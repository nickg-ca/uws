//! Low-level ISA step lemmas and GHASH macro-block lemmas for
//! `uws_aes128_ctr_ghash_stitched_aesni` (`2,371` bytes).

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::{
    lemma_decode_addsub_r64_imm8, lemma_decode_alu_ri64_s8, lemma_decode_no_prefix,
    spec_modrm_byte,
};
use crate::exec_proof::{
    REG_R11, REG_RAX, REG_RDI, REG_RDX, REG_RSI, lemma_exec_snoc, lemma_pack_u64_w32_zero_ext,
    lemma_read_write_reg64_diff, lemma_read_write_reg64_w32_same, lemma_step_alu_reg_dst,
    lemma_step_bytes_from_decode, lemma_write_reg_len, spec_exec_n_from, spec_mem_eq_outside,
    spec_perms_eq, spec_reg64,
};
use crate::ghash::{
    lemma_get_u64_le_pair, lemma_ghash_vex_bits, lemma_u64_byte_eq_shift, lemma_vpclmulqdq_128_low,
    lemma_vpclmulqdq_pair, lemma_vpshufd_128_low, lemma_vpshufd_4e_pair, lemma_vpslldq_128_low,
    lemma_vpsrldq_128_low, lemma_vpxor_pair, lemma_vpxor_xmm_pair, spec_ghash_prep,
    spec_ghash_reduce64, spec_ghash_reduce_parts, spec_kmul_parts, spec_pair_to_xmm,
};
use crate::kernel_bytes::UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES;
use crate::simd_exec_aead::{
    lemma_decode_vex2_bin_rr, lemma_decode_vex2_shift_imm, lemma_decode_vex2_vpshufd_rr,
    lemma_decode_vex3_bin_rr, lemma_decode_vex3_shift_imm, lemma_decode_vex3_vpclmulqdq_rr,
    lemma_decode_vex3_vpshufd_rr, lemma_modrm_reg_reg, lemma_read_write_xmm_same_128,
    lemma_read_write_ymm_diff, lemma_step_simd_bin_imm_rr, lemma_step_simd_bin_rr,
    lemma_step_simd_shift_imm, lemma_step_simd_shuffle_imm_rr, lemma_write_ymm_preserves_other_xmm,
    spec_pad_zero_32, spec_xmm, spec_ymm,
};
use uws_x86_ct::isa::decoder::{
    spec_decode_0f_b0_ff, spec_decode_0f_escape, spec_decode_after_prefixes, spec_decode_modrm,
    spec_decode_primary_high, spec_decode_x86_64,
};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::semantics::{
    eval_inst_ext_spec, eval_inst_raw_spec, eval_misc_cond_spec, eval_mov_basic_spec,
    spec_attach_sink_obs_concrete, spec_bswap_concrete, spec_obs_base, spec_write_loc_concrete,
};
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdBinImmOp, SimdShiftImmOp, SimdShuffleImmOp, spec_clmul64, spec_eval_simd_bin,
    spec_eval_simd_bin_imm, spec_eval_simd_shift_imm, spec_eval_simd_shuffle_imm, spec_get_u32_le,
    spec_u64_byte, spec_zero_upper_32,
};

pub const AES_GCM_STITCHED_LEN: usize = 2371;

/// Exact instruction count executed by `uws_aes128_ctr_ghash_stitched_aesni` for `bulk_len`.
pub open spec fn spec_stitched_steps(bulk_len: nat) -> nat {
    let groups = bulk_len / 64;
    if groups == 0 {
        47
    } else {
        230 + ((groups - 1) as nat) * 161 + 2 + 62 + 28
    }
}

/// Three-range memory framing helper: `m1` agrees with `m0` outside
/// `[a1, a1+n1) ∪ [a2, a2+n2) ∪ [a3, a3+n3)`.
pub open spec fn spec_mem_eq_outside3(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    a1: u64,
    n1: nat,
    a2: u64,
    n2: nat,
    a3: u64,
    n3: nat,
) -> bool {
    forall|a: u64|
        !((a1 as int) <= (a as int) && (a as int) < (a1 as int) + (n1 as int))
            && !((a2 as int) <= (a as int) && (a as int) < (a2 as int) + (n2 as int))
            && !((a3 as int) <= (a as int) && (a as int) < (a3 as int) + (n3 as int))
            ==> m1[a] == m0[a]
}

pub proof fn lemma_mem_eq_outside_to3(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    a1: u64,
    n1: nat,
    a2: u64,
    n2: nat,
    a3: u64,
    n3: nat,
)
    requires
        spec_mem_eq_outside(m0, m1, a1, n1)
            || spec_mem_eq_outside(m0, m1, a2, n2)
            || spec_mem_eq_outside(m0, m1, a3, n3),
    ensures
        spec_mem_eq_outside3(m0, m1, a1, n1, a2, n2, a3, n3),
{
}

pub proof fn lemma_mem_eq_outside3_trans(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    a1: u64,
    n1: nat,
    a2: u64,
    n2: nat,
    a3: u64,
    n3: nat,
)
    requires
        spec_mem_eq_outside3(m0, m1, a1, n1, a2, n2, a3, n3),
        spec_mem_eq_outside3(m1, m2, a1, n1, a2, n2, a3, n3),
    ensures
        spec_mem_eq_outside3(m0, m2, a1, n1, a2, n2, a3, n3),
{
}

pub proof fn lemma_vmovdqu_load128_xmm(
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    dst: u8,
    ea: u64,
    val16: Seq<u8>,
)
    requires
        s0.ymm.len() == 512,
        dst < 16u8,
        val16.len() == 16,
        crate::exec_proof::spec_mem_bytes(s0.mem, ea, 16) == val16,
        s1.ymm == uws_x86_ct::isa::simd::spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < 16 { s0.mem[(ea as int + i) as u64] } else { 0u8 }),
        ),
    ensures
        spec_xmm(s1, dst) == val16,
        forall|r: u8| 0 <= r < 16u8 && r != dst ==> spec_ymm(s1, r) == spec_ymm(s0, r) && spec_xmm(s1, r) == spec_xmm(s0, r),
{
    let raw = Seq::new(32, |i: int| if i < 16 { s0.mem[(ea as int + i) as u64] } else { 0u8 });
    assert(raw =~= spec_pad_zero_32(val16));
    lemma_read_write_xmm_same_128(s0.ymm, dst, val16);
    assert forall|r: u8| 0 <= r < 16u8 && r != dst implies spec_ymm(s1, r) == spec_ymm(s0, r) && spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, dst, r, spec_pad_zero_32(val16));
        lemma_write_ymm_preserves_other_xmm(s0, s1, dst, spec_pad_zero_32(val16), r);
    };
}

proof fn lemma_read_reg_w32_eq_low32(regs: Seq<u8>, r: u8)
    requires
        regs.len() == 128,
        r < 16u8,
    ensures
        spec_read_reg_concrete(regs, r, Width::W32, true)
            == (spec_read_reg_concrete(regs, r, Width::W64, true) & 0xffff_ffffu64),
{
    let base = (r as int) * 8;
    let b0 = regs[base]; let b1 = regs[base + 1];
    let b2 = regs[base + 2]; let b3 = regs[base + 3];
    let b4 = regs[base + 4]; let b5 = regs[base + 5];
    let b6 = regs[base + 6]; let b7 = regs[base + 7];
    let u0 = b0 as u64; let u1 = b1 as u64; let u2 = b2 as u64; let u3 = b3 as u64;
    let u4 = b4 as u64; let u5 = b5 as u64; let u6 = b6 as u64; let u7 = b7 as u64;
    assert(spec_read_reg_concrete(regs, r, Width::W32, true)
        == (spec_read_reg_concrete(regs, r, Width::W64, true) & 0xffff_ffffu64)) by {
        reveal(spec_read_reg_concrete);
        assert(Width::W32.spec_bytes() == 4 && Width::W64.spec_bytes() == 8);
        assert(spec_reg_byte_index(r, Width::W32, true, 0) == base
            && spec_reg_byte_index(r, Width::W64, true, 0) == base);
        assert(((u0 | (u1 << 8u64) | (u2 << 16u64) | (u3 << 24u64)
            | (u4 << 32u64) | (u5 << 40u64) | (u6 << 48u64) | (u7 << 56u64)) & 0xffff_ffffu64)
            == (u0 | (u1 << 8u64) | (u2 << 16u64) | (u3 << 24u64)
                | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64))) by (bit_vector)
            requires u0 < 256u64, u1 < 256u64, u2 < 256u64, u3 < 256u64,
                u4 < 256u64, u5 < 256u64, u6 < 256u64, u7 < 256u64;
    };
}

/// Decode and step `mov eax, edx` (`89 d0`, 2 bytes).
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
pub proof fn lemma_decode_step_mov_eax_edx(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x89u8 && code[off + 1] == 0xd0u8,
    ensures
        crate::exec_proof::spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.flags == s0.flags,
        s1.if_flag == s0.if_flag,
        s1.rip == code_base.wrapping_add((off + 2) as u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, REG_RAX) == (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let inst = X86Inst::Mov {
        width: Width::W32,
        has_rex: true,
        dst: RegOrMem::Reg(0u8),
        src_op: Operand::Reg(2u8),
    };
    assert(0xd0u8 == spec_modrm_byte(3u8, 2u8, 0u8)) by (compute_only);
    lemma_modrm_reg_reg(code, off + 1, false, false, false, 2u8, 0u8);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 2usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, s0.rip, inst, 2usize);
    let fallthrough = s0.rip.wrapping_add(2u64);
    let rdx_v = spec_reg64(s0, REG_RDX);
    let low32 = rdx_v & 0xffff_ffffu64;
    lemma_read_reg_w32_eq_low32(s0.regs, 2u8);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s0.regs, 0u8, Width::W32, true, low32),
        rip: fallthrough,
        ..s0
    };
    lemma_write_reg_len(s0.regs, 0u8, Width::W32, true, low32);
    let obs = SpecObs { mem_read: None, mem_write: None, ..spec_obs_base(s0.rip, fallthrough) };
    assert(eval_inst_ext_spec(inst, 2u64, ext, s0)
        == Some((s1, spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s0,
        inst,
        2usize,
        s1,
        spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, obs),
    );
    lemma_read_write_reg64_w32_same(s0.regs, 0u8, low32);
    assert((low32 & 0xffff_ffffu64) == low32) by (bit_vector)
        requires low32 == (rdx_v & 0xffff_ffffu64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(s0.regs, 0u8, r, Width::W32, true, low32);
    };
    s1
}

/// Decode and step `bswap eax` (`0f c8`, 2 bytes).
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
pub proof fn lemma_decode_step_bswap_eax(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x0fu8 && code[off + 1] == 0xc8u8,
    ensures
        crate::exec_proof::spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.flags == s0.flags,
        s1.if_flag == s0.if_flag,
        s1.rip == code_base.wrapping_add((off + 2) as u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, REG_RAX) == spec_bswap_concrete(Width::W32, spec_reg64(s0, REG_RAX) & 0xffff_ffffu64),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let inst = X86Inst::Bswap { width: Width::W32, reg: 0u8 };
    assert(((0xc8u8 - 0xc8u8) as u8 | 0u8) == 0u8) by (bit_vector);
    assert(spec_decode_0f_b0_ff(code, off, 0xc8u8, (off + 2) as usize, false, false, false, false, false, false)
        == Some((inst, 2usize))) by {
        reveal(spec_decode_0f_b0_ff);
    };
    assert(spec_decode_0f_escape(code, off, (off + 1) as usize, s0.rip, false, false, false, false, false, false)
        == Some((inst, 2usize))) by {
        reveal(spec_decode_0f_escape);
    };
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 2usize))) by {
        reveal(spec_decode_after_prefixes);
        assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    };
    lemma_decode_no_prefix(code, off, s0.rip, inst, 2usize);
    let fallthrough = s0.rip.wrapping_add(2u64);
    let rax_v = spec_reg64(s0, REG_RAX);
    let low32 = rax_v & 0xffff_ffffu64;
    lemma_read_reg_w32_eq_low32(s0.regs, 0u8);
    let swapped = spec_bswap_concrete(Width::W32, low32);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s0.regs, 0u8, Width::W32, true, swapped),
        rip: fallthrough,
        ..s0
    };
    lemma_write_reg_len(s0.regs, 0u8, Width::W32, true, swapped);
    let obs = spec_obs_base(s0.rip, fallthrough);
    assert(eval_inst_ext_spec(inst, 2u64, ext, s0)
        == Some((s1, spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_misc_cond_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s0,
        inst,
        2usize,
        s1,
        spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, obs),
    );
    lemma_read_write_reg64_w32_same(s0.regs, 0u8, swapped);
    assert((swapped & 0xffff_ffffu64) == swapped) by {
        let b0 = spec_extract_byte(low32, 3) as u64;
        let b1 = spec_extract_byte(low32, 2) as u64;
        let b2 = spec_extract_byte(low32, 1) as u64;
        let b3 = spec_extract_byte(low32, 0) as u64;
        assert(swapped == (b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
            | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)));
        assert(((b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
            | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)) & 0xffff_ffffu64)
            == (b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
            | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64))) by (bit_vector)
            requires b0 < 256u64, b1 < 256u64, b2 < 256u64, b3 < 256u64;
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(s0.regs, 0u8, r, Width::W32, true, swapped);
    };
    s1
}

/// Decode and step `and r11, -64` (`49 83 e3 c0`, 4 bytes).
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
pub proof fn lemma_decode_step_and_r11_neg64(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x49u8 && code[off + 1] == 0x83u8 && code[off + 2] == 0xe3u8 && code[off + 3] == 0xc0u8,
    ensures
        crate::exec_proof::spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.if_flag == s0.if_flag,
        s1.rip == code_base.wrapping_add((off + 4) as u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, REG_R11) == ((spec_reg64(s0, REG_R11) / 64u64) * 64u64) as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_R11 ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let mask: u64 = 0xffff_ffff_ffff_ffc0u64;
    assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_u64(0xc0u8) == 0xffff_ffff_ffff_ffc0u64) by (compute_only);
    assert(uws_x86_ct::isa::decoder::spec_alu_op_from_code(4u8) == AluOp::And) by (compute_only);
    lemma_decode_alu_ri64_s8(code, off, s0.rip, 4u8, AluOp::And, REG_R11, 0xc0u8);
    let s1 = lemma_step_alu_reg_dst(code, code_base, ext, s0, 4usize, AluOp::And, Width::W64, true, REG_R11, Operand::Imm(mask), mask, None);
    let v = spec_reg64(s0, REG_R11);
    assert((v & 0xffff_ffff_ffff_ffc0u64) == ((v / 64u64) * 64u64) as u64) by (bit_vector);
    s1
}

/// Decode and step `add rsi/rdi, 64` or `sub r11, 64` (4 bytes).
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
pub proof fn lemma_decode_step_addsub_r64_64(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    is_sub: bool,
    reg: u8,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        (!is_sub && reg == REG_RSI && code[off] == 0x48u8 && code[off + 1] == 0x83u8 && code[off + 2] == 0xc6u8 && code[off + 3] == 0x40u8)
            || (!is_sub && reg == REG_RDI && code[off] == 0x48u8 && code[off + 1] == 0x83u8 && code[off + 2] == 0xc7u8 && code[off + 3] == 0x40u8)
            || (is_sub && reg == REG_R11 && code[off] == 0x49u8 && code[off + 1] == 0x83u8 && code[off + 2] == 0xebu8 && code[off + 3] == 0x40u8),
    ensures
        crate::exec_proof::spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.if_flag == s0.if_flag,
        s1.rip == code_base.wrapping_add((off + 4) as u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, reg) == (if is_sub { spec_reg64(s0, reg).wrapping_sub(64u64) } else { spec_reg64(s0, reg).wrapping_add(64u64) }),
        forall|r: u8| 0 <= r < 16u8 && r != reg ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_u64(0x40u8) == 64u64) by (bit_vector);
    let ext_f: u8 = if is_sub { 5u8 } else { 0u8 };
    let op = if is_sub { AluOp::Sub } else { AluOp::Add };
    lemma_decode_addsub_r64_imm8(code, off, s0.rip, ext_f, op, reg, 0x40u8);
    lemma_step_alu_reg_dst(code, code_base, ext, s0, 4usize, op, Width::W64, true, reg, Operand::Imm(64u64), 64u64, None)
}

/// Execute `UWS_AEAD_GHASH_PREP(dst, src)` (8 insts, 42 bytes, `dst in 8..12`, `src in {0, 1}`).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_ghash_prep(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    dst: u8,
    src: u8,
    v: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        (dst == 8u8 && off == 0x0f3int && src == 0u8)
            || (dst == 9u8 && off == 0x17fint && src == 1u8)
            || (dst == 10u8 && off == 0x20bint && src == 1u8)
            || (dst == 11u8 && off == 0x297int && src == 1u8),
        exts.len() >= idx + 8,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, src) == spec_pair_to_xmm(v.0, v.1),
        spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + 42) as u64),
        spec_perms_eq(s0, s),
        spec_xmm(s, dst) == spec_pair_to_xmm(spec_ghash_prep(v).0, spec_ghash_prep(v).1),
        forall|r: u8| 0 <= r < 16u8 && r != dst && r != 14u8 && r != 15u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    lemma_ghash_vex_bits();
    let pv = spec_ghash_prep(v);
    lemma_decode_vex2_shift_imm(code, off, s0.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, false, 14u8, src, 1u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[idx as int], s0, 5usize, SimdShiftImmOp::Vpsllq, false, 14u8, src, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_decode_vex2_shift_imm(code, off + 5, s1.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, false, 15u8, src, 63u8);
    let s2 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdShiftImmOp::Vpsrlq, false, 15u8, src, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vex3_shift_imm(code, off + 10, s2.rip, 0xc1u8, 0x01u8, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 15u8, 15u8, 8u8);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 6usize, SimdShiftImmOp::Vpslldq, false, 15u8, 15u8, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vex3_bin_rr(code, off + 16, s3.rip, 0x41u8, 0x09u8, 0xebu8, SimdAluOp::Vpor, false, dst, 14u8, 15u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, SimdAluOp::Vpor, false, dst, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex2_vpshufd_rr(code, off + 21, s4.rip, false, 14u8, src, 0xffu8);
    let s5 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 4) as int], s4, 5usize, SimdShuffleImmOp::Vpshufd, false, 14u8, src, 0xffu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_vpshufd_128_low(spec_ymm(s4, src), 0xffu8);
    lemma_get_u64_le_pair(v.0, v.1);
    assert(spec_get_u32_le(spec_ymm(s4, src), 12) == (v.1 >> 32u64) as u32) by {
        let v1 = v.1;
        lemma_u64_byte_eq_shift(v1, 4); lemma_u64_byte_eq_shift(v1, 5);
        lemma_u64_byte_eq_shift(v1, 6); lemma_u64_byte_eq_shift(v1, 7);
        assert((v1 >> 32u64) as u32 == ((((v1 >> 32u64) & 0xffu64) as u8 as u32)
            | ((((v1 >> 40u64) & 0xffu64) as u8 as u32) << 8u32)
            | ((((v1 >> 48u64) & 0xffu64) as u8 as u32) << 16u32)
            | ((((v1 >> 56u64) & 0xffu64) as u8 as u32) << 24u32))) by (bit_vector);
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s5, r) == spec_xmm(s4, r) by {
        lemma_read_write_ymm_diff(s4.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s4, src), 0xffu8), false));
    };
    lemma_decode_vex3_shift_imm(code, off + 26, s5.rip, 0xc1u8, 0x09u8, 0x72u8, 4u8, SimdShiftImmOp::Vpsrad, false, 14u8, 14u8, 31u8);
    let s6 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 5) as int], s5, 6usize, SimdShiftImmOp::Vpsrad, false, 14u8, 14u8, 31u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s6, r) == spec_xmm(s5, r) by {
        lemma_read_write_ymm_diff(s5.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrad, spec_ymm(s5, 14u8), 31u8), false));
    };
    lemma_decode_vex3_bin_rr(code, off + 32, s6.rip, 0x41u8, 0x09u8, 0xdbu8, SimdAluOp::Vpand, false, 14u8, 14u8, 13u8);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdAluOp::Vpand, false, 14u8, 14u8, 13u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s7, r) == spec_xmm(s6, r) by {
        lemma_read_write_ymm_diff(s6.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpand, spec_ymm(s6, 14u8), spec_ymm(s6, 13u8)), false));
    };
    let b2_xor = (0x01u8 | ((dst ^ 0x0fu8) << 3u8)) as u8;
    assert(b2_xor == (0x79u8 - (dst * 8u8) as u8));
    assert(code[off + 39] == b2_xor) by {
        if dst == 8u8 { assert(code[0x11a] == 0x39u8); }
        else if dst == 9u8 { assert(code[0x1a6] == 0x31u8); }
        else if dst == 10u8 { assert(code[0x232] == 0x29u8); }
        else { assert(code[0x2be] == 0x21u8); }
    };
    assert((0x79u8 - (8u8 * 8u8)) == 0x39u8 && (0x79u8 - (9u8 * 8u8)) == 0x31u8
        && (0x79u8 - (10u8 * 8u8)) == 0x29u8 && (0x79u8 - (11u8 * 8u8)) == 0x21u8) by (bit_vector);
    lemma_decode_vex3_bin_rr(code, off + 37, s7.rip, 0x41u8, b2_xor, 0xefu8, SimdAluOp::Vpxor, false, dst, dst, 14u8);
    let s8 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], s7, 5usize, SimdAluOp::Vpxor, false, dst, dst, 14u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    let slo = v.0 << 1u64;
    let shi = (v.1 << 1u64) | (v.0 >> 63u64);
    assert(spec_xmm(s4, dst) =~= spec_pair_to_xmm(slo, shi)) by {
        let v0 = v.0; let v1 = v.1;
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s4, dst)[i] == spec_pair_to_xmm(slo, shi)[i] by {
            if i < 8 {
                let sh = (i * 8) as u64;
                lemma_u64_byte_eq_shift(v0 << 1u64, i);
                lemma_u64_byte_eq_shift(slo, i);
                assert(((((v0 << 1u64) >> sh) & 0xffu64) as u8 | 0u8) == (((slo >> sh) & 0xffu64) as u8)) by (bit_vector)
                    requires slo == (v0 << 1u64), sh < 64u64;
            } else {
                let sh = ((i - 8) * 8) as u64;
                lemma_u64_byte_eq_shift(v1 << 1u64, i - 8);
                lemma_u64_byte_eq_shift(v0 >> 63u64, i - 8);
                lemma_u64_byte_eq_shift(shi, i - 8);
                assert(((((v1 << 1u64) >> sh) & 0xffu64) as u8 | (((v0 >> 63u64) >> sh) & 0xffu64) as u8)
                    == (((shi >> sh) & 0xffu64) as u8)) by (bit_vector)
                    requires shi == ((v1 << 1u64) | (v0 >> 63u64)), sh < 64u64;
            }
        };
    };
    let mask_neg = (v.1 & 0x8000_0000_0000_0000u64) != 0u64;
    let mpair = if mask_neg { (1u64, 0xc200_0000_0000_0000u64) } else { (0u64, 0u64) };
    assert(spec_xmm(s7, 14u8) =~= spec_pair_to_xmm(mpair.0, mpair.1)) by {
        let raw_and = spec_eval_simd_bin(SimdAluOp::Vpand, spec_ymm(s6, 14u8), spec_ymm(s6, 13u8));
        assert(spec_zero_upper_32(raw_and, false) =~= spec_pad_zero_32(Seq::new(16, |i: int| raw_and[i])));
        lemma_read_write_xmm_same_128(s6.ymm, 14u8, Seq::new(16, |i: int| raw_and[i]));
        let w3 = (v.1 >> 32u64) as u32;
        let sm = ((w3 as i32) >> 31i32) as u32;
        let v1 = v.1;
        assert(sm == (if mask_neg { 0xffff_ffffu32 } else { 0u32 })) by (bit_vector)
            requires mask_neg == ((v1 & 0x8000_0000_0000_0000u64) != 0u64), w3 == (v1 >> 32u64) as u32, sm == ((w3 as i32) >> 31i32) as u32;
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s7, 14u8)[i] == spec_pair_to_xmm(mpair.0, mpair.1)[i] by {
            let mb = if mask_neg { 0xffu8 } else { 0u8 };
            assert(spec_xmm(s6, 14u8)[i] == mb) by {
                assert(((0xffu8 >> 0u8) & 3u8) == 3u8 && ((0xffu8 >> 2u8) & 3u8) == 3u8
                    && ((0xffu8 >> 4u8) & 3u8) == 3u8 && ((0xffu8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
                assert(spec_get_u32_le(spec_ymm(s5, 14u8), (i / 4) * 4) == w3);
                let sh = ((i % 4) * 8) as u32;
                assert(((sm >> sh) & 0xffu32) as u8 == mb) by (bit_vector)
                    requires sm == (if mask_neg { 0xffff_ffffu32 } else { 0u32 }), mb == (if mask_neg { 0xffu8 } else { 0u8 }), sh == 0u32 || sh == 8u32 || sh == 16u32 || sh == 24u32;
            };
            let cb = spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)[i];
            assert(spec_ymm(s6, 13u8)[i] == cb && spec_ymm(s6, 14u8)[i] == mb);
            assert((mb & cb) == (if mask_neg { cb } else { 0u8 })) by (bit_vector)
                requires mb == (if mask_neg { 0xffu8 } else { 0u8 });
            if !mask_neg {
                let bsh = ((i % 8) * 8) as u64;
                lemma_u64_byte_eq_shift(0u64, i % 8);
                assert(((0u64 >> bsh) & 0xffu64) == 0u64) by (bit_vector) requires bsh < 64u64;
            }
        };
    };
    lemma_vpxor_xmm_pair(s7, s8, dst, dst, 14u8, (slo, shi), mpair);
    assert((slo ^ 0u64) == slo && (shi ^ 0u64) == shi) by (bit_vector);
    assert(spec_xmm(s8, dst) == spec_pair_to_xmm(pv.0, pv.1));
    assert forall|r: u8| 0 <= r < 16u8 && r != dst && r != 14u8 && r != 15u8 implies spec_xmm(s8, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsllq, spec_ymm(s0, src), 1u8), false));
        lemma_read_write_ymm_diff(s1.ymm, 15u8, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrlq, spec_ymm(s1, src), 63u8), false));
        lemma_read_write_ymm_diff(s2.ymm, 15u8, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s2, 15u8), 8u8), false));
        lemma_read_write_ymm_diff(s3.ymm, dst, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpor, spec_ymm(s3, 14u8), spec_ymm(s3, 15u8)), false));
        lemma_read_write_ymm_diff(s7.ymm, dst, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s7, dst), spec_ymm(s7, 14u8)), false));
    };
    s8
}

/// Execute `UWS_AEAD_GHASH_REDUCE(dst, xmm4, xmm5, xmm6)` (11 insts, 52 bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_ghash_reduce(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    dst: u8,
    lo: (u64, u64),
    mid: (u64, u64),
    hi: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        (dst == 1u8 && (off == 0x14bint || off == 0x1d7int || off == 0x263int))
            || (dst == 7u8 && (off == 0x69dint || off == 0x86eint)),
        exts.len() >= idx + 11,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, 4u8) == spec_pair_to_xmm(lo.0, lo.1),
        spec_xmm(s0, 5u8) == spec_pair_to_xmm(mid.0, mid.1),
        spec_xmm(s0, 6u8) == spec_pair_to_xmm(hi.0, hi.1),
        spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 11) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + 52) as u64),
        spec_perms_eq(s0, s),
        spec_xmm(s, dst) == spec_pair_to_xmm(
            spec_ghash_reduce_parts(lo, mid, hi).0,
            spec_ghash_reduce_parts(lo, mid, hi).1,
        ),
        forall|r: u8| 0 <= r < 16u8 && r != dst && r != 4u8 && r != 6u8 && r != 14u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    lemma_ghash_vex_bits();
    let lo_c = (lo.0, lo.1 ^ mid.0);
    let hi_c = (hi.0 ^ mid.1, hi.1);
    let r1 = spec_ghash_reduce64(lo_c);
    let r2 = spec_ghash_reduce64(r1);
    let res = spec_ghash_reduce_parts(lo, mid, hi);
    assert(code[off + 51] == spec_modrm_byte(3u8, dst, 4u8)
        && code[off + 20] == 0x59u8 && code[off + 35] == 0x59u8) by {
        if off == 0x14bint { assert(code[0x17e] == 0xccu8 && code[0x15f] == 0x59u8 && code[0x16e] == 0x59u8); }
        else if off == 0x1d7int { assert(code[0x20a] == 0xccu8 && code[0x1eb] == 0x59u8 && code[0x1fa] == 0x59u8); }
        else if off == 0x263int { assert(code[0x296] == 0xccu8 && code[0x277] == 0x59u8 && code[0x286] == 0x59u8); }
        else if off == 0x69dint { assert(code[0x6d0] == 0xfcu8 && code[0x6b1] == 0x59u8 && code[0x6c0] == 0x59u8); }
        else { assert(code[0x8a1] == 0xfcu8 && code[0x882] == 0x59u8 && code[0x891] == 0x59u8); }
    };
    lemma_decode_vex2_shift_imm(code, off, s0.rip, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 14u8, 5u8, 8u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[idx as int], s0, 5usize, SimdShiftImmOp::Vpslldq, false, 14u8, 5u8, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(spec_xmm(s0, 5u8) =~= spec_ymm(s0, 5u8).subrange(0, 16));
    lemma_vpslldq_128_low(spec_ymm(s0, 5u8), 8u8);
    lemma_read_write_xmm_same_128(s0.ymm, 14u8, Seq::new(16, |i: int| spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s0, 5u8), 8u8)[i]));
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s0, 5u8), 8u8), false));
    };
    assert(spec_xmm(s1, 14u8) =~= spec_pair_to_xmm(0u64, mid.0)) by {
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s1, 14u8)[i] == spec_pair_to_xmm(0u64, mid.0)[i] by {
            if i < 8 {
                lemma_u64_byte_eq_shift(0u64, i);
                let sh = (i * 8) as u64;
                assert(((0u64 >> sh) & 0xffu64) == 0u64) by (bit_vector) requires sh < 64u64;
            }
        };
    };
    lemma_decode_vex2_bin_rr(code, off + 5, s1.rip, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s2, r) == spec_xmm(s1, r) by {
        lemma_read_write_ymm_diff(s1.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s1, 14u8), spec_ymm(s1, 4u8)), false));
    };
    lemma_vpxor_xmm_pair(s1, s2, 4u8, 14u8, 4u8, (0u64, mid.0), lo);
    let lo0 = lo.0; let lo1 = lo.1; let mid0 = mid.0;
    assert((0u64 ^ lo0) == lo0 && (mid0 ^ lo1) == (lo1 ^ mid0)) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, off + 9, s2.rip, 0x73u8, 3u8, SimdShiftImmOp::Vpsrldq, false, 14u8, 5u8, 8u8);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 5usize, SimdShiftImmOp::Vpsrldq, false, 14u8, 5u8, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s3, r) == spec_xmm(s2, r) by {
        lemma_read_write_ymm_diff(s2.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrldq, spec_ymm(s2, 5u8), 8u8), false));
    };
    assert(spec_ymm(s2, 5u8).subrange(0, 16) =~= spec_pair_to_xmm(mid.0, mid.1));
    lemma_vpsrldq_128_low(spec_ymm(s2, 5u8), 8u8);
    lemma_read_write_xmm_same_128(s2.ymm, 14u8, Seq::new(16, |i: int| spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrldq, spec_ymm(s2, 5u8), 8u8)[i]));
    assert(spec_xmm(s3, 14u8) =~= spec_pair_to_xmm(mid.1, 0u64)) by {
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s3, 14u8)[i] == spec_pair_to_xmm(mid.1, 0u64)[i] by {
            if i >= 8 {
                let sh = ((i - 8) * 8) as u64;
                lemma_u64_byte_eq_shift(0u64, i - 8);
                assert(((0u64 >> sh) & 0xffu64) == 0u64) by (bit_vector) requires sh < 64u64;
            }
        };
    };
    lemma_decode_vex2_bin_rr(code, off + 14, s3.rip, 0xefu8, SimdAluOp::Vpxor, false, 6u8, 14u8, 6u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, false, 6u8, 14u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert forall|r: u8| 0 <= r < 16u8 && r != 6u8 implies spec_xmm(s4, r) == spec_xmm(s3, r) by {
        lemma_read_write_ymm_diff(s3.ymm, 6u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s3, 14u8), spec_ymm(s3, 6u8)), false));
    };
    lemma_vpxor_xmm_pair(s3, s4, 6u8, 14u8, 6u8, (mid.1, 0u64), hi);
    let hi0 = hi.0; let hi1 = hi.1; let mid1 = mid.1;
    assert((mid1 ^ hi0) == (hi0 ^ mid1) && (0u64 ^ hi1) == hi1) by (bit_vector);
    // Reduce64 step 1
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 18, s4.rip, 0x43u8, 0x59u8, 14u8, 4u8, 13u8, 0x10u8);
    let s5 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 4) as int], s4, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, 4u8, 13u8, 0x10u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s5, r) == spec_xmm(s4, r) by {
        lemma_read_write_ymm_diff(s4.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s4, 4u8), spec_ymm(s4, 13u8), 0x10u8), false));
    };
    assert(spec_ymm(s4, 4u8).subrange(0, 16) =~= spec_pair_to_xmm(lo_c.0, lo_c.1));
    assert(spec_ymm(s4, 13u8).subrange(0, 16) =~= spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    lemma_vpclmulqdq_128_low(spec_ymm(s4, 4u8), spec_ymm(s4, 13u8), 0x10u8);
    lemma_vpclmulqdq_pair(lo_c, (1u64, 0xc200_0000_0000_0000u64), 0x10u8);
    let p1 = spec_clmul64(lo_c.0, 0xc200_0000_0000_0000u64);
    lemma_read_write_xmm_same_128(s4.ymm, 14u8, Seq::new(16, |i: int| spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s4, 4u8), spec_ymm(s4, 13u8), 0x10u8)[i]));
    assert(spec_xmm(s5, 14u8) =~= spec_pair_to_xmm(p1.0, p1.1));
    lemma_decode_vex2_vpshufd_rr(code, off + 24, s5.rip, false, 4u8, 4u8, 0x4eu8);
    let s6 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 5) as int], s5, 5usize, SimdShuffleImmOp::Vpshufd, false, 4u8, 4u8, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s6, r) == spec_xmm(s5, r) by {
        lemma_read_write_ymm_diff(s5.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s5, 4u8), 0x4eu8), false));
    };
    assert(spec_ymm(s5, 4u8).subrange(0, 16) =~= spec_pair_to_xmm(lo_c.0, lo_c.1));
    lemma_vpshufd_128_low(spec_ymm(s5, 4u8), 0x4eu8);
    lemma_vpshufd_4e_pair(lo_c);
    lemma_read_write_xmm_same_128(s5.ymm, 4u8, Seq::new(16, |i: int| spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s5, 4u8), 0x4eu8)[i]));
    assert(spec_xmm(s6, 4u8) =~= spec_pair_to_xmm(lo_c.1, lo_c.0));
    lemma_decode_vex2_bin_rr(code, off + 29, s6.rip, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 4usize, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s7, r) == spec_xmm(s6, r) by {
        lemma_read_write_ymm_diff(s6.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s6, 14u8), spec_ymm(s6, 4u8)), false));
    };
    lemma_vpxor_xmm_pair(s6, s7, 4u8, 14u8, 4u8, p1, (lo_c.1, lo_c.0));
    let p10 = p1.0; let p11 = p1.1; let loc0 = lo_c.0; let loc1 = lo_c.1;
    assert((p10 ^ loc1) == (loc1 ^ p10) && (p11 ^ loc0) == (loc0 ^ p11)) by (bit_vector);
    // Reduce64 step 2
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 33, s7.rip, 0x43u8, 0x59u8, 14u8, 4u8, 13u8, 0x10u8);
    let s8 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 7) as int], s7, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, 4u8, 13u8, 0x10u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s8, r) == spec_xmm(s7, r) by {
        lemma_read_write_ymm_diff(s7.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s7, 4u8), spec_ymm(s7, 13u8), 0x10u8), false));
    };
    assert(spec_ymm(s7, 4u8).subrange(0, 16) =~= spec_pair_to_xmm(r1.0, r1.1));
    assert(spec_ymm(s7, 13u8).subrange(0, 16) =~= spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    lemma_vpclmulqdq_128_low(spec_ymm(s7, 4u8), spec_ymm(s7, 13u8), 0x10u8);
    lemma_vpclmulqdq_pair(r1, (1u64, 0xc200_0000_0000_0000u64), 0x10u8);
    let p2 = spec_clmul64(r1.0, 0xc200_0000_0000_0000u64);
    lemma_read_write_xmm_same_128(s7.ymm, 14u8, Seq::new(16, |i: int| spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s7, 4u8), spec_ymm(s7, 13u8), 0x10u8)[i]));
    assert(spec_xmm(s8, 14u8) =~= spec_pair_to_xmm(p2.0, p2.1));
    lemma_decode_vex2_vpshufd_rr(code, off + 39, s8.rip, false, 4u8, 4u8, 0x4eu8);
    let s9 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 8) as int], s8, 5usize, SimdShuffleImmOp::Vpshufd, false, 4u8, 4u8, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s9, r) == spec_xmm(s8, r) by {
        lemma_read_write_ymm_diff(s8.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s8, 4u8), 0x4eu8), false));
    };
    assert(spec_ymm(s8, 4u8).subrange(0, 16) =~= spec_pair_to_xmm(r1.0, r1.1));
    lemma_vpshufd_128_low(spec_ymm(s8, 4u8), 0x4eu8);
    lemma_vpshufd_4e_pair(r1);
    lemma_read_write_xmm_same_128(s8.ymm, 4u8, Seq::new(16, |i: int| spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s8, 4u8), 0x4eu8)[i]));
    assert(spec_xmm(s9, 4u8) =~= spec_pair_to_xmm(r1.1, r1.0));
    lemma_decode_vex2_bin_rr(code, off + 44, s9.rip, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    let s10 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 9) as int], s9, 4usize, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s10, r) == spec_xmm(s9, r) by {
        lemma_read_write_ymm_diff(s9.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s9, 14u8), spec_ymm(s9, 4u8)), false));
    };
    lemma_vpxor_xmm_pair(s9, s10, 4u8, 14u8, 4u8, p2, (r1.1, r1.0));
    let p20 = p2.0; let p21 = p2.1; let r10 = r1.0; let r11 = r1.1;
    assert((p20 ^ r11) == (r11 ^ p20) && (p21 ^ r10) == (r10 ^ p21)) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, off + 48, s10.rip, 0xefu8, SimdAluOp::Vpxor, false, dst, 6u8, 4u8);
    let s11 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 10) as int], s10, 4usize, SimdAluOp::Vpxor, false, dst, 6u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    assert forall|r: u8| 0 <= r < 16u8 && r != dst implies spec_xmm(s11, r) == spec_xmm(s10, r) by {
        lemma_read_write_ymm_diff(s10.ymm, dst, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s10, 6u8), spec_ymm(s10, 4u8)), false));
    };
    lemma_vpxor_xmm_pair(s10, s11, dst, 6u8, 4u8, hi_c, r2);
    assert(spec_xmm(s11, dst) =~= spec_pair_to_xmm(res.0, res.1));
    s11
}

/// Execute `UWS_AEAD_GHASH_KMUL_SET(a, b, xmm4, xmm5, xmm6)` (9 insts, 46 bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_ghash_kmul_set(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    a_reg: u8,
    b_reg: u8,
    a: (u64, u64),
    b: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        (off == 0x11dint && a_reg == 0u8 && b_reg == 8u8)
            || (off == 0x1a9int && a_reg == 1u8 && b_reg == 8u8)
            || (off == 0x235int && a_reg == 1u8 && b_reg == 8u8)
            || ((off == 0x4e4int || off == 0x780int) && a_reg == 7u8 && b_reg == 11u8),
        exts.len() >= idx + 9,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, a_reg) == spec_pair_to_xmm(a.0, a.1),
        spec_xmm(s0, b_reg) == spec_pair_to_xmm(b.0, b.1),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 9) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + 46) as u64),
        spec_perms_eq(s0, s),
        spec_xmm(s, 4u8) == spec_pair_to_xmm(spec_kmul_parts(a, b).0.0, spec_kmul_parts(a, b).0.1),
        spec_xmm(s, 5u8) == spec_pair_to_xmm(spec_kmul_parts(a, b).1.0, spec_kmul_parts(a, b).1.1),
        spec_xmm(s, 6u8) == spec_pair_to_xmm(spec_kmul_parts(a, b).2.0, spec_kmul_parts(a, b).2.1),
        forall|r: u8| 0 <= r < 16u8 && r != 4u8 && r != 5u8 && r != 6u8 && r != 14u8 && r != 15u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    lemma_ghash_vex_bits();
    let (lo, mid, hi) = spec_kmul_parts(a, b);
    let b2_a = (0x01u8 | ((a_reg ^ 0x0fu8) << 3u8)) as u8;
    assert(b2_a == (if a_reg == 0u8 { 0x79u8 } else if a_reg == 1u8 { 0x71u8 } else { 0x41u8 }));
    assert(code[off + 2] == b2_a && code[off + 8] == b2_a
        && code[off + 19] == spec_modrm_byte(3u8, 14u8, a_reg)
        && code[off + 24] == spec_modrm_byte(3u8, 14u8, a_reg)) by {
        if off == 0x11dint { assert(code[0x11f] == 0x79u8 && code[0x125] == 0x79u8 && code[0x130] == 0xf0u8 && code[0x135] == 0xf0u8); }
        else if off == 0x1a9int { assert(code[0x1ab] == 0x71u8 && code[0x1b1] == 0x71u8 && code[0x1bc] == 0xf1u8 && code[0x1c1] == 0xf1u8); }
        else if off == 0x235int { assert(code[0x237] == 0x71u8 && code[0x23d] == 0x71u8 && code[0x248] == 0xf1u8 && code[0x24d] == 0xf1u8); }
        else if off == 0x4e4int { assert(code[0x4e6] == 0x41u8 && code[0x4ec] == 0x41u8 && code[0x4f7] == 0xf7u8 && code[0x4fc] == 0xf7u8); }
        else { assert(code[0x782] == 0x41u8 && code[0x788] == 0x41u8 && code[0x793] == 0xf7u8 && code[0x798] == 0xf7u8); }
    };
    lemma_decode_vex3_vpclmulqdq_rr(code, off, s0.rip, 0xc3u8, b2_a, 4u8, a_reg, b_reg, 0x00u8);
    let s1 = lemma_step_simd_bin_imm_rr(code, code_base, exts[idx as int], s0, 6usize, SimdBinImmOp::Vpclmulqdq, false, 4u8, a_reg, b_reg, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vpclmulqdq_pair(a, b, 0x00u8);
    lemma_vpclmulqdq_128_low(spec_ymm(s0, a_reg), spec_ymm(s0, b_reg), 0x00u8);
    let v1 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s0, a_reg), spec_ymm(s0, b_reg), 0x00u8), false);
    assert(spec_ymm(s0, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(spec_ymm(s0, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v1 =~= spec_pad_zero_32(spec_pair_to_xmm(lo.0, lo.1)));
    assert(spec_xmm(s1, 4u8) == spec_pair_to_xmm(lo.0, lo.1)) by { lemma_read_write_xmm_same_128(s0.ymm, 4u8, spec_pair_to_xmm(lo.0, lo.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by { lemma_write_ymm_preserves_other_xmm(s0, s1, 4u8, v1, r); };
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 6, s1.rip, 0xc3u8, b2_a, 6u8, a_reg, b_reg, 0x11u8);
    let s2 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 1) as int], s1, 6usize, SimdBinImmOp::Vpclmulqdq, false, 6u8, a_reg, b_reg, 0x11u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_vpclmulqdq_pair(a, b, 0x11u8);
    lemma_vpclmulqdq_128_low(spec_ymm(s1, a_reg), spec_ymm(s1, b_reg), 0x11u8);
    let v2 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s1, a_reg), spec_ymm(s1, b_reg), 0x11u8), false);
    assert(spec_ymm(s1, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(spec_ymm(s1, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v2 =~= spec_pad_zero_32(spec_pair_to_xmm(hi.0, hi.1)));
    assert(spec_xmm(s2, 6u8) == spec_pair_to_xmm(hi.0, hi.1)) by { lemma_read_write_xmm_same_128(s1.ymm, 6u8, spec_pair_to_xmm(hi.0, hi.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 6u8 implies spec_xmm(s2, r) == spec_xmm(s1, r) by { lemma_write_ymm_preserves_other_xmm(s1, s2, 6u8, v2, r); };
    lemma_decode_vex2_bin_rr(code, off + 12, s2.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 4u8, 6u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpxor, false, 5u8, 4u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_vpxor_pair(lo, hi);
    let v3 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s2, 4u8), spec_ymm(s2, 6u8)), false);
    assert(v3 =~= spec_pad_zero_32(spec_pair_to_xmm(lo.0 ^ hi.0, lo.1 ^ hi.1)));
    assert(spec_xmm(s3, 5u8) == spec_pair_to_xmm(lo.0 ^ hi.0, lo.1 ^ hi.1)) by { lemma_read_write_xmm_same_128(s2.ymm, 5u8, spec_pair_to_xmm(lo.0 ^ hi.0, lo.1 ^ hi.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s3, r) == spec_xmm(s2, r) by { lemma_write_ymm_preserves_other_xmm(s2, s3, 5u8, v3, r); };
    lemma_decode_vex2_vpshufd_rr(code, off + 16, s3.rip, false, 14u8, a_reg, 0x4eu8);
    let s4 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, SimdShuffleImmOp::Vpshufd, false, 14u8, a_reg, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_vpshufd_4e_pair(a);
    lemma_vpshufd_128_low(spec_ymm(s3, a_reg), 0x4eu8);
    let v4 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s3, a_reg), 0x4eu8), false);
    assert(spec_ymm(s3, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(v4 =~= spec_pad_zero_32(spec_pair_to_xmm(a.1, a.0)));
    assert(spec_xmm(s4, 14u8) == spec_pair_to_xmm(a.1, a.0)) by { lemma_read_write_xmm_same_128(s3.ymm, 14u8, spec_pair_to_xmm(a.1, a.0)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s4, r) == spec_xmm(s3, r) by { lemma_write_ymm_preserves_other_xmm(s3, s4, 14u8, v4, r); };
    lemma_decode_vex2_bin_rr(code, off + 21, s4.rip, 0xefu8, SimdAluOp::Vpxor, false, 14u8, 14u8, a_reg);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpxor, false, 14u8, 14u8, a_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_vpxor_pair((a.1, a.0), a);
    let v5 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s4, 14u8), spec_ymm(s4, a_reg)), false);
    assert(v5 =~= spec_pad_zero_32(spec_pair_to_xmm(a.1 ^ a.0, a.0 ^ a.1)));
    assert(spec_xmm(s5, 14u8) == spec_pair_to_xmm(a.1 ^ a.0, a.0 ^ a.1)) by { lemma_read_write_xmm_same_128(s4.ymm, 14u8, spec_pair_to_xmm(a.1 ^ a.0, a.0 ^ a.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s5, r) == spec_xmm(s4, r) by { lemma_write_ymm_preserves_other_xmm(s4, s5, 14u8, v5, r); };
    lemma_decode_vex3_vpshufd_rr(code, off + 25, s5.rip, 0x41u8, 0x79u8, false, 15u8, b_reg, 0x4eu8);
    let s6 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 5) as int], s5, 6usize, SimdShuffleImmOp::Vpshufd, false, 15u8, b_reg, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_vpshufd_4e_pair(b);
    lemma_vpshufd_128_low(spec_ymm(s5, b_reg), 0x4eu8);
    let v6 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s5, b_reg), 0x4eu8), false);
    assert(spec_ymm(s5, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v6 =~= spec_pad_zero_32(spec_pair_to_xmm(b.1, b.0)));
    assert(spec_xmm(s6, 15u8) == spec_pair_to_xmm(b.1, b.0)) by { lemma_read_write_xmm_same_128(s5.ymm, 15u8, spec_pair_to_xmm(b.1, b.0)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s6, r) == spec_xmm(s5, r) by { lemma_write_ymm_preserves_other_xmm(s5, s6, 15u8, v6, r); };
    lemma_decode_vex3_bin_rr(code, off + 31, s6.rip, 0x41u8, 0x01u8, 0xefu8, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_vpxor_pair((b.1, b.0), b);
    let v7 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s6, 15u8), spec_ymm(s6, b_reg)), false);
    assert(v7 =~= spec_pad_zero_32(spec_pair_to_xmm(b.1 ^ b.0, b.0 ^ b.1)));
    assert(spec_xmm(s7, 15u8) == spec_pair_to_xmm(b.1 ^ b.0, b.0 ^ b.1)) by { lemma_read_write_xmm_same_128(s6.ymm, 15u8, spec_pair_to_xmm(b.1 ^ b.0, b.0 ^ b.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s7, r) == spec_xmm(s6, r) by { lemma_write_ymm_preserves_other_xmm(s6, s7, 15u8, v7, r); };
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 36, s7.rip, 0x43u8, 0x09u8, 14u8, 14u8, 15u8, 0x00u8);
    let s8 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 7) as int], s7, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, 14u8, 15u8, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    lemma_vpclmulqdq_pair((a.1 ^ a.0, a.0 ^ a.1), (b.1 ^ b.0, b.0 ^ b.1), 0x00u8);
    let m0 = spec_clmul64(a.1 ^ a.0, b.1 ^ b.0);
    let v8 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s7, 14u8), spec_ymm(s7, 15u8), 0x00u8), false);
    assert(v8 =~= spec_pad_zero_32(spec_pair_to_xmm(m0.0, m0.1)));
    assert(spec_xmm(s8, 14u8) == spec_pair_to_xmm(m0.0, m0.1)) by { lemma_read_write_xmm_same_128(s7.ymm, 14u8, spec_pair_to_xmm(m0.0, m0.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s8, r) == spec_xmm(s7, r) by { lemma_write_ymm_preserves_other_xmm(s7, s8, 14u8, v8, r); };
    lemma_decode_vex2_bin_rr(code, off + 42, s8.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    let s9 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 8) as int], s8, 4usize, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_vpxor_pair(m0, (lo.0 ^ hi.0, lo.1 ^ hi.1));
    let v9 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s8, 14u8), spec_ymm(s8, 5u8)), false);
    assert(v9 =~= spec_pad_zero_32(spec_pair_to_xmm(m0.0 ^ (lo.0 ^ hi.0), m0.1 ^ (lo.1 ^ hi.1))));
    assert(spec_xmm(s9, 5u8) == spec_pair_to_xmm(m0.0 ^ (lo.0 ^ hi.0), m0.1 ^ (lo.1 ^ hi.1))) by { lemma_read_write_xmm_same_128(s8.ymm, 5u8, spec_pair_to_xmm(m0.0 ^ (lo.0 ^ hi.0), m0.1 ^ (lo.1 ^ hi.1))); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s9, r) == spec_xmm(s8, r) by { lemma_write_ymm_preserves_other_xmm(s8, s9, 5u8, v9, r); };
    let m00 = m0.0; let m01 = m0.1; let l0 = lo.0; let l1 = lo.1; let h0 = hi.0; let h1 = hi.1;
    assert((m00 ^ (l0 ^ h0)) == (l0 ^ h0 ^ m00) && (m01 ^ (l1 ^ h1)) == (l1 ^ h1 ^ m01)) by (bit_vector);
    assert(spec_xmm(s9, 5u8) =~= spec_pair_to_xmm(mid.0, mid.1));
    s9
}

/// Execute `UWS_AEAD_GHASH_KMUL_ACC(xmm7, b, xmm4, xmm5, xmm6)` (12 insts, 58 bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_ghash_kmul_acc(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    b_reg: u8,
    a: (u64, u64),
    b: (u64, u64),
    acc_lo: (u64, u64),
    acc_mid: (u64, u64),
    acc_hi: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        ((off == 0x54aint || off == 0x7b4int) && b_reg == 10u8)
            || ((off == 0x5bcint || off == 0x7f4int) && b_reg == 9u8)
            || ((off == 0x62eint || off == 0x834int) && b_reg == 8u8),
        exts.len() >= idx + 12,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, 7u8) == spec_pair_to_xmm(a.0, a.1),
        spec_xmm(s0, b_reg) == spec_pair_to_xmm(b.0, b.1),
        spec_xmm(s0, 4u8) == spec_pair_to_xmm(acc_lo.0, acc_lo.1),
        spec_xmm(s0, 5u8) == spec_pair_to_xmm(acc_mid.0, acc_mid.1),
        spec_xmm(s0, 6u8) == spec_pair_to_xmm(acc_hi.0, acc_hi.1),
    ensures
        ({
            let (lo, mid, hi) = spec_kmul_parts(a, b);
            spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.mem == s0.mem
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add((off + 58) as u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 4u8) == spec_pair_to_xmm(acc_lo.0 ^ lo.0, acc_lo.1 ^ lo.1)
                && spec_xmm(s, 5u8) == spec_pair_to_xmm(acc_mid.0 ^ mid.0, acc_mid.1 ^ mid.1)
                && spec_xmm(s, 6u8) == spec_pair_to_xmm(acc_hi.0 ^ hi.0, acc_hi.1 ^ hi.1)
                && (forall|r: u8| 0 <= r < 16u8 && r != 4u8 && r != 5u8 && r != 6u8 && r != 14u8 && r != 15u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    lemma_ghash_vex_bits();
    let (lo, mid, hi) = spec_kmul_parts(a, b);
    lemma_decode_vex3_vpclmulqdq_rr(code, off, s0.rip, 0x43u8, 0x41u8, 14u8, 7u8, b_reg, 0x00u8);
    let s1 = lemma_step_simd_bin_imm_rr(code, code_base, exts[idx as int], s0, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, 7u8, b_reg, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vpclmulqdq_pair(a, b, 0x00u8);
    let v1 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s0, 7u8), spec_ymm(s0, b_reg), 0x00u8), false);
    assert(v1 =~= spec_pad_zero_32(spec_pair_to_xmm(lo.0, lo.1)));
    assert(spec_xmm(s1, 14u8) == spec_pair_to_xmm(lo.0, lo.1)) by { lemma_read_write_xmm_same_128(s0.ymm, 14u8, spec_pair_to_xmm(lo.0, lo.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by { lemma_write_ymm_preserves_other_xmm(s0, s1, 14u8, v1, r); };
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 6, s1.rip, 0x43u8, 0x41u8, 15u8, 7u8, b_reg, 0x11u8);
    let s2 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 1) as int], s1, 6usize, SimdBinImmOp::Vpclmulqdq, false, 15u8, 7u8, b_reg, 0x11u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_vpclmulqdq_pair(a, b, 0x11u8);
    let v2 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s1, 7u8), spec_ymm(s1, b_reg), 0x11u8), false);
    assert(v2 =~= spec_pad_zero_32(spec_pair_to_xmm(hi.0, hi.1)));
    assert(spec_xmm(s2, 15u8) == spec_pair_to_xmm(hi.0, hi.1)) by { lemma_read_write_xmm_same_128(s1.ymm, 15u8, spec_pair_to_xmm(hi.0, hi.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s2, r) == spec_xmm(s1, r) by { lemma_write_ymm_preserves_other_xmm(s1, s2, 15u8, v2, r); };
    lemma_decode_vex2_bin_rr(code, off + 12, s2.rip, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_vpxor_xmm_pair(s2, s3, 4u8, 14u8, 4u8, lo, acc_lo);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s3, r) == spec_xmm(s2, r) by { lemma_read_write_ymm_diff(s2.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s2, 14u8), spec_ymm(s2, 4u8)), false)); };
    lemma_decode_vex2_bin_rr(code, off + 16, s3.rip, 0xefu8, SimdAluOp::Vpxor, false, 6u8, 15u8, 6u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, false, 6u8, 15u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_vpxor_xmm_pair(s3, s4, 6u8, 15u8, 6u8, hi, acc_hi);
    assert forall|r: u8| 0 <= r < 16u8 && r != 6u8 implies spec_xmm(s4, r) == spec_xmm(s3, r) by { lemma_read_write_ymm_diff(s3.ymm, 6u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s3, 15u8), spec_ymm(s3, 6u8)), false)); };
    lemma_decode_vex2_bin_rr(code, off + 20, s4.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_vpxor_xmm_pair(s4, s5, 5u8, 14u8, 5u8, lo, acc_mid);
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s5, r) == spec_xmm(s4, r) by { lemma_read_write_ymm_diff(s4.ymm, 5u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s4, 14u8), spec_ymm(s4, 5u8)), false)); };
    lemma_decode_vex2_bin_rr(code, off + 24, s5.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 15u8, 5u8);
    let s6 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], s5, 4usize, SimdAluOp::Vpxor, false, 5u8, 15u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_vpxor_xmm_pair(s5, s6, 5u8, 15u8, 5u8, hi, (lo.0 ^ acc_mid.0, lo.1 ^ acc_mid.1));
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s6, r) == spec_xmm(s5, r) by { lemma_read_write_ymm_diff(s5.ymm, 5u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s5, 15u8), spec_ymm(s5, 5u8)), false)); };
    lemma_decode_vex2_vpshufd_rr(code, off + 28, s6.rip, false, 14u8, 7u8, 0x4eu8);
    let s7 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdShuffleImmOp::Vpshufd, false, 14u8, 7u8, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_vpshufd_4e_pair(a);
    lemma_vpshufd_128_low(spec_ymm(s6, 7u8), 0x4eu8);
    let v7 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s6, 7u8), 0x4eu8), false);
    assert(spec_ymm(s6, 7u8).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(v7 =~= spec_pad_zero_32(spec_pair_to_xmm(a.1, a.0)));
    assert(spec_xmm(s7, 14u8) == spec_pair_to_xmm(a.1, a.0)) by { lemma_read_write_xmm_same_128(s6.ymm, 14u8, spec_pair_to_xmm(a.1, a.0)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s7, r) == spec_xmm(s6, r) by { lemma_write_ymm_preserves_other_xmm(s6, s7, 14u8, v7, r); };
    lemma_decode_vex2_bin_rr(code, off + 33, s7.rip, 0xefu8, SimdAluOp::Vpxor, false, 14u8, 14u8, 7u8);
    let s8 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], s7, 4usize, SimdAluOp::Vpxor, false, 14u8, 14u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    lemma_vpxor_xmm_pair(s7, s8, 14u8, 14u8, 7u8, (a.1, a.0), a);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s8, r) == spec_xmm(s7, r) by { lemma_read_write_ymm_diff(s7.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s7, 14u8), spec_ymm(s7, 7u8)), false)); };
    lemma_decode_vex3_vpshufd_rr(code, off + 37, s8.rip, 0x41u8, 0x79u8, false, 15u8, b_reg, 0x4eu8);
    let s9 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 8) as int], s8, 6usize, SimdShuffleImmOp::Vpshufd, false, 15u8, b_reg, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_vpshufd_4e_pair(b);
    lemma_vpshufd_128_low(spec_ymm(s8, b_reg), 0x4eu8);
    let v9 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s8, b_reg), 0x4eu8), false);
    assert(spec_ymm(s8, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v9 =~= spec_pad_zero_32(spec_pair_to_xmm(b.1, b.0)));
    assert(spec_xmm(s9, 15u8) == spec_pair_to_xmm(b.1, b.0)) by { lemma_read_write_xmm_same_128(s8.ymm, 15u8, spec_pair_to_xmm(b.1, b.0)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s9, r) == spec_xmm(s8, r) by { lemma_write_ymm_preserves_other_xmm(s8, s9, 15u8, v9, r); };
    lemma_decode_vex3_bin_rr(code, off + 43, s9.rip, 0x41u8, 0x01u8, 0xefu8, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    let s10 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 9) as int], s9, 5usize, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_vpxor_xmm_pair(s9, s10, 15u8, 15u8, b_reg, (b.1, b.0), b);
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s10, r) == spec_xmm(s9, r) by { lemma_read_write_ymm_diff(s9.ymm, 15u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s9, 15u8), spec_ymm(s9, b_reg)), false)); };
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 48, s10.rip, 0x43u8, 0x09u8, 14u8, 14u8, 15u8, 0x00u8);
    let s11 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 10) as int], s10, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, 14u8, 15u8, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    lemma_vpclmulqdq_pair((a.1 ^ a.0, a.0 ^ a.1), (b.1 ^ b.0, b.0 ^ b.1), 0x00u8);
    let m0 = spec_clmul64(a.1 ^ a.0, b.1 ^ b.0);
    let v11 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s10, 14u8), spec_ymm(s10, 15u8), 0x00u8), false);
    assert(v11 =~= spec_pad_zero_32(spec_pair_to_xmm(m0.0, m0.1)));
    assert(spec_xmm(s11, 14u8) == spec_pair_to_xmm(m0.0, m0.1)) by { lemma_read_write_xmm_same_128(s10.ymm, 14u8, spec_pair_to_xmm(m0.0, m0.1)); };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s11, r) == spec_xmm(s10, r) by { lemma_write_ymm_preserves_other_xmm(s10, s11, 14u8, v11, r); };
    lemma_decode_vex2_bin_rr(code, off + 54, s11.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    let s12 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 11) as int], s11, 4usize, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);
    let s6_m = (hi.0 ^ (lo.0 ^ acc_mid.0), hi.1 ^ (lo.1 ^ acc_mid.1));
    lemma_vpxor_xmm_pair(s11, s12, 5u8, 14u8, 5u8, m0, s6_m);
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s12, r) == spec_xmm(s11, r) by { lemma_read_write_ymm_diff(s11.ymm, 5u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s11, 14u8), spec_ymm(s11, 5u8)), false)); };
    let l0 = lo.0; let l1 = lo.1; let h0 = hi.0; let h1 = hi.1;
    let a0 = acc_lo.0; let a1 = acc_lo.1; let ah0 = acc_hi.0; let ah1 = acc_hi.1;
    let am0 = acc_mid.0; let am1 = acc_mid.1; let m00 = m0.0; let m01 = m0.1;
    assert((l0 ^ a0) == (a0 ^ l0) && (l1 ^ a1) == (a1 ^ l1)
        && (h0 ^ ah0) == (ah0 ^ h0) && (h1 ^ ah1) == (ah1 ^ h1)
        && (m00 ^ (h0 ^ (l0 ^ am0))) == (am0 ^ (l0 ^ h0 ^ m00))
        && (m01 ^ (h1 ^ (l1 ^ am1))) == (am1 ^ (l1 ^ h1 ^ m01))) by (bit_vector);
    s12
}

} // verus!
