//! Reusable Verus-verified machine-code execution framework directly over
//! `uws-x86-ct`'s concrete `spec_decode_x86_64`, `eval_inst_ext_spec`, and
//! `eval_simd_inst_spec`.
//!
//! All execution theorems quantify over arbitrary `exts: Seq<ExtStepInput>` so
//! Intel-SDM-UNDEFINED flags/values and external inputs never leak or restrict
//! soundness.

use vstd::prelude::*;

verus! {

use uws_x86_ct::isa::decoder::spec_decode_x86_64;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::semantics::*;
use uws_x86_ct::isa::simd::{SimdInst, eval_simd_inst_spec};

// ============================================================================
// x86_64 GPR indices (matching `uws-x86-ct`)
// ============================================================================

pub const REG_RAX: u8 = 0u8;
pub const REG_RCX: u8 = 1u8;
pub const REG_RDX: u8 = 2u8;
pub const REG_RBX: u8 = 3u8;
pub const REG_RSP: u8 = 4u8;
pub const REG_RBP: u8 = 5u8;
pub const REG_RSI: u8 = 6u8;
pub const REG_RDI: u8 = 7u8;
pub const REG_R8: u8 = 8u8;
pub const REG_R9: u8 = 9u8;
pub const REG_R10: u8 = 10u8;
pub const REG_R11: u8 = 11u8;
pub const REG_R12: u8 = 12u8;
pub const REG_R13: u8 = 13u8;
pub const REG_R14: u8 = 14u8;
pub const REG_R15: u8 = 15u8;

// ============================================================================
// Core Multi-Step Byte Execution Specs
// ============================================================================

/// Execute one x86_64 instruction fetched and decoded from `code` at `s.rip - code_base`.
///
/// Dispatches `X86Inst::Simd` through `eval_simd_inst_spec` (which matches
/// `eval_inst_ext_spec`'s internal SIMD branch) and all scalar/system instructions
/// through `eval_inst_ext_spec` with arbitrary `ext`.
pub open spec fn spec_step_bytes(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<SpecConcreteState> {
    if (s.rip as int) < (code_base as int)
        || (s.rip as int) >= (code_base as int) + (code.len() as int)
    {
        None
    } else {
        let off = (s.rip as int) - (code_base as int);
        match spec_decode_x86_64(code, off, s.rip) {
            Some((inst, inst_len)) => {
                let stepped = match inst {
                    X86Inst::Simd(si) => eval_simd_inst_spec(si, inst_len as u64, s),
                    _ => eval_inst_ext_spec(inst, inst_len as u64, ext, s),
                };
                match stepped {
                    Some((s_next, _obs)) => Some(s_next),
                    None => None,
                }
            }
            None => None,
        }
    }
}

/// Execute `n` consecutive steps starting at external-input index `idx`.
pub open spec fn spec_exec_n_from(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s: SpecConcreteState,
    n: nat,
) -> Option<SpecConcreteState>
    decreases n,
{
    if n == 0 {
        Some(s)
    } else if exts.len() <= idx {
        None
    } else {
        match spec_step_bytes(code, code_base, exts[idx as int], s) {
            Some(s1) => spec_exec_n_from(code, code_base, exts, idx + 1, s1, (n - 1) as nat),
            None => None,
        }
    }
}

/// Execute `n` consecutive steps starting at external-input index `0`.
pub open spec fn spec_exec_n(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s: SpecConcreteState,
    n: nat,
) -> Option<SpecConcreteState> {
    spec_exec_n_from(code, code_base, exts, 0, s, n)
}

pub proof fn lemma_exec_zero(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s: SpecConcreteState,
)
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s, 0) == Some(s),
{
}

pub proof fn lemma_exec_one(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s1: SpecConcreteState,
)
    requires
        idx < exts.len(),
        spec_step_bytes(code, code_base, exts[idx as int], s0) == Some(s1),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 1) == Some(s1),
{
    assert(spec_exec_n_from(code, code_base, exts, idx + 1, s1, 0) == Some(s1));
}

/// Compose two multi-step executions (`n1` steps followed by `n2` steps).
pub proof fn lemma_exec_seq(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    n1: nat,
    n2: nat,
)
    requires
        spec_exec_n_from(code, code_base, exts, idx, s0, n1) == Some(s1),
        spec_exec_n_from(code, code_base, exts, idx + n1, s1, n2) == Some(s2),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, n1 + n2) == Some(s2),
    decreases n1,
{
    if n1 == 0 {
        assert(idx + 0 == idx);
        assert(0 + n2 == n2);
    } else {
        let s_mid = spec_step_bytes(code, code_base, exts[idx as int], s0).unwrap();
        assert(spec_exec_n_from(code, code_base, exts, idx + 1, s_mid, (n1 - 1) as nat) == Some(s1));
        lemma_exec_seq(code, code_base, exts, idx + 1, s_mid, s1, s2, (n1 - 1) as nat, n2);
        assert((idx + 1) + ((n1 - 1) as nat) == idx + n1);
        assert(1 + (((n1 - 1) as nat) + n2) == n1 + n2);
    }
}

/// Append a single `spec_step_bytes` step onto an `n`-step execution trace.
pub proof fn lemma_exec_snoc(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    start: nat,
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    n: nat,
)
    requires
        spec_exec_n_from(code, code_base, exts, start, s0, n) == Some(s1),
        start + n < exts.len(),
        spec_step_bytes(code, code_base, exts[(start + n) as int], s1) == Some(s2),
    ensures
        spec_exec_n_from(code, code_base, exts, start, s0, n + 1) == Some(s2),
{
    lemma_exec_one(code, code_base, exts, start + n, s1, s2);
    lemma_exec_seq(code, code_base, exts, start, s0, s1, s2, n, 1);
}

/// Soundness bridge: `spec_step_bytes` agrees with `eval_inst_ext_spec` on SIMD too.
pub proof fn lemma_step_bytes_matches_eval_inst_ext(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    ensures
        spec_step_bytes(code, code_base, ext, s) == (
            if (s.rip as int) < (code_base as int)
                || (s.rip as int) >= (code_base as int) + (code.len() as int)
            {
                None
            } else {
                match spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) {
                    Some((inst, inst_len)) => match eval_inst_ext_spec(inst, inst_len as u64, ext, s) {
                        Some((s_next, _obs)) => Some(s_next),
                        None => None,
                    },
                    None => None,
                }
            }
        ),
{
    if (s.rip as int) >= (code_base as int)
        && (s.rip as int) < (code_base as int) + (code.len() as int)
    {
        let off = (s.rip as int) - (code_base as int);
        match spec_decode_x86_64(code, off, s.rip) {
            Some((inst, inst_len)) => {
                if let X86Inst::Simd(_) = inst {
                    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s) matches Some((sn, _)) ==>
                        eval_simd_inst_spec(match inst { X86Inst::Simd(si) => si, _ => arbitrary() }, inst_len as u64, s) matches Some((sn2, _)) && sn == sn2
                    ) by {
                        reveal(eval_inst_ext_spec);
                        reveal(eval_inst_raw_spec);
                    };
                    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s).is_none() <==>
                        eval_simd_inst_spec(match inst { X86Inst::Simd(si) => si, _ => arbitrary() }, inst_len as u64, s).is_none()
                    ) by {
                        reveal(eval_inst_ext_spec);
                        reveal(eval_inst_raw_spec);
                    };
                }
            }
            None => {}
        }
    }
}

/// Convenience lemma to turn a decoded instruction + `eval_inst_ext_spec` step into `spec_step_bytes`.
pub proof fn lemma_step_bytes_from_decode(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst: X86Inst,
    inst_len: usize,
    s_next: SpecConcreteState,
    obs: SpecObs,
)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some((inst, inst_len)),
        eval_inst_ext_spec(inst, inst_len as u64, ext, s) == Some((s_next, obs)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
{
    lemma_step_bytes_matches_eval_inst_ext(code, code_base, ext, s);
}

/// Convenience lemma to turn a decoded SIMD instruction + `eval_simd_inst_spec` step into `spec_step_bytes`.
pub proof fn lemma_step_bytes_simd(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    si: SimdInst,
    inst_len: usize,
    s_next: SpecConcreteState,
    obs: SpecObs,
)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Simd(si), inst_len)),
        eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
{
}

// ============================================================================
// Register, Memory, Disjointness & Win64 ABI Helpers
// ============================================================================

pub open spec fn spec_reg64(s: SpecConcreteState, r: u8) -> u64 {
    spec_read_reg_concrete(s.regs, r, Width::W64, true)
}

pub open spec fn spec_read_u64_mem(mem: Map<u64, u8>, addr: u64) -> u64 {
    spec_pack_u64(
        mem[addr],
        mem[(addr + 1) as u64],
        mem[(addr + 2) as u64],
        mem[(addr + 3) as u64],
        mem[(addr + 4) as u64],
        mem[(addr + 5) as u64],
        mem[(addr + 6) as u64],
        mem[(addr + 7) as u64],
    )
}

pub open spec fn spec_write_u64_mem(mem: Map<u64, u8>, addr: u64, val: u64) -> Map<u64, u8> {
    mem.insert(addr, spec_extract_byte(val, 0))
        .insert((addr + 1) as u64, spec_extract_byte(val, 1))
        .insert((addr + 2) as u64, spec_extract_byte(val, 2))
        .insert((addr + 3) as u64, spec_extract_byte(val, 3))
        .insert((addr + 4) as u64, spec_extract_byte(val, 4))
        .insert((addr + 5) as u64, spec_extract_byte(val, 5))
        .insert((addr + 6) as u64, spec_extract_byte(val, 6))
        .insert((addr + 7) as u64, spec_extract_byte(val, 7))
}

pub open spec fn spec_mem_range_readable(s: SpecConcreteState, base: u64, len: nat) -> bool {
    (base as nat) + len <= (u64::MAX as nat) + 1
        && forall|k: nat| k < len ==> #[trigger] s.mem_readable[((base as nat) + k) as u64]
}

pub open spec fn spec_mem_range_writable(s: SpecConcreteState, base: u64, len: nat) -> bool {
    (base as nat) + len <= (u64::MAX as nat) + 1
        && forall|k: nat| k < len ==> #[trigger] s.mem_writable[((base as nat) + k) as u64]
}

pub open spec fn spec_mem_range_rw(s: SpecConcreteState, base: u64, len: nat) -> bool {
    spec_mem_range_readable(s, base, len) && spec_mem_range_writable(s, base, len)
}

pub open spec fn spec_ranges_disjoint(a: u64, alen: nat, b: u64, blen: nat) -> bool {
    (a as nat) + alen <= (b as nat) || (b as nat) + blen <= (a as nat)
}

pub open spec fn spec_mem_eq_outside(
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    base: u64,
    len: nat,
) -> bool {
    forall|addr: u64|
        !((base as nat) <= (addr as nat) && (addr as nat) < (base as nat) + len)
            ==> m1[addr] == m2[addr]
}

pub open spec fn spec_mem_zeroed(mem: Map<u64, u8>, base: u64, len: nat) -> bool {
    forall|k: nat| k < len ==> #[trigger] mem[((base as nat) + k) as u64] == 0u8
}

pub open spec fn spec_mem_bytes(mem: Map<u64, u8>, base: u64, len: nat) -> Seq<u8> {
    Seq::new(len, |k: int| mem[((base as nat) + (k as nat)) as u64])
}

pub open spec fn spec_read_u64_array_5(mem: Map<u64, u8>, base: u64) -> [u64; 5] {
    [
        spec_read_u64_mem(mem, base),
        spec_read_u64_mem(mem, (base + 8) as u64),
        spec_read_u64_mem(mem, (base + 16) as u64),
        spec_read_u64_mem(mem, (base + 24) as u64),
        spec_read_u64_mem(mem, (base + 32) as u64),
    ]
}

pub open spec fn spec_read_u64_array_6(mem: Map<u64, u8>, base: u64) -> [u64; 6] {
    [
        spec_read_u64_mem(mem, base),
        spec_read_u64_mem(mem, (base + 8) as u64),
        spec_read_u64_mem(mem, (base + 16) as u64),
        spec_read_u64_mem(mem, (base + 24) as u64),
        spec_read_u64_mem(mem, (base + 32) as u64),
        spec_read_u64_mem(mem, (base + 40) as u64),
    ]
}

/// Microsoft x64 (win64) non-volatile GPR preservation:
/// `rbx`, `rbp`, `rdi`, `rsi`, `rsp`, `r12`, `r13`, `r14`, `r15`.
/// Microsoft x64 (win64) non-volatile GPR preservation after `ret` (`rsp == entry_rsp + 8`).
pub open spec fn win64_callee_saved_gprs_eq(s0: SpecConcreteState, s1: SpecConcreteState) -> bool {
    spec_reg64(s1, REG_RBX) == spec_reg64(s0, REG_RBX)
        && spec_reg64(s1, REG_RBP) == spec_reg64(s0, REG_RBP)
        && spec_reg64(s1, REG_RDI) == spec_reg64(s0, REG_RDI)
        && spec_reg64(s1, REG_RSI) == spec_reg64(s0, REG_RSI)
        && spec_reg64(s1, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(8u64)
        && spec_reg64(s1, REG_R12) == spec_reg64(s0, REG_R12)
        && spec_reg64(s1, REG_R13) == spec_reg64(s0, REG_R13)
        && spec_reg64(s1, REG_R14) == spec_reg64(s0, REG_R14)
        && spec_reg64(s1, REG_R15) == spec_reg64(s0, REG_R15)
}

/// Microsoft x64 (win64) non-volatile `XMM6..XMM15[127:0]` preservation.
pub open spec fn win64_callee_saved_xmm_eq(s0: SpecConcreteState, s1: SpecConcreteState) -> bool {
    forall|r: int, k: int|
        6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s1.ymm[r * 32 + k] == s0.ymm[r * 32 + k]
}

/// Upper 128-bit lanes of all `YMM0..YMM15` are zero (`vzeroupper` postcondition).
pub open spec fn ymm_upper_zeroed(s: SpecConcreteState) -> bool {
    forall|r: int, k: int|
        0 <= r < 16 && 16 <= k < 32 ==> #[trigger] s.ymm[r * 32 + k] == 0u8
}

/// Volatile `YMM0..YMM5[255:0]` are completely zeroed.
pub open spec fn ymm_volatile_zeroed(s: SpecConcreteState) -> bool {
    forall|r: int, k: int|
        0 <= r < 6 && 0 <= k < 32 ==> #[trigger] s.ymm[r * 32 + k] == 0u8
}

/// Standard entry well-formedness for a win64 leaf function with `stack_bytes` of
/// private stack frame below `rsp` (excluding the 8-byte return address slot at `[rsp..rsp+8]`).
pub open spec fn spec_win64_entry(
    s: SpecConcreteState,
    code_base: u64,
    ret_addr: u64,
    stack_bytes: nat,
) -> bool {
    let rsp = spec_reg64(s, REG_RSP);
    s.regs.len() == 128
        && s.ymm.len() == 512
        && s.rip == code_base
        && (rsp as nat) >= stack_bytes
        && spec_mem_range_readable(s, rsp, 8)
        && spec_read_u64_mem(s.mem, rsp) == ret_addr
        && spec_mem_range_rw(s, ((rsp as nat) - stack_bytes) as u64, stack_bytes)
}

/// Memory permissions are invariant across every non-privileged instruction.
pub open spec fn spec_perms_eq(s0: SpecConcreteState, s1: SpecConcreteState) -> bool {
    s1.mem_readable == s0.mem_readable
        && s1.mem_writable == s0.mem_writable
        && s1.mem_sink == s0.mem_sink
        && s1.mem_dma == s0.mem_dma
}

// ============================================================================
// Register & Memory Read/Write Frame Lemmas
// ============================================================================

pub proof fn lemma_pack_u64_w64_roundtrip(v: u64)
    ensures
        spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 3),
            spec_extract_byte(v, 4),
            spec_extract_byte(v, 5),
            spec_extract_byte(v, 6),
            spec_extract_byte(v, 7),
        ) == v,
{
    assert(
        (
            ((v & 0xffu64) as u8 as u64)
            | ((((v >> 8u64) & 0xffu64) as u8 as u64) << 8u64)
            | ((((v >> 16u64) & 0xffu64) as u8 as u64) << 16u64)
            | ((((v >> 24u64) & 0xffu64) as u8 as u64) << 24u64)
            | ((((v >> 32u64) & 0xffu64) as u8 as u64) << 32u64)
            | ((((v >> 40u64) & 0xffu64) as u8 as u64) << 40u64)
            | ((((v >> 48u64) & 0xffu64) as u8 as u64) << 48u64)
            | ((((v >> 56u64) & 0xffu64) as u8 as u64) << 56u64)
        ) == v
    ) by (bit_vector);
}

pub proof fn lemma_pack_u64_w32_zero_ext(v: u64)
    ensures
        spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 3),
            0u8,
            0u8,
            0u8,
            0u8,
        ) == (v & 0xffff_ffffu64),
{
    assert(
        (
            ((v & 0xffu64) as u8 as u64)
            | ((((v >> 8u64) & 0xffu64) as u8 as u64) << 8u64)
            | ((((v >> 16u64) & 0xffu64) as u8 as u64) << 16u64)
            | ((((v >> 24u64) & 0xffu64) as u8 as u64) << 24u64)
            | (0u64 << 32u64)
            | (0u64 << 40u64)
            | (0u64 << 48u64)
            | (0u64 << 56u64)
        ) == (v & 0xffff_ffffu64)
    ) by (bit_vector);
}

pub proof fn lemma_write_reg_len(
    regs: Seq<u8>,
    r: u8,
    w: Width,
    has_rex: bool,
    val: u64,
)
    requires
        regs.len() == 128,
        r < 16u8,
    ensures
        spec_write_reg_concrete(regs, r, w, has_rex, val).len() == 128,
{
    assert(spec_write_reg_concrete(regs, r, w, has_rex, val).len() == 128) by {
        reveal(spec_write_reg_concrete);
    };
}

pub proof fn lemma_read_write_reg64_same(regs: Seq<u8>, r: u8, val: u64)
    requires
        regs.len() == 128,
        r < 16u8,
    ensures
        spec_read_reg_concrete(
            spec_write_reg_concrete(regs, r, Width::W64, true, val),
            r,
            Width::W64,
            true,
        ) == val,
{
    assert(
        spec_read_reg_concrete(
            spec_write_reg_concrete(regs, r, Width::W64, true, val),
            r,
            Width::W64,
            true,
        ) == spec_pack_u64(
            spec_extract_byte(val, 0),
            spec_extract_byte(val, 1),
            spec_extract_byte(val, 2),
            spec_extract_byte(val, 3),
            spec_extract_byte(val, 4),
            spec_extract_byte(val, 5),
            spec_extract_byte(val, 6),
            spec_extract_byte(val, 7),
        )
    ) by {
        reveal(spec_read_reg_concrete);
        reveal(spec_write_reg_concrete);
    };
    lemma_pack_u64_w64_roundtrip(val);
}

pub proof fn lemma_read_write_reg64_diff(
    regs: Seq<u8>,
    r_write: u8,
    r_read: u8,
    w: Width,
    has_rex: bool,
    val: u64,
)
    requires
        regs.len() == 128,
        r_write < 16u8,
        r_read < 16u8,
        r_write != r_read,
        !(w == Width::W8 && !has_rex && 4u8 <= r_write && r_write < 8u8),
    ensures
        spec_read_reg_concrete(
            spec_write_reg_concrete(regs, r_write, w, has_rex, val),
            r_read,
            Width::W64,
            true,
        ) == spec_read_reg_concrete(regs, r_read, Width::W64, true),
{
    assert(
        spec_read_reg_concrete(
            spec_write_reg_concrete(regs, r_write, w, has_rex, val),
            r_read,
            Width::W64,
            true,
        ) == spec_read_reg_concrete(regs, r_read, Width::W64, true)
    ) by {
        reveal(spec_read_reg_concrete);
        reveal(spec_write_reg_concrete);
    };
}

pub proof fn lemma_read_write_reg64_w32_same(regs: Seq<u8>, r: u8, val: u64)
    requires
        regs.len() == 128,
        r < 16u8,
    ensures
        spec_read_reg_concrete(
            spec_write_reg_concrete(regs, r, Width::W32, true, val),
            r,
            Width::W64,
            true,
        ) == (val & 0xffff_ffffu64),
{
    assert(
        spec_read_reg_concrete(
            spec_write_reg_concrete(regs, r, Width::W32, true, val),
            r,
            Width::W64,
            true,
        ) == spec_pack_u64(
            spec_extract_byte(val, 0),
            spec_extract_byte(val, 1),
            spec_extract_byte(val, 2),
            spec_extract_byte(val, 3),
            0u8,
            0u8,
            0u8,
            0u8,
        )
    ) by {
        reveal(spec_read_reg_concrete);
        reveal(spec_write_reg_concrete);
    };
    lemma_pack_u64_w32_zero_ext(val);
}

pub proof fn lemma_read_write_mem64_same(mem: Map<u64, u8>, addr: u64, val: u64)
    requires
        (addr as nat) + 8 <= (u64::MAX as nat) + 1,
    ensures
        spec_read_u64_mem(spec_write_u64_mem(mem, addr, val), addr) == val,
{
    lemma_pack_u64_w64_roundtrip(val);
}

pub proof fn lemma_read_write_mem64_disjoint(
    mem: Map<u64, u8>,
    w_addr: u64,
    r_addr: u64,
    val: u64,
)
    requires
        (w_addr as nat) + 8 <= (u64::MAX as nat) + 1,
        (r_addr as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_ranges_disjoint(w_addr, 8, r_addr, 8),
    ensures
        spec_read_u64_mem(spec_write_u64_mem(mem, w_addr, val), r_addr)
            == spec_read_u64_mem(mem, r_addr),
{
}

pub proof fn lemma_mem_read_u64_frame(
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    base: u64,
    len: nat,
    addr: u64,
)
    requires
        spec_mem_eq_outside(m1, m2, base, len),
        (addr as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_ranges_disjoint(addr, 8, base, len),
    ensures
        spec_read_u64_mem(m1, addr) == spec_read_u64_mem(m2, addr),
{
}

pub proof fn lemma_mem_eq_outside_write_u64(
    mem: Map<u64, u8>,
    addr: u64,
    val: u64,
    base: u64,
    len: nat,
)
    requires
        (addr as nat) + 8 <= (u64::MAX as nat) + 1,
        (base as nat) <= (addr as nat),
        (addr as nat) + 8 <= (base as nat) + len,
    ensures
        spec_mem_eq_outside(mem, spec_write_u64_mem(mem, addr, val), base, len),
{
}

pub proof fn lemma_mem_eq_outside_trans(
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    m3: Map<u64, u8>,
    base: u64,
    len: nat,
)
    requires
        spec_mem_eq_outside(m1, m2, base, len),
        spec_mem_eq_outside(m2, m3, base, len),
    ensures
        spec_mem_eq_outside(m1, m3, base, len),
{
}

pub proof fn lemma_mem_eq_outside_mono(
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    inner_base: u64,
    inner_len: nat,
    outer_base: u64,
    outer_len: nat,
)
    requires
        spec_mem_eq_outside(m1, m2, inner_base, inner_len),
        (outer_base as nat) <= (inner_base as nat),
        (inner_base as nat) + inner_len <= (outer_base as nat) + outer_len,
    ensures
        spec_mem_eq_outside(m1, m2, outer_base, outer_len),
{
}

pub proof fn lemma_extract_byte_zero(i: int)
    requires
        0 <= i < 8,
    ensures
        spec_extract_byte(0u64, i) == 0u8,
{
    assert((0u64 & 0xffu64) == 0u64
        && ((0u64 >> 8u64) & 0xffu64) == 0u64
        && ((0u64 >> 16u64) & 0xffu64) == 0u64
        && ((0u64 >> 24u64) & 0xffu64) == 0u64
        && ((0u64 >> 32u64) & 0xffu64) == 0u64
        && ((0u64 >> 40u64) & 0xffu64) == 0u64
        && ((0u64 >> 48u64) & 0xffu64) == 0u64
        && ((0u64 >> 56u64) & 0xffu64) == 0u64) by (bit_vector);
}

pub proof fn lemma_mem_range_readable_subrange(
    s: SpecConcreteState,
    base: u64,
    len: nat,
    sub_base: u64,
    sub_len: nat,
)
    requires
        spec_mem_range_readable(s, base, len),
        (base as nat) <= (sub_base as nat),
        (sub_base as nat) + sub_len <= (base as nat) + len,
    ensures
        spec_mem_range_readable(s, sub_base, sub_len),
{
    assert forall|k: nat| k < sub_len implies #[trigger] s.mem_readable[((sub_base as nat) + k) as u64] by {
        let k2: nat = ((sub_base as nat) - (base as nat) + k) as nat;
        assert(k2 < len);
        assert(((base as nat) + k2) as u64 == ((sub_base as nat) + k) as u64);
    };
}

pub proof fn lemma_mem_range_readable_concat(
    s: SpecConcreteState,
    base: u64,
    len1: nat,
    len2: nat,
)
    requires
        spec_mem_range_readable(s, base, len1),
        spec_mem_range_readable(s, ((base as nat) + len1) as u64, len2),
        (base as nat) + len1 + len2 <= (u64::MAX as nat) + 1,
    ensures
        spec_mem_range_readable(s, base, len1 + len2),
{
    assert forall|k: nat| k < len1 + len2 implies #[trigger] s.mem_readable[((base as nat) + k) as u64] by {
        if k < len1 {
            assert(s.mem_readable[((base as nat) + k) as u64]);
        } else {
            let k2: nat = (k - len1) as nat;
            assert(k2 < len2);
            assert((((base as nat) + len1) + k2) as u64 == ((base as nat) + k) as u64);
        }
    };
}

pub proof fn lemma_mem_range_writable_subrange(
    s: SpecConcreteState,
    base: u64,
    len: nat,
    sub_base: u64,
    sub_len: nat,
)
    requires
        spec_mem_range_writable(s, base, len),
        (base as nat) <= (sub_base as nat),
        (sub_base as nat) + sub_len <= (base as nat) + len,
    ensures
        spec_mem_range_writable(s, sub_base, sub_len),
{
    assert forall|k: nat| k < sub_len implies #[trigger] s.mem_writable[((sub_base as nat) + k) as u64] by {
        let k2: nat = ((sub_base as nat) - (base as nat) + k) as nat;
        assert(k2 < len);
        assert(((base as nat) + k2) as u64 == ((sub_base as nat) + k) as u64);
    };
}

pub proof fn lemma_read_mem_concrete_w64(s: SpecConcreteState, addr: u64)
    requires
        spec_mem_range_readable(s, addr, 8),
    ensures
        spec_mem_range_ok(s.mem_readable, addr, Width::W64),
        spec_read_mem_concrete(s, addr, Width::W64) == Some(spec_read_u64_mem(s.mem, addr)),
{
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_readable[(addr + k) as u64] by {
        assert(((addr as nat) + (k as nat)) as u64 == (addr + k) as u64);
        assert(s.mem_readable[((addr as nat) + (k as nat)) as u64]);
    };
    assert(spec_read_mem_concrete(s, addr, Width::W64) == Some(spec_read_u64_mem(s.mem, addr))) by {
        reveal(spec_read_mem_concrete);
    };
}

pub proof fn lemma_write_mem_concrete_w64(s: SpecConcreteState, addr: u64, val: u64)
    requires
        spec_mem_range_writable(s, addr, 8),
    ensures
        spec_mem_range_ok(s.mem_writable, addr, Width::W64),
        spec_write_mem_concrete(s, addr, Width::W64, val)
            == Some(spec_write_u64_mem(s.mem, addr, val)),
{
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[(addr + k) as u64] by {
        assert(((addr as nat) + (k as nat)) as u64 == (addr + k) as u64);
        assert(s.mem_writable[((addr as nat) + (k as nat)) as u64]);
    };
    assert(
        spec_write_mem_concrete(s, addr, Width::W64, val)
            == Some(spec_write_u64_mem(s.mem, addr, val))
    ) by {
        reveal(spec_write_mem_concrete);
    };
}

// ============================================================================
// Modular / Carry Arithmetic Helpers
// ============================================================================

/// Convert a boolean flag into `0` or `1` as `nat`.
pub open spec fn b2n(b: bool) -> nat {
    if b { 1nat } else { 0nat }
}

/// `2^64` as `nat`.
pub open spec fn p64() -> nat {
    0x1_0000_0000_0000_0000nat
}

/// Exact unsigned `ADD` equation (arbitrary `cf_in`/`df_in`): `res + cf * 2^64 == a + b`.
pub proof fn lemma_add64_math_any(a: u64, b: u64, cf_in: bool, df_in: bool)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Add, Width::W64, a, b, cf_in, df_in);
            (res as nat) + b2n(f.cf) * p64() == (a as nat) + (b as nat)
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Add, Width::W64, a, b, cf_in, df_in);
    assert(res == a.wrapping_add(b) && f.cf == (res < a)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (a.wrapping_add(b) & 0xffff_ffff_ffff_ffffu64) == a.wrapping_add(b)) by (bit_vector);
    };
    assert((res as nat) + (if res < a { p64() } else { 0nat }) == (a as nat) + (b as nat));
}

/// Exact unsigned `ADC` equation (arbitrary `df_in`): `res + cf * 2^64 == a + b + cf_in`.
pub proof fn lemma_adc64_math_any(a: u64, b: u64, cf_in: bool, df_in: bool)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Adc, Width::W64, a, b, cf_in, df_in);
            (res as nat) + b2n(f.cf) * p64() == (a as nat) + (b as nat) + b2n(cf_in)
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Adc, Width::W64, a, b, cf_in, df_in);
    let c_u64: u64 = if cf_in { 1u64 } else { 0u64 };
    let r1 = a.wrapping_add(b);
    let c1 = r1 < a;
    let c2 = res < r1;
    assert(res == r1.wrapping_add(c_u64) && f.cf == (c1 || c2)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (r1 & 0xffff_ffff_ffff_ffffu64) == r1
            && (r1.wrapping_add(c_u64) & 0xffff_ffff_ffff_ffffu64) == r1.wrapping_add(c_u64)) by (bit_vector)
            requires r1 == a.wrapping_add(b);
    };
    assert((r1 as nat) + (if c1 { p64() } else { 0nat }) == (a as nat) + (b as nat));
    assert((res as nat) + (if c2 { p64() } else { 0nat }) == (r1 as nat) + (c_u64 as nat));
    assert(!(c1 && c2));
    assert(b2n(f.cf) == (if c1 { 1nat } else { 0nat }) + (if c2 { 1nat } else { 0nat }));
    assert(b2n(f.cf) * p64()
        == (if c1 { p64() } else { 0nat }) + (if c2 { p64() } else { 0nat }));
}

/// Exact unsigned `SUB` equation (arbitrary `cf_in`/`df_in`): `res + b == a + cf * 2^64`.
pub proof fn lemma_sub64_math_any(a: u64, b: u64, cf_in: bool, df_in: bool)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Sub, Width::W64, a, b, cf_in, df_in);
            (res as nat) + (b as nat) == (a as nat) + b2n(f.cf) * p64()
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Sub, Width::W64, a, b, cf_in, df_in);
    assert(res == a.wrapping_sub(b) && f.cf == (a < b)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (a.wrapping_sub(b) & 0xffff_ffff_ffff_ffffu64) == a.wrapping_sub(b)) by (bit_vector);
    };
}

/// Exact unsigned `SBB` equation (arbitrary `df_in`): `res + b + cf_in == a + cf_out * 2^64`.
pub proof fn lemma_sbb64_math_any(a: u64, b: u64, cf_in: bool, df_in: bool)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Sbb, Width::W64, a, b, cf_in, df_in);
            (res as nat) + (b as nat) + b2n(cf_in) == (a as nat) + b2n(f.cf) * p64()
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Sbb, Width::W64, a, b, cf_in, df_in);
    let c_u64: u64 = if cf_in { 1u64 } else { 0u64 };
    let r1 = a.wrapping_sub(b);
    let b1 = a < b;
    let b2 = r1 < c_u64;
    assert(res == r1.wrapping_sub(c_u64) && f.cf == (b1 || b2)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (r1 & 0xffff_ffff_ffff_ffffu64) == r1
            && (r1.wrapping_sub(c_u64) & 0xffff_ffff_ffff_ffffu64) == r1.wrapping_sub(c_u64)) by (bit_vector)
            requires r1 == a.wrapping_sub(b);
    };
    assert(!(b1 && b2));
}

/// Exact unsigned `ADD` equation: `res + cf * 2^64 == a + b`.
pub proof fn lemma_add64_math(a: u64, b: u64)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Add, Width::W64, a, b, false, false);
            (res as nat) + b2n(f.cf) * p64() == (a as nat) + (b as nat)
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Add, Width::W64, a, b, false, false);
    assert(res == a.wrapping_add(b) && f.cf == (res < a)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (a.wrapping_add(b) & 0xffff_ffff_ffff_ffffu64) == a.wrapping_add(b)) by (bit_vector);
    };
    assert((res as nat) + (if res < a { p64() } else { 0nat }) == (a as nat) + (b as nat));
}

/// Exact unsigned `ADC` equation: `res + cf * 2^64 == a + b + cf_in`.
pub proof fn lemma_adc64_math(a: u64, b: u64, cf_in: bool)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Adc, Width::W64, a, b, cf_in, false);
            (res as nat) + b2n(f.cf) * p64() == (a as nat) + (b as nat) + b2n(cf_in)
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Adc, Width::W64, a, b, cf_in, false);
    let c_u64: u64 = if cf_in { 1u64 } else { 0u64 };
    let r1 = a.wrapping_add(b);
    let c1 = r1 < a;
    let c2 = res < r1;
    assert(res == r1.wrapping_add(c_u64) && f.cf == (c1 || c2)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (r1 & 0xffff_ffff_ffff_ffffu64) == r1
            && (r1.wrapping_add(c_u64) & 0xffff_ffff_ffff_ffffu64) == r1.wrapping_add(c_u64)) by (bit_vector)
            requires r1 == a.wrapping_add(b);
    };
    assert((r1 as nat) + (if c1 { p64() } else { 0nat }) == (a as nat) + (b as nat));
    assert((res as nat) + (if c2 { p64() } else { 0nat }) == (r1 as nat) + (c_u64 as nat));
    assert(!(c1 && c2));
    assert(b2n(f.cf) == (if c1 { 1nat } else { 0nat }) + (if c2 { 1nat } else { 0nat }));
    assert(b2n(f.cf) * p64()
        == (if c1 { p64() } else { 0nat }) + (if c2 { p64() } else { 0nat }));
}

/// Exact unsigned `ADCX`/`ADOX` equation: `res + carry_out * 2^64 == a + b + carry_in`.
pub proof fn lemma_adcx_adox64_math(a: u64, b: u64, carry_in: bool)
    ensures
        ({
            let (res, cout) = spec_compute_adcx_adox(a, b, carry_in, Width::W64);
            (res as nat) + b2n(cout) * p64() == (a as nat) + (b as nat) + b2n(carry_in)
        }),
{
    let (res, cout) = spec_compute_adcx_adox(a, b, carry_in, Width::W64);
    let cin: u128 = if carry_in { 1u128 } else { 0u128 };
    let sum: u128 = ((a as u128) + (b as u128) + cin) as u128;
    assert(res == (sum & 0xffff_ffff_ffff_ffffu128) as u64
        && cout == (sum > 0xffff_ffff_ffff_ffffu128)) by {
        reveal(spec_compute_adcx_adox);
    };
    assert((sum & 0xffff_ffff_ffff_ffffu128) == sum % 0x1_0000_0000_0000_0000u128) by (bit_vector);
}

/// Exact unsigned 64x64->128 multiply equation: `lo + hi * 2^64 == a * b`.
pub proof fn lemma_mul128_u64_math(a: u64, b: u64)
    ensures
        ({
            let (lo, hi, _ovf) = spec_compute_mul128(false, Width::W64, a, b);
            (lo as nat) + (hi as nat) * p64() == (a as nat) * (b as nat)
        }),
{
    let (lo, hi, _ovf) = spec_compute_mul128(false, Width::W64, a, b);
    let p: u128 = mul(a as u128, b as u128);
    assert((p as nat) == (a as nat) * (b as nat)) by (nonlinear_arith)
        requires p == mul(a as u128, b as u128);
    assert(lo == ((p & 0xffff_ffff_ffff_ffffu128) as u64) && hi == ((p >> 64u128) as u64)) by {
        reveal(spec_compute_mul128);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a && (b & 0xffff_ffff_ffff_ffffu64) == b) by (bit_vector);
    };
    assert((p & 0xffff_ffff_ffff_ffffu128) == p % 0x1_0000_0000_0000_0000u128) by (bit_vector);
    assert((p >> 64u128) == p / 0x1_0000_0000_0000_0000u128) by (bit_vector);
    assert((p & 0xffff_ffff_ffff_ffffu128) <= 0xffff_ffff_ffff_ffffu128) by (bit_vector);
    assert((p >> 64u128) <= 0xffff_ffff_ffff_ffffu128) by (nonlinear_arith)
        requires
            (p as nat) == (a as nat) * (b as nat),
            (p >> 64u128) == p / 0x1_0000_0000_0000_0000u128;
    assert((lo as u128) == p % 0x1_0000_0000_0000_0000u128);
    assert((hi as u128) == p / 0x1_0000_0000_0000_0000u128);
    assert((lo as nat) + (hi as nat) * p64() == (p as nat)) by (nonlinear_arith)
        requires
            (lo as u128) == p % 0x1_0000_0000_0000_0000u128,
            (hi as u128) == p / 0x1_0000_0000_0000_0000u128;
}

/// Exact unsigned `SUB` equation: `res + (a as nat) == ...` i.e. `res + b == a + cf * 2^64`.
pub proof fn lemma_sub64_math(a: u64, b: u64)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Sub, Width::W64, a, b, false, false);
            (res as nat) + (b as nat) == (a as nat) + b2n(f.cf) * p64()
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Sub, Width::W64, a, b, false, false);
    assert(res == a.wrapping_sub(b) && f.cf == (a < b)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (a.wrapping_sub(b) & 0xffff_ffff_ffff_ffffu64) == a.wrapping_sub(b)) by (bit_vector);
    };
}

/// Exact unsigned `SBB` equation: `res + b + cf_in == a + cf_out * 2^64`.
pub proof fn lemma_sbb64_math(a: u64, b: u64, cf_in: bool)
    ensures
        ({
            let (res, f) = spec_compute_alu(AluOp::Sbb, Width::W64, a, b, cf_in, false);
            (res as nat) + (b as nat) + b2n(cf_in) == (a as nat) + b2n(f.cf) * p64()
        }),
{
    let (res, f) = spec_compute_alu(AluOp::Sbb, Width::W64, a, b, cf_in, false);
    let c_u64: u64 = if cf_in { 1u64 } else { 0u64 };
    let r1 = a.wrapping_sub(b);
    let b1 = a < b;
    let b2 = r1 < c_u64;
    assert(res == r1.wrapping_sub(c_u64) && f.cf == (b1 || b2)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (r1 & 0xffff_ffff_ffff_ffffu64) == r1
            && (r1.wrapping_sub(c_u64) & 0xffff_ffff_ffff_ffffu64) == r1.wrapping_sub(c_u64)) by (bit_vector)
            requires r1 == a.wrapping_sub(b);
    };
    assert(!(b1 && b2));
}

// ============================================================================
// Single-Instruction Compositional Stepping Lemmas
// (All quantify over arbitrary `ext: ExtStepInput` and avoid relying on
//  Intel-SDM-UNDEFINED flag values!)
// ============================================================================

pub proof fn lemma_step_push_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    src_reg: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        src_reg < 16u8,
        src_reg != REG_RSP,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Push { src_op: Operand::Reg(src_reg) }, inst_len)),
        spec_reg64(s, REG_RSP) >= 8u64,
        spec_mem_range_writable(s, (spec_reg64(s, REG_RSP) - 8u64) as u64, 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s, s1),
        spec_reg64(s1, REG_RSP) == (spec_reg64(s, REG_RSP) - 8u64) as u64,
        forall|r: u8| r < 16u8 && r != REG_RSP ==> spec_reg64(s1, r) == spec_reg64(s, r),
        s1.mem == spec_write_u64_mem(s.mem, (spec_reg64(s, REG_RSP) - 8u64) as u64, spec_reg64(s, src_reg)),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let rsp = spec_reg64(s, REG_RSP);
    let new_rsp = rsp.wrapping_sub(8u64);
    let val = spec_reg64(s, src_reg);
    lemma_write_mem_concrete_w64(s, new_rsp, val);
    let m1 = spec_write_u64_mem(s.mem, new_rsp, val);
    let r1 = spec_write_reg_concrete(s.regs, REG_RSP, Width::W64, true, new_rsp);
    let s1 = SpecConcreteState { regs: r1, rip: fallthrough, mem: m1, ..s };
    lemma_write_reg_len(s.regs, REG_RSP, Width::W64, true, new_rsp);
    lemma_read_write_reg64_same(s.regs, REG_RSP, new_rsp);
    assert forall|r: u8| r < 16u8 && r != REG_RSP implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, REG_RSP, r, Width::W64, true, new_rsp);
    };
    let obs = SpecObs {
        mem_read: None,
        mem_write: Some((new_rsp, 8u8)),
        ..spec_obs_base(s.rip, fallthrough)
    };
    assert(eval_inst_ext_spec(
        X86Inst::Push { src_op: Operand::Reg(src_reg) },
        inst_len as u64,
        ext,
        s,
    ) == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_stack_branch_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        X86Inst::Push { src_op: Operand::Reg(src_reg) },
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_pop_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst_reg: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst_reg < 16u8,
        dst_reg != REG_RSP,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Pop { dst_reg }, inst_len)),
        spec_mem_range_readable(s, spec_reg64(s, REG_RSP), 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, REG_RSP) == spec_reg64(s, REG_RSP).wrapping_add(8u64),
        spec_reg64(s1, dst_reg) == spec_read_u64_mem(s.mem, spec_reg64(s, REG_RSP)),
        forall|r: u8| r < 16u8 && r != REG_RSP && r != dst_reg ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let rsp = spec_reg64(s, REG_RSP);
    let new_rsp = rsp.wrapping_add(8u64);
    lemma_read_mem_concrete_w64(s, rsp);
    let val = spec_read_u64_mem(s.mem, rsp);
    let r1 = spec_write_reg_concrete(s.regs, REG_RSP, Width::W64, true, new_rsp);
    let r2 = spec_write_reg_concrete(r1, dst_reg, Width::W64, true, val);
    let s1 = SpecConcreteState { regs: r2, rip: fallthrough, ..s };
    lemma_write_reg_len(s.regs, REG_RSP, Width::W64, true, new_rsp);
    lemma_write_reg_len(r1, dst_reg, Width::W64, true, val);
    lemma_read_write_reg64_same(s.regs, REG_RSP, new_rsp);
    lemma_read_write_reg64_diff(r1, dst_reg, REG_RSP, Width::W64, true, val);
    lemma_read_write_reg64_same(r1, dst_reg, val);
    assert forall|r: u8| r < 16u8 && r != REG_RSP && r != dst_reg
        implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(r1, dst_reg, r, Width::W64, true, val);
        lemma_read_write_reg64_diff(s.regs, REG_RSP, r, Width::W64, true, new_rsp);
    };
    let obs = SpecObs { mem_read: Some((rsp, 8u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_inst_ext_spec(X86Inst::Pop { dst_reg }, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_stack_branch_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        X86Inst::Pop { dst_reg },
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_ret(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Ret, inst_len)),
        spec_mem_range_readable(s, spec_reg64(s, REG_RSP), 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == spec_read_u64_mem(s.mem, spec_reg64(s, REG_RSP)),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, REG_RSP) == spec_reg64(s, REG_RSP).wrapping_add(8u64),
        forall|r: u8| r < 16u8 && r != REG_RSP ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let rsp = spec_reg64(s, REG_RSP);
    lemma_read_mem_concrete_w64(s, rsp);
    let ret_addr = spec_read_u64_mem(s.mem, rsp);
    let new_rsp = rsp.wrapping_add(8u64);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, REG_RSP, Width::W64, true, new_rsp),
        rip: ret_addr,
        ..s
    };
    lemma_write_reg_len(s.regs, REG_RSP, Width::W64, true, new_rsp);
    lemma_read_write_reg64_same(s.regs, REG_RSP, new_rsp);
    assert forall|r: u8| r < 16u8 && r != REG_RSP implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, REG_RSP, r, Width::W64, true, new_rsp);
    };
    let obs = SpecObs { mem_read: Some((rsp, 8u8)), ..spec_obs_base(s.rip, ret_addr) };
    assert(eval_inst_ext_spec(X86Inst::Ret, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_stack_branch_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        X86Inst::Ret,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_mov_rr64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        src < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Reg(src),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, dst) == spec_reg64(s, src),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let val = spec_reg64(s, src);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, val),
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, val);
    lemma_read_write_reg64_same(s.regs, dst, val);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, val);
    };
    let obs = SpecObs { mem_read: None, mem_write: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Reg(src),
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_mov_ri(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    w: Width,
    has_rex: bool,
    dst: u8,
    imm: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        w == Width::W32 || w == Width::W64,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Mov {
                width: w,
                has_rex,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(imm),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, dst) == (if w == Width::W64 { imm } else { imm & 0xffff_ffffu64 }),
        w == Width::W32 && imm <= 0xffff_ffffu64 ==> spec_reg64(s1, dst) == imm,
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let masked = imm & spec_width_mask(w);
    assert(imm <= 0xffff_ffffu64 ==> (imm & 0xffff_ffffu64) == imm) by (bit_vector);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, w, has_rex, masked),
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, w, has_rex, masked);
    assert(spec_write_reg_concrete(s.regs, dst, w, has_rex, masked)
        == spec_write_reg_concrete(s.regs, dst, w, true, masked)) by {
        reveal(spec_write_reg_concrete);
    };
    if w == Width::W64 {
        assert(masked == imm) by {
            assert((imm & 0xffff_ffff_ffff_ffffu64) == imm) by (bit_vector);
        };
        lemma_read_write_reg64_same(s.regs, dst, masked);
        assert(spec_reg64(s1, dst) == imm);
    } else {
        assert(masked == (imm & 0xffff_ffffu64));
        assert((masked & 0xffff_ffffu64) == masked) by (bit_vector)
            requires masked == (imm & 0xffff_ffffu64);
        lemma_read_write_reg64_w32_same(s.regs, dst, masked);
        assert(spec_reg64(s1, dst) == (imm & 0xffff_ffffu64));
    }
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, w, has_rex, masked);
    };
    let obs = SpecObs { mem_read: None, mem_write: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Mov {
        width: w,
        has_rex,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(imm),
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_mov_rm64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    addr: MemAddr,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Mem(addr),
            }, inst_len)),
        spec_eval_addr_concrete(s, addr, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_readable(s, ea, 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, dst) == spec_read_u64_mem(s.mem, ea),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    lemma_read_mem_concrete_w64(s, ea);
    let val = spec_read_u64_mem(s.mem, ea);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, val),
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, val);
    lemma_read_write_reg64_same(s.regs, dst, val);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, val);
    };
    let obs = SpecObs { mem_read: Some((ea, 8u8)), mem_write: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Mem(addr),
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_mov_mr64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    addr: MemAddr,
    ea: u64,
    src: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        src < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Mem(addr),
                src_op: Operand::Reg(src),
            }, inst_len)),
        spec_eval_addr_concrete(s, addr, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_writable(s, ea, 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs == s.regs,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == spec_write_u64_mem(s.mem, ea, spec_reg64(s, src)),
        spec_perms_eq(s, s1),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let val = spec_reg64(s, src);
    lemma_write_mem_concrete_w64(s, ea, val);
    let m1 = spec_write_u64_mem(s.mem, ea, val);
    let s1 = SpecConcreteState { rip: fallthrough, mem: m1, ..s };
    let obs = SpecObs { mem_read: None, mem_write: Some((ea, 8u8)), ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Mem(addr),
        src_op: Operand::Reg(src),
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_mulx_rm64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst_hi: u8,
    dst_lo: u8,
    src: RegOrMem,
    vb: u64,
    mr: Option<(u64, u8)>,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst_hi < 16u8,
        dst_lo < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Mulx {
                width: Width::W64,
                dst_hi,
                dst_lo,
                src,
            }, inst_len)),
        match src {
            RegOrMem::Reg(r) => r < 16u8 && vb == spec_reg64(s, r) && mr.is_none(),
            RegOrMem::Mem(addr) => exists|ea: u64|
                spec_eval_addr_concrete(s, addr, s.rip.wrapping_add(inst_len as u64)) == Some(ea)
                    && spec_mem_range_readable(s, ea, 8)
                    && vb == spec_read_u64_mem(s.mem, ea)
                    && mr == Some((ea, 8u8)),
        },
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        ({
            let (lo, hi, _ovf) = spec_compute_mul128(false, Width::W64, spec_reg64(s, REG_RDX), vb);
            (lo as nat) + (hi as nat) * p64() == (spec_reg64(s, REG_RDX) as nat) * (vb as nat)
                && spec_reg64(s1, dst_hi) == hi
                && (dst_lo != dst_hi ==> spec_reg64(s1, dst_lo) == lo)
        }),
        forall|r: u8| r < 16u8 && r != dst_lo && r != dst_hi ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_reg64(s, REG_RDX);
    let (lo, hi, _ovf) = spec_compute_mul128(false, Width::W64, va, vb);
    lemma_mul128_u64_math(va, vb);
    let r1 = spec_write_reg_concrete(s.regs, dst_lo, Width::W64, true, lo);
    let r2 = spec_write_reg_concrete(r1, dst_hi, Width::W64, true, hi);
    let s1 = SpecConcreteState { regs: r2, rip: fallthrough, ..s };
    lemma_write_reg_len(s.regs, dst_lo, Width::W64, true, lo);
    lemma_write_reg_len(r1, dst_hi, Width::W64, true, hi);
    lemma_read_write_reg64_same(r1, dst_hi, hi);
    if dst_lo != dst_hi {
        lemma_read_write_reg64_diff(r1, dst_hi, dst_lo, Width::W64, true, hi);
        lemma_read_write_reg64_same(s.regs, dst_lo, lo);
    }
    assert forall|r: u8| r < 16u8 && r != dst_lo && r != dst_hi
        implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(r1, dst_hi, r, Width::W64, true, hi);
        lemma_read_write_reg64_diff(s.regs, dst_lo, r, Width::W64, true, lo);
    };
    match src {
        RegOrMem::Reg(_) => {}
        RegOrMem::Mem(addr) => {
            let ea = choose|ea: u64|
                spec_eval_addr_concrete(s, addr, fallthrough) == Some(ea)
                    && spec_mem_range_readable(s, ea, 8)
                    && vb == spec_read_u64_mem(s.mem, ea)
                    && mr == Some((ea, 8u8));
            lemma_read_mem_concrete_w64(s, ea);
        }
    }
    let obs = SpecObs { mem_read: mr, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Mulx { width: Width::W64, dst_hi, dst_lo, src };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_bmi2_adx_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_adcx_rr64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        src < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Adcx {
                width: Width::W64,
                dst_reg: dst,
                src: RegOrMem::Reg(src),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.of == s.flags.of,
        s1.flags.zf == s.flags.zf,
        s1.flags.sf == s.flags.sf,
        s1.flags.pf == s.flags.pf,
        s1.flags.af == s.flags.af,
        s1.flags.df == s.flags.df,
        (spec_reg64(s1, dst) as nat) + b2n(s1.flags.cf) * p64()
            == (spec_reg64(s, dst) as nat) + (spec_reg64(s, src) as nat) + b2n(s.flags.cf),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_reg64(s, dst);
    let vb = spec_reg64(s, src);
    let (res, cf_out) = spec_compute_adcx_adox(va, vb, s.flags.cf, Width::W64);
    lemma_adcx_adox64_math(va, vb, s.flags.cf);
    let f_out = ArchFlags { cf: cf_out, ..s.flags };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, res),
        flags: f_out,
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, res);
    lemma_read_write_reg64_same(s.regs, dst, res);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, res);
    };
    let obs = SpecObs { mem_read: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Adcx { width: Width::W64, dst_reg: dst, src: RegOrMem::Reg(src) };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_bmi2_adx_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

pub proof fn lemma_step_adox_rr64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        src < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Adox {
                width: Width::W64,
                dst_reg: dst,
                src: RegOrMem::Reg(src),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.cf == s.flags.cf,
        s1.flags.zf == s.flags.zf,
        s1.flags.sf == s.flags.sf,
        s1.flags.pf == s.flags.pf,
        s1.flags.af == s.flags.af,
        s1.flags.df == s.flags.df,
        (spec_reg64(s1, dst) as nat) + b2n(s1.flags.of) * p64()
            == (spec_reg64(s, dst) as nat) + (spec_reg64(s, src) as nat) + b2n(s.flags.of),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_reg64(s, dst);
    let vb = spec_reg64(s, src);
    let (res, of_out) = spec_compute_adcx_adox(va, vb, s.flags.of, Width::W64);
    lemma_adcx_adox64_math(va, vb, s.flags.of);
    let f_out = ArchFlags { of: of_out, ..s.flags };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, res),
        flags: f_out,
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, res);
    lemma_read_write_reg64_same(s.regs, dst, res);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, res);
    };
    let obs = SpecObs { mem_read: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Adox { width: Width::W64, dst_reg: dst, src: RegOrMem::Reg(src) };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_bmi2_adx_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// Generic `AluBin` register-destination stepping lemma covering
/// `Add`, `Adc`, `Sub`, `Sbb`, `And`, `Or`, `Xor` on `W32`/`W64`.
///
/// Only asserts defined architectural outputs (omits `AF` for logical ops so the
/// lemma remains valid under nondeterministic Intel-SDM-UNDEFINED `ExtStepInput`).
pub proof fn lemma_step_alu_reg_dst(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    op: AluOp,
    w: Width,
    has_rex: bool,
    dst: u8,
    src_op: Operand,
    vb: u64,
    src_mem: Option<(u64, u8)>,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        w == Width::W32 || w == Width::W64,
        op != AluOp::Cmp && op != AluOp::Test,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::AluBin {
                bin_op: op,
                width: w,
                has_rex,
                dst: RegOrMem::Reg(dst),
                src_op,
            }, inst_len)),
        match src_op {
            Operand::Reg(r) => r < 16u8
                && vb == spec_read_reg_concrete(s.regs, r, w, has_rex)
                && src_mem.is_none(),
            Operand::Imm(imm) => (if w == Width::W64 {
                vb == imm
            } else {
                vb == (imm & 0xffff_ffffu64)
            }) && src_mem.is_none(),
            Operand::Mem(addr) => w == Width::W64 && exists|ea: u64|
                spec_eval_addr_concrete(s, addr, s.rip.wrapping_add(inst_len as u64)) == Some(ea)
                    && spec_mem_range_readable(s, ea, 8)
                    && vb == spec_read_u64_mem(s.mem, ea)
                    && src_mem == Some((ea, 8u8)),
        },
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.df == s.flags.df,
        ({
            let va = spec_read_reg_concrete(s.regs, dst, w, has_rex);
            let (res, f_out) = spec_compute_alu(op, w, va, vb, s.flags.cf, s.flags.df);
            spec_reg64(s1, dst) == (if w == Width::W64 { res } else { res & 0xffff_ffffu64 })
                && s1.flags.cf == f_out.cf
                && s1.flags.of == f_out.of
                && s1.flags.zf == f_out.zf
                && s1.flags.sf == f_out.sf
                && s1.flags.pf == f_out.pf
                && (op == AluOp::Add && w == Width::W64 ==> (spec_reg64(s1, dst) as nat) + b2n(s1.flags.cf) * p64() == (va as nat) + (vb as nat))
                && (op == AluOp::Adc && w == Width::W64 ==> (spec_reg64(s1, dst) as nat) + b2n(s1.flags.cf) * p64() == (va as nat) + (vb as nat) + b2n(s.flags.cf))
                && (op == AluOp::Sub && w == Width::W64 ==> (spec_reg64(s1, dst) as nat) + (vb as nat) == (va as nat) + b2n(s1.flags.cf) * p64())
                && (op == AluOp::Sbb && w == Width::W64 ==> (spec_reg64(s1, dst) as nat) + (vb as nat) + b2n(s.flags.cf) == (va as nat) + b2n(s1.flags.cf) * p64())
                && (op == AluOp::Xor && src_op == Operand::Reg(dst) ==> spec_reg64(s1, dst) == 0u64)
                && (op == AluOp::And && w == Width::W64 ==> spec_reg64(s1, dst) == (va & vb))
                && (op == AluOp::Or && w == Width::W64 ==> spec_reg64(s1, dst) == (va | vb))
                && (op == AluOp::Xor && w == Width::W64 ==> spec_reg64(s1, dst) == (va ^ vb))
                && ((op == AluOp::And || op == AluOp::Or || op == AluOp::Xor) ==> !s1.flags.cf && !s1.flags.of)
        }),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_read_reg_concrete(s.regs, dst, w, has_rex);
    let (res, f_out) = spec_compute_alu(op, w, va, vb, s.flags.cf, s.flags.df);
    assert(match src_op {
        Operand::Imm(imm) => vb == (imm & spec_width_mask(w)),
        _ => true,
    }) by {
        if w == Width::W64 {
            assert((vb & 0xffff_ffff_ffff_ffffu64) == vb) by (bit_vector);
        }
    };
    if w == Width::W64 {
        match op {
            AluOp::Add => lemma_add64_math_any(va, vb, s.flags.cf, s.flags.df),
            AluOp::Adc => lemma_adc64_math_any(va, vb, s.flags.cf, s.flags.df),
            AluOp::Sub => lemma_sub64_math_any(va, vb, s.flags.cf, s.flags.df),
            AluOp::Sbb => lemma_sbb64_math_any(va, vb, s.flags.cf, s.flags.df),
            AluOp::And => {
                assert(res == (va & vb)) by {
                    reveal(spec_compute_alu);
                    assert((va & 0xffff_ffff_ffff_ffffu64) == va && (vb & 0xffff_ffff_ffff_ffffu64) == vb) by (bit_vector);
                };
            }
            AluOp::Or => {
                assert(res == (va | vb)) by {
                    reveal(spec_compute_alu);
                    assert((va & 0xffff_ffff_ffff_ffffu64) == va && (vb & 0xffff_ffff_ffff_ffffu64) == vb) by (bit_vector);
                };
            }
            AluOp::Xor => {
                assert(res == (va ^ vb) && ((va ^ va) == 0u64)) by {
                    reveal(spec_compute_alu);
                    assert((va & 0xffff_ffff_ffff_ffffu64) == va
                        && (vb & 0xffff_ffff_ffff_ffffu64) == vb
                        && (va ^ va) == 0u64) by (bit_vector);
                };
            }
            _ => {}
        }
    } else if op == AluOp::Xor && src_op == Operand::Reg(dst) {
        assert((res & 0xffff_ffffu64) == 0u64) by {
            reveal(spec_compute_alu);
            let m = 0xffff_ffffu64;
            assert((((va & m) ^ (va & m)) & m) == 0u64) by (bit_vector)
                requires m == 0xffff_ffffu64;
        };
    }
    assert(f_out.df == s.flags.df
        && ((op == AluOp::And || op == AluOp::Or || op == AluOp::Xor) ==> !f_out.cf && !f_out.of)
        && (w == Width::W32 ==> (res & 0xffff_ffffu64) == res)) by {
        reveal(spec_compute_alu);
        if w == Width::W32 {
            let mask = 0xffff_ffffu64;
            let ua = va & mask;
            let ub = vb & mask;
            assert((ua & mask) == ua && (ub & mask) == ub
                && ((ua & ub) & mask) == (ua & ub)
                && ((ua | ub) & mask) == (ua | ub)
                && ((ua ^ ub) & mask) == (ua ^ ub)
                && ((ua.wrapping_add(ub) & mask) & mask) == (ua.wrapping_add(ub) & mask)
                && ((ua.wrapping_sub(ub) & mask) & mask) == (ua.wrapping_sub(ub) & mask)
            ) by (bit_vector)
                requires
                    mask == 0xffff_ffffu64,
                    ua == (va & mask),
                    ub == (vb & mask);
            let r1a = ua.wrapping_add(ub) & mask;
            let r1s = ua.wrapping_sub(ub) & mask;
            let cu: u64 = if s.flags.cf { 1u64 } else { 0u64 };
            assert(((r1a.wrapping_add(cu) & mask) & mask) == (r1a.wrapping_add(cu) & mask)
                && ((r1s.wrapping_sub(cu) & mask) & mask) == (r1s.wrapping_sub(cu) & mask)
            ) by (bit_vector)
                requires mask == 0xffff_ffffu64;
        }
    };
    assert(spec_write_reg_concrete(s.regs, dst, w, has_rex, res)
        == spec_write_reg_concrete(s.regs, dst, w, true, res)) by {
        reveal(spec_write_reg_concrete);
    };
    let f_eff = if matches!(op, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test) {
        ArchFlags { af: ext.undef_flags.af, ..f_out }
    } else {
        f_out
    };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, w, has_rex, res),
        flags: f_eff,
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, w, has_rex, res);
    if w == Width::W64 {
        lemma_read_write_reg64_same(s.regs, dst, res);
    } else {
        lemma_read_write_reg64_w32_same(s.regs, dst, res);
    }
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, w, has_rex, res);
    };
    match src_op {
        Operand::Reg(_) | Operand::Imm(_) => {}
        Operand::Mem(addr) => {
            let ea = choose|ea: u64|
                spec_eval_addr_concrete(s, addr, fallthrough) == Some(ea)
                    && spec_mem_range_readable(s, ea, 8)
                    && vb == spec_read_u64_mem(s.mem, ea)
                    && src_mem == Some((ea, 8u8));
            lemma_read_mem_concrete_w64(s, ea);
        }
    }
    let obs = SpecObs { mem_read: src_mem, mem_write: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::AluBin {
        bin_op: op,
        width: w,
        has_rex,
        dst: RegOrMem::Reg(dst),
        src_op,
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_alu_bin_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// Conditional move `cmovcc r64, r64` (preserves ALL flags!).
pub proof fn lemma_step_cmovcc_rr64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    cc: u8,
    dst: u8,
    src: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        src < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Cmovcc {
                cc,
                width: Width::W64,
                dst_reg: dst,
                src: RegOrMem::Reg(src),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, dst) == (if spec_eval_cond(s.flags, cc) {
            spec_reg64(s, src)
        } else {
            spec_reg64(s, dst)
        }),
        cc == 2u8 ==> spec_eval_cond(s.flags, cc) == s.flags.cf,
        cc == 3u8 ==> spec_eval_cond(s.flags, cc) == !s.flags.cf,
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let vs = spec_reg64(s, src);
    let vd = spec_reg64(s, dst);
    let chosen = if spec_eval_cond(s.flags, cc) { vs } else { vd };
    assert((2u8 & 0xfu8) == 2u8 && (3u8 & 0xfu8) == 3u8) by (bit_vector);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, chosen),
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, chosen);
    lemma_read_write_reg64_same(s.regs, dst, chosen);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, chosen);
    };
    let obs = SpecObs { mem_read: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Cmovcc { cc, width: Width::W64, dst_reg: dst, src: RegOrMem::Reg(src) };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_misc_cond_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// Immediate 64-bit `SHL` / `SHR` on a register with count `1 <= cnt < 64`.
/// Only asserts defined outputs (leaves `AF` and multi-bit `OF` unconstrained).
pub proof fn lemma_step_shift_imm64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    sh_op: ShiftOp,
    dst: u8,
    cnt: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        sh_op == ShiftOp::Shl || sh_op == ShiftOp::Shr,
        1u8 <= cnt && cnt < 64u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Shift {
                sh_op,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                count: ShiftCount::Imm(cnt),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.df == s.flags.df,
        spec_reg64(s1, dst) == (if sh_op == ShiftOp::Shl {
            spec_reg64(s, dst) << (cnt as u64)
        } else {
            spec_reg64(s, dst) >> (cnt as u64)
        }),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_reg64(s, dst);
    let (res, f_out) = spec_compute_shift(sh_op, Width::W64, va, cnt, s.flags);
    assert(f_out.df == s.flags.df && res == (if sh_op == ShiftOp::Shl { va << (cnt as u64) } else { va >> (cnt as u64) })) by {
        reveal(spec_compute_shift);
        assert((cnt & 63u8) == cnt) by (bit_vector)
            requires 1u8 <= cnt && cnt < 64u8;
        assert((va & 0xffff_ffff_ffff_ffffu64) == va) by (bit_vector);
        if sh_op == ShiftOp::Shl {
            assert(((va << (cnt as u64)) & 0xffff_ffff_ffff_ffffu64) == (va << (cnt as u64))) by (bit_vector);
        } else {
            assert(((va >> (cnt as u64)) & 0xffff_ffff_ffff_ffffu64) == (va >> (cnt as u64))) by (bit_vector);
        }
    };
    let f_eff = ArchFlags {
        af: ext.undef_flags.af,
        of: if cnt > 1u8 { ext.undef_flags.of } else { f_out.of },
        ..f_out
    };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, res),
        flags: f_eff,
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, res);
    lemma_read_write_reg64_same(s.regs, dst, res);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, res);
    };
    let obs = SpecObs { mem_read: None, mem_write: None, dyn_shift: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Shift {
        sh_op,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        count: ShiftCount::Imm(cnt),
    };
    assert((cnt & 63u8) == cnt) by (bit_vector)
        requires 1u8 <= cnt && cnt < 64u8;
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_shift_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// Immediate 64-bit `SHRD dst, src, imm` on registers (`1 <= cnt < 64`).
pub proof fn lemma_step_shrd_rri64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src: u8,
    cnt: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        src < 16u8,
        1u8 <= cnt && cnt < 64u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::DoubleShift {
                left: false,
                width: Width::W64,
                dst: RegOrMem::Reg(dst),
                src_reg: src,
                count: ShiftCount::Imm(cnt),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.df == s.flags.df,
        spec_reg64(s1, dst) == (spec_reg64(s, dst) >> (cnt as u64))
            | (spec_reg64(s, src) << ((64u8 - cnt) as u64)),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let vd = spec_reg64(s, dst);
    let vs = spec_reg64(s, src);
    let (res, f_out) = spec_compute_double_shift(false, Width::W64, vd, vs, cnt, s.flags);
    assert(f_out.df == s.flags.df && res == ((vd >> (cnt as u64)) | (vs << ((64u8 - cnt) as u64)))) by {
        reveal(spec_compute_double_shift);
        assert((cnt & 63u8) == cnt) by (bit_vector)
            requires 1u8 <= cnt && cnt < 64u8;
        assert((vd & 0xffff_ffff_ffff_ffffu64) == vd) by (bit_vector);
        assert((vs & 0xffff_ffff_ffff_ffffu64) == vs) by (bit_vector);
        assert((((vd >> (cnt as u64)) | (vs << ((64u8 - cnt) as u64))) & 0xffff_ffff_ffff_ffffu64)
            == ((vd >> (cnt as u64)) | (vs << ((64u8 - cnt) as u64)))) by (bit_vector);
    };
    let f_eff = ArchFlags {
        af: ext.undef_flags.af,
        of: if cnt > 1u8 { ext.undef_flags.of } else { f_out.of },
        ..f_out
    };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, res),
        flags: f_eff,
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, res);
    lemma_read_write_reg64_same(s.regs, dst, res);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, res);
    };
    let obs = SpecObs { mem_read: None, mem_write: None, dyn_shift: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::DoubleShift {
        left: false,
        width: Width::W64,
        dst: RegOrMem::Reg(dst),
        src_reg: src,
        count: ShiftCount::Imm(cnt),
    };
    assert((cnt & 63u8) == cnt) by (bit_vector)
        requires 1u8 <= cnt && cnt < 64u8;
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_dshift_bt_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// Unsigned `MUL r64` (`RDX:RAX = RAX * src`). Leaves undefined `SF/ZF/AF/PF` unconstrained.
pub proof fn lemma_step_mul_r64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    src: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        src < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Mul {
                signed: false,
                width: Width::W64,
                form: MulForm::OneOp { src: RegOrMem::Reg(src) },
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.df == s.flags.df,
        (spec_reg64(s1, REG_RAX) as nat) + (spec_reg64(s1, REG_RDX) as nat) * p64()
            == (spec_reg64(s, REG_RAX) as nat) * (spec_reg64(s, src) as nat),
        forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RDX ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_reg64(s, REG_RAX);
    let vb = spec_reg64(s, src);
    let (lo, hi, ovf) = spec_compute_mul128(false, Width::W64, va, vb);
    lemma_mul128_u64_math(va, vb);
    let f_out = ArchFlags {
        cf: ovf,
        pf: ext.undef_flags.pf,
        af: ext.undef_flags.af,
        zf: ext.undef_flags.zf,
        sf: ext.undef_flags.sf,
        of: ovf,
        df: s.flags.df,
    };
    let r1 = spec_write_reg_concrete(s.regs, REG_RAX, Width::W64, true, lo);
    let r2 = spec_write_reg_concrete(r1, REG_RDX, Width::W64, true, hi);
    let s1 = SpecConcreteState { regs: r2, flags: f_out, rip: fallthrough, ..s };
    lemma_write_reg_len(s.regs, REG_RAX, Width::W64, true, lo);
    lemma_write_reg_len(r1, REG_RDX, Width::W64, true, hi);
    lemma_read_write_reg64_same(r1, REG_RDX, hi);
    lemma_read_write_reg64_diff(r1, REG_RDX, REG_RAX, Width::W64, true, hi);
    lemma_read_write_reg64_same(s.regs, REG_RAX, lo);
    assert forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RDX
        implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(r1, REG_RDX, r, Width::W64, true, hi);
        lemma_read_write_reg64_diff(s.regs, REG_RAX, r, Width::W64, true, lo);
    };
    let obs = SpecObs { mem_read: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Mul {
        signed: false,
        width: Width::W64,
        form: MulForm::OneOp { src: RegOrMem::Reg(src) },
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mul_div_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// `LEA r64, [addr]` (preserves ALL flags!).
pub proof fn lemma_step_lea64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    addr: MemAddr,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Lea { width: Width::W64, dst_reg: dst, addr }, inst_len)),
        spec_eval_addr_concrete(s, addr, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, dst) == ea,
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    assert((ea & 0xffff_ffff_ffff_ffffu64) == ea) by (bit_vector);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, ea),
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, ea);
    lemma_read_write_reg64_same(s.regs, dst, ea);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, ea);
    };
    let obs = spec_obs_base(s.rip, fallthrough);
    let inst = X86Inst::Lea { width: Width::W64, dst_reg: dst, addr };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_sext_lea_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// Conditional jump `jcc target`.
pub proof fn lemma_step_jcc(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    cc: u8,
    target: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Jcc { cc, target }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs == s.regs,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.rip == (if spec_eval_cond(s.flags, cc) {
            target
        } else {
            s.rip.wrapping_add(inst_len as u64)
        }),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let next = if spec_eval_cond(s.flags, cc) { target } else { fallthrough };
    let s1 = SpecConcreteState { rip: next, ..s };
    let obs = spec_obs_base(s.rip, next);
    let inst = X86Inst::Jcc { cc, target };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_stack_branch_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// Unconditional jump `jmp target`.
pub proof fn lemma_step_jmp(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    target: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Jmp { target }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs == s.regs,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.rip == target,
{
    let s1 = SpecConcreteState { rip: target, ..s };
    let obs = spec_obs_base(s.rip, target);
    let inst = X86Inst::Jmp { target };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_stack_branch_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// `CMP`/`TEST` on a register destination (`flags` updated, registers & memory unchanged).
pub proof fn lemma_step_cmp_test_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    op: AluOp,
    w: Width,
    has_rex: bool,
    dst: u8,
    src_op: Operand,
    vb: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        w == Width::W32 || w == Width::W64,
        op == AluOp::Cmp || op == AluOp::Test,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::AluBin {
                bin_op: op,
                width: w,
                has_rex,
                dst: RegOrMem::Reg(dst),
                src_op,
            }, inst_len)),
        match src_op {
            Operand::Reg(r) => r < 16u8 && vb == spec_read_reg_concrete(s.regs, r, w, has_rex),
            Operand::Imm(imm) => vb == (imm & spec_width_mask(w)),
            Operand::Mem(_) => false,
        },
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs == s.regs,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.df == s.flags.df,
        ({
            let va = spec_read_reg_concrete(s.regs, dst, w, has_rex);
            let (_res, f_out) = spec_compute_alu(op, w, va, vb, s.flags.cf, s.flags.df);
            s1.flags.cf == f_out.cf
                && s1.flags.of == f_out.of
                && s1.flags.zf == f_out.zf
                && s1.flags.sf == f_out.sf
                && s1.flags.pf == f_out.pf
        }),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_read_reg_concrete(s.regs, dst, w, has_rex);
    let (_res, f_out) = spec_compute_alu(op, w, va, vb, s.flags.cf, s.flags.df);
    assert(f_out.df == s.flags.df) by {
        reveal(spec_compute_alu);
    };
    let f_eff = if matches!(op, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test) {
        ArchFlags { af: ext.undef_flags.af, ..f_out }
    } else {
        f_out
    };
    let s1 = SpecConcreteState { flags: f_eff, rip: fallthrough, ..s };
    let obs = SpecObs { mem_read: None, mem_write: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::AluBin {
        bin_op: op,
        width: w,
        has_rex,
        dst: RegOrMem::Reg(dst),
        src_op,
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_alu_bin_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// `INC r64` (preserves `CF` and `DF`).
pub proof fn lemma_step_inc_r64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::AluUnary {
                un_op: UnaryOp::Inc,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
            }, inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        s1.flags.cf == s.flags.cf,
        s1.flags.df == s.flags.df,
        spec_reg64(s1, dst) == spec_reg64(s, dst).wrapping_add(1u64),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let va = spec_reg64(s, dst);
    let res = va.wrapping_add(1u64);
    let (res_c, f_out) = spec_compute_unary(UnaryOp::Inc, Width::W64, va, s.flags);
    assert(res_c == res && f_out.cf == s.flags.cf && f_out.df == s.flags.df) by {
        reveal(spec_compute_unary);
        assert((va & 0xffff_ffff_ffff_ffffu64) == va) by (bit_vector);
        assert((res & 0xffff_ffff_ffff_ffffu64) == res) by (bit_vector);
    };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, res),
        flags: f_out,
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W64, true, res);
    lemma_read_write_reg64_same(s.regs, dst, res);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W64, true, res);
    };
    let obs = SpecObs { mem_read: None, mem_write: None, ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::AluUnary {
        un_op: UnaryOp::Inc,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(spec_read_reg_concrete);
        reveal(spec_write_loc_concrete);
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_alu_unary_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// `MOVZX dst32, BYTE PTR [addr]` (zero-extends byte to 64-bit register, preserves flags).
pub proof fn lemma_step_movzx_m8_w32(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    addr: MemAddr,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        dst < 16u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Movzx {
                dst_width: Width::W32,
                src_width: Width::W8,
                src_has_rex: true,
                dst_reg: dst,
                src: RegOrMem::Mem(addr),
            }, inst_len)),
        spec_eval_addr_concrete(s, addr, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_readable(s, ea, 1),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        s1.mem == s.mem,
        spec_perms_eq(s, s1),
        spec_reg64(s1, dst) == (s.mem[ea] as u64),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let b = s.mem[ea];
    let zval = b as u64;
    assert(s.mem_readable[ea]) by {
        assert(((ea as nat) + 0nat) as u64 == ea);
    };
    assert(spec_mem_range_ok(s.mem_readable, ea, Width::W8));
    assert((zval & 0xffu64) == zval) by (bit_vector) requires zval == b as u64;
    assert(spec_read_mem_concrete(s, ea, Width::W8) == Some(zval)) by {
        reveal(spec_read_mem_concrete);
        let p = spec_pack_u64(b, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8);
        assert(p == (b as u64)) by (bit_vector)
            requires p == ((b as u64)
                | ((0u8 as u64) << 8u64) | ((0u8 as u64) << 16u64) | ((0u8 as u64) << 24u64)
                | ((0u8 as u64) << 32u64) | ((0u8 as u64) << 40u64) | ((0u8 as u64) << 48u64)
                | ((0u8 as u64) << 56u64));
    };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W32, true, zval),
        rip: fallthrough,
        ..s
    };
    lemma_write_reg_len(s.regs, dst, Width::W32, true, zval);
    lemma_read_write_reg64_w32_same(s.regs, dst, zval);
    assert((zval & 0xffff_ffffu64) == zval) by (bit_vector) requires zval == b as u64;
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, dst, r, Width::W32, true, zval);
    };
    let obs = SpecObs { mem_read: Some((ea, 1u8)), ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Movzx {
        dst_width: Width::W32,
        src_width: Width::W8,
        src_has_rex: true,
        dst_reg: dst,
        src: RegOrMem::Mem(addr),
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

/// `MOV BYTE PTR [addr], src8` (no REX, `src < 4`, writes 1 byte, preserves regs & flags).
pub proof fn lemma_step_mov_m8_r8_norex(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    addr: MemAddr,
    src: u8,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128,
        src < 4u8,
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Mov {
                width: Width::W8,
                has_rex: false,
                dst: RegOrMem::Mem(addr),
                src_op: Operand::Reg(src),
            }, inst_len)),
        spec_eval_addr_concrete(s, addr, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_writable(s, ea, 1),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s1),
        s1.regs == s.regs,
        s1.ymm == s.ymm,
        s1.flags == s.flags,
        s1.if_flag == s.if_flag,
        s1.rip == s.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s, s1),
        s1.mem == s.mem.insert(ea, (spec_reg64(s, src) & 0xffu64) as u8),
        s1.mem[ea] == (spec_reg64(s, src) & 0xffu64) as u8,
        forall|a: u64| a != ea ==> s1.mem[a] == s.mem[a],
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let val_r = spec_read_reg_concrete(s.regs, src, Width::W8, false);
    let b = (val_r & 0xffu64) as u8;
    let r64 = spec_reg64(s, src);
    assert(val_r == (s.regs[(src as int) * 8] as u64)) by {
        let base = (src as int) * 8;
        let b0 = s.regs[base];
        assert(val_r == spec_pack_u64(b0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8)) by {
            reveal(spec_read_reg_concrete);
        };
        assert(spec_pack_u64(b0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == (b0 as u64)) by (bit_vector);
    };
    assert(b == (r64 & 0xffu64) as u8) by {
        let base = (src as int) * 8;
        let b0 = s.regs[base];
        let b1 = s.regs[base + 1]; let b2 = s.regs[base + 2]; let b3 = s.regs[base + 3];
        let b4 = s.regs[base + 4]; let b5 = s.regs[base + 5]; let b6 = s.regs[base + 6]; let b7 = s.regs[base + 7];
        assert(r64 == spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)) by {
            reveal(spec_read_reg_concrete);
        };
        assert((spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) & 0xffu64) == (b0 as u64)
            && ((b0 as u64) & 0xffu64) == (b0 as u64)) by (bit_vector);
    };
    assert(s.mem_writable[ea]) by {
        assert(((ea as nat) + 0nat) as u64 == ea);
    };
    assert(spec_mem_range_ok(s.mem_writable, ea, Width::W8));
    let m1 = s.mem.insert(ea, b);
    assert(spec_write_mem_concrete(s, ea, Width::W8, val_r) == Some(m1)) by {
        reveal(spec_write_mem_concrete);
        assert(spec_extract_byte(val_r, 0) == b) by (bit_vector) requires b == (val_r & 0xffu64) as u8;
    };
    let s1 = SpecConcreteState { mem: m1, rip: fallthrough, ..s };
    let obs = SpecObs { mem_write: Some((ea, 1u8)), ..spec_obs_base(s.rip, fallthrough) };
    let inst = X86Inst::Mov {
        width: Width::W8,
        has_rex: false,
        dst: RegOrMem::Mem(addr),
        src_op: Operand::Reg(src),
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s)
        == Some((s1, spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs)))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s1,
        spec_attach_sink_obs_concrete(s.mem_sink, s1.mem, obs),
    );
    s1
}

} // verus!
