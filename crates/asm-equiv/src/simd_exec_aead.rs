//! Reusable Verus-verified VEX/SIMD decoding, execution, ABI, and math-bridge
//! lemmas for the 4 Tier-3 SIMD AEAD kernels in `crates/tls/src/simd_aead.rs`:
//! - `uws_aes128_expand_key_aesni`
//! - `uws_aes128_ctr_xor_aesni`
//! - `uws_ghash_update_padded_pclmul`
//! - `uws_chacha20_xor_avx2`
//!
//! All lemmas execute directly over `uws_x86_ct::isa::decoder::spec_decode_x86_64`,
//! `uws_x86_ct::isa::semantics::eval_inst_ext_spec`, and
//! `uws_x86_ct::isa::simd::eval_simd_inst_spec` via `crate::exec_proof::spec_step_bytes`.
//!
//! Zero `unsafe`, zero `assume`, zero `admit`, zero `external_body`.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::spec_modrm_byte;
use crate::exec_proof::{
    lemma_step_bytes_simd, spec_mem_bytes, spec_mem_eq_outside, spec_mem_range_readable,
    spec_mem_range_writable, spec_perms_eq, spec_reg64, spec_step_bytes,
};
use uws_x86_ct::isa::decoder::{
    spec_decode_after_prefixes, spec_decode_modrm, spec_decode_vex_inst, spec_decode_vex_payload,
    spec_decode_x86_64, spec_scan_prefixes, spec_sext_u32_to_i64, spec_sext_u32_to_u64,
    spec_sext_u8_to_i64, spec_sext_u8_to_u64, spec_vex_bin_op_map1_66, spec_vex_shift_op,
};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::semantics::*;
use uws_x86_ct::isa::simd::*;

// ============================================================================
// Basic YMM / XMM Register Bank Views and Read/Write Lemmas
// ============================================================================

/// Low 16-byte (`XMM[r]`) view of architectural vector register `r` (`0 <= r < 16`).
pub open spec fn spec_xmm(s: SpecConcreteState, r: u8) -> Seq<u8> {
    let base = (r as int) * 32;
    Seq::new(16, |i: int| s.ymm[base + i])
}

/// Full 32-byte (`YMM[r]`) view of architectural vector register `r` (`0 <= r < 16`).
pub open spec fn spec_ymm(s: SpecConcreteState, r: u8) -> Seq<u8> {
    spec_read_ymm_concrete(s.ymm, r)
}

/// Extract a 16-byte sequence from `s.mem` starting at `addr`.
pub open spec fn spec_mem_16(mem: Map<u64, u8>, addr: u64) -> Seq<u8> {
    spec_mem_bytes(mem, addr, 16)
}

/// Extract a 32-byte sequence from `s.mem` starting at `addr`.
pub open spec fn spec_mem_32(mem: Map<u64, u8>, addr: u64) -> Seq<u8> {
    spec_mem_bytes(mem, addr, 32)
}

pub open spec fn spec_zero_16() -> Seq<u8> {
    Seq::new(16, |_i: int| 0u8)
}

pub open spec fn spec_zero_32() -> Seq<u8> {
    Seq::new(32, |_i: int| 0u8)
}

pub open spec fn spec_pad_zero_32(v16: Seq<u8>) -> Seq<u8> {
    Seq::new(32, |i: int| if i < 16 { v16[i] } else { 0u8 })
}

pub proof fn lemma_write_ymm_len(ymm: Seq<u8>, reg: u8, val: Seq<u8>)
    ensures
        spec_write_ymm_concrete(ymm, reg, val).len() == 512,
{
}

pub proof fn lemma_read_write_ymm_same(ymm: Seq<u8>, reg: u8, val: Seq<u8>)
    requires
        ymm.len() == 512,
        reg < 16u8,
        val.len() == 32,
    ensures
        spec_read_ymm_concrete(spec_write_ymm_concrete(ymm, reg, val), reg) == val,
{
    assert(spec_read_ymm_concrete(spec_write_ymm_concrete(ymm, reg, val), reg) =~= val);
}

pub proof fn lemma_read_write_ymm_diff(ymm: Seq<u8>, dst: u8, src: u8, val: Seq<u8>)
    requires
        ymm.len() == 512,
        dst < 16u8,
        src < 16u8,
        dst != src,
        val.len() == 32,
    ensures
        spec_read_ymm_concrete(spec_write_ymm_concrete(ymm, dst, val), src)
            == spec_read_ymm_concrete(ymm, src),
{
    assert(spec_read_ymm_concrete(spec_write_ymm_concrete(ymm, dst, val), src)
        =~= spec_read_ymm_concrete(ymm, src));
}

pub proof fn lemma_read_write_xmm_same_128(ymm: Seq<u8>, reg: u8, val16: Seq<u8>)
    requires
        ymm.len() == 512,
        reg < 16u8,
        val16.len() == 16,
    ensures
        ({
            let y2 = spec_write_ymm_concrete(ymm, reg, spec_pad_zero_32(val16));
            let s_dummy = spec_read_ymm_concrete(y2, reg);
            (forall|i: int| 0 <= i < 16 ==> s_dummy[i] == val16[i])
                && (forall|i: int| 16 <= i < 32 ==> s_dummy[i] == 0u8)
        }),
{
    let y2 = spec_write_ymm_concrete(ymm, reg, spec_pad_zero_32(val16));
    let s_dummy = spec_read_ymm_concrete(y2, reg);
    assert(forall|i: int| 0 <= i < 16 ==> s_dummy[i] == val16[i]);
    assert(forall|i: int| 16 <= i < 32 ==> s_dummy[i] == 0u8);
}

pub proof fn lemma_xmm_eq_from_ymm_eq(s0: SpecConcreteState, s1: SpecConcreteState, r: u8)
    requires
        s0.ymm.len() == 512,
        s1.ymm.len() == 512,
        r < 16u8,
        spec_read_ymm_concrete(s0.ymm, r) == spec_read_ymm_concrete(s1.ymm, r),
    ensures
        spec_xmm(s0, r) == spec_xmm(s1, r),
{
    assert(spec_xmm(s0, r) =~= spec_xmm(s1, r)) by {
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s0, r)[i] == spec_xmm(s1, r)[i] by {
            let base = (r as int) * 32;
            assert(spec_xmm(s0, r)[i] == s0.ymm[base + i]);
            assert(spec_xmm(s1, r)[i] == s1.ymm[base + i]);
            assert(spec_read_ymm_concrete(s0.ymm, r)[i] == s0.ymm[base + i]);
            assert(spec_read_ymm_concrete(s1.ymm, r)[i] == s1.ymm[base + i]);
        };
    };
}

pub proof fn lemma_write_ymm_preserves_other_xmm(
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    dst: u8,
    val: Seq<u8>,
    r: u8,
)
    requires
        s0.ymm.len() == 512,
        dst < 16u8,
        r < 16u8,
        r != dst,
        val.len() == 32,
        s1.ymm == spec_write_ymm_concrete(s0.ymm, dst, val),
    ensures
        spec_xmm(s1, r) == spec_xmm(s0, r),
        spec_ymm(s1, r) == spec_ymm(s0, r),
{
    lemma_read_write_ymm_diff(s0.ymm, dst, r, val);
    assert(spec_xmm(s1, r) =~= spec_xmm(s0, r));
}

pub proof fn lemma_zero_upper_32_eq_pad(v: Seq<u8>)
    requires
        v.len() == 32,
    ensures
        spec_zero_upper_32(v, false) == spec_pad_zero_32(Seq::new(16, |i: int| v[i])),
        spec_zero_upper_32(v, true) == v,
{
    assert(spec_zero_upper_32(v, false) =~= spec_pad_zero_32(Seq::new(16, |i: int| v[i])));
    assert(spec_zero_upper_32(v, true) =~= v);
}

// ============================================================================
// Vector Memory Permission & Framing Helpers
// ============================================================================

/// Memory range is non-sink (`!s.mem_sink[addr]`) — required for SIMD stores.
pub open spec fn spec_mem_range_no_sink(s: SpecConcreteState, base: u64, len: nat) -> bool {
    (base as nat) + len <= (u64::MAX as nat) + 1
        && forall|k: nat| k < len ==> !(#[trigger] s.mem_sink[((base as nat) + k) as u64])
}

/// Memory range is writable and non-sink (matching `eval_simd_inst_spec`'s store check).
pub open spec fn spec_mem_range_writable_ns(s: SpecConcreteState, base: u64, len: nat) -> bool {
    spec_mem_range_writable(s, base, len) && spec_mem_range_no_sink(s, base, len)
}

pub proof fn lemma_mem_range_no_sink_subrange(
    s: SpecConcreteState,
    base: u64,
    len: nat,
    sub: u64,
    slen: nat,
)
    requires
        spec_mem_range_no_sink(s, base, len),
        (base as nat) <= (sub as nat),
        (sub as nat) + slen <= (base as nat) + len,
    ensures
        spec_mem_range_no_sink(s, sub, slen),
{
    assert forall|k: nat| k < slen implies !(#[trigger] s.mem_sink[((sub as nat) + k) as u64]) by {
        let j: nat = ((sub as nat) - (base as nat)) as nat + k;
        assert(j < len);
        assert(((base as nat) + j) as u64 == ((sub as nat) + k) as u64);
    };
}

pub proof fn lemma_mem_bytes_readable_of_range(s: SpecConcreteState, ea: u64, n: nat)
    requires
        spec_mem_range_readable(s, ea, n),
    ensures
        spec_mem_bytes_readable(s.mem_readable, ea, n),
{
    assert forall|k: int| 0 <= k < n implies #[trigger] s.mem_readable[(ea as int + k) as u64] by {
        let kn = k as nat;
        assert(kn < n);
        assert(((ea as nat) + kn) as u64 == (ea as int + k) as u64);
    };
}

pub proof fn lemma_mem_bytes_writable_no_sink_of_range(s: SpecConcreteState, ea: u64, n: nat)
    requires
        spec_mem_range_writable_ns(s, ea, n),
    ensures
        spec_mem_bytes_writable(s.mem_writable, ea, n),
        spec_mem_bytes_no_sink(s.mem_sink, ea, n),
{
    assert forall|k: int| 0 <= k < n implies #[trigger] s.mem_writable[(ea as int + k) as u64] by {
        let kn = k as nat;
        assert(kn < n);
        assert(((ea as nat) + kn) as u64 == (ea as int + k) as u64);
    };
    assert forall|k: int| 0 <= k < n implies !(#[trigger] s.mem_sink[(ea as int + k) as u64]) by {
        let kn = k as nat;
        assert(kn < n);
        assert(((ea as nat) + kn) as u64 == (ea as int + k) as u64);
    };
}

pub proof fn lemma_mem_eq_outside_write_vec(
    mem: Map<u64, u8>,
    mem2: Map<u64, u8>,
    ea: u64,
    n: nat,
    val: Seq<u8>,
    base: u64,
    len: nat,
)
    requires
        (ea as int) + (n as int) <= u64::MAX as int + 1,
        (base as int) <= (ea as int),
        (ea as int) + (n as int) <= (base as int) + (len as int),
        (base as int) + (len as int) <= u64::MAX as int + 1,
        forall|a: u64| mem2[a] == (
            if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                val[(a as int) - (ea as int)]
            } else {
                mem[a]
            }
        ),
    ensures
        spec_mem_eq_outside(mem, mem2, base, len),
{
    assert forall|a: u64|
        (a as int) < (base as int) || (a as int) >= (base as int) + (len as int)
        implies mem2[a] == mem[a]
    by {
    };
}

pub proof fn lemma_read_vec_mem_concrete_of_range(s: SpecConcreteState, ea: u64, n: nat)
    requires
        n == 16 || n == 32,
        spec_mem_range_readable(s, ea, n),
    ensures
        spec_read_vec_mem_concrete(s, ea, n)
            == Some(Seq::new(32, |i: int| if i < (n as int) { s.mem[(ea as int + i) as u64] } else { 0u8 })),
{
    lemma_mem_bytes_readable_of_range(s, ea, n);
}

pub proof fn lemma_read_vec_after_write_same_16(
    mem: Map<u64, u8>,
    mem2: Map<u64, u8>,
    ea: u64,
    val: Seq<u8>,
)
    requires
        (ea as int) + 16 <= u64::MAX as int + 1,
        val.len() >= 16,
        forall|a: u64| mem2[a] == (
            if (ea as int) <= (a as int) && (a as int) < (ea as int) + 16 {
                val[(a as int) - (ea as int)]
            } else {
                mem[a]
            }
        ),
    ensures
        spec_mem_bytes(mem2, ea, 16) == Seq::new(16, |i: int| val[i]),
{
    assert(spec_mem_bytes(mem2, ea, 16) =~= Seq::new(16, |i: int| val[i]));
}

pub proof fn lemma_read_vec_after_write_same_32(
    mem: Map<u64, u8>,
    mem2: Map<u64, u8>,
    ea: u64,
    val: Seq<u8>,
)
    requires
        (ea as int) + 32 <= u64::MAX as int + 1,
        val.len() >= 32,
        forall|a: u64| mem2[a] == (
            if (ea as int) <= (a as int) && (a as int) < (ea as int) + 32 {
                val[(a as int) - (ea as int)]
            } else {
                mem[a]
            }
        ),
    ensures
        spec_mem_bytes(mem2, ea, 32) == Seq::new(32, |i: int| val[i]),
{
    assert(spec_mem_bytes(mem2, ea, 32) =~= Seq::new(32, |i: int| val[i]));
}

pub proof fn lemma_mem_bytes_eq_of_outside(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    wbase: u64,
    wlen: nat,
    rbase: u64,
    rlen: nat,
)
    requires
        spec_mem_eq_outside(m0, m1, wbase, wlen),
        (rbase as int) + (rlen as int) <= (wbase as int)
            || (wbase as int) + (wlen as int) <= (rbase as int),
        (rbase as int) + (rlen as int) <= u64::MAX as int + 1,
    ensures
        spec_mem_bytes(m1, rbase, rlen) == spec_mem_bytes(m0, rbase, rlen),
{
    assert(spec_mem_bytes(m1, rbase, rlen) =~= spec_mem_bytes(m0, rbase, rlen));
}

// ============================================================================
// Effective Address Helpers
// ============================================================================

pub proof fn lemma_eval_addr_base_disp(
    s: SpecConcreteState,
    base: u8,
    disp: i64,
    ft: u64,
)
    requires
        s.regs.len() == 128,
        base < 16u8,
    ensures
        spec_eval_addr_concrete(
            s,
            MemAddr { base: Some(base), index: None, disp, rip_rel: false },
            ft,
        ) == Some(spec_reg64(s, base).wrapping_add(disp as u64)),
{
}

pub proof fn lemma_eval_addr_base_idx_disp(
    s: SpecConcreteState,
    base: u8,
    idx: u8,
    disp: i64,
    ft: u64,
)
    requires
        s.regs.len() == 128,
        base < 16u8,
        idx < 16u8,
    ensures
        spec_eval_addr_concrete(
            s,
            MemAddr { base: Some(base), index: Some((idx, 1u8)), disp, rip_rel: false },
            ft,
        ) == Some(spec_reg64(s, base).wrapping_add(spec_reg64(s, idx)).wrapping_add(disp as u64)),
{
    let bv = spec_reg64(s, base);
    let iv = spec_reg64(s, idx);
    assert(iv.wrapping_mul(1u64) == iv) by {
        assert(mul(iv, 1u64) == iv) by (bit_vector);
    };
}

// ============================================================================
// ModRM Decoding Helpers (General, disp8/disp32, SIB base+index*1)
// ============================================================================

pub proof fn lemma_modrm_reg_reg(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    rm_reg: u8,
)
    requires
        0 <= pos && pos + 1 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        rm_reg < 16u8,
        rex_r == (reg_f >= 8u8),
        rex_b == (rm_reg >= 8u8),
        code[pos] == spec_modrm_byte(3u8, reg_f, rm_reg),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((reg_f, (reg_f & 7u8), RegOrMem::Reg(rm_reg), (pos + 1) as usize)),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == 3u8 && ef == (reg_f & 7u8) && rf == reg_f && rr == rm_reg) by (bit_vector)
        requires
            reg_f < 16u8,
            rm_reg < 16u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (rm_reg >= 8u8),
            modrm == ((3u8 * 64u8 + (reg_f % 8u8) * 8u8 + (rm_reg % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 }));
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8
        && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((reg_f, (reg_f & 7u8), RegOrMem::Reg(rm_reg), (pos + 1) as usize))) by {
        reveal(spec_decode_modrm);
    };
}

pub proof fn lemma_modrm_base_disp0(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
)
    requires
        0 <= pos && pos + 1 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8 && base != 5u8 && base != 13u8,
        rex_r == (reg_f >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(0u8, reg_f, base),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp: 0i64, rip_rel: false }),
                (pos + 1) as usize,
            )),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == 0u8 && ef == (reg_f & 7u8) && rl == (base & 7u8) && rl != 4u8 && rl != 5u8 && rf == reg_f && rr == base)
        by (bit_vector)
        requires
            reg_f < 16u8,
            base < 16u8,
            base != 4u8 && base != 12u8 && base != 5u8 && base != 13u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (base >= 8u8),
            modrm == (((reg_f % 8u8) * 8u8 + (base % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 }));
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8
        && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp: 0i64, rip_rel: false }),
            (pos + 1) as usize,
        ))) by {
        reveal(spec_decode_modrm);
    };
}

pub proof fn lemma_modrm_base_disp8(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    disp: i8,
)
    requires
        0 <= pos && pos + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        rex_r == (reg_f >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(1u8, reg_f, base),
        code[pos + 1] == (disp as u8),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false }),
                (pos + 2) as usize,
            )),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == 1u8 && ef == (reg_f & 7u8) && rl == (base & 7u8) && rl != 4u8 && rf == reg_f && rr == base)
        by (bit_vector)
        requires
            reg_f < 16u8,
            base < 16u8,
            base != 4u8 && base != 12u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (base >= 8u8),
            modrm == ((64u8 + (reg_f % 8u8) * 8u8 + (base % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 }));
    assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector);
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8
        && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false }),
            (pos + 2) as usize,
        ))) by {
        reveal(spec_decode_modrm);
    };
}

pub proof fn lemma_modrm_base_disp32(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    d32: u32,
)
    requires
        0 <= pos && pos + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        rex_r == (reg_f >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(2u8, reg_f, base),
        code[pos + 1] == (d32 & 0xffu32) as u8,
        code[pos + 2] == ((d32 >> 8u32) & 0xffu32) as u8,
        code[pos + 3] == ((d32 >> 16u32) & 0xffu32) as u8,
        code[pos + 4] == ((d32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: None,
                    disp: spec_sext_u32_to_i64(d32),
                    rip_rel: false,
                }),
                (pos + 5) as usize,
            )),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == 2u8 && ef == (reg_f & 7u8) && rl == (base & 7u8) && rl != 4u8 && rf == reg_f && rr == base)
        by (bit_vector)
        requires
            reg_f < 16u8,
            base < 16u8,
            base != 4u8 && base != 12u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (base >= 8u8),
            modrm == ((128u8 + (reg_f % 8u8) * 8u8 + (base % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 }));
    let b0 = code[pos + 1];
    let b1 = code[pos + 2];
    let b2 = code[pos + 3];
    let b3 = code[pos + 4];
    assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == d32)
        by (bit_vector)
        requires
            b0 == (d32 & 0xffu32) as u8,
            b1 == ((d32 >> 8u32) & 0xffu32) as u8,
            b2 == ((d32 >> 16u32) & 0xffu32) as u8,
            b3 == ((d32 >> 24u32) & 0xffu32) as u8;
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8
        && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(MemAddr {
                base: Some(base),
                index: None,
                disp: spec_sext_u32_to_i64(d32),
                rip_rel: false,
            }),
            (pos + 5) as usize,
        ))) by {
        reveal(spec_decode_modrm);
    };
}

pub proof fn lemma_modrm_sib_rsp_disp(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    disp_kind: u8, // 0 = none, 1 = disp8, 2 = disp32
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= pos,
        pos + (if disp_kind == 0u8 { 2int } else if disp_kind == 1u8 { 3int } else { 6int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        rex_r == (reg_f >= 8u8),
        !rex_x,
        !rex_b,
        code[pos] == spec_modrm_byte(disp_kind, reg_f, 4u8),
        code[pos + 1] == 0x24u8,
        disp_kind != 1u8 || d32 < 256u32,
        disp_kind != 1u8 || code[pos + 2] == d32 as u8,
        disp_kind != 2u8 || (
            code[pos + 2] == (d32 & 0xffu32) as u8
            && code[pos + 3] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[pos + 4] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[pos + 5] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                }),
                (pos + (if disp_kind == 0u8 { 2int } else if disp_kind == 1u8 { 3int } else { 6int })) as usize,
            )),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    assert(mb == disp_kind && ef == (reg_f & 7u8) && rl == 4u8 && rf == reg_f) by (bit_vector)
        requires
            disp_kind <= 2u8,
            reg_f < 16u8,
            rex_r == (reg_f >= 8u8),
            modrm == ((disp_kind * 64u8 + (reg_f % 8u8) * 8u8 + 4u8) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 }));
    if disp_kind == 2u8 {
        let b0 = code[pos + 2];
        let b1 = code[pos + 3];
        let b2 = code[pos + 4];
        let b3 = code[pos + 5];
        assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == d32)
            by (bit_vector)
            requires
                b0 == (d32 & 0xffu32) as u8,
                b1 == ((d32 >> 8u32) & 0xffu32) as u8,
                b2 == ((d32 >> 16u32) & 0xffu32) as u8,
                b3 == ((d32 >> 24u32) & 0xffu32) as u8;
    }
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8
        && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8
        && (4u8 | 0u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(MemAddr {
                base: Some(4u8),
                index: None,
                disp: if disp_kind == 0u8 {
                    0i64
                } else if disp_kind == 1u8 {
                    spec_sext_u8_to_i64(d32 as u8)
                } else {
                    spec_sext_u32_to_i64(d32)
                },
                rip_rel: false,
            }),
            (pos + (if disp_kind == 0u8 { 2int } else if disp_kind == 1u8 { 3int } else { 6int })) as usize,
        ))) by {
        reveal(spec_decode_modrm);
        if disp_kind == 0u8 {
        } else if disp_kind == 1u8 {
        } else {
            let b0 = code[pos + 2];
            let b1 = code[pos + 3];
            let b2 = code[pos + 4];
            let b3 = code[pos + 5];
            assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == d32);
        }
    };
}

// ============================================================================
// VEX 2-Byte (0xC5) & 3-Byte (0xC4) Decode Helpers
// ============================================================================

/// Helper: unwrap `spec_decode_x86_64` directly into `spec_decode_vex_payload` for 2-byte VEX (`0xC5`).
pub proof fn lemma_decode_vex2_payload(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    vex_r: bool,
    vvvv: u8,
    is_256: bool,
    pp: u8,
)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xc5u8,
        code[off + 1] == b1,
        vex_r == ((b1 & 0x80u8) == 0u8),
        vvvv == (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8),
        is_256 == ((b1 & 0x04u8) != 0u8),
        pp == (b1 & 0x03u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == spec_decode_vex_payload(code, off, (off + 2) as usize, code.len() as int, 1u8, pp, false, vex_r, false, false, vvvv, is_256),
{
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false)
        == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0xc5u8));
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false)
        == spec_decode_vex_inst(code, off, 0xc5u8, (off + 1) as usize, code.len() as int)) by {
        reveal(spec_decode_after_prefixes);
    };
    assert(spec_decode_vex_inst(code, off, 0xc5u8, (off + 1) as usize, code.len() as int)
        == spec_decode_vex_payload(code, off, (off + 2) as usize, code.len() as int, 1u8, pp, false, vex_r, false, false, vvvv, is_256)) by {
        reveal(spec_decode_vex_inst);
    };
}

/// Helper: unwrap `spec_decode_x86_64` directly into `spec_decode_vex_payload` for 3-byte VEX (`0xC4`).
pub proof fn lemma_decode_vex3_payload(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    map: u8,
    vex_r: bool,
    vex_x: bool,
    vex_b: bool,
    vex_w: bool,
    vvvv: u8,
    is_256: bool,
    pp: u8,
)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        map == (b1 & 0x1fu8),
        1u8 <= map && map <= 3u8,
        vex_r == ((b1 & 0x80u8) == 0u8),
        vex_x == ((b1 & 0x40u8) == 0u8),
        vex_b == ((b1 & 0x20u8) == 0u8),
        vex_w == ((b2 & 0x80u8) != 0u8),
        vvvv == (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8),
        is_256 == ((b2 & 0x04u8) != 0u8),
        pp == (b2 & 0x03u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == spec_decode_vex_payload(code, off, (off + 3) as usize, code.len() as int, map, pp, vex_w, vex_r, vex_x, vex_b, vvvv, is_256),
{
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false)
        == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0xc4u8));
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false)
        == spec_decode_vex_inst(code, off, 0xc4u8, (off + 1) as usize, code.len() as int)) by {
        reveal(spec_decode_after_prefixes);
    };
    assert(spec_decode_vex_inst(code, off, 0xc4u8, (off + 1) as usize, code.len() as int)
        == spec_decode_vex_payload(code, off, (off + 3) as usize, code.len() as int, map, pp, vex_w, vex_r, vex_x, vex_b, vvvv, is_256)) by {
        reveal(spec_decode_vex_inst);
    };
}

// ============================================================================
// High-Level SIMD Decode Lemmas (exact opcode match)
// ============================================================================

pub proof fn lemma_decode_vzeroupper(code: Seq<u8>, off: int, rip: u64)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xc5u8,
        code[off + 1] == 0xf8u8,
        code[off + 2] == 0x77u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((X86Inst::Simd(SimdInst::Vzeroupper), 3usize)),
{
    assert(((0xf8u8 & 0x80u8) == 0u8) == false
        && (((0xf8u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((0xf8u8 & 0x04u8) != 0u8) == false
        && (0xf8u8 & 0x03u8) == 0u8) by (bit_vector);
    lemma_decode_vex2_payload(code, off, rip, 0xf8u8, false, 0u8, false, 0u8);
}

pub proof fn lemma_decode_vpxor_rr_2byte(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    dst: u8,
    src1: u8,
    src2: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src1 < 16u8,
        src2 < 8u8,
        code[off] == 0xc5u8,
        code[off + 1] == (0x81u8 | (((src1 ^ 0x0fu8) << 3u8)) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == 0xefu8,
        code[off + 3] == spec_modrm_byte(3u8, dst, src2),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: SimdAluOp::Vpxor,
                is_256,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
            }),
            4usize,
        )),
{
    let b1 = code[off + 1];
    assert(((b1 & 0x80u8) == 0u8) == false
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 1u8) by (bit_vector)
        requires
            src1 < 16u8,
            b1 == (0x81u8 | ((src1 ^ 0x0fu8) << 3u8) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, false, src1, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 3, false, false, false, dst, src2);
}

pub proof fn lemma_decode_vex2_bin_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    alu_op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    src2: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        dst < 16u8,
        src1 < 16u8,
        src2 < 8u8,
        code[off] == 0xc5u8,
        code[off + 1] == ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 })
            | ((src1 ^ 0x0fu8) << 3u8)
            | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == op_byte,
        code[off + 3] == spec_modrm_byte(3u8, dst, src2),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
            }),
            4usize,
        )),
{
    let b1 = code[off + 1];
    let vex_r = dst >= 8u8;
    assert(((b1 & 0x80u8) == 0u8) == vex_r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 1u8) by (bit_vector)
        requires
            dst < 16u8,
            src1 < 16u8,
            vex_r == (dst >= 8u8),
            b1 == ((if vex_r { 0x01u8 } else { 0x81u8 })
                | ((src1 ^ 0x0fu8) << 3u8)
                | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, vex_r, src1, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 3, vex_r, false, false, dst, src2);
}

pub proof fn lemma_decode_vex2_shift_imm(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    ext_f: u8,
    sh_op: SimdShiftImmOp,
    is_256: bool,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        op_byte == 0x71u8 || op_byte == 0x72u8 || op_byte == 0x73u8,
        ext_f < 8u8,
        spec_vex_shift_op(op_byte, ext_f) == Some(sh_op),
        dst < 16u8,
        src < 8u8,
        code[off] == 0xc5u8,
        code[off + 1] == (0x81u8 | ((dst ^ 0x0fu8) << 3u8) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == op_byte,
        code[off + 3] == spec_modrm_byte(3u8, ext_f, src),
        code[off + 4] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShiftImm {
                op: sh_op,
                is_256,
                dst,
                src,
                imm,
            }),
            5usize,
        )),
{
    let b1 = code[off + 1];
    assert(((b1 & 0x80u8) == 0u8) == false
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == dst
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 1u8) by (bit_vector)
        requires
            dst < 16u8,
            b1 == (0x81u8 | ((dst ^ 0x0fu8) << 3u8) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, false, dst, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 3, false, false, false, ext_f, src);
    assert((ext_f & 7u8) == ext_f) by (bit_vector)
        requires ext_f < 8u8;
    assert(spec_vex_bin_op_map1_66(op_byte).is_none());
    assert(spec_vex_shift_op(op_byte, ext_f) == Some(sh_op));
    assert(spec_decode_vex_payload(code, off, (off + 2) as usize, code.len() as int, 1u8, 1u8, false, false, false, false, dst, is_256)
        == Some((X86Inst::Simd(SimdInst::SimdShiftImm { op: sh_op, is_256, dst, src, imm }), 5usize)));
}

pub proof fn lemma_decode_vex2_vpshufd_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 8u8,
        code[off] == 0xc5u8,
        code[off + 1] == ((if dst >= 8u8 { 0x79u8 } else { 0xf9u8 }) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == 0x70u8,
        code[off + 3] == spec_modrm_byte(3u8, dst, src),
        code[off + 4] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShuffleImm {
                op: SimdShuffleImmOp::Vpshufd,
                is_256,
                dst,
                src_is_mem: false,
                src_reg: src,
                src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                imm,
            }),
            5usize,
        )),
{
    let b1 = code[off + 1];
    let vex_r = dst >= 8u8;
    assert(((b1 & 0x80u8) == 0u8) == vex_r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 1u8) by (bit_vector)
        requires
            dst < 16u8,
            vex_r == (dst >= 8u8),
            b1 == ((if vex_r { 0x79u8 } else { 0xf9u8 }) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, vex_r, 0u8, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 3, vex_r, false, false, dst, src);
}

pub proof fn lemma_decode_vex3_vaeskeygenassist_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src < 8u8,
        code[off] == 0xc4u8,
        code[off + 1] == 0xe3u8,
        code[off + 2] == 0x79u8,
        code[off + 3] == 0xdfu8,
        code[off + 4] == spec_modrm_byte(3u8, dst, src),
        code[off + 5] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShuffleImm {
                op: SimdShuffleImmOp::Vaeskeygenassist,
                is_256: false,
                dst,
                src_is_mem: false,
                src_reg: src,
                src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                imm,
            }),
            6usize,
        )),
{
    assert(((0xe3u8 & 0x1fu8) == 3u8)
        && ((0xe3u8 & 0x80u8) == 0u8) == false
        && ((0xe3u8 & 0x40u8) == 0u8) == false
        && ((0xe3u8 & 0x20u8) == 0u8) == false
        && ((0x79u8 & 0x80u8) != 0u8) == false
        && (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((0x79u8 & 0x04u8) != 0u8) == false
        && (0x79u8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex3_payload(code, off, rip, 0xe3u8, 0x79u8, 3u8, false, false, false, false, 0u8, false, 1u8);
    lemma_modrm_reg_reg(code, off + 4, false, false, false, dst, src);
}

pub proof fn lemma_decode_vex2_vmovdqu_load_base(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    dst: u8,
    base: u8,
    disp_kind: u8, // 0 = none, 1 = disp8, 2 = disp32
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 4 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        base < 8u8,
        base != 4u8,
        disp_kind != 0u8 || base != 5u8,
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc5u8,
        code[off + 1] == ((if dst >= 8u8 { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == 0x6fu8,
        code[off + 3] == spec_modrm_byte(disp_kind, dst, base),
        disp_kind != 1u8 || code[off + 4] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 4] == (d32 & 0xffu32) as u8
            && code[off + 5] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovdquLoad {
                is_256,
                dst,
                src: MemAddr {
                    base: Some(base),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
            }),
            (4 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let b1 = code[off + 1];
    let vex_r = dst >= 8u8;
    assert(((b1 & 0x80u8) == 0u8) == vex_r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 2u8) by (bit_vector)
        requires
            dst < 16u8,
            vex_r == (dst >= 8u8),
            b1 == ((if vex_r { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, vex_r, 0u8, is_256, 2u8);
    if disp_kind == 0u8 {
        lemma_modrm_base_disp0(code, off + 3, vex_r, false, false, dst, base);
    } else if disp_kind == 1u8 {
        lemma_sext_u8_i64_eq(d32 as u8);
        lemma_modrm_base_disp8(code, off + 3, vex_r, false, false, dst, base, (d32 as u8) as i8);
    } else {
        lemma_modrm_base_disp32(code, off + 3, vex_r, false, false, dst, base, d32);
    }
}

pub proof fn lemma_decode_vex2_vmovdqu_store_base(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    base: u8,
    src: u8,
    disp_kind: u8, // 0 = none, 1 = disp8, 2 = disp32
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 4 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        src < 16u8,
        base < 8u8,
        base != 4u8,
        disp_kind != 0u8 || base != 5u8,
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc5u8,
        code[off + 1] == ((if src >= 8u8 { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == 0x7fu8,
        code[off + 3] == spec_modrm_byte(disp_kind, src, base),
        disp_kind != 1u8 || code[off + 4] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 4] == (d32 & 0xffu32) as u8
            && code[off + 5] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovdquStore {
                is_256,
                dst: MemAddr {
                    base: Some(base),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
                src,
            }),
            (4 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let b1 = code[off + 1];
    let vex_r = src >= 8u8;
    assert(((b1 & 0x80u8) == 0u8) == vex_r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 2u8) by (bit_vector)
        requires
            src < 16u8,
            vex_r == (src >= 8u8),
            b1 == ((if vex_r { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, vex_r, 0u8, is_256, 2u8);
    if disp_kind == 0u8 {
        lemma_modrm_base_disp0(code, off + 3, vex_r, false, false, src, base);
    } else if disp_kind == 1u8 {
        lemma_sext_u8_i64_eq(d32 as u8);
        lemma_modrm_base_disp8(code, off + 3, vex_r, false, false, src, base, (d32 as u8) as i8);
    } else {
        lemma_modrm_base_disp32(code, off + 3, vex_r, false, false, src, base, d32);
    }
}

pub proof fn lemma_decode_vex2_vmovdqu_load_rsp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    dst: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc5u8,
        code[off + 1] == ((if dst >= 8u8 { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == 0x6fu8,
        code[off + 3] == spec_modrm_byte(disp_kind, dst, 4u8),
        code[off + 4] == 0x24u8,
        disp_kind != 1u8 || code[off + 5] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 5] == (d32 & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovdquLoad {
                is_256,
                dst,
                src: MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
            }),
            (5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let b1 = code[off + 1];
    let vex_r = dst >= 8u8;
    assert(((b1 & 0x80u8) == 0u8) == vex_r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 2u8) by (bit_vector)
        requires
            dst < 16u8,
            vex_r == (dst >= 8u8),
            b1 == ((if vex_r { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, vex_r, 0u8, is_256, 2u8);
    lemma_modrm_sib_rsp_disp(code, off + 3, vex_r, false, false, dst, disp_kind, d32);
}

pub proof fn lemma_decode_vex2_vmovdqu_store_rsp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    src: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        src < 16u8,
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc5u8,
        code[off + 1] == ((if src >= 8u8 { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == 0x7fu8,
        code[off + 3] == spec_modrm_byte(disp_kind, src, 4u8),
        code[off + 4] == 0x24u8,
        disp_kind != 1u8 || code[off + 5] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 5] == (d32 & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovdquStore {
                is_256,
                dst: MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
                src,
            }),
            (5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let b1 = code[off + 1];
    let vex_r = src >= 8u8;
    assert(((b1 & 0x80u8) == 0u8) == vex_r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 2u8) by (bit_vector)
        requires
            src < 16u8,
            vex_r == (src >= 8u8),
            b1 == ((if vex_r { 0x7au8 } else { 0xfau8 }) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, vex_r, 0u8, is_256, 2u8);
    lemma_modrm_sib_rsp_disp(code, off + 3, vex_r, false, false, src, disp_kind, d32);
}

// ============================================================================
// Step Lemmas over `spec_step_bytes` for SIMD Instructions
// ============================================================================

pub proof fn lemma_step_vzeroupper(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((X86Inst::Simd(SimdInst::Vzeroupper), 3usize)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_vzeroupper_concrete(s0.ymm),
        s1.rip == s0.rip.wrapping_add(3u64),
        spec_perms_eq(s0, s1),
        forall|r: u8| 0 <= r < 16u8 ==> spec_xmm(s1, r) == spec_xmm(s0, r),
        crate::exec_proof::ymm_upper_zeroed(s1),
{
    let s1 = SpecConcreteState { ymm: spec_vzeroupper_concrete(s0.ymm), rip: s0.rip.wrapping_add(3u64), ..s0 };
    let obs = spec_obs_base(s0.rip, s0.rip.wrapping_add(3u64));
    assert(eval_simd_inst_spec(SimdInst::Vzeroupper, 3u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, SimdInst::Vzeroupper, 3usize, s1, obs);
    assert forall|r: u8| 0 <= r < 16u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        assert(spec_xmm(s1, r) =~= spec_xmm(s0, r));
    };
    s1
}

pub proof fn lemma_step_simd_bin_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    src2: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src1 < 16u8,
        src2 < 16u8,
        !matches!(op, SimdAluOp::Vpermd) || is_256,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::SimdBin {
                    op,
                    is_256,
                    dst,
                    src1,
                    src2_is_mem: false,
                    src2_reg: src2,
                    src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_zero_upper_32(
                spec_eval_simd_bin(op, spec_read_ymm_concrete(s0.ymm, src1), spec_read_ymm_concrete(s0.ymm, src2)),
                is_256,
            ),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::SimdBin {
        op,
        is_256,
        dst,
        src1,
        src2_is_mem: false,
        src2_reg: src2,
        src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
    };
    let out = spec_zero_upper_32(
        spec_eval_simd_bin(op, spec_read_ymm_concrete(s0.ymm, src1), spec_read_ymm_concrete(s0.ymm, src2)),
        is_256,
    );
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: s0.rip.wrapping_add(inst_len as u64), ..s0 };
    let obs = spec_obs_base(s0.rip, s0.rip.wrapping_add(inst_len as u64));
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

pub proof fn lemma_step_simd_shift_imm(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    op: SimdShiftImmOp,
    is_256: bool,
    dst: u8,
    src: u8,
    imm: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src < 16u8,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((X86Inst::Simd(SimdInst::SimdShiftImm { op, is_256, dst, src, imm }), inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_zero_upper_32(spec_eval_simd_shift_imm(op, spec_read_ymm_concrete(s0.ymm, src), imm), is_256),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::SimdShiftImm { op, is_256, dst, src, imm };
    let out = spec_zero_upper_32(spec_eval_simd_shift_imm(op, spec_read_ymm_concrete(s0.ymm, src), imm), is_256);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: s0.rip.wrapping_add(inst_len as u64), ..s0 };
    let obs = spec_obs_base(s0.rip, s0.rip.wrapping_add(inst_len as u64));
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

pub proof fn lemma_step_simd_shuffle_imm_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    op: SimdShuffleImmOp,
    is_256: bool,
    dst: u8,
    src: u8,
    imm: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src < 16u8,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::SimdShuffleImm {
                    op,
                    is_256,
                    dst,
                    src_is_mem: false,
                    src_reg: src,
                    src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                    imm,
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, spec_read_ymm_concrete(s0.ymm, src), imm), is_256),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::SimdShuffleImm {
        op,
        is_256,
        dst,
        src_is_mem: false,
        src_reg: src,
        src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
        imm,
    };
    let out = spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, spec_read_ymm_concrete(s0.ymm, src), imm), is_256);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: s0.rip.wrapping_add(inst_len as u64), ..s0 };
    let obs = spec_obs_base(s0.rip, s0.rip.wrapping_add(inst_len as u64));
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

pub proof fn lemma_step_vmovdqu_load(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    is_256: bool,
    dst: u8,
    base: u8,
    disp: i64,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        base < 16u8,
        ea == spec_reg64(s0, base).wrapping_add(disp as u64),
        spec_mem_range_readable(s0, ea, if is_256 { 32nat } else { 16nat }),
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::VmovdquLoad {
                    is_256,
                    dst,
                    src: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < (if is_256 { 32int } else { 16int }) { s0.mem[(ea as int + i) as u64] } else { 0u8 }),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let n: nat = if is_256 { 32nat } else { 16nat };
    let addr = MemAddr { base: Some(base), index: None, disp, rip_rel: false };
    let si = SimdInst::VmovdquLoad { is_256, dst, src: addr };
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let v = Seq::new(32, |i: int| if i < (n as int) { s0.mem[(ea as int + i) as u64] } else { 0u8 });
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, v), rip: ft, ..s0 };
    let obs = SpecObs { mem_read: Some((ea, n as u8)), ..spec_obs_base(s0.rip, ft) };
    lemma_mem_bytes_readable_of_range(s0, ea, n);
    lemma_eval_addr_base_disp(s0, base, disp, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

pub proof fn lemma_step_vmovdqu_store(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    is_256: bool,
    base: u8,
    disp: i64,
    src: u8,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        src < 16u8,
        base < 16u8,
        ea == spec_reg64(s0, base).wrapping_add(disp as u64),
        spec_mem_range_writable_ns(s0, ea, if is_256 { 32nat } else { 16nat }),
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::VmovdquStore {
                    is_256,
                    dst: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
                    src,
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.ymm == s0.ymm,
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
        spec_mem_eq_outside(s0.mem, s1.mem, ea, if is_256 { 32nat } else { 16nat }),
        spec_mem_bytes(s1.mem, ea, if is_256 { 32nat } else { 16nat })
            == Seq::new(if is_256 { 32nat } else { 16nat }, |i: int| spec_read_ymm_concrete(s0.ymm, src)[i]),
{
    let n: nat = if is_256 { 32nat } else { 16nat };
    let addr = MemAddr { base: Some(base), index: None, disp, rip_rel: false };
    let si = SimdInst::VmovdquStore { is_256, dst: addr, src };
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let val = spec_read_ymm_concrete(s0.ymm, src);
    lemma_mem_bytes_writable_no_sink_of_range(s0, ea, n);
    let m = spec_write_vec_mem_concrete(s0, ea, n, val).unwrap();
    let s1 = SpecConcreteState { mem: m, rip: ft, ..s0 };
    let obs = SpecObs { mem_write: Some((ea, n as u8)), ..spec_obs_base(s0.rip, ft) };
    lemma_eval_addr_base_disp(s0, base, disp, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    assert forall|a: u64| s1.mem[a] == (
        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
            val[(a as int) - (ea as int)]
        } else {
            s0.mem[a]
        }
    ) by {
        lemma_all_u64_set_contains(a);
    };
    assert(spec_mem_eq_outside(s0.mem, s1.mem, ea, n)) by {
        assert forall|a: u64|
            !((ea as nat) <= (a as nat) && (a as nat) < (ea as nat) + n)
            implies s0.mem[a] == s1.mem[a]
        by {
            lemma_all_u64_set_contains(a);
        };
    };
    assert(spec_mem_bytes(s1.mem, ea, n) =~= Seq::new(n, |i: int| val[i])) by {
        assert forall|i: int| 0 <= i < n implies spec_mem_bytes(s1.mem, ea, n)[i] == val[i] by {
            let a: u64 = (ea as int + i) as u64;
            lemma_all_u64_set_contains(a);
        };
    };
    s1
}

// ============================================================================
// AES-128 Equivalence Bridge: `uws-x86-ct` <-> `uws-tls::aead::aes128_gcm`
// ============================================================================

/// Check `spec_gf256_xtime` equality between `uws_x86_ct` and `uws_tls`.
pub proof fn lemma_aes_xtime_eq(a: u8)
    ensures
        uws_x86_ct::isa::simd::spec_gf256_xtime(a)
            == uws_tls::aead::aes128_gcm::spec_gf256_xtime(a),
{
    assert(
        (if (a & 0x80u8) != 0u8 { (a << 1u8) ^ 0x1bu8 } else { a << 1u8 })
            == (if (a & 0x80u8) != 0u8 { (a << 1u8) ^ 0x1bu8 } else { a << 1u8 })
    ) by (bit_vector);
}

proof fn lemma_gf256_mul_iter_eq(a: u8, b: u8, acc: u8, steps: nat)
    ensures
        uws_x86_ct::isa::simd::spec_gf256_mul_iter(a, b, acc, steps)
            == (acc ^ uws_tls::aead::aes128_gcm::spec_gf256_mul_steps(a, b, steps)),
    decreases steps,
{
    if steps == 0 {
        assert((acc ^ 0u8) == acc) by (bit_vector);
    } else {
        let term: u8 = if (b & 1u8) != 0u8 { a } else { 0u8 };
        let acc2 = if (b & 1u8) != 0u8 { acc ^ a } else { acc };
        assert(acc2 == (acc ^ term)) by (bit_vector)
            requires
                term == (if (b & 1u8) != 0u8 { a } else { 0u8 }),
                acc2 == (if (b & 1u8) != 0u8 { acc ^ a } else { acc });
        lemma_aes_xtime_eq(a);
        let na = uws_tls::aead::aes128_gcm::spec_gf256_xtime(a);
        let nb = b >> 1u8;
        let rem = (steps - 1) as nat;
        lemma_gf256_mul_iter_eq(na, nb, acc2, rem);
        let tail = uws_tls::aead::aes128_gcm::spec_gf256_mul_steps(na, nb, rem);
        assert(((acc ^ term) ^ tail) == (acc ^ (term ^ tail))) by (bit_vector);
    }
}

pub proof fn lemma_aes_gf256_mul_eq(a: u8, b: u8)
    ensures
        uws_x86_ct::isa::simd::spec_gf256_mul(a, b)
            == uws_tls::aead::aes128_gcm::spec_gf256_mul(a, b),
{
    lemma_gf256_mul_iter_eq(a, b, 0u8, 8);
    let r = uws_tls::aead::aes128_gcm::spec_gf256_mul(a, b);
    assert((0u8 ^ r) == r) by (bit_vector);
}

/// Both `uws_x86_ct::spec_aes_sbox` and `uws_tls::spec_aes_sbox` agree on all 256 bytes!
/// Strategy: prove `uws_x86_ct::spec_gf256_inv(x) == uws_tls::spec_gf256_inv(x)` directly
/// using the exact same `compute_only` binary range check (instant!).
pub open spec fn spec_sbox_eq_at(x: u8) -> bool {
    uws_x86_ct::isa::simd::spec_aes_sbox(x)
        == uws_tls::aead::aes128_gcm::spec_aes_sbox_raw(x)
}

pub open spec fn spec_sbox_eq_range(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if lo >= hi {
        spec_sbox_eq_at(lo as u8)
    } else {
        let mid: nat = (lo + hi) / 2;
        spec_sbox_eq_range(lo, mid) && spec_sbox_eq_range(mid + 1, hi)
    }
}

proof fn lemma_sbox_eq_range_extract(lo: nat, hi: nat, target: nat)
    requires
        lo <= target <= hi,
        hi <= 255,
        spec_sbox_eq_range(lo, hi),
    ensures
        spec_sbox_eq_at(target as u8),
    decreases hi - lo,
{
    if lo < hi {
        let mid: nat = (lo + hi) / 2;
        if target <= mid {
            lemma_sbox_eq_range_extract(lo, mid, target);
        } else {
            lemma_sbox_eq_range_extract(mid + 1, hi, target);
        }
    }
}

pub open spec fn spec_gf256_inv_eq_at(x: u8) -> bool {
    uws_x86_ct::isa::simd::spec_gf256_inv(x)
        == uws_tls::aead::aes128_gcm::spec_gf256_inv(x)
}

pub open spec fn spec_gf256_inv_eq_range(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if lo >= hi {
        spec_gf256_inv_eq_at(lo as u8)
    } else {
        let mid: nat = (lo + hi) / 2;
        spec_gf256_inv_eq_range(lo, mid) && spec_gf256_inv_eq_range(mid + 1, hi)
    }
}

proof fn lemma_gf256_inv_eq_range_extract(lo: nat, hi: nat, target: nat)
    requires
        lo <= target <= hi,
        hi <= 255,
        spec_gf256_inv_eq_range(lo, hi),
    ensures
        spec_gf256_inv_eq_at(target as u8),
    decreases hi - lo,
{
    if lo < hi {
        let mid: nat = (lo + hi) / 2;
        if target <= mid {
            lemma_gf256_inv_eq_range_extract(lo, mid, target);
        } else {
            lemma_gf256_inv_eq_range_extract(mid + 1, hi, target);
        }
    }
}

pub proof fn lemma_aes_sbox_eq(x: u8)
    ensures
        uws_x86_ct::isa::simd::spec_aes_sbox(x)
            == uws_tls::aead::aes128_gcm::spec_aes_sbox(x),
{
    assert(spec_gf256_inv_eq_range(0, 255)) by (compute_only);
    lemma_gf256_inv_eq_range_extract(0, 255, x as nat);
    assert(((x as nat) as u8) == x);
    let s = uws_x86_ct::isa::simd::spec_gf256_inv(x);
    assert(s == uws_tls::aead::aes128_gcm::spec_gf256_inv(x));
    assert(
        uws_x86_ct::isa::simd::spec_rotl8(s, 1u8) == uws_tls::aead::aes128_gcm::spec_rotl8(s, 1u8)
        && uws_x86_ct::isa::simd::spec_rotl8(s, 2u8) == uws_tls::aead::aes128_gcm::spec_rotl8(s, 2u8)
        && uws_x86_ct::isa::simd::spec_rotl8(s, 3u8) == uws_tls::aead::aes128_gcm::spec_rotl8(s, 3u8)
        && uws_x86_ct::isa::simd::spec_rotl8(s, 4u8) == uws_tls::aead::aes128_gcm::spec_rotl8(s, 4u8)
    ) by (bit_vector);
    assert(uws_tls::aead::aes128_gcm::spec_aes_sbox(x)
        == uws_tls::aead::aes128_gcm::spec_aes_sbox_raw(x)) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes_sbox);
    };
}

/// Pure 16-byte spec of one `UWS_AEAD_AES_KEYGEN_STEP(rcon)`.
pub open spec fn spec_aes_keygen_step_16(prev16: Seq<u8>, rcon: u8) -> Seq<u8> {
    let k0 = prev16;
    let k1 = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vaeskeygenassist, spec_pad_zero_32(k0), rcon);
    let k1s = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, k1, 0xffu8);
    let t1 = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_pad_zero_32(k0), 4u8);
    let x1 = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_pad_zero_32(k0), t1);
    let t2 = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, t1, 4u8);
    let x2 = spec_eval_simd_bin(SimdAluOp::Vpxor, x1, t2);
    let t3 = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, t2, 4u8);
    let x3 = spec_eval_simd_bin(SimdAluOp::Vpxor, x2, t3);
    let x4 = spec_eval_simd_bin(SimdAluOp::Vpxor, x3, k1s);
    Seq::new(16, |i: int| x4[i])
}

/// Proof: `UWS_AEAD_AES_KEYGEN_STEP(rcon)` computes 4 consecutive words of `spec_aes128_expand_from`.
pub proof fn lemma_aes_keygen_step_matches_expand(rk: Seq<u8>, round: nat, rcon: u8)
    requires
        rk.len() == 176,
        1 <= round <= 10,
        rcon == uws_tls::aead::aes128_gcm::spec_aes128_rcon((round as int) - 1),
    ensures
        ({
            let w0 = (round * 4) as nat;
            let prev16 = Seq::new(16, |i: int| rk[((round - 1) * 16 + i) as int]);
            let next16 = spec_aes_keygen_step_16(prev16, rcon);
            let r1 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(rk, w0);
            let r2 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r1, w0 + 1);
            let r3 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r2, w0 + 2);
            let r4 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r3, w0 + 3);
            r4.len() == 176
                && (forall|k: int| 0 <= k < (round as int) * 16 ==> r4[k] == rk[k])
                && (forall|i: int| 0 <= i < 16 ==> r4[(round as int) * 16 + i] == next16[i])
        }),
{
    let w0 = (round * 4) as nat;
    let prev16 = Seq::new(16, |i: int| rk[((round - 1) * 16 + i) as int]);
    let next16 = spec_aes_keygen_step_16(prev16, rcon);
    let r1 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(rk, w0);
    let r2 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r1, w0 + 1);
    let r3 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r2, w0 + 2);
    let r4 = uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r3, w0 + 3);
    assert(
        r1 == {
            let p = ((w0 as int) - 1) * 4;
            let t0 = uws_tls::aead::aes128_gcm::spec_aes_sbox(rk[p + 1]) ^ rcon;
            let t1 = uws_tls::aead::aes128_gcm::spec_aes_sbox(rk[p + 2]);
            let t2 = uws_tls::aead::aes128_gcm::spec_aes_sbox(rk[p + 3]);
            let t3 = uws_tls::aead::aes128_gcm::spec_aes_sbox(rk[p]);
            let base = (w0 as int) * 4;
            let back = ((w0 as int) - 4) * 4;
            rk.update(base, rk[back] ^ t0)
                .update(base + 1, rk[back + 1] ^ t1)
                .update(base + 2, rk[back + 2] ^ t2)
                .update(base + 3, rk[back + 3] ^ t3)
        }
    ) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    assert(r2.len() == 176 && r3.len() == 176 && r4.len() == 176) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    assert(forall|k: int| 0 <= k < (round as int) * 16 ==> r1[k] == rk[k]);
    assert(forall|k: int| 0 <= k < (round as int) * 16 + 4 ==> r2[k] == r1[k]) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    assert(forall|k: int| 0 <= k < (round as int) * 16 + 8 ==> r3[k] == r2[k]) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    assert(forall|k: int| 0 <= k < (round as int) * 16 + 12 ==> r4[k] == r3[k]) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    lemma_aes_sbox_eq(prev16[12]);
    lemma_aes_sbox_eq(prev16[13]);
    lemma_aes_sbox_eq(prev16[14]);
    lemma_aes_sbox_eq(prev16[15]);
    // Prove XOR associativity/commutativity byte-by-byte for all 4 words.
    let g0 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[13]) ^ rcon;
    let g1 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[14]);
    let g2 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[15]);
    let g3 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[12]);
    // Compute vpshufd(0xff) indices
    assert(((0xffu8 >> 0u8) & 3u8) == 3u8
        && ((0xffu8 >> 2u8) & 3u8) == 3u8
        && ((0xffu8 >> 4u8) & 3u8) == 3u8
        && ((0xffu8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(forall|i: int| 0 <= i < 16 ==> (
        next16[i] == r4[(round as int) * 16 + i]
    )) by {
        lemma_aes_keygen_step_bytes_eq(prev16, rcon, rk, round, r1, r2, r3, r4);
    };
}

proof fn lemma_xor_zero_3(p: u8)
    ensures
        (((p ^ 0u8) ^ 0u8) ^ 0u8) == p,
{
    assert((((p ^ 0u8) ^ 0u8) ^ 0u8) == p) by (bit_vector);
}

proof fn lemma_xor_chain3(a: u8, b: u8, c: u8)
    ensures
        ((((a ^ b) ^ 0u8) ^ 0u8) ^ c) == (a ^ (b ^ c)),
{
    assert(((((a ^ b) ^ 0u8) ^ 0u8) ^ c) == (a ^ (b ^ c))) by (bit_vector);
}

proof fn lemma_xor_word_step(a: u8, b: u8, c: u8, g: u8)
    ensures
        ((((a ^ b) ^ c) ^ g) == ((b ^ a) ^ (c ^ g))),
        (((((a ^ b) ^ c) ^ d_zero()) ^ g) == ((a ^ b) ^ (c ^ g))),
{
    assert((((a ^ b) ^ c) ^ g) == ((b ^ a) ^ (c ^ g))) by (bit_vector);
    assert(((((a ^ b) ^ c) ^ 0u8) ^ g) == ((a ^ b) ^ (c ^ g))) by (bit_vector);
}

spec fn d_zero() -> u8 { 0u8 }

proof fn lemma_aes_keygen_word_eq(w_prev: u8, w_curr: u8, g: u8, k_prev: u8)
    requires
        w_curr == (w_prev ^ g),
    ensures
        w_curr == (k_prev ^ (w_prev ^ k_prev ^ g)),
{
    assert((w_prev ^ g) == (k_prev ^ ((w_prev ^ k_prev) ^ g))) by (bit_vector);
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_aes_keygen_step_16_formula(prev16: Seq<u8>, rcon: u8)
    requires
        prev16.len() == 16,
    ensures
        ({
            let next16 = spec_aes_keygen_step_16(prev16, rcon);
            let g0 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[13]) ^ rcon;
            let g1 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[14]);
            let g2 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[15]);
            let g3 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[12]);
            next16[0] == (prev16[0] ^ g0)
                && next16[1] == (prev16[1] ^ g1)
                && next16[2] == (prev16[2] ^ g2)
                && next16[3] == (prev16[3] ^ g3)
                && next16[4] == (prev16[4] ^ (prev16[0] ^ g0))
                && next16[5] == (prev16[5] ^ (prev16[1] ^ g1))
                && next16[6] == (prev16[6] ^ (prev16[2] ^ g2))
                && next16[7] == (prev16[7] ^ (prev16[3] ^ g3))
                && next16[8] == (prev16[8] ^ (prev16[4] ^ (prev16[0] ^ g0)))
                && next16[9] == (prev16[9] ^ (prev16[5] ^ (prev16[1] ^ g1)))
                && next16[10] == (prev16[10] ^ (prev16[6] ^ (prev16[2] ^ g2)))
                && next16[11] == (prev16[11] ^ (prev16[7] ^ (prev16[3] ^ g3)))
                && next16[12] == (prev16[12] ^ (prev16[8] ^ (prev16[4] ^ (prev16[0] ^ g0))))
                && next16[13] == (prev16[13] ^ (prev16[9] ^ (prev16[5] ^ (prev16[1] ^ g1))))
                && next16[14] == (prev16[14] ^ (prev16[10] ^ (prev16[6] ^ (prev16[2] ^ g2))))
                && next16[15] == (prev16[15] ^ (prev16[11] ^ (prev16[7] ^ (prev16[3] ^ g3))))
        }),
{
    lemma_aes_sbox_eq(prev16[12]);
    lemma_aes_sbox_eq(prev16[13]);
    lemma_aes_sbox_eq(prev16[14]);
    lemma_aes_sbox_eq(prev16[15]);
    assert(((0xffu8 >> 0u8) & 3u8) == 3u8
        && ((0xffu8 >> 2u8) & 3u8) == 3u8
        && ((0xffu8 >> 4u8) & 3u8) == 3u8
        && ((0xffu8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    let g0 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[13]) ^ rcon;
    let g1 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[14]);
    let g2 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[15]);
    let g3 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[12]);
    let k0 = spec_pad_zero_32(prev16);
    let k1 = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vaeskeygenassist, k0, rcon);
    let k1s = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, k1, 0xffu8);
    let t1 = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, k0, 4u8);
    let x1 = spec_eval_simd_bin(SimdAluOp::Vpxor, k0, t1);
    let t2 = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, t1, 4u8);
    let x2 = spec_eval_simd_bin(SimdAluOp::Vpxor, x1, t2);
    let t3 = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, t2, 4u8);
    let x3 = spec_eval_simd_bin(SimdAluOp::Vpxor, x2, t3);
    let x4 = spec_eval_simd_bin(SimdAluOp::Vpxor, x3, k1s);
    assert(k1s[0] == g0 && k1s[4] == g0 && k1s[8] == g0 && k1s[12] == g0);
    assert(k1s[1] == g1 && k1s[5] == g1 && k1s[9] == g1 && k1s[13] == g1);
    assert(k1s[2] == g2 && k1s[6] == g2 && k1s[10] == g2 && k1s[14] == g2);
    assert(k1s[3] == g3 && k1s[7] == g3 && k1s[11] == g3 && k1s[15] == g3);
    assert(x4[0] == ((((prev16[0] ^ 0u8) ^ 0u8) ^ 0u8) ^ g0));
    assert(x4[1] == ((((prev16[1] ^ 0u8) ^ 0u8) ^ 0u8) ^ g1));
    assert(x4[2] == ((((prev16[2] ^ 0u8) ^ 0u8) ^ 0u8) ^ g2));
    assert(x4[3] == ((((prev16[3] ^ 0u8) ^ 0u8) ^ 0u8) ^ g3));
    assert(x4[4] == ((((prev16[4] ^ prev16[0]) ^ 0u8) ^ 0u8) ^ g0));
    assert(x4[5] == ((((prev16[5] ^ prev16[1]) ^ 0u8) ^ 0u8) ^ g1));
    assert(x4[6] == ((((prev16[6] ^ prev16[2]) ^ 0u8) ^ 0u8) ^ g2));
    assert(x4[7] == ((((prev16[7] ^ prev16[3]) ^ 0u8) ^ 0u8) ^ g3));
    assert(x4[8] == ((((prev16[8] ^ prev16[4]) ^ prev16[0]) ^ 0u8) ^ g0));
    assert(x4[9] == ((((prev16[9] ^ prev16[5]) ^ prev16[1]) ^ 0u8) ^ g1));
    assert(x4[10] == ((((prev16[10] ^ prev16[6]) ^ prev16[2]) ^ 0u8) ^ g2));
    assert(x4[11] == ((((prev16[11] ^ prev16[7]) ^ prev16[3]) ^ 0u8) ^ g3));
    assert(x4[12] == ((((prev16[12] ^ prev16[8]) ^ prev16[4]) ^ prev16[0]) ^ g0));
    assert(x4[13] == ((((prev16[13] ^ prev16[9]) ^ prev16[5]) ^ prev16[1]) ^ g1));
    assert(x4[14] == ((((prev16[14] ^ prev16[10]) ^ prev16[6]) ^ prev16[2]) ^ g2));
    assert(x4[15] == ((((prev16[15] ^ prev16[11]) ^ prev16[7]) ^ prev16[3]) ^ g3));
    lemma_xor_keygen_lane(prev16[0], prev16[4], prev16[8], prev16[12], g0);
    lemma_xor_keygen_lane(prev16[1], prev16[5], prev16[9], prev16[13], g1);
    lemma_xor_keygen_lane(prev16[2], prev16[6], prev16[10], prev16[14], g2);
    lemma_xor_keygen_lane(prev16[3], prev16[7], prev16[11], prev16[15], g3);
}

proof fn lemma_aes_keygen_step_bytes_eq(
    prev16: Seq<u8>,
    rcon: u8,
    rk: Seq<u8>,
    round: nat,
    r1: Seq<u8>,
    r2: Seq<u8>,
    r3: Seq<u8>,
    r4: Seq<u8>,
)
    requires
        prev16.len() == 16,
        rk.len() == 176,
        1 <= round <= 10,
        rcon == uws_tls::aead::aes128_gcm::spec_aes128_rcon((round as int) - 1),
        forall|i: int| 0 <= i < 16 ==> prev16[i] == rk[((round - 1) * 16 + i) as int],
        r1 == uws_tls::aead::aes128_gcm::spec_aes128_expand_step(rk, (round * 4) as nat),
        r2 == uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r1, (round * 4 + 1) as nat),
        r3 == uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r2, (round * 4 + 2) as nat),
        r4 == uws_tls::aead::aes128_gcm::spec_aes128_expand_step(r3, (round * 4 + 3) as nat),
    ensures
        forall|i: int| 0 <= i < 16 ==> spec_aes_keygen_step_16(prev16, rcon)[i]
            == r4[(round as int) * 16 + i],
{
    let base = (round as int) * 16;
    lemma_aes_keygen_step_16_formula(prev16, rcon);
    let g0 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[13]) ^ rcon;
    let g1 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[14]);
    let g2 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[15]);
    let g3 = uws_tls::aead::aes128_gcm::spec_aes_sbox(prev16[12]);
    assert(r1[base + 0] == (prev16[0] ^ g0)
        && r1[base + 1] == (prev16[1] ^ g1)
        && r1[base + 2] == (prev16[2] ^ g2)
        && r1[base + 3] == (prev16[3] ^ g3)) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    assert(r2[base + 4] == (prev16[4] ^ r1[base + 0])
        && r2[base + 5] == (prev16[5] ^ r1[base + 1])
        && r2[base + 6] == (prev16[6] ^ r1[base + 2])
        && r2[base + 7] == (prev16[7] ^ r1[base + 3])
        && r2[base + 0] == r1[base + 0] && r2[base + 1] == r1[base + 1]
        && r2[base + 2] == r1[base + 2] && r2[base + 3] == r1[base + 3]) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    assert(r3[base + 8] == (prev16[8] ^ r2[base + 4])
        && r3[base + 9] == (prev16[9] ^ r2[base + 5])
        && r3[base + 10] == (prev16[10] ^ r2[base + 6])
        && r3[base + 11] == (prev16[11] ^ r2[base + 7])
        && (forall|k: int| 0 <= k < 8 ==> #[trigger] r3[base + k] == r2[base + k])) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
    assert(r4[base + 12] == (prev16[12] ^ r3[base + 8])
        && r4[base + 13] == (prev16[13] ^ r3[base + 9])
        && r4[base + 14] == (prev16[14] ^ r3[base + 10])
        && r4[base + 15] == (prev16[15] ^ r3[base + 11])
        && (forall|k: int| 0 <= k < 12 ==> #[trigger] r4[base + k] == r3[base + k])) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_expand_step);
    };
}

proof fn lemma_xor_keygen_lane(p0: u8, p1: u8, p2: u8, p3: u8, g: u8)
    ensures
        ((((p0 ^ 0u8) ^ 0u8) ^ 0u8) ^ g) == (p0 ^ g),
        ((((p1 ^ p0) ^ 0u8) ^ 0u8) ^ g) == (p1 ^ (p0 ^ g)),
        ((((p2 ^ p1) ^ p0) ^ 0u8) ^ g) == (p2 ^ (p1 ^ (p0 ^ g))),
        ((((p3 ^ p2) ^ p1) ^ p0) ^ g) == (p3 ^ (p2 ^ (p1 ^ (p0 ^ g)))),
{
    assert(((((p0 ^ 0u8) ^ 0u8) ^ 0u8) ^ g) == (p0 ^ g)
        && ((((p1 ^ p0) ^ 0u8) ^ 0u8) ^ g) == (p1 ^ (p0 ^ g))
        && ((((p2 ^ p1) ^ p0) ^ 0u8) ^ g) == (p2 ^ (p1 ^ (p0 ^ g)))
        && ((((p3 ^ p2) ^ p1) ^ p0) ^ g) == (p3 ^ (p2 ^ (p1 ^ (p0 ^ g))))) by (bit_vector);
}

proof fn lemma_sext_u8_i64_eq(d8_u8: u8)
    ensures
        spec_sext_u8_to_i64(d8_u8) == (d8_u8 as i8) as i64,
        ((d8_u8 as i8) as u8) == d8_u8,
{
    let d8: i8 = d8_u8 as i8;
    let b64: u64 = d8_u8 as u64;
    let ext: u64 = if ((b64 & 0xffu64) & 0x80u64) != 0u64 {
        (b64 & 0xffu64) | (!0xffu64)
    } else {
        b64 & 0xffu64
    };
    assert((ext & 0xffff_ffff_ffff_ffffu64) as i64 == d8 as i64 && (d8 as u8) == d8_u8)
        by (bit_vector)
        requires
            d8 == d8_u8 as i8,
            b64 == d8_u8 as u64,
            ext == (if ((b64 & 0xffu64) & 0x80u64) != 0u64 {
                (b64 & 0xffu64) | (!0xffu64)
            } else {
                b64 & 0xffu64
            });
}

/// MixColumns row 0 identity (no quantifiers!).
proof fn lemma_mixcol_row0(a0: u8, a1: u8, a2: u8, a3: u8)
    ensures
        (uws_x86_ct::isa::simd::spec_gf256_xtime(a0)
            ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a1) ^ a1 ^ a2 ^ a3)
            == (a0 ^ (a0 ^ a1 ^ a2 ^ a3) ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a0 ^ a1)),
{
    assert(
        ((if (a0 & 0x80u8) != 0u8 { (a0 << 1u8) ^ 0x1bu8 } else { a0 << 1u8 })
            ^ (if (a1 & 0x80u8) != 0u8 { (a1 << 1u8) ^ 0x1bu8 } else { a1 << 1u8 })
            ^ a1 ^ a2 ^ a3)
        == (a0 ^ (a0 ^ a1 ^ a2 ^ a3)
            ^ (if ((a0 ^ a1) & 0x80u8) != 0u8 { ((a0 ^ a1) << 1u8) ^ 0x1bu8 } else { (a0 ^ a1) << 1u8 }))
    ) by (bit_vector);
}

proof fn lemma_mixcol_row1(a0: u8, a1: u8, a2: u8, a3: u8)
    ensures
        (a0 ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a1)
            ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a2) ^ a2 ^ a3)
            == (a1 ^ (a0 ^ a1 ^ a2 ^ a3) ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a1 ^ a2)),
{
    assert(
        (a0 ^ (if (a1 & 0x80u8) != 0u8 { (a1 << 1u8) ^ 0x1bu8 } else { a1 << 1u8 })
            ^ (if (a2 & 0x80u8) != 0u8 { (a2 << 1u8) ^ 0x1bu8 } else { a2 << 1u8 })
            ^ a2 ^ a3)
        == (a1 ^ (a0 ^ a1 ^ a2 ^ a3)
            ^ (if ((a1 ^ a2) & 0x80u8) != 0u8 { ((a1 ^ a2) << 1u8) ^ 0x1bu8 } else { (a1 ^ a2) << 1u8 }))
    ) by (bit_vector);
}

proof fn lemma_mixcol_row2(a0: u8, a1: u8, a2: u8, a3: u8)
    ensures
        (a0 ^ a1 ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a2)
            ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a3) ^ a3)
            == (a2 ^ (a0 ^ a1 ^ a2 ^ a3) ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a2 ^ a3)),
{
    assert(
        (a0 ^ a1 ^ (if (a2 & 0x80u8) != 0u8 { (a2 << 1u8) ^ 0x1bu8 } else { a2 << 1u8 })
            ^ (if (a3 & 0x80u8) != 0u8 { (a3 << 1u8) ^ 0x1bu8 } else { a3 << 1u8 })
            ^ a3)
        == (a2 ^ (a0 ^ a1 ^ a2 ^ a3)
            ^ (if ((a2 ^ a3) & 0x80u8) != 0u8 { ((a2 ^ a3) << 1u8) ^ 0x1bu8 } else { (a2 ^ a3) << 1u8 }))
    ) by (bit_vector);
}

proof fn lemma_mixcol_row3(a0: u8, a1: u8, a2: u8, a3: u8)
    ensures
        (uws_x86_ct::isa::simd::spec_gf256_xtime(a0) ^ a0 ^ a1 ^ a2
            ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a3))
            == (a3 ^ (a0 ^ a1 ^ a2 ^ a3) ^ uws_x86_ct::isa::simd::spec_gf256_xtime(a3 ^ a0)),
{
    assert(
        ((if (a0 & 0x80u8) != 0u8 { (a0 << 1u8) ^ 0x1bu8 } else { a0 << 1u8 })
            ^ a0 ^ a1 ^ a2
            ^ (if (a3 & 0x80u8) != 0u8 { (a3 << 1u8) ^ 0x1bu8 } else { a3 << 1u8 }))
        == (a3 ^ (a0 ^ a1 ^ a2 ^ a3)
            ^ (if ((a3 ^ a0) & 0x80u8) != 0u8 { ((a3 ^ a0) << 1u8) ^ 0x1bu8 } else { (a3 ^ a0) << 1u8 }))
    ) by (bit_vector);
}

/// Bridge: `VAESENC` (`spec_aes_enc_byte`) equals `uws_tls::aead::aes128_gcm::spec_aes128_round` (`round < 10`).
pub proof fn lemma_aesenc_eq_round(st: Seq<u8>, rk_full: Seq<u8>, round: nat)
    requires
        st.len() == 16,
        rk_full.len() == 176,
        1 <= round < 10,
    ensures
        ({
            let rk_r = Seq::new(16, |k: int| rk_full[(round as int) * 16 + k]);
            Seq::new(16, |i: int| spec_aes_enc_byte(st, rk_r, i))
                == uws_tls::aead::aes128_gcm::spec_aes128_round(st, rk_full, round)
        }),
{
    let rk_r = Seq::new(16, |k: int| rk_full[(round as int) * 16 + k]);
    let lhs = Seq::new(16, |i: int| spec_aes_enc_byte(st, rk_r, i));
    let rhs = uws_tls::aead::aes128_gcm::spec_aes128_round(st, rk_full, round);
    assert forall|j: int| 0 <= j < 16 implies
        #[trigger] spec_aes_sub_shift_byte(st, j)
            == uws_tls::aead::aes128_gcm::spec_aes_sbox(st[spec_aes_shift_src(j)])
    by {
        lemma_aes_sbox_eq(st[spec_aes_shift_src(j)]);
    };
    assert forall|a: u8| #[trigger] uws_x86_ct::isa::simd::spec_gf256_xtime(a)
        == uws_tls::aead::aes128_gcm::spec_gf256_xtime(a)
    by {
        lemma_aes_xtime_eq(a);
    };
    assert forall|k: int| 0 <= k < 16 implies lhs[k] == rhs[k] by {
        let col = k / 4;
        let row = k % 4;
        let c0 = spec_aes_sub_shift_byte(st, col * 4);
        let c1 = spec_aes_sub_shift_byte(st, col * 4 + 1);
        let c2 = spec_aes_sub_shift_byte(st, col * 4 + 2);
        let c3 = spec_aes_sub_shift_byte(st, col * 4 + 3);
        if row == 0 {
            lemma_mixcol_row0(c0, c1, c2, c3);
        } else if row == 1 {
            lemma_mixcol_row1(c0, c1, c2, c3);
        } else if row == 2 {
            lemma_mixcol_row2(c0, c1, c2, c3);
        } else {
            lemma_mixcol_row3(c0, c1, c2, c3);
        }
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_mix_col);
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_round);
    };
    assert(lhs.len() == 16 && rhs.len() == 16) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_round);
    };
    assert(lhs =~= rhs);
}

/// Bridge: `VAESENCLAST` (`spec_aes_enclast_byte`) equals `uws_tls::aead::aes128_gcm::spec_aes128_round(..., 10)`.
pub proof fn lemma_aesenclast_eq_round10(st: Seq<u8>, rk_full: Seq<u8>)
    requires
        st.len() == 16,
        rk_full.len() == 176,
    ensures
        ({
            let rk_10 = Seq::new(16, |k: int| rk_full[160 + k]);
            Seq::new(16, |i: int| spec_aes_enclast_byte(st, rk_10, i))
                == uws_tls::aead::aes128_gcm::spec_aes128_round(st, rk_full, 10)
        }),
{
    let rk_10 = Seq::new(16, |k: int| rk_full[160 + k]);
    let lhs = Seq::new(16, |i: int| spec_aes_enclast_byte(st, rk_10, i));
    let rhs = uws_tls::aead::aes128_gcm::spec_aes128_round(st, rk_full, 10);
    assert forall|k: int| 0 <= k < 16 implies lhs[k] == rhs[k] by {
        lemma_aes_sbox_eq(st[spec_aes_shift_src(k)]);
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_round);
    };
    assert(lhs.len() == 16 && rhs.len() == 16) by {
        reveal(uws_tls::aead::aes128_gcm::spec_aes128_round);
    };
    assert(lhs =~= rhs);
}

// ============================================================================
// Additional Universal VEX2/VEX3 Decode & Step Lemmas (AES-CTR, GHASH, ChaCha20)
// ============================================================================

/// Helper: decode `modrm` byte with SIB `[base + index*1 + disp]` (`disp_kind = 0/1/2`).
pub proof fn lemma_modrm_sib_base_idx_disp(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    idx: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= pos,
        pos + (if disp_kind == 0u8 { 2int } else if disp_kind == 1u8 { 3int } else { 6int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        idx < 16u8,
        idx != 4u8,
        disp_kind != 0u8 || (base != 5u8 && base != 13u8),
        rex_r == (reg_f >= 8u8),
        rex_x == (idx >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(disp_kind, reg_f, 4u8),
        code[pos + 1] == (((idx % 8u8) * 8u8) + (base % 8u8)) as u8,
        disp_kind != 1u8 || d32 < 256u32,
        disp_kind != 1u8 || code[pos + 2] == d32 as u8,
        disp_kind != 2u8 || (
            code[pos + 2] == (d32 & 0xffu32) as u8
            && code[pos + 3] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[pos + 4] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[pos + 5] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: Some((idx, 1u8)),
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                }),
                (pos + (if disp_kind == 0u8 { 2int } else if disp_kind == 1u8 { 3int } else { 6int })) as usize,
            )),
{
    let modrm = code[pos];
    let sib = code[pos + 1];
    assert(((modrm >> 6u8) & 3u8) == disp_kind
        && ((modrm >> 3u8) & 7u8) == (reg_f & 7u8)
        && (modrm & 7u8) == 4u8
        && (((modrm >> 3u8) & 7u8) | (if rex_r { 8u8 } else { 0u8 })) == reg_f) by (bit_vector)
        requires
            disp_kind <= 2u8,
            reg_f < 16u8,
            rex_r == (reg_f >= 8u8),
            modrm == ((disp_kind * 64u8 + (reg_f % 8u8) * 8u8 + 4u8) as u8);
    assert(((sib >> 6u8) & 3u8) == 0u8
        && (((sib >> 3u8) & 7u8) | (if rex_x { 8u8 } else { 0u8 })) == idx
        && ((sib & 7u8) | (if rex_b { 8u8 } else { 0u8 })) == base
        && (disp_kind != 0u8 || (sib & 7u8) != 5u8)) by (bit_vector)
        requires
            base < 16u8,
            idx < 16u8,
            disp_kind <= 2u8,
            disp_kind != 0u8 || (base != 5u8 && base != 13u8),
            rex_x == (idx >= 8u8),
            rex_b == (base >= 8u8),
            sib == ((((idx % 8u8) * 8u8) + (base % 8u8)) as u8);
    if disp_kind == 2u8 {
        let b0 = code[pos + 2];
        let b1 = code[pos + 3];
        let b2 = code[pos + 4];
        let b3 = code[pos + 5];
        assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == d32)
            by (bit_vector)
            requires
                b0 == (d32 & 0xffu32) as u8,
                b1 == ((d32 >> 8u32) & 0xffu32) as u8,
                b2 == ((d32 >> 16u32) & 0xffu32) as u8,
                b3 == ((d32 >> 24u32) & 0xffu32) as u8;
    }
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(MemAddr {
                base: Some(base),
                index: Some((idx, 1u8)),
                disp: if disp_kind == 0u8 {
                    0i64
                } else if disp_kind == 1u8 {
                    spec_sext_u8_to_i64(d32 as u8)
                } else {
                    spec_sext_u32_to_i64(d32)
                },
                rip_rel: false,
            }),
            (pos + (if disp_kind == 0u8 { 2int } else if disp_kind == 1u8 { 3int } else { 6int })) as usize,
        ))) by {
        reveal(spec_decode_modrm);
    };
}

/// Exact-byte helper: verify `u32` little-endian bytes match `d32`.
pub proof fn lemma_sext_u32_small_eq(d32: u32)
    requires
        d32 < 0x8000_0000u32,
    ensures
        spec_sext_u32_to_i64(d32) == d32 as i64,
        spec_sext_u32_to_u64(d32) == d32 as u64,
{
    let b64 = d32 as u64;
    let ext: u64 = if ((b64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64 {
        (b64 & 0xffff_ffffu64) | (!0xffff_ffffu64)
    } else {
        b64 & 0xffff_ffffu64
    };
    assert((ext & 0xffff_ffff_ffff_ffffu64) == b64 && b64 as i64 == d32 as i64) by (bit_vector)
        requires
            d32 < 0x8000_0000u32,
            b64 == d32 as u64,
            ext == (if ((b64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64 {
                (b64 & 0xffff_ffffu64) | (!0xffff_ffffu64)
            } else {
                b64 & 0xffff_ffffu64
            });
}

pub proof fn lemma_sext_u32_neg_eq(d32: u32, delta: i64)
    requires
        d32 >= 0x8000_0000u32,
        delta == (d32 as i64) - 0x1_0000_0000i64,
    ensures
        spec_sext_u32_to_u64(d32) == delta as u64,
{
    let b64 = d32 as u64;
    let ext: u64 = if ((b64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64 {
        (b64 & 0xffff_ffffu64) | (!0xffff_ffffu64)
    } else {
        b64 & 0xffff_ffffu64
    };
    assert((ext & 0xffff_ffff_ffff_ffffu64) == (b64 | 0xffff_ffff_0000_0000u64)) by (bit_vector)
        requires
            d32 >= 0x8000_0000u32,
            b64 == d32 as u64,
            ext == (if ((b64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64 {
                (b64 & 0xffff_ffffu64) | (!0xffff_ffffu64)
            } else {
                b64 & 0xffff_ffffu64
            });
    assert((b64 | 0xffff_ffff_0000_0000u64) == ((b64 as i64) - 0x1_0000_0000i64) as u64) by (bit_vector)
        requires
            d32 >= 0x8000_0000u32,
            b64 == d32 as u64;
}

/// Step lemma for `SimdBin` with a memory second operand (`vpxor`/`vpaddd` `[base + disp]`).
pub proof fn lemma_step_simd_bin_rm(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    base: u8,
    disp: i64,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src1 < 16u8,
        base < 16u8,
        !matches!(op, SimdAluOp::Vpermd) || is_256,
        ea == spec_reg64(s0, base).wrapping_add(disp as u64),
        spec_mem_range_readable(s0, ea, if is_256 { 32nat } else { 16nat }),
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::SimdBin {
                    op,
                    is_256,
                    dst,
                    src1,
                    src2_is_mem: true,
                    src2_reg: 0u8,
                    src2_mem: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_zero_upper_32(
                spec_eval_simd_bin(
                    op,
                    spec_read_ymm_concrete(s0.ymm, src1),
                    Seq::new(32, |i: int| if i < (if is_256 { 32int } else { 16int }) { s0.mem[(ea as int + i) as u64] } else { 0u8 }),
                ),
                is_256,
            ),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let n: nat = if is_256 { 32nat } else { 16nat };
    let addr = MemAddr { base: Some(base), index: None, disp, rip_rel: false };
    let si = SimdInst::SimdBin { op, is_256, dst, src1, src2_is_mem: true, src2_reg: 0u8, src2_mem: addr };
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let v = Seq::new(32, |i: int| if i < (n as int) { s0.mem[(ea as int + i) as u64] } else { 0u8 });
    let out = spec_zero_upper_32(spec_eval_simd_bin(op, spec_read_ymm_concrete(s0.ymm, src1), v), is_256);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = SpecObs { mem_read: Some((ea, n as u8)), ..spec_obs_base(s0.rip, ft) };
    lemma_mem_bytes_readable_of_range(s0, ea, n);
    lemma_eval_addr_base_disp(s0, base, disp, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `SimdBinImm` reg-reg (`vinserti128`, `vpclmulqdq`).
pub proof fn lemma_step_simd_bin_imm_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    op: SimdBinImmOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    src2: u8,
    imm: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src1 < 16u8,
        src2 < 16u8,
        !matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128) || is_256,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::SimdBinImm {
                    op,
                    is_256,
                    dst,
                    src1,
                    src2_is_mem: false,
                    src2_reg: src2,
                    src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                    imm,
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_zero_upper_32(
                spec_eval_simd_bin_imm(op, spec_read_ymm_concrete(s0.ymm, src1), spec_read_ymm_concrete(s0.ymm, src2), imm),
                is_256,
            ),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::SimdBinImm {
        op,
        is_256,
        dst,
        src1,
        src2_is_mem: false,
        src2_reg: src2,
        src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
        imm,
    };
    let out = spec_zero_upper_32(
        spec_eval_simd_bin_imm(op, spec_read_ymm_concrete(s0.ymm, src1), spec_read_ymm_concrete(s0.ymm, src2), imm),
        is_256,
    );
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `VmovdqaReg` / `VmovdquReg`.
pub proof fn lemma_step_vmovdqa_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    is_256: bool,
    dst: u8,
    src: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src < 16u8,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((X86Inst::Simd(SimdInst::VmovdqaReg { is_256, dst, src }), inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(s0.ymm, dst, spec_zero_upper_32(spec_read_ymm_concrete(s0.ymm, src), is_256)),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::VmovdqaReg { is_256, dst, src };
    let v = spec_zero_upper_32(spec_read_ymm_concrete(s0.ymm, src), is_256);
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, v), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `Vextracti128` reg-reg.
pub proof fn lemma_step_vextracti128_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src: u8,
    imm: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src < 16u8,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::Vextracti128 {
                    dst_is_mem: false,
                    dst_reg: dst,
                    dst_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                    src,
                    imm,
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < 16 {
                spec_read_ymm_concrete(s0.ymm, src)[(if (imm & 1u8) != 0u8 { 16int } else { 0int }) + i]
            } else {
                0u8
            }),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::Vextracti128 {
        dst_is_mem: false,
        dst_reg: dst,
        dst_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
        src,
        imm,
    };
    let y = spec_read_ymm_concrete(s0.ymm, src);
    let off: int = if (imm & 1u8) != 0u8 { 16 } else { 0 };
    let out = Seq::new(32, |i: int| if i < 16 { y[off + i] } else { 0u8 });
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `VmovdToXmm` (reg or mem).
pub proof fn lemma_step_vmovd_to_xmm_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src_reg: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src_reg < 16u8,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((X86Inst::Simd(SimdInst::VmovdToXmm { dst, src: RegOrMem::Reg(src_reg) }), inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(s0, src_reg) & 0xffff_ffffu64, i) } else { 0u8 }),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::VmovdToXmm { dst, src: RegOrMem::Reg(src_reg) };
    let v = spec_read_reg_concrete(s0.regs, src_reg, Width::W32, true);
    let out = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(v, i) } else { 0u8 });
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    let b = (src_reg as int) * 8;
    let x0 = s0.regs[b];
    let x1 = s0.regs[b + 1];
    let x2 = s0.regs[b + 2];
    let x3 = s0.regs[b + 3];
    let x4 = s0.regs[b + 4];
    let x5 = s0.regs[b + 5];
    let x6 = s0.regs[b + 6];
    let x7 = s0.regs[b + 7];
    assert(v == (spec_reg64(s0, src_reg) & 0xffff_ffffu64)) by {
        assert((((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
            | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
            & 0xffff_ffffu64)
            == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)))
            by (bit_vector);
        assert(spec_pack_u64(x0, x1, x2, x3, 0u8, 0u8, 0u8, 0u8)
            == (spec_pack_u64(x0, x1, x2, x3, x4, x5, x6, x7) & 0xffff_ffffu64)) by {
            let p32 = (x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64);
            assert((p32 | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)) == p32) by (bit_vector);
        };
        assert(v == spec_pack_u64(x0, x1, x2, x3, 0u8, 0u8, 0u8, 0u8)) by {
            reveal(spec_read_reg_concrete);
            assert(spec_reg_byte_index(src_reg, Width::W32, true, 0) == b);
        };
        assert(spec_reg64(s0, src_reg) == spec_pack_u64(x0, x1, x2, x3, x4, x5, x6, x7)) by {
            reveal(spec_read_reg_concrete);
            assert(spec_reg_byte_index(src_reg, Width::W64, true, 0) == b);
        };
    };
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `VmovqToXmm` (reg).
pub proof fn lemma_step_vmovq_to_xmm_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src_reg: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src_reg < 16u8,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((X86Inst::Simd(SimdInst::VmovqToXmm { dst, src: RegOrMem::Reg(src_reg) }), inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < 8 { spec_extract_byte(spec_reg64(s0, src_reg), i) } else { 0u8 }),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::VmovqToXmm { dst, src: RegOrMem::Reg(src_reg) };
    let v = spec_reg64(s0, src_reg);
    let out = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `VmovdToXmm` (mem).
pub proof fn lemma_step_vmovd_to_xmm_mem(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    base: u8,
    disp: i64,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        base < 16u8,
        ea == spec_reg64(s0, base).wrapping_add(disp as u64),
        spec_mem_range_readable(s0, ea, 4),
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::VmovdToXmm {
                    dst,
                    src: RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp, rip_rel: false }),
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < 4 { s0.mem[(ea as int + i) as u64] } else { 0u8 }),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::VmovdToXmm {
        dst,
        src: RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp, rip_rel: false }),
    };
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let b0 = s0.mem[ea];
    let b1 = s0.mem[(ea as int + 1) as u64];
    let b2 = s0.mem[(ea as int + 2) as u64];
    let b3 = s0.mem[(ea as int + 3) as u64];
    let v = spec_pack_u64(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8);
    let out = Seq::new(32, |i: int| if i < 4 { s0.mem[(ea as int + i) as u64] } else { 0u8 });
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = SpecObs { mem_read: Some((ea, 4u8)), ..spec_obs_base(s0.rip, ft) };
    lemma_eval_addr_base_disp(s0, base, disp, ft);
    assert(spec_mem_bytes_readable(s0.mem_readable, ea, 4)) by {
        lemma_mem_bytes_readable_of_range(s0, ea, 4);
    };
    assert(spec_read_mem_concrete(s0, ea, Width::W32) == Some(v)) by {
        reveal(spec_read_mem_concrete);
        assert(spec_mem_range_ok(s0.mem_readable, ea, Width::W32)) by {
            assert((ea as int) + 4 <= u64::MAX as int + 1);
            assert forall|k: int| 0 <= k < 4 implies #[trigger] s0.mem_readable[(ea + k) as u64] by {
                assert((ea + k) as u64 == ((ea as int) + k) as u64);
            };
        };
        assert(s0.mem[(ea + 1) as u64] == b1);
        assert(s0.mem[(ea + 2) as u64] == b2);
        assert(s0.mem[(ea + 3) as u64] == b3);
        assert(v == spec_pack_u64(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8));
    };
    assert(Seq::new(32, |i: int| if i < 4 { spec_extract_byte(v, i) } else { 0u8 }) =~= out) by {
        let vw: u64 = (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64);
        assert((vw & 0xffu64) as u8 == b0
            && ((vw >> 8u64) & 0xffu64) as u8 == b1
            && ((vw >> 16u64) & 0xffu64) as u8 == b2
            && ((vw >> 24u64) & 0xffu64) as u8 == b3) by (bit_vector)
            requires vw == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64));
        assert(v == vw) by {
            assert((vw | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)) == vw) by (bit_vector);
        };
    };
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `VmovqToXmm` (mem).
pub proof fn lemma_step_vmovq_to_xmm_mem(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    base: u8,
    disp: i64,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        base < 16u8,
        ea == spec_reg64(s0, base).wrapping_add(disp as u64),
        spec_mem_range_readable(s0, ea, 8),
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::VmovqToXmm {
                    dst,
                    src: RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp, rip_rel: false }),
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < 8 { s0.mem[(ea as int + i) as u64] } else { 0u8 }),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::VmovqToXmm {
        dst,
        src: RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp, rip_rel: false }),
    };
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let v = crate::exec_proof::spec_read_u64_mem(s0.mem, ea);
    let out = Seq::new(32, |i: int| if i < 8 { s0.mem[(ea as int + i) as u64] } else { 0u8 });
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = SpecObs { mem_read: Some((ea, 8u8)), ..spec_obs_base(s0.rip, ft) };
    lemma_eval_addr_base_disp(s0, base, disp, ft);
    crate::exec_proof::lemma_read_mem_concrete_w64(s0, ea);
    assert(Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 }) =~= out) by {
        assert forall|i: int| 0 <= i < 8 implies spec_extract_byte(v, i) == s0.mem[(ea as int + i) as u64] by {
            crate::exec_proof::lemma_pack_u64_w64_roundtrip(v);
            let b0 = s0.mem[ea];
            let b1 = s0.mem[(ea as int + 1) as u64];
            let b2 = s0.mem[(ea as int + 2) as u64];
            let b3 = s0.mem[(ea as int + 3) as u64];
            let b4 = s0.mem[(ea as int + 4) as u64];
            let b5 = s0.mem[(ea as int + 5) as u64];
            let b6 = s0.mem[(ea as int + 6) as u64];
            let b7 = s0.mem[(ea as int + 7) as u64];
            assert(((v & 0xffu64) as u8 == b0)
                && (((v >> 8u64) & 0xffu64) as u8 == b1)
                && (((v >> 16u64) & 0xffu64) as u8 == b2)
                && (((v >> 24u64) & 0xffu64) as u8 == b3)
                && (((v >> 32u64) & 0xffu64) as u8 == b4)
                && (((v >> 40u64) & 0xffu64) as u8 == b5)
                && (((v >> 48u64) & 0xffu64) as u8 == b6)
                && (((v >> 56u64) & 0xffu64) as u8 == b7)) by (bit_vector)
                requires v == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                    | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64));
        };
    };
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Step lemma for `Vpbroadcast` D32 (reg or mem).
pub proof fn lemma_step_vpbroadcastd_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    is_256: bool,
    dst: u8,
    src_reg: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src_reg < 16u8,
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::Vpbroadcast {
                    is_256,
                    elem: SimdElemWidth::D32,
                    dst,
                    src_is_mem: false,
                    src_reg,
                    src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_eval_broadcast_concrete(SimdElemWidth::D32, is_256, spec_read_ymm_concrete(s0.ymm, src_reg)),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::Vpbroadcast {
        is_256,
        elem: SimdElemWidth::D32,
        dst,
        src_is_mem: false,
        src_reg,
        src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
    };
    let out = spec_eval_broadcast_concrete(SimdElemWidth::D32, is_256, spec_read_ymm_concrete(s0.ymm, src_reg));
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

pub proof fn lemma_step_vpbroadcastd_mem(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    inst_len: usize,
    is_256: bool,
    dst: u8,
    base: u8,
    disp: i64,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        base < 16u8,
        ea == spec_reg64(s0, base).wrapping_add(disp as u64),
        spec_mem_range_readable(s0, ea, 4),
        (s0.rip as int) >= (code_base as int),
        (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip)
            == Some((
                X86Inst::Simd(SimdInst::Vpbroadcast {
                    is_256,
                    elem: SimdElemWidth::D32,
                    dst,
                    src_is_mem: true,
                    src_reg: 0u8,
                    src_mem: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
                }),
                inst_len,
            )),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.mem == s0.mem,
        s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if is_256 || i < 16 { s0.mem[(ea as int + (i % 4)) as u64] } else { 0u8 }),
        ),
        s1.rip == s0.rip.wrapping_add(inst_len as u64),
        spec_perms_eq(s0, s1),
{
    let si = SimdInst::Vpbroadcast {
        is_256,
        elem: SimdElemWidth::D32,
        dst,
        src_is_mem: true,
        src_reg: 0u8,
        src_mem: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
    };
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let b0 = s0.mem[ea];
    let b1 = s0.mem[(ea as int + 1) as u64];
    let b2 = s0.mem[(ea as int + 2) as u64];
    let b3 = s0.mem[(ea as int + 3) as u64];
    let v = spec_pack_u64(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8);
    let bs = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
    let out = Seq::new(32, |i: int| if is_256 || i < 16 { s0.mem[(ea as int + (i % 4)) as u64] } else { 0u8 });
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = SpecObs { mem_read: Some((ea, 4u8)), ..spec_obs_base(s0.rip, ft) };
    lemma_eval_addr_base_disp(s0, base, disp, ft);
    lemma_mem_bytes_readable_of_range(s0, ea, 4);
    assert(spec_read_mem_concrete(s0, ea, Width::W32) == Some(v)) by {
        reveal(spec_read_mem_concrete);
        assert(spec_mem_range_ok(s0.mem_readable, ea, Width::W32)) by {
            assert((ea as int) + 4 <= u64::MAX as int + 1);
            assert forall|k: int| 0 <= k < 4 implies #[trigger] s0.mem_readable[(ea + k) as u64] by {
                assert((ea + k) as u64 == ((ea as int) + k) as u64);
                assert(s0.mem_readable[((ea as int) + k) as u64]);
            };
        };
        assert(s0.mem[(ea + 1) as u64] == b1);
        assert(s0.mem[(ea + 2) as u64] == b2);
        assert(s0.mem[(ea + 3) as u64] == b3);
        assert(v == spec_pack_u64(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8));
    };
    assert(spec_eval_broadcast_concrete(SimdElemWidth::D32, is_256, bs) =~= out) by {
        let vw: u64 = (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64);
        assert((vw & 0xffu64) as u8 == b0
            && ((vw >> 8u64) & 0xffu64) as u8 == b1
            && ((vw >> 16u64) & 0xffu64) as u8 == b2
            && ((vw >> 24u64) & 0xffu64) as u8 == b3) by (bit_vector)
            requires vw == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64));
        assert(v == vw) by {
            assert((vw | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)) == vw) by (bit_vector);
        };
    };
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    s1
}

/// Convenience helper: prove a single concrete `code[off..]` byte slice decodes to `inst`
/// by checking 2-byte/3-byte VEX prefix bits directly via `bit_vector`.
pub proof fn lemma_decode_vex3_bin_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    op_byte: u8,
    alu_op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    src2: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        src2 < 16u8,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(3u8, dst, src2),
        (b1 & 0x1fu8) == 1u8 || (b1 & 0x1fu8) == 2u8,
        (b1 & 0x1fu8) == 1u8 ==> spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        (b1 & 0x1fu8) == 2u8 ==> (
            (op_byte == 0x00u8 && alu_op == SimdAluOp::Vpshufb)
            || (op_byte == 0xdcu8 && !is_256 && alu_op == SimdAluOp::Vaesenc)
            || (op_byte == 0xddu8 && !is_256 && alu_op == SimdAluOp::Vaesenclast)
        ),
        (b2 & 0x03u8) == 1u8,
        ((b2 & 0x04u8) != 0u8) == is_256,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1,
        ((b1 & 0x80u8) == 0u8) == (dst >= 8u8),
        ((b1 & 0x20u8) == 0u8) == (src2 >= 8u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
            }),
            5usize,
        )),
{
    let map = b1 & 0x1fu8;
    let vex_r = dst >= 8u8;
    let vex_x = (b1 & 0x40u8) == 0u8;
    let vex_b = src2 >= 8u8;
    let vex_w = (b2 & 0x80u8) != 0u8;
    lemma_decode_vex3_payload(code, off, rip, b1, b2, map, vex_r, vex_x, vex_b, vex_w, src1, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 4, vex_r, vex_x, vex_b, dst, src2);
}

/// Exact-byte helper for `0xC4` VEX3 `SimdBin` with `[base + disp]` (`disp_kind = 0/1/2`).
pub proof fn lemma_decode_vex3_bin_rm_base(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    op_byte: u8,
    alu_op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    base: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        disp_kind != 0u8 || (base != 5u8 && base != 13u8),
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(disp_kind, dst, base),
        disp_kind != 1u8 || code[off + 5] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 5] == (d32 & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
        (b1 & 0x1fu8) == 1u8,
        spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        (b2 & 0x03u8) == 1u8,
        ((b2 & 0x04u8) != 0u8) == is_256,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1,
        ((b1 & 0x80u8) == 0u8) == (dst >= 8u8),
        ((b1 & 0x20u8) == 0u8) == (base >= 8u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: true,
                src2_reg: 0u8,
                src2_mem: MemAddr {
                    base: Some(base),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
            }),
            (5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let vex_r = dst >= 8u8;
    let vex_x = (b1 & 0x40u8) == 0u8;
    let vex_b = base >= 8u8;
    let vex_w = (b2 & 0x80u8) != 0u8;
    lemma_decode_vex3_payload(code, off, rip, b1, b2, 1u8, vex_r, vex_x, vex_b, vex_w, src1, is_256, 1u8);
    if disp_kind == 0u8 {
        lemma_modrm_base_disp0(code, off + 4, vex_r, vex_x, vex_b, dst, base);
    } else if disp_kind == 1u8 {
        lemma_sext_u8_i64_eq(d32 as u8);
        lemma_modrm_base_disp8(code, off + 4, vex_r, vex_x, vex_b, dst, base, (d32 as u8) as i8);
    } else {
        lemma_modrm_base_disp32(code, off + 4, vex_r, vex_x, vex_b, dst, base, d32);
    }
}

/// Exact-byte helper for `0xC4` VEX3 `vmovdqu` load/store `[base + disp]`.
pub proof fn lemma_decode_vex3_vmovdqu_base(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_store: bool,
    b1: u8,
    b2: u8,
    is_256: bool,
    reg: u8,
    base: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        disp_kind != 0u8 || (base != 5u8 && base != 13u8),
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        code[off + 3] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 4] == spec_modrm_byte(disp_kind, reg, base),
        disp_kind != 1u8 || code[off + 5] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 5] == (d32 & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
        (b1 & 0x1fu8) == 1u8,
        (b2 & 0x03u8) == 2u8,
        ((b2 & 0x04u8) != 0u8) == is_256,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8,
        ((b1 & 0x80u8) == 0u8) == (reg >= 8u8),
        ((b1 & 0x20u8) == 0u8) == (base >= 8u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(if is_store {
                SimdInst::VmovdquStore {
                    is_256,
                    dst: MemAddr {
                        base: Some(base),
                        index: None,
                        disp: if disp_kind == 0u8 {
                            0i64
                        } else if disp_kind == 1u8 {
                            spec_sext_u8_to_i64(d32 as u8)
                        } else {
                            spec_sext_u32_to_i64(d32)
                        },
                        rip_rel: false,
                    },
                    src: reg,
                }
            } else {
                SimdInst::VmovdquLoad {
                    is_256,
                    dst: reg,
                    src: MemAddr {
                        base: Some(base),
                        index: None,
                        disp: if disp_kind == 0u8 {
                            0i64
                        } else if disp_kind == 1u8 {
                            spec_sext_u8_to_i64(d32 as u8)
                        } else {
                            spec_sext_u32_to_i64(d32)
                        },
                        rip_rel: false,
                    },
                }
            }),
            (5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let vex_r = reg >= 8u8;
    let vex_x = (b1 & 0x40u8) == 0u8;
    let vex_b = base >= 8u8;
    let vex_w = (b2 & 0x80u8) != 0u8;
    lemma_decode_vex3_payload(code, off, rip, b1, b2, 1u8, vex_r, vex_x, vex_b, vex_w, 0u8, is_256, 2u8);
    if disp_kind == 0u8 {
        lemma_modrm_base_disp0(code, off + 4, vex_r, vex_x, vex_b, reg, base);
    } else if disp_kind == 1u8 {
        lemma_sext_u8_i64_eq(d32 as u8);
        lemma_modrm_base_disp8(code, off + 4, vex_r, vex_x, vex_b, reg, base, (d32 as u8) as i8);
    } else {
        lemma_modrm_base_disp32(code, off + 4, vex_r, vex_x, vex_b, reg, base, d32);
    }
}

/// Exact-byte helper for `0xC4` VEX3 shift-imm (`vpsllq`, `vpsrlq`, `vpsrad`, `vpslld`, `vpsrld`, `vpslldq`, `vpsrldq`).
pub proof fn lemma_decode_vex3_shift_imm(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    op_byte: u8,
    ext_f: u8,
    sh_op: SimdShiftImmOp,
    is_256: bool,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        op_byte == 0x71u8 || op_byte == 0x72u8 || op_byte == 0x73u8,
        ext_f < 8u8,
        spec_vex_shift_op(op_byte, ext_f) == Some(sh_op),
        dst < 16u8,
        src < 16u8,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(3u8, ext_f, src),
        code[off + 5] == imm,
        (b1 & 0x1fu8) == 1u8,
        (b2 & 0x03u8) == 1u8,
        ((b2 & 0x04u8) != 0u8) == is_256,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == dst,
        ((b1 & 0x20u8) == 0u8) == (src >= 8u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShiftImm { op: sh_op, is_256, dst, src, imm }),
            6usize,
        )),
{
    let vex_r = (b1 & 0x80u8) == 0u8;
    let vex_x = (b1 & 0x40u8) == 0u8;
    let vex_b = src >= 8u8;
    let vex_w = (b2 & 0x80u8) != 0u8;
    let reg_f: u8 = if vex_r { (ext_f | 8u8) as u8 } else { ext_f };
    assert(spec_modrm_byte(3u8, ext_f, src) == spec_modrm_byte(3u8, reg_f, src)
        && (reg_f & 7u8) == ext_f
        && reg_f < 16u8
        && (reg_f >= 8u8) == vex_r) by (bit_vector)
        requires
            ext_f < 8u8,
            src < 16u8,
            reg_f == (if vex_r { (ext_f | 8u8) as u8 } else { ext_f });
    lemma_decode_vex3_payload(code, off, rip, b1, b2, 1u8, vex_r, vex_x, vex_b, vex_w, dst, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 4, vex_r, vex_x, vex_b, reg_f, src);
    assert(spec_vex_bin_op_map1_66(op_byte).is_none());
}

/// Exact-byte helper for `0xC4` VEX3 `vpclmulqdq` reg-reg.
pub proof fn lemma_decode_vex3_vpclmulqdq_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    dst: u8,
    src1: u8,
    src2: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        src2 < 16u8,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        code[off + 3] == 0x44u8,
        code[off + 4] == spec_modrm_byte(3u8, dst, src2),
        code[off + 5] == imm,
        (b1 & 0x1fu8) == 3u8,
        (b2 & 0x03u8) == 1u8,
        (b2 & 0x04u8) == 0u8,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1,
        ((b1 & 0x80u8) == 0u8) == (dst >= 8u8),
        ((b1 & 0x20u8) == 0u8) == (src2 >= 8u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBinImm {
                op: SimdBinImmOp::Vpclmulqdq,
                is_256: false,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                imm,
            }),
            6usize,
        )),
{
    let vex_r = dst >= 8u8;
    let vex_x = (b1 & 0x40u8) == 0u8;
    let vex_b = src2 >= 8u8;
    let vex_w = (b2 & 0x80u8) != 0u8;
    lemma_decode_vex3_payload(code, off, rip, b1, b2, 3u8, vex_r, vex_x, vex_b, vex_w, src1, false, 1u8);
    lemma_modrm_reg_reg(code, off + 4, vex_r, vex_x, vex_b, dst, src2);
}

/// Helper: check `vmovd`/`vmovq` (reg -> xmm) step + decode in `C5`/`C4`.
pub proof fn lemma_decode_vex_mov_gpr_to_xmm(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_64: bool,
    dst: u8,
    src_reg: u8,
)
    requires
        0 <= off,
        off + (if is_64 || dst >= 8u8 || src_reg >= 8u8 { 5int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src_reg < 16u8,
        (!is_64 && dst < 8u8 && src_reg < 8u8) ==> (
            code[off] == 0xc5u8
            && code[off + 1] == 0xf9u8
            && code[off + 2] == 0x6eu8
            && code[off + 3] == spec_modrm_byte(3u8, dst, src_reg)
        ),
        (is_64 || dst >= 8u8 || src_reg >= 8u8) ==> (
            code[off] == 0xc4u8
            && code[off + 1] == ((if dst >= 8u8 { 0x61u8 } else { 0xe1u8 }) & (if src_reg >= 8u8 { 0xdfu8 } else { 0xffu8 }))
            && code[off + 2] == (if is_64 { 0xf9u8 } else { 0x79u8 })
            && code[off + 3] == 0x6eu8
            && code[off + 4] == spec_modrm_byte(3u8, dst, src_reg)
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(if is_64 {
                SimdInst::VmovqToXmm { dst, src: RegOrMem::Reg(src_reg) }
            } else {
                SimdInst::VmovdToXmm { dst, src: RegOrMem::Reg(src_reg) }
            }),
            (if is_64 || dst >= 8u8 || src_reg >= 8u8 { 5int } else { 4int }) as usize,
        )),
{
    if !is_64 && dst < 8u8 && src_reg < 8u8 {
        assert(((0xf9u8 & 0x80u8) == 0u8) == false
            && (((0xf9u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
            && ((0xf9u8 & 0x04u8) != 0u8) == false
            && (0xf9u8 & 0x03u8) == 1u8) by (bit_vector);
        lemma_decode_vex2_payload(code, off, rip, 0xf9u8, false, 0u8, false, 1u8);
        lemma_modrm_reg_reg(code, off + 3, false, false, false, dst, src_reg);
    } else {
        let b1 = code[off + 1];
        let b2 = code[off + 2];
        let vex_r = dst >= 8u8;
        let vex_b = src_reg >= 8u8;
        assert((b1 & 0x1fu8) == 1u8
            && ((b1 & 0x80u8) == 0u8) == vex_r
            && ((b1 & 0x40u8) == 0u8) == false
            && ((b1 & 0x20u8) == 0u8) == vex_b) by (bit_vector)
            requires
                vex_r == (dst >= 8u8),
                vex_b == (src_reg >= 8u8),
                b1 == ((if vex_r { 0x61u8 } else { 0xe1u8 }) & (if vex_b { 0xdfu8 } else { 0xffu8 }));
        assert(((b2 & 0x80u8) != 0u8) == is_64
            && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
            && ((b2 & 0x04u8) != 0u8) == false
            && (b2 & 0x03u8) == 1u8) by (bit_vector)
            requires b2 == (if is_64 { 0xf9u8 } else { 0x79u8 });
        lemma_decode_vex3_payload(code, off, rip, b1, b2, 1u8, vex_r, false, vex_b, is_64, 0u8, false, 1u8);
        lemma_modrm_reg_reg(code, off + 4, vex_r, false, vex_b, dst, src_reg);
    }
}

/// Scalar helper: decode + step `sub rsp, imm32` (`48 81 ec <d32>`) or `add rsp, imm32` (`48 81 c4 <d32>`).
pub proof fn lemma_decode_step_addsub_rsp_imm32(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    is_sub: bool,
    imm: u32,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 7 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        imm < 0x8000_0000u32,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x48u8,
        code[off + 1] == 0x81u8,
        code[off + 2] == (if is_sub { 0xecu8 } else { 0xc4u8 }),
        code[off + 3] == (imm & 0xffu32) as u8,
        code[off + 4] == ((imm >> 8u32) & 0xffu32) as u8,
        code[off + 5] == ((imm >> 16u32) & 0xffu32) as u8,
        code[off + 6] == ((imm >> 24u32) & 0xffu32) as u8,
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(7u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, 4u8) == (if is_sub {
            spec_reg64(s0, 4u8).wrapping_sub(imm as u64)
        } else {
            spec_reg64(s0, 4u8).wrapping_add(imm as u64)
        }),
        forall|r: u8| 0 <= r < 16u8 && r != 4u8 ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let op_byte: u8 = if is_sub { 0xecu8 } else { 0xc4u8 };
    let ext_f: u8 = if is_sub { 5u8 } else { 0u8 };
    let bin_op = if is_sub { AluOp::Sub } else { AluOp::Add };
    assert(((op_byte >> 6u8) & 3u8) == 3u8
        && ((op_byte >> 3u8) & 7u8) == ext_f
        && (op_byte & 7u8) == 4u8) by (bit_vector)
        requires
            op_byte == (if is_sub { 0xecu8 } else { 0xc4u8 }),
            ext_f == (if is_sub { 5u8 } else { 0u8 });
    let b0 = code[off + 3];
    let b1 = code[off + 4];
    let b2 = code[off + 5];
    let b3 = code[off + 6];
    assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == imm)
        by (bit_vector)
        requires
            b0 == (imm & 0xffu32) as u8,
            b1 == ((imm >> 8u32) & 0xffu32) as u8,
            b2 == ((imm >> 16u32) & 0xffu32) as u8,
            b3 == ((imm >> 24u32) & 0xffu32) as u8;
    lemma_sext_u32_small_eq(imm);
    let inst = X86Inst::AluBin {
        bin_op,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(4u8),
        src_op: Operand::Imm(imm as u64),
    };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x48u8));
    };
    lemma_modrm_reg_reg(code, off + 2, false, false, false, ext_f, 4u8);
    assert(((0x48u8 & 0x08u8) != 0u8) == true
        && ((0x48u8 & 0x04u8) != 0u8) == false
        && ((0x48u8 & 0x02u8) != 0u8) == false
        && ((0x48u8 & 0x01u8) != 0u8) == false) by (bit_vector);
    assert((5u8 & 7u8) == 5u8 && (0u8 & 7u8) == 0u8) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 7usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(uws_x86_ct::isa::decoder::spec_alu_op_from_code(ext_f) == bin_op);
        assert(uws_x86_ct::isa::decoder::spec_op_width(true, false) == Width::W64);
        assert(uws_x86_ct::isa::decoder::spec_read_imm_for_width(code, off + 3, Width::W64) == Some((imm as u64, (off + 7) as usize)));
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 7usize)));
    let dst_v = spec_reg64(s0, 4u8);
    let s1 = crate::exec_proof::lemma_step_alu_reg_dst(
        code, code_base, ext, s0, 7usize, bin_op, Width::W64, true, 4u8, Operand::Imm(imm as u64),
        imm as u64, None,
    );
    assert(spec_compute_alu(bin_op, Width::W64, dst_v, imm as u64, s0.flags.cf, s0.flags.df).0
        == (if is_sub { dst_v.wrapping_sub(imm as u64) } else { dst_v.wrapping_add(imm as u64) })) by {
        reveal(spec_compute_alu);
    };
    crate::exec_proof::lemma_read_write_reg64_same(
        s0.regs, 4u8,
        if is_sub { dst_v.wrapping_sub(imm as u64) } else { dst_v.wrapping_add(imm as u64) },
    );
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        crate::exec_proof::lemma_read_write_reg64_diff(
            s0.regs, 4u8, r, Width::W64, true,
            if is_sub { dst_v.wrapping_sub(imm as u64) } else { dst_v.wrapping_add(imm as u64) },
        );
    };
    s1
}

/// Scalar helper: decode + step `test r64, r64` (`4d 85 <modrm>` for `r8..r15`).
pub proof fn lemma_decode_step_test_r64_self(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    reg: u8,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        8u8 <= reg && reg < 16u8,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x4du8,
        code[off + 1] == 0x85u8,
        code[off + 2] == spec_modrm_byte(3u8, reg, reg),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(3u64),
        spec_perms_eq(s0, s1),
        s1.flags.zf == (spec_reg64(s0, reg) == 0u64),
        s1.flags.cf == false,
{
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Test,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(reg),
        src_op: Operand::Reg(reg),
    };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x4du8));
    };
    lemma_modrm_reg_reg(code, off + 2, true, false, true, reg, reg);
    assert(((0x4du8 & 0x08u8) != 0u8) == true
        && ((0x4du8 & 0x04u8) != 0u8) == true
        && ((0x4du8 & 0x02u8) != 0u8) == false
        && ((0x4du8 & 0x01u8) != 0u8) == true) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 3usize)));
    let rv = spec_reg64(s0, reg);
    let s1 = crate::exec_proof::lemma_step_cmp_test_reg(
        code, code_base, ext, s0, 3usize, AluOp::Test, Width::W64, true, reg, Operand::Reg(reg), rv,
    );
    assert((rv & rv) == rv && ((rv & 0xffff_ffff_ffff_ffffu64) == rv)) by (bit_vector);
    assert(spec_compute_alu(AluOp::Test, Width::W64, rv, rv, s0.flags.cf, s0.flags.df).1.zf == (rv == 0u64)
        && spec_compute_alu(AluOp::Test, Width::W64, rv, rv, s0.flags.cf, s0.flags.df).1.cf == false) by {
        reveal(spec_compute_alu);
        assert(spec_width_mask(Width::W64) == 0xffff_ffff_ffff_ffffu64);
    };
    s1
}

/// Scalar helper: decode + step `cmp r64, imm` (`49 83 <modrm> <imm8>` or `49 81 <modrm> <imm32>` for `r8..r15`).
pub proof fn lemma_decode_step_cmp_r64_imm(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    reg: u8,
    imm: u32,
    is_imm32: bool,
) -> (s1: SpecConcreteState)
    requires
        0 <= off,
        off + (if is_imm32 { 7int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        8u8 <= reg && reg < 16u8,
        !is_imm32 ==> imm < 128u32,
        is_imm32 ==> imm < 0x8000_0000u32,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x49u8,
        code[off + 1] == (if is_imm32 { 0x81u8 } else { 0x83u8 }),
        code[off + 2] == spec_modrm_byte(3u8, 7u8, reg),
        !is_imm32 ==> code[off + 3] == imm as u8,
        is_imm32 ==> (
            code[off + 3] == (imm & 0xffu32) as u8
            && code[off + 4] == ((imm >> 8u32) & 0xffu32) as u8
            && code[off + 5] == ((imm >> 16u32) & 0xffu32) as u8
            && code[off + 6] == ((imm >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(if is_imm32 { 7u64 } else { 4u64 }),
        spec_perms_eq(s0, s1),
        s1.flags.cf == (spec_reg64(s0, reg) < imm as u64),
        s1.flags.zf == (spec_reg64(s0, reg) == imm as u64),
{
    let inst_len: usize = if is_imm32 { 7usize } else { 4usize };
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Cmp,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(reg),
        src_op: Operand::Imm(imm as u64),
    };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x49u8));
    };
    let m = code[off + 2];
    assert(m == ((3u8 * 64u8 + 7u8 * 8u8 + (reg % 8u8)) as u8));
    assert(((m >> 6u8) & 3u8) == 3u8
        && ((m >> 3u8) & 7u8) == 7u8
        && (((m >> 3u8) & 7u8) | 0u8) == 7u8
        && (7u8 & 7u8) == 7u8
        && ((m & 7u8) | 8u8) == reg) by (bit_vector)
        requires
            8u8 <= reg && reg < 16u8,
            m == ((3u8 * 64u8 + 7u8 * 8u8 + (reg % 8u8)) as u8);
    assert(((0x49u8 & 0x08u8) != 0u8) == true
        && ((0x49u8 & 0x04u8) != 0u8) == false
        && ((0x49u8 & 0x02u8) != 0u8) == false
        && ((0x49u8 & 0x01u8) != 0u8) == true) by (bit_vector);
    assert(spec_decode_modrm(code, off + 2, false, false, true) == Some((7u8, 7u8, RegOrMem::Reg(reg), (off + 3) as usize))) by {
        reveal(spec_decode_modrm);
    };
    if is_imm32 {
        let b0 = code[off + 3];
        let b1 = code[off + 4];
        let b2 = code[off + 5];
        let b3 = code[off + 6];
        assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == imm)
            by (bit_vector)
            requires
                b0 == (imm & 0xffu32) as u8,
                b1 == ((imm >> 8u32) & 0xffu32) as u8,
                b2 == ((imm >> 16u32) & 0xffu32) as u8,
                b3 == ((imm >> 24u32) & 0xffu32) as u8;
        lemma_sext_u32_small_eq(imm);
    } else {
        lemma_sext_u8_i64_eq(imm as u8);
        assert(((imm as u8) as i8) as u64 == imm as u64) by (bit_vector)
            requires imm < 128u32;
    }
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, inst_len))) by {
        reveal(spec_decode_after_prefixes);
        assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off) == Some((0x49u8, (off + 1) as usize)));
        assert(uws_x86_ct::isa::decoder::spec_alu_op_from_code(7u8) == AluOp::Cmp);
        assert(uws_x86_ct::isa::decoder::spec_op_width(true, false) == Width::W64);
        if is_imm32 {
            assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off + 1) == Some((0x81u8, (off + 2) as usize)));
            assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, off + 3) == Some((imm, (off + 7) as usize)));
            assert(uws_x86_ct::isa::decoder::spec_read_imm_for_width(code, off + 3, Width::W64)
                == Some((imm as u64, (off + 7) as usize)));
        } else {
            assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off + 1) == Some((0x83u8, (off + 2) as usize)));
            assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off + 3) == Some((imm as u8, (off + 4) as usize)));
            assert(uws_x86_ct::isa::model::spec_sign_extend((imm as u8) as u64, Width::W8, Width::W64) == imm as u64) by {
                assert(spec_width_mask(Width::W8) == 0xffu64);
                assert(spec_width_sign_bit(Width::W8) == 0x80u64);
                assert(spec_width_mask(Width::W64) == 0xffff_ffff_ffff_ffffu64);
                let v = (imm as u8) as u64;
                assert((v & 0xffu64) == v
                    && (v & 0x80u64) == 0u64
                    && (v & 0xffff_ffff_ffff_ffffu64) == v) by (bit_vector)
                    requires v == (imm as u8) as u64, imm < 128u32;
            };
        }
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, inst_len)));
    let rv = spec_reg64(s0, reg);
    assert(spec_width_mask(Width::W64) == 0xffff_ffff_ffff_ffffu64);
    assert(((imm as u64) & 0xffff_ffff_ffff_ffffu64) == imm as u64) by (bit_vector);
    let s1 = crate::exec_proof::lemma_step_cmp_test_reg(
        code, code_base, ext, s0, inst_len, AluOp::Cmp, Width::W64, true, reg, Operand::Imm(imm as u64), imm as u64,
    );
    assert(spec_compute_alu(AluOp::Cmp, Width::W64, rv, imm as u64, s0.flags.cf, s0.flags.df).1.cf == (rv < imm as u64)
        && spec_compute_alu(AluOp::Cmp, Width::W64, rv, imm as u64, s0.flags.cf, s0.flags.df).1.zf == (rv == imm as u64)) by {
        reveal(spec_compute_alu);
        assert((rv & 0xffff_ffff_ffff_ffffu64) == rv) by (bit_vector);
        assert((rv.wrapping_sub(imm as u64) & 0xffff_ffff_ffff_ffffu64) == rv.wrapping_sub(imm as u64)) by (bit_vector);
    };
    s1
}

/// Scalar helper: decode + step `jcc` rel32 (`0f 8x <rel32>`) or rel8 (`7x <rel8>`).
pub proof fn lemma_decode_step_jcc(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    cc: u8,
    is_rel32: bool,
    rel_u32: u32,
    target_off: int,
    taken: bool,
) -> (s1: SpecConcreteState)
    requires
        cc < 16u8,
        0 <= off,
        off + (if is_rel32 { 6int } else { 2int }) <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        is_rel32 ==> (
            code[off] == 0x0fu8
            && code[off + 1] == (0x80u8 | cc)
            && code[off + 2] == (rel_u32 & 0xffu32) as u8
            && code[off + 3] == ((rel_u32 >> 8u32) & 0xffu32) as u8
            && code[off + 4] == ((rel_u32 >> 16u32) & 0xffu32) as u8
            && code[off + 5] == ((rel_u32 >> 24u32) & 0xffu32) as u8
            && code_base.wrapping_add(off as u64).wrapping_add(6u64).wrapping_add(spec_sext_u32_to_u64(rel_u32))
                == code_base.wrapping_add(target_off as u64)
        ),
        !is_rel32 ==> (
            rel_u32 < 256u32
            && code[off] == (0x70u8 | cc)
            && code[off + 1] == rel_u32 as u8
            && code_base.wrapping_add(off as u64).wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel_u32 as u8))
                == code_base.wrapping_add(target_off as u64)
        ),
        taken == spec_eval_cond(s0.flags, cc),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        spec_perms_eq(s0, s1),
        s1.rip == (if taken {
            code_base.wrapping_add(target_off as u64)
        } else {
            code_base.wrapping_add((off + (if is_rel32 { 6int } else { 2int })) as u64)
        }),
{
    let inst_len: usize = if is_rel32 { 6usize } else { 2usize };
    let target = code_base.wrapping_add(target_off as u64);
    let inst = X86Inst::Jcc { cc, target };
    if is_rel32 {
        assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
            assert(!crate::decode_lemmas::spec_is_prefix(0x0fu8));
        };
        let b0 = code[off + 2];
        let b1 = code[off + 3];
        let b2 = code[off + 4];
        let b3 = code[off + 5];
        assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == rel_u32)
            by (bit_vector)
            requires
                b0 == (rel_u32 & 0xffu32) as u8,
                b1 == ((rel_u32 >> 8u32) & 0xffu32) as u8,
                b2 == ((rel_u32 >> 16u32) & 0xffu32) as u8,
                b3 == ((rel_u32 >> 24u32) & 0xffu32) as u8;
        assert(0x80u8 <= (0x80u8 | cc) && (0x80u8 | cc) <= 0x8fu8 && ((0x80u8 | cc) & 0x0fu8) == cc) by (bit_vector)
            requires cc < 16u8;
        assert(uws_x86_ct::isa::decoder::spec_decode_0f_escape(
            code, off, (off + 1) as usize, s0.rip, false, false, false, false, false, false,
        ) == Some((inst, inst_len))) by {
            reveal(uws_x86_ct::isa::decoder::spec_decode_0f_escape);
            assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off + 1) == Some(((0x80u8 | cc) as u8, (off + 2) as usize)));
            assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, off + 2) == Some((rel_u32, (off + 6) as usize)));
            assert(s0.rip.wrapping_add((((off + 6) as usize as int) - off) as u64).wrapping_add(spec_sext_u32_to_u64(rel_u32)) == target);
            assert(uws_x86_ct::isa::decoder::spec_finish_decode(inst, off, (off + 6) as usize, code.len() as int)
                == Some((inst, 6usize)));
        };
        assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, inst_len))) by {
            reveal(spec_decode_after_prefixes);
            assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off) == Some((0x0fu8, (off + 1) as usize)));
            assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
        };
    } else {
        assert(0x70u8 <= (0x70u8 | cc) && (0x70u8 | cc) <= 0x7fu8 && ((0x70u8 | cc) & 0x0fu8) == cc) by (bit_vector)
            requires cc < 16u8;
        assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
            assert(!crate::decode_lemmas::spec_is_prefix((0x70u8 | cc) as u8));
        };
        assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, inst_len))) by {
            reveal(spec_decode_after_prefixes);
        };
    }
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, inst_len)));
    let s1 = crate::exec_proof::lemma_step_jcc(code, code_base, ext, s0, inst_len, cc, target);
    s1
}

/// Scalar helper: decode + step `jmp` rel32 (`e9 <rel32>`) or rel8 (`eb <rel8>`).
pub proof fn lemma_decode_step_jmp(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    is_rel32: bool,
    rel_u32: u32,
    target_off: int,
) -> (s1: SpecConcreteState)
    requires
        0 <= off,
        off + (if is_rel32 { 5int } else { 2int }) <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        is_rel32 ==> (
            code[off] == 0xe9u8
            && code[off + 1] == (rel_u32 & 0xffu32) as u8
            && code[off + 2] == ((rel_u32 >> 8u32) & 0xffu32) as u8
            && code[off + 3] == ((rel_u32 >> 16u32) & 0xffu32) as u8
            && code[off + 4] == ((rel_u32 >> 24u32) & 0xffu32) as u8
            && code_base.wrapping_add(off as u64).wrapping_add(5u64).wrapping_add(spec_sext_u32_to_u64(rel_u32))
                == code_base.wrapping_add(target_off as u64)
        ),
        !is_rel32 ==> (
            rel_u32 < 256u32
            && code[off] == 0xebu8
            && code[off + 1] == rel_u32 as u8
            && code_base.wrapping_add(off as u64).wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel_u32 as u8))
                == code_base.wrapping_add(target_off as u64)
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        spec_perms_eq(s0, s1),
        s1.rip == code_base.wrapping_add(target_off as u64),
{
    let inst_len: usize = if is_rel32 { 5usize } else { 2usize };
    let target = code_base.wrapping_add(target_off as u64);
    let inst = X86Inst::Jmp { target };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(code[off]));
    };
    if is_rel32 {
        let b0 = code[off + 1];
        let b1 = code[off + 2];
        let b2 = code[off + 3];
        let b3 = code[off + 4];
        assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == rel_u32)
            by (bit_vector)
            requires
                b0 == (rel_u32 & 0xffu32) as u8,
                b1 == ((rel_u32 >> 8u32) & 0xffu32) as u8,
                b2 == ((rel_u32 >> 16u32) & 0xffu32) as u8,
                b3 == ((rel_u32 >> 24u32) & 0xffu32) as u8;
    }
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, inst_len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_high);
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_c0_ff);
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_e0_ff);
        if is_rel32 {
            assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, off + 1) == Some((rel_u32, (off + 5) as usize)));
        }
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, inst_len)));
    crate::exec_proof::lemma_step_jmp(code, code_base, ext, s0, inst_len, target)
}

// ============================================================================
// Additional Shared VEX & Scalar Decode/Step Helpers (AES-CTR / GHASH / ChaCha20)
// ============================================================================

/// Exact-byte helper for `0xC5` VEX2 `SimdBin` with `[rsp + disp]` (`disp_kind = 0/1/2`).
pub proof fn lemma_decode_vex2_bin_rm_rsp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    alu_op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src1 < 16u8,
        spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc5u8,
        code[off + 1] == ((0x81u8 | ((src1 ^ 0x0fu8) << 3u8)) | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == op_byte,
        code[off + 3] == spec_modrm_byte(disp_kind, dst, 4u8),
        code[off + 4] == 0x24u8,
        disp_kind != 1u8 || code[off + 5] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 5] == (d32 & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: true,
                src2_reg: 0u8,
                src2_mem: MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
            }),
            (5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let b1 = code[off + 1];
    assert(((b1 & 0x80u8) == 0u8) == false
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 1u8) by (bit_vector)
        requires
            src1 < 16u8,
            b1 == ((0x81u8 | ((src1 ^ 0x0fu8) << 3u8)) | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, false, src1, is_256, 1u8);
    lemma_modrm_sib_rsp_disp(code, off + 3, false, false, false, dst, disp_kind, d32);
}

/// Exact-byte helper for `0xC4` VEX3 `SimdBin` map 1/2 with `[rsp + disp]` (`disp_kind = 0/1/2`).
pub proof fn lemma_decode_vex3_bin_rm_rsp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    op_byte: u8,
    alu_op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 6 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(disp_kind, dst, 4u8),
        code[off + 5] == 0x24u8,
        disp_kind != 1u8 || code[off + 6] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 6] == (d32 & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 8] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 9] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
        (b1 & 0x1fu8) == 1u8 || (b1 & 0x1fu8) == 2u8,
        (b1 & 0x1fu8) == 1u8 ==> spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        (b1 & 0x1fu8) == 2u8 ==> (op_byte == 0x00u8 && alu_op == SimdAluOp::Vpshufb),
        (b2 & 0x03u8) == 1u8,
        ((b2 & 0x04u8) != 0u8) == is_256,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1,
        ((b1 & 0x80u8) == 0u8) == (dst >= 8u8),
        (b1 & 0x40u8) != 0u8,
        (b1 & 0x20u8) != 0u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: true,
                src2_reg: 0u8,
                src2_mem: MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
            }),
            (6 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let map = b1 & 0x1fu8;
    let vex_r = dst >= 8u8;
    let vex_w = (b2 & 0x80u8) != 0u8;
    lemma_decode_vex3_payload(code, off, rip, b1, b2, map, vex_r, false, false, vex_w, src1, is_256, 1u8);
    lemma_modrm_sib_rsp_disp(code, off + 4, vex_r, false, false, dst, disp_kind, d32);
}

/// Exact-byte helper for `0xC5` VEX2 `vmovdqa` reg-reg (`c5 f9/fd 6f <modrm>`).
pub proof fn lemma_decode_vex2_vmovdqa_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    dst: u8,
    src: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src < 8u8,
        code[off] == 0xc5u8,
        code[off + 1] == (if is_256 { 0xfdu8 } else { 0xf9u8 }),
        code[off + 2] == 0x6fu8,
        code[off + 3] == spec_modrm_byte(3u8, dst, src),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovdqaReg { is_256, dst, src }),
            4usize,
        )),
{
    let b1 = code[off + 1];
    assert(((b1 & 0x80u8) == 0u8) == false
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 1u8) by (bit_vector)
        requires b1 == (if is_256 { 0xfdu8 } else { 0xf9u8 });
    lemma_decode_vex2_payload(code, off, rip, b1, false, 0u8, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 3, false, false, false, dst, src);
}

/// Exact-byte helper for `vmovd`/`vmovq` (mem `[base+disp]` -> xmm) in VEX2 (`0xC5`) or VEX3 (`0xC4`).
pub proof fn lemma_decode_vex_mov_mem_to_xmm(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_vex3: bool,
    is_64: bool,
    dst: u8,
    base: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + (if is_vex3 { 5int } else { 4int })
            + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        disp_kind != 0u8 || (base != 5u8 && base != 13u8),
        disp_kind != 1u8 || d32 < 256u32,
        !is_vex3 ==> (
            dst < 16u8 && base < 8u8
            && code[off] == 0xc5u8
            && code[off + 1] == ((if dst >= 8u8 { 0x78u8 } else { 0xf8u8 }) | (if is_64 { 0x02u8 } else { 0x01u8 }))
            && code[off + 2] == (if is_64 { 0x7eu8 } else { 0x6eu8 })
            && code[off + 3] == spec_modrm_byte(disp_kind, dst, base)
            && (disp_kind != 1u8 || code[off + 4] == d32 as u8)
            && (disp_kind != 2u8 || (
                code[off + 4] == (d32 & 0xffu32) as u8
                && code[off + 5] == ((d32 >> 8u32) & 0xffu32) as u8
                && code[off + 6] == ((d32 >> 16u32) & 0xffu32) as u8
                && code[off + 7] == ((d32 >> 24u32) & 0xffu32) as u8
            ))
        ),
        is_vex3 ==> (
            code[off] == 0xc4u8
            && code[off + 1] == ((if dst >= 8u8 { 0x61u8 } else { 0xe1u8 }) & (if base >= 8u8 { 0xdfu8 } else { 0xffu8 }))
            && code[off + 2] == (if is_64 { 0x7au8 } else { 0x79u8 })
            && code[off + 3] == (if is_64 { 0x7eu8 } else { 0x6eu8 })
            && code[off + 4] == spec_modrm_byte(disp_kind, dst, base)
            && (disp_kind != 1u8 || code[off + 5] == d32 as u8)
            && (disp_kind != 2u8 || (
                code[off + 5] == (d32 & 0xffu32) as u8
                && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
                && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
                && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8
            ))
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(if is_64 {
                SimdInst::VmovqToXmm {
                    dst,
                    src: RegOrMem::Mem(MemAddr {
                        base: Some(base),
                        index: None,
                        disp: if disp_kind == 0u8 {
                            0i64
                        } else if disp_kind == 1u8 {
                            spec_sext_u8_to_i64(d32 as u8)
                        } else {
                            spec_sext_u32_to_i64(d32)
                        },
                        rip_rel: false,
                    }),
                }
            } else {
                SimdInst::VmovdToXmm {
                    dst,
                    src: RegOrMem::Mem(MemAddr {
                        base: Some(base),
                        index: None,
                        disp: if disp_kind == 0u8 {
                            0i64
                        } else if disp_kind == 1u8 {
                            spec_sext_u8_to_i64(d32 as u8)
                        } else {
                            spec_sext_u32_to_i64(d32)
                        },
                        rip_rel: false,
                    }),
                }
            }),
            ((if is_vex3 { 5int } else { 4int })
                + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let vex_r = dst >= 8u8;
    let pp: u8 = if is_64 { 2u8 } else { 1u8 };
    let modrm_off = if is_vex3 { off + 4 } else { off + 3 };
    let vex_b = if is_vex3 { base >= 8u8 } else { false };
    if !is_vex3 {
        let b1 = code[off + 1];
        assert(((b1 & 0x80u8) == 0u8) == vex_r
            && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
            && ((b1 & 0x04u8) != 0u8) == false
            && (b1 & 0x03u8) == pp) by (bit_vector)
            requires
                vex_r == (dst >= 8u8),
                pp == (if is_64 { 2u8 } else { 1u8 }),
                b1 == ((if vex_r { 0x78u8 } else { 0xf8u8 }) | (if is_64 { 0x02u8 } else { 0x01u8 }));
        lemma_decode_vex2_payload(code, off, rip, b1, vex_r, 0u8, false, pp);
    } else {
        let b1 = code[off + 1];
        let b2 = code[off + 2];
        assert((b1 & 0x1fu8) == 1u8
            && ((b1 & 0x80u8) == 0u8) == vex_r
            && ((b1 & 0x40u8) == 0u8) == false
            && ((b1 & 0x20u8) == 0u8) == vex_b) by (bit_vector)
            requires
                vex_r == (dst >= 8u8),
                vex_b == (base >= 8u8),
                b1 == ((if vex_r { 0x61u8 } else { 0xe1u8 }) & (if vex_b { 0xdfu8 } else { 0xffu8 }));
        assert(((b2 & 0x80u8) != 0u8) == false
            && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
            && ((b2 & 0x04u8) != 0u8) == false
            && (b2 & 0x03u8) == pp) by (bit_vector)
            requires
                pp == (if is_64 { 2u8 } else { 1u8 }),
                b2 == (if is_64 { 0x7au8 } else { 0x79u8 });
        lemma_decode_vex3_payload(code, off, rip, b1, b2, 1u8, vex_r, false, vex_b, false, 0u8, false, pp);
    }
    if disp_kind == 0u8 {
        lemma_modrm_base_disp0(code, modrm_off, vex_r, false, vex_b, dst, base);
    } else if disp_kind == 1u8 {
        lemma_sext_u8_i64_eq(d32 as u8);
        lemma_modrm_base_disp8(code, modrm_off, vex_r, false, vex_b, dst, base, (d32 as u8) as i8);
    } else {
        lemma_modrm_base_disp32(code, modrm_off, vex_r, false, vex_b, dst, base, d32);
    }
}

/// Exact-byte helper for `0xC4` VEX3 `vinserti128` reg-reg (`c4 e3 b2 38 <modrm> <imm8>`).
pub proof fn lemma_decode_vex3_vinserti128_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    src1: u8,
    src2: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src1 < 16u8,
        src2 < 8u8,
        code[off] == 0xc4u8,
        code[off + 1] == 0xe3u8,
        code[off + 2] == (0x05u8 | ((src1 ^ 0x0fu8) << 3u8)),
        code[off + 3] == 0x38u8,
        code[off + 4] == spec_modrm_byte(3u8, dst, src2),
        code[off + 5] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBinImm {
                op: SimdBinImmOp::Vinserti128,
                is_256: true,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                imm,
            }),
            6usize,
        )),
{
    let b2 = code[off + 2];
    assert((0xe3u8 & 0x1fu8) == 3u8
        && ((0xe3u8 & 0x80u8) == 0u8) == false
        && ((0xe3u8 & 0x40u8) == 0u8) == false
        && ((0xe3u8 & 0x20u8) == 0u8) == false) by (bit_vector);
    assert(((b2 & 0x80u8) != 0u8) == false
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1
        && ((b2 & 0x04u8) != 0u8) == true
        && (b2 & 0x03u8) == 1u8) by (bit_vector)
        requires
            src1 < 16u8,
            b2 == (0x05u8 | ((src1 ^ 0x0fu8) << 3u8));
    lemma_decode_vex3_payload(code, off, rip, 0xe3u8, b2, 3u8, false, false, false, false, src1, true, 1u8);
    lemma_modrm_reg_reg(code, off + 4, false, false, false, dst, src2);
}

/// Exact-byte helper for `0xC4` VEX3 `vpbroadcastd` reg-reg (`c4 e2 7d 58 <modrm>`).
pub proof fn lemma_decode_vex3_vpbroadcastd_reg(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    dst: u8,
    src: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src < 8u8,
        code[off] == 0xc4u8,
        code[off + 1] == 0xe2u8,
        code[off + 2] == (if is_256 { 0x7du8 } else { 0x79u8 }),
        code[off + 3] == 0x58u8,
        code[off + 4] == spec_modrm_byte(3u8, dst, src),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::Vpbroadcast {
                is_256,
                elem: SimdElemWidth::D32,
                dst,
                src_is_mem: false,
                src_reg: src,
                src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
            }),
            5usize,
        )),
{
    let b2 = code[off + 2];
    assert((0xe2u8 & 0x1fu8) == 2u8
        && ((0xe2u8 & 0x80u8) == 0u8) == false
        && ((0xe2u8 & 0x40u8) == 0u8) == false
        && ((0xe2u8 & 0x20u8) == 0u8) == false) by (bit_vector);
    assert(((b2 & 0x80u8) != 0u8) == false
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b2 & 0x04u8) != 0u8) == is_256
        && (b2 & 0x03u8) == 1u8) by (bit_vector)
        requires b2 == (if is_256 { 0x7du8 } else { 0x79u8 });
    lemma_decode_vex3_payload(code, off, rip, 0xe2u8, b2, 2u8, false, false, false, false, 0u8, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 4, false, false, false, dst, src);
}

/// Exact-byte helper for `0xC4` VEX3 `vpbroadcastd` mem `[base+disp]` (`disp_kind = 0/1`).
pub proof fn lemma_decode_vex3_vpbroadcastd_mem(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    dst: u8,
    base: u8,
    disp_kind: u8,
    d8: u8,
)
    requires
        disp_kind <= 1u8,
        0 <= off,
        off + 5 + (if disp_kind == 0u8 { 0int } else { 1int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        disp_kind != 0u8 || (base != 5u8 && base != 13u8),
        code[off] == 0xc4u8,
        code[off + 1] == (if base >= 8u8 { 0xc2u8 } else { 0xe2u8 }),
        code[off + 2] == (if is_256 { 0x7du8 } else { 0x79u8 }),
        code[off + 3] == 0x58u8,
        code[off + 4] == spec_modrm_byte(disp_kind, dst, base),
        disp_kind != 1u8 || code[off + 5] == d8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::Vpbroadcast {
                is_256,
                elem: SimdElemWidth::D32,
                dst,
                src_is_mem: true,
                src_reg: 0u8,
                src_mem: MemAddr {
                    base: Some(base),
                    index: None,
                    disp: if disp_kind == 0u8 { 0i64 } else { spec_sext_u8_to_i64(d8) },
                    rip_rel: false,
                },
            }),
            (5 + (if disp_kind == 0u8 { 0int } else { 1int })) as usize,
        )),
{
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    let vex_b = base >= 8u8;
    assert((b1 & 0x1fu8) == 2u8
        && ((b1 & 0x80u8) == 0u8) == false
        && ((b1 & 0x40u8) == 0u8) == false
        && ((b1 & 0x20u8) == 0u8) == vex_b) by (bit_vector)
        requires
            vex_b == (base >= 8u8),
            b1 == (if vex_b { 0xc2u8 } else { 0xe2u8 });
    assert(((b2 & 0x80u8) != 0u8) == false
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((b2 & 0x04u8) != 0u8) == is_256
        && (b2 & 0x03u8) == 1u8) by (bit_vector)
        requires b2 == (if is_256 { 0x7du8 } else { 0x79u8 });
    lemma_decode_vex3_payload(code, off, rip, b1, b2, 2u8, false, false, vex_b, false, 0u8, is_256, 1u8);
    if disp_kind == 0u8 {
        lemma_modrm_base_disp0(code, off + 4, false, false, vex_b, dst, base);
    } else {
        lemma_sext_u8_i64_eq(d8);
        lemma_modrm_base_disp8(code, off + 4, false, false, vex_b, dst, base, d8 as i8);
    }
}

/// Scalar helper: decode + step `add/sub r64, imm32` (`49 81 c1/c3/ea <imm32>`) for `r8..r15`.
pub proof fn lemma_decode_step_addsub_r64_imm32(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    reg: u8,
    is_sub: bool,
    imm: u32,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 7 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        8u8 <= reg && reg < 16u8,
        imm < 0x8000_0000u32,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x49u8,
        code[off + 1] == 0x81u8,
        code[off + 2] == spec_modrm_byte(3u8, if is_sub { 5u8 } else { 0u8 }, reg),
        code[off + 3] == (imm & 0xffu32) as u8,
        code[off + 4] == ((imm >> 8u32) & 0xffu32) as u8,
        code[off + 5] == ((imm >> 16u32) & 0xffu32) as u8,
        code[off + 6] == ((imm >> 24u32) & 0xffu32) as u8,
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(7u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, reg) == (if is_sub {
            spec_reg64(s0, reg).wrapping_sub(imm as u64)
        } else {
            spec_reg64(s0, reg).wrapping_add(imm as u64)
        }),
        forall|r: u8| 0 <= r < 16u8 && r != reg ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let ext_f: u8 = if is_sub { 5u8 } else { 0u8 };
    let bin_op = if is_sub { AluOp::Sub } else { AluOp::Add };
    let b0 = code[off + 3];
    let b1 = code[off + 4];
    let b2 = code[off + 5];
    let b3 = code[off + 6];
    assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == imm)
        by (bit_vector)
        requires
            b0 == (imm & 0xffu32) as u8,
            b1 == ((imm >> 8u32) & 0xffu32) as u8,
            b2 == ((imm >> 16u32) & 0xffu32) as u8,
            b3 == ((imm >> 24u32) & 0xffu32) as u8;
    lemma_sext_u32_small_eq(imm);
    let inst = X86Inst::AluBin {
        bin_op,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(reg),
        src_op: Operand::Imm(imm as u64),
    };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x49u8));
    };
    lemma_modrm_reg_reg(code, off + 2, false, false, true, ext_f, reg);
    assert(((0x49u8 & 0x08u8) != 0u8) == true
        && ((0x49u8 & 0x04u8) != 0u8) == false
        && ((0x49u8 & 0x02u8) != 0u8) == false
        && ((0x49u8 & 0x01u8) != 0u8) == true) by (bit_vector);
    assert((5u8 & 7u8) == 5u8 && (0u8 & 7u8) == 0u8) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 7usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(uws_x86_ct::isa::decoder::spec_alu_op_from_code(ext_f) == bin_op);
        assert(uws_x86_ct::isa::decoder::spec_op_width(true, false) == Width::W64);
        assert(uws_x86_ct::isa::decoder::spec_read_imm_for_width(code, off + 3, Width::W64)
            == Some((imm as u64, (off + 7) as usize)));
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 7usize)));
    let dst_v = spec_reg64(s0, reg);
    let new_v = if is_sub { dst_v.wrapping_sub(imm as u64) } else { dst_v.wrapping_add(imm as u64) };
    let s1 = crate::exec_proof::lemma_step_alu_reg_dst(
        code, code_base, ext, s0, 7usize, bin_op, Width::W64, true, reg, Operand::Imm(imm as u64),
        imm as u64, None,
    );
    assert(spec_compute_alu(bin_op, Width::W64, dst_v, imm as u64, s0.flags.cf, s0.flags.df).0 == new_v) by {
        reveal(spec_compute_alu);
    };
    crate::exec_proof::lemma_read_write_reg64_same(s0.regs, reg, new_v);
    assert forall|r: u8| 0 <= r < 16u8 && r != reg implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        crate::exec_proof::lemma_read_write_reg64_diff(s0.regs, reg, r, Width::W64, true, new_v);
    };
    s1
}

/// Scalar helper: decode + step `add r32, imm8` (`83 c0+r imm8`, `r < 8`, `imm8 < 128`).
pub proof fn lemma_decode_step_add_r32_imm8(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    reg: u8,
    imm8: u8,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        reg < 8u8,
        imm8 < 128u8,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x83u8,
        code[off + 1] == spec_modrm_byte(3u8, 0u8, reg),
        code[off + 2] == imm8,
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(3u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, reg) == ((spec_reg64(s0, reg) as u32).wrapping_add(imm8 as u32) as u64),
        forall|r: u8| 0 <= r < 16u8 && r != reg ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Add,
        width: Width::W32,
        has_rex: true,
        dst: RegOrMem::Reg(reg),
        src_op: Operand::Imm(imm8 as u64),
    };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x83u8));
    };
    lemma_modrm_reg_reg(code, off + 1, false, false, false, 0u8, reg);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
        assert((0u8 & 7u8) == 0u8) by (bit_vector);
        assert(uws_x86_ct::isa::decoder::spec_alu_op_from_code(0u8) == AluOp::Add);
        assert(uws_x86_ct::isa::decoder::spec_op_width(false, false) == Width::W32);
        assert(spec_width_mask(Width::W8) == 0xffu64);
        assert(spec_width_sign_bit(Width::W8) == 0x80u64);
        assert(spec_width_mask(Width::W32) == 0xffff_ffffu64);
        assert(uws_x86_ct::isa::model::spec_sign_extend(imm8 as u64, Width::W8, Width::W32) == imm8 as u64)
            by (bit_vector)
            requires imm8 < 128u8;
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 3usize)));
    let rv = spec_reg64(s0, reg);
    let rv32 = rv & 0xffff_ffffu64;
    let new_v = (rv as u32).wrapping_add(imm8 as u32) as u64;
    assert(spec_read_reg_concrete(s0.regs, reg, Width::W32, true) == rv32) by {
        reveal(spec_read_reg_concrete);
        let b = (reg as int) * 8;
        let x0 = s0.regs[b]; let x1 = s0.regs[b + 1]; let x2 = s0.regs[b + 2]; let x3 = s0.regs[b + 3];
        let x4 = s0.regs[b + 4]; let x5 = s0.regs[b + 5]; let x6 = s0.regs[b + 6]; let x7 = s0.regs[b + 7];
        assert(spec_reg_byte_index(reg, Width::W32, true, 0) == b);
        assert(spec_reg_byte_index(reg, Width::W64, true, 0) == b);
        assert(spec_pack_u64(x0, x1, x2, x3, 0u8, 0u8, 0u8, 0u8)
            == (spec_pack_u64(x0, x1, x2, x3, x4, x5, x6, x7) & 0xffff_ffffu64)) by (bit_vector);
    };
    assert((imm8 as u64) & spec_width_mask(Width::W32) == imm8 as u64) by (bit_vector)
        requires imm8 < 128u8;
    let s1 = crate::exec_proof::lemma_step_alu_reg_dst(
        code, code_base, ext, s0, 3usize, AluOp::Add, Width::W32, true, reg, Operand::Imm(imm8 as u64),
        imm8 as u64, None,
    );
    assert(spec_compute_alu(AluOp::Add, Width::W32, rv32, imm8 as u64, s0.flags.cf, s0.flags.df).0 == new_v) by {
        reveal(spec_compute_alu);
        assert(((rv32 & 0xffff_ffffu64).wrapping_add(imm8 as u64) & 0xffff_ffffu64) == new_v) by (bit_vector)
            requires rv32 == (rv & 0xffff_ffffu64), new_v == ((rv as u32).wrapping_add(imm8 as u32) as u64);
    };
    assert((new_v & 0xffff_ffffu64) == new_v) by (bit_vector)
        requires new_v == ((rv as u32).wrapping_add(imm8 as u32) as u64);
    crate::exec_proof::lemma_read_write_reg64_w32_same(s0.regs, reg, new_v);
    assert forall|r: u8| 0 <= r < 16u8 && r != reg implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        crate::exec_proof::lemma_read_write_reg64_diff(s0.regs, reg, r, Width::W32, true, new_v);
    };
    s1
}

/// Scalar helper: decode + step `inc r64` (`48 ff c0+r`, `r < 8`).
pub proof fn lemma_decode_step_inc_r64(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    reg: u8,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        reg < 8u8,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x48u8,
        code[off + 1] == 0xffu8,
        code[off + 2] == spec_modrm_byte(3u8, 0u8, reg),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(3u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, reg) == spec_reg64(s0, reg).wrapping_add(1u64),
        forall|r: u8| 0 <= r < 16u8 && r != reg ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let inst = X86Inst::AluUnary { un_op: UnaryOp::Inc, width: Width::W64, has_rex: true, dst: RegOrMem::Reg(reg) };
    let ft = s0.rip.wrapping_add(3u64);
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x48u8));
    };
    lemma_modrm_reg_reg(code, off + 2, false, false, false, 0u8, reg);
    assert((0u8 & 7u8) == 0u8) by (bit_vector);
    assert(((0x48u8 & 0x08u8) != 0u8) == true
        && ((0x48u8 & 0x04u8) != 0u8) == false
        && ((0x48u8 & 0x02u8) != 0u8) == false
        && ((0x48u8 & 0x01u8) != 0u8) == false) by (bit_vector);
    assert(uws_x86_ct::isa::decoder::spec_decode_primary_e0_ff(
        code, off, 0xffu8, (off + 2) as usize, s0.rip, false, true, true, false, false, false,
    ) == Some((inst, 3usize))) by {
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_e0_ff);
        assert(uws_x86_ct::isa::decoder::spec_op_width(true, false) == Width::W64);
        assert(uws_x86_ct::isa::decoder::spec_finish_decode(inst, off, (off + 3) as usize, code.len() as int)
            == Some((inst, 3usize)));
    };
    assert(uws_x86_ct::isa::decoder::spec_decode_primary_c0_ff(
        code, off, 0xffu8, (off + 2) as usize, s0.rip, false, true, true, false, false, false,
    ) == Some((inst, 3usize))) by {
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_c0_ff);
    };
    assert(uws_x86_ct::isa::decoder::spec_decode_primary_high(
        code, off, 0xffu8, (off + 2) as usize, s0.rip, false, true, true, false, false, false,
    ) == Some((inst, 3usize))) by {
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_high);
    };
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off) == Some((0x48u8, (off + 1) as usize)));
        assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off + 1) == Some((0xffu8, (off + 2) as usize)));
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 3usize)));
    let rv = spec_reg64(s0, reg);
    let new_v = rv.wrapping_add(1u64);
    let (res, f_out) = spec_compute_unary(UnaryOp::Inc, Width::W64, rv, s0.flags);
    assert(res == new_v) by {
        reveal(spec_compute_unary);
        assert((rv & 0xffff_ffff_ffff_ffffu64) == rv) by (bit_vector);
        assert((new_v & 0xffff_ffff_ffff_ffffu64) == new_v) by (bit_vector);
    };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s0.regs, reg, Width::W64, true, new_v),
        flags: f_out,
        rip: ft,
        ..s0
    };
    let raw_obs = spec_obs_base(s0.rip, ft);
    let obs = spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, raw_obs);
    assert(eval_inst_ext_spec(inst, 3u64, ext, s0) == Some((s1, obs))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_alu_unary_spec);
        assert(spec_resolve_rm_concrete(s0, RegOrMem::Reg(reg), Width::W64, ft) == Some((DstLoc::RegLoc(reg), None)));
        assert(spec_read_loc_concrete(s0, DstLoc::RegLoc(reg), Width::W64, true) == Some(rv));
        assert(spec_write_loc_concrete(s0, DstLoc::RegLoc(reg), Width::W64, true, new_v, f_out, ft) == Some(s1)) by {
            reveal(spec_write_loc_concrete);
        };
    };
    crate::exec_proof::lemma_step_bytes_from_decode(code, code_base, ext, s0, inst, 3usize, s1, obs);
    crate::exec_proof::lemma_write_reg_len(s0.regs, reg, Width::W64, true, new_v);
    crate::exec_proof::lemma_read_write_reg64_same(s0.regs, reg, new_v);
    assert forall|r: u8| 0 <= r < 16u8 && r != reg implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        crate::exec_proof::lemma_read_write_reg64_diff(s0.regs, reg, r, Width::W64, true, new_v);
    };
    s1
}

/// Scalar helper: decode + step `inc r32` (`ff c0+r`) or `dec r32` (`ff c8+r`) for `r < 8`.
pub proof fn lemma_decode_step_incdec_r32(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    reg: u8,
    is_dec: bool,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        reg < 8u8,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0xffu8,
        code[off + 1] == spec_modrm_byte(3u8, if is_dec { 1u8 } else { 0u8 }, reg),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(2u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, reg) == (if is_dec {
            (spec_reg64(s0, reg) as u32).wrapping_sub(1u32) as u64
        } else {
            (spec_reg64(s0, reg) as u32).wrapping_add(1u32) as u64
        }),
        s1.flags.zf == (spec_reg64(s1, reg) == 0u64),
        forall|r: u8| 0 <= r < 16u8 && r != reg ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let ext_f: u8 = if is_dec { 1u8 } else { 0u8 };
    let un_op = if is_dec { UnaryOp::Dec } else { UnaryOp::Inc };
    let inst = X86Inst::AluUnary { un_op, width: Width::W32, has_rex: true, dst: RegOrMem::Reg(reg) };
    let ft = s0.rip.wrapping_add(2u64);
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0xffu8));
    };
    lemma_modrm_reg_reg(code, off + 1, false, false, false, ext_f, reg);
    assert((0u8 & 7u8) == 0u8 && (1u8 & 7u8) == 1u8) by (bit_vector);
    assert(uws_x86_ct::isa::decoder::spec_decode_primary_e0_ff(
        code, off, 0xffu8, (off + 1) as usize, s0.rip, false, false, false, false, false, false,
    ) == Some((inst, 2usize))) by {
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_e0_ff);
        assert(uws_x86_ct::isa::decoder::spec_op_width(false, false) == Width::W32);
        assert(uws_x86_ct::isa::decoder::spec_finish_decode(inst, off, (off + 2) as usize, code.len() as int)
            == Some((inst, 2usize)));
    };
    assert(uws_x86_ct::isa::decoder::spec_decode_primary_c0_ff(
        code, off, 0xffu8, (off + 1) as usize, s0.rip, false, false, false, false, false, false,
    ) == Some((inst, 2usize))) by {
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_c0_ff);
    };
    assert(uws_x86_ct::isa::decoder::spec_decode_primary_high(
        code, off, 0xffu8, (off + 1) as usize, s0.rip, false, false, false, false, false, false,
    ) == Some((inst, 2usize))) by {
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_high);
    };
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 2usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off) == Some((0xffu8, (off + 1) as usize)));
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 2usize)));
    let rv = spec_reg64(s0, reg);
    let new_v: u64 = if is_dec { (rv as u32).wrapping_sub(1u32) as u64 } else { (rv as u32).wrapping_add(1u32) as u64 };
    let (res, f_out) = spec_compute_unary(un_op, Width::W32, rv, s0.flags);
    assert(res == new_v && f_out.zf == (new_v == 0u64)) by {
        reveal(spec_compute_unary);
        if is_dec {
            assert(((rv & 0xffff_ffffu64).wrapping_sub(1u64) & 0xffff_ffffu64) == ((rv as u32).wrapping_sub(1u32) as u64))
                by (bit_vector);
        } else {
            assert(((rv & 0xffff_ffffu64).wrapping_add(1u64) & 0xffff_ffffu64) == ((rv as u32).wrapping_add(1u32) as u64))
                by (bit_vector);
        }
    };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s0.regs, reg, Width::W32, true, new_v),
        flags: f_out,
        rip: ft,
        ..s0
    };
    let raw_obs = spec_obs_base(s0.rip, ft);
    let obs = spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, raw_obs);
    assert(eval_inst_ext_spec(inst, 2u64, ext, s0) == Some((s1, obs))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_alu_unary_spec);
        assert(spec_resolve_rm_concrete(s0, RegOrMem::Reg(reg), Width::W32, ft) == Some((DstLoc::RegLoc(reg), None)));
        assert(spec_read_loc_concrete(s0, DstLoc::RegLoc(reg), Width::W32, true)
            == Some(spec_read_reg_concrete(s0.regs, reg, Width::W32, true)));
        assert(spec_read_reg_concrete(s0.regs, reg, Width::W32, true) == (rv & 0xffff_ffffu64)) by {
            reveal(spec_read_reg_concrete);
            let b = (reg as int) * 8;
            let x0 = s0.regs[b]; let x1 = s0.regs[b + 1]; let x2 = s0.regs[b + 2]; let x3 = s0.regs[b + 3];
            let x4 = s0.regs[b + 4]; let x5 = s0.regs[b + 5]; let x6 = s0.regs[b + 6]; let x7 = s0.regs[b + 7];
            assert(spec_reg_byte_index(reg, Width::W32, true, 0) == b);
            assert(spec_reg_byte_index(reg, Width::W64, true, 0) == b);
            assert(spec_pack_u64(x0, x1, x2, x3, 0u8, 0u8, 0u8, 0u8)
                == (spec_pack_u64(x0, x1, x2, x3, x4, x5, x6, x7) & 0xffff_ffffu64)) by (bit_vector);
        };
        assert(spec_compute_unary(un_op, Width::W32, rv & 0xffff_ffffu64, s0.flags) == (res, f_out)) by {
            reveal(spec_compute_unary);
            assert(((rv & 0xffff_ffffu64) & 0xffff_ffffu64) == (rv & 0xffff_ffffu64)) by (bit_vector);
        };
        assert(spec_write_loc_concrete(s0, DstLoc::RegLoc(reg), Width::W32, true, new_v, f_out, ft) == Some(s1)) by {
            reveal(spec_write_loc_concrete);
        };
    };
    crate::exec_proof::lemma_step_bytes_from_decode(code, code_base, ext, s0, inst, 2usize, s1, obs);
    crate::exec_proof::lemma_write_reg_len(s0.regs, reg, Width::W32, true, new_v);
    assert((new_v & 0xffff_ffffu64) == new_v) by (bit_vector)
        requires new_v == (if is_dec { (rv as u32).wrapping_sub(1u32) as u64 } else { (rv as u32).wrapping_add(1u32) as u64 });
    crate::exec_proof::lemma_read_write_reg64_w32_same(s0.regs, reg, new_v);
    assert forall|r: u8| 0 <= r < 16u8 && r != reg implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        crate::exec_proof::lemma_read_write_reg64_diff(s0.regs, reg, r, Width::W32, true, new_v);
    };
    s1
}

/// Scalar helper: decode + step `cmp rax, r64` (`4c 39 c8/d0`, `src_reg >= 8`).
pub proof fn lemma_decode_step_cmp_rax_r64(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    src_reg: u8,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        8u8 <= src_reg && src_reg < 16u8,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0x4cu8,
        code[off + 1] == 0x39u8,
        code[off + 2] == spec_modrm_byte(3u8, src_reg, 0u8),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(3u64),
        spec_perms_eq(s0, s1),
        s1.flags.cf == (spec_reg64(s0, 0u8) < spec_reg64(s0, src_reg)),
        s1.flags.zf == (spec_reg64(s0, 0u8) == spec_reg64(s0, src_reg)),
{
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Cmp,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(0u8),
        src_op: Operand::Reg(src_reg),
    };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x4cu8));
    };
    lemma_modrm_reg_reg(code, off + 2, true, false, false, src_reg, 0u8);
    assert(((0x4cu8 & 0x08u8) != 0u8) == true
        && ((0x4cu8 & 0x04u8) != 0u8) == true
        && ((0x4cu8 & 0x02u8) != 0u8) == false
        && ((0x4cu8 & 0x01u8) != 0u8) == false) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(((0x39u8 >> 3u8) & 7u8) == 7u8 && (0x39u8 & 7u8) == 1u8) by (bit_vector);
        assert(uws_x86_ct::isa::decoder::spec_alu_op_from_code(0x39u8 >> 3u8) == AluOp::Cmp);
        assert(uws_x86_ct::isa::decoder::spec_op_width(true, false) == Width::W64);
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 3usize)));
    let va = spec_reg64(s0, 0u8);
    let vb = spec_reg64(s0, src_reg);
    let s1 = crate::exec_proof::lemma_step_cmp_test_reg(
        code, code_base, ext, s0, 3usize, AluOp::Cmp, Width::W64, true, 0u8, Operand::Reg(src_reg), vb,
    );
    assert(spec_compute_alu(AluOp::Cmp, Width::W64, va, vb, s0.flags.cf, s0.flags.df).1.cf == (va < vb)
        && spec_compute_alu(AluOp::Cmp, Width::W64, va, vb, s0.flags.cf, s0.flags.df).1.zf == (va == vb)) by {
        reveal(spec_compute_alu);
        assert((va & 0xffff_ffff_ffff_ffffu64) == va) by (bit_vector);
        assert((vb & 0xffff_ffff_ffff_ffffu64) == vb) by (bit_vector);
        assert((va.wrapping_sub(vb) & 0xffff_ffff_ffff_ffffu64) == va.wrapping_sub(vb)) by (bit_vector);
    };
    s1
}

/// Scalar helper: decode + step `movzx dst32, byte [base + rax*1]` (`41/45 0f b6 <modrm> <sib>`).
pub proof fn lemma_decode_step_movzx_byte_base_rax(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    dst: u8,
    base: u8,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        dst < 16u8,
        8u8 <= base && base < 16u8 && base != 12u8 && base != 13u8,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        ea == spec_reg64(s0, base).wrapping_add(spec_reg64(s0, 0u8)),
        spec_mem_range_readable(s0, ea, 1),
        code[off] == (if dst >= 8u8 { 0x45u8 } else { 0x41u8 }),
        code[off + 1] == 0x0fu8,
        code[off + 2] == 0xb6u8,
        code[off + 3] == spec_modrm_byte(0u8, dst, 4u8),
        code[off + 4] == ((0u8 << 3u8) | (base & 7u8)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.flags == s0.flags,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(5u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, dst) == (s0.mem[ea] as u64),
        forall|r: u8| 0 <= r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let rex_r = dst >= 8u8;
    let maddr = MemAddr { base: Some(base), index: Some((0u8, 1u8)), disp: 0i64, rip_rel: false };
    let inst = X86Inst::Movzx {
        dst_width: Width::W32,
        src_width: Width::W8,
        src_has_rex: true,
        dst_reg: dst,
        src: RegOrMem::Mem(maddr),
    };
    let ft = s0.rip.wrapping_add(5u64);
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(code[off]));
    };
    let rex_b0 = code[off];
    assert(((rex_b0 & 0x08u8) != 0u8) == false
        && ((rex_b0 & 0x04u8) != 0u8) == rex_r
        && ((rex_b0 & 0x02u8) != 0u8) == false
        && ((rex_b0 & 0x01u8) != 0u8) == true) by (bit_vector)
        requires rex_r == (dst >= 8u8), rex_b0 == (if rex_r { 0x45u8 } else { 0x41u8 });
    assert(((0u8 << 3u8) | (base & 7u8)) == (((0u8 % 8u8) * 8u8) + (base % 8u8)) as u8) by (bit_vector)
        requires base < 16u8;
    lemma_modrm_sib_base_idx_disp(code, off + 3, rex_r, false, true, dst, base, 0u8, 0u8, 0u32);
    assert(uws_x86_ct::isa::decoder::spec_decode_0f_escape(
        code, off, (off + 2) as usize, s0.rip, false, true, false, rex_r, false, true,
    ) == Some((inst, 5usize))) by {
        reveal(uws_x86_ct::isa::decoder::spec_decode_0f_escape);
        reveal(uws_x86_ct::isa::decoder::spec_decode_0f_b0_ff);
        assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off + 2) == Some((0xb6u8, (off + 3) as usize)));
        assert(uws_x86_ct::isa::decoder::spec_op_width(false, false) == Width::W32);
        assert(uws_x86_ct::isa::decoder::spec_finish_decode(inst, off, (off + 5) as usize, code.len() as int)
            == Some((inst, 5usize)));
    };
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 5usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(uws_x86_ct::isa::decoder::spec_read_u8(code, off + 1) == Some((0x0fu8, (off + 2) as usize)));
        assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 5usize)));
    lemma_eval_addr_base_idx_disp(s0, base, 0u8, 0i64, ft);
    lemma_mem_bytes_readable_of_range(s0, ea, 1);
    let b = s0.mem[ea];
    assert(spec_read_mem_concrete(s0, ea, Width::W8) == Some(b as u64)) by {
        reveal(spec_read_mem_concrete);
        assert(spec_mem_range_ok(s0.mem_readable, ea, Width::W8)) by {
            assert((ea as int) + 1 <= u64::MAX as int + 1);
            assert(s0.mem_readable[((ea as nat) + 0nat) as u64]);
            assert(s0.mem_readable[ea]);
        };
        assert(spec_pack_u64(b, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == b as u64) by (bit_vector);
    };
    assert(((b as u64) & spec_width_mask(Width::W8)) == b as u64) by (bit_vector);
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s0.regs, dst, Width::W32, true, b as u64),
        rip: ft,
        ..s0
    };
    let raw_obs = SpecObs { mem_read: Some((ea, 1u8)), ..spec_obs_base(s0.rip, ft) };
    let obs = spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, raw_obs);
    assert(eval_inst_ext_spec(inst, 5u64, ext, s0) == Some((s1, obs))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
    };
    crate::exec_proof::lemma_step_bytes_from_decode(code, code_base, ext, s0, inst, 5usize, s1, obs);
    crate::exec_proof::lemma_write_reg_len(s0.regs, dst, Width::W32, true, b as u64);
    crate::exec_proof::lemma_read_write_reg64_w32_same(s0.regs, dst, b as u64);
    assert(((b as u64) & 0xffff_ffffu64) == b as u64) by (bit_vector);
    assert forall|r: u8| 0 <= r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        crate::exec_proof::lemma_read_write_reg64_diff(s0.regs, dst, r, Width::W32, true, b as u64);
    };
    s1
}

/// Scalar helper: decode + step `xor dl, byte [rsp + rax*1 + disp]` (`32 54 04 <d8>` or `32 94 04 <d32>`).
pub proof fn lemma_decode_step_xor_dl_rsp_rax_disp(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    disp_kind: u8,
    d32: u32,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        disp_kind == 1u8 || disp_kind == 2u8,
        0 <= off,
        off + (if disp_kind == 1u8 { 4int } else { 7int }) <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        disp_kind != 1u8 || d32 < 128u32,
        disp_kind != 2u8 || d32 < 0x8000_0000u32,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        ea == spec_reg64(s0, 4u8).wrapping_add(spec_reg64(s0, 0u8)).wrapping_add(d32 as u64),
        spec_mem_range_readable(s0, ea, 1),
        code[off] == 0x32u8,
        code[off + 1] == spec_modrm_byte(disp_kind, 2u8, 4u8),
        code[off + 2] == 0x04u8,
        disp_kind != 1u8 || code[off + 3] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 3] == (d32 & 0xffu32) as u8
            && code[off + 4] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 5] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.mem == s0.mem,
        s1.rip == s0.rip.wrapping_add(if disp_kind == 1u8 { 4u64 } else { 7u64 }),
        spec_perms_eq(s0, s1),
        (spec_reg64(s1, 2u8) & 0xffu64) == ((spec_reg64(s0, 2u8) & 0xffu64) ^ (s0.mem[ea] as u64)),
        forall|r: u8| 0 <= r < 16u8 && r != 2u8 ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    let inst_len: usize = if disp_kind == 1u8 { 4usize } else { 7usize };
    let maddr = MemAddr { base: Some(4u8), index: Some((0u8, 1u8)), disp: d32 as i64, rip_rel: false };
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Xor,
        width: Width::W8,
        has_rex: false,
        dst: RegOrMem::Reg(2u8),
        src_op: Operand::Mem(maddr),
    };
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x32u8));
    };
    lemma_modrm_sib_base_idx_disp(code, off + 1, false, false, false, 2u8, 4u8, 0u8, disp_kind, d32);
    if disp_kind == 1u8 {
        lemma_sext_u8_i64_eq(d32 as u8);
        assert(((d32 as u8) as i8) as i64 == d32 as i64) by (bit_vector)
            requires d32 < 128u32;
    } else {
        lemma_sext_u32_small_eq(d32);
    }
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, inst_len))) by {
        reveal(spec_decode_after_prefixes);
        assert(((0x32u8 >> 3u8) & 7u8) == 6u8 && (0x32u8 & 7u8) == 2u8) by (bit_vector);
        assert(uws_x86_ct::isa::decoder::spec_alu_op_from_code(0x32u8 >> 3u8) == AluOp::Xor);
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, inst_len)));
    let ft = s0.rip.wrapping_add(inst_len as u64);
    lemma_eval_addr_base_idx_disp(s0, 4u8, 0u8, d32 as i64, ft);
    lemma_mem_bytes_readable_of_range(s0, ea, 1);
    let mb = s0.mem[ea];
    assert(spec_read_mem_concrete(s0, ea, Width::W8) == Some(mb as u64)) by {
        reveal(spec_read_mem_concrete);
        assert(spec_mem_range_ok(s0.mem_readable, ea, Width::W8)) by {
            assert((ea as int) + 1 <= u64::MAX as int + 1);
            assert(s0.mem_readable[((ea as nat) + 0nat) as u64]);
            assert(s0.mem_readable[ea]);
        };
        assert(spec_pack_u64(mb, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == mb as u64) by (bit_vector);
    };
    let rdx0 = spec_reg64(s0, 2u8);
    let old_dl = rdx0 & 0xffu64;
    assert((old_dl & 0xffu64) == old_dl) by (bit_vector)
        requires old_dl == (rdx0 & 0xffu64);
    let mb64: u64 = mb as u64;
    let new_dl = old_dl ^ mb64;
    assert(spec_read_reg_concrete(s0.regs, 2u8, Width::W8, false) == old_dl) by {
        reveal(spec_read_reg_concrete);
        assert(spec_reg_byte_index(2u8, Width::W8, false, 0) == 16);
        assert(spec_reg_byte_index(2u8, Width::W64, true, 0) == 16);
        let b0 = s0.regs[16];
        let b1 = s0.regs[17];
        let b2 = s0.regs[18];
        let b3 = s0.regs[19];
        let b4 = s0.regs[20];
        let b5 = s0.regs[21];
        let b6 = s0.regs[22];
        let b7 = s0.regs[23];
        assert((spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) & 0xffu64) == b0 as u64) by (bit_vector);
        assert(spec_pack_u64(b0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == b0 as u64) by (bit_vector);
    };
    let (res, f_out) = spec_compute_alu(AluOp::Xor, Width::W8, old_dl, mb64, s0.flags.cf, s0.flags.df);
    assert(mb64 <= 0xffu64);
    assert(res == new_dl) by {
        reveal(spec_compute_alu);
        assert(spec_width_mask(Width::W8) == 0xffu64);
        assert(spec_compute_alu(AluOp::Xor, Width::W8, old_dl, mb64, s0.flags.cf, s0.flags.df).0
            == ((old_dl & 0xffu64) ^ (mb64 & 0xffu64)));
        assert((mb64 & 0xffu64) == mb64) by (bit_vector)
            requires mb64 <= 0xffu64;
    };
    let f_eff = ArchFlags { af: ext.undef_flags.af, ..f_out };
    let s1 = SpecConcreteState {
        regs: spec_write_reg_concrete(s0.regs, 2u8, Width::W8, false, new_dl),
        flags: f_eff,
        rip: ft,
        ..s0
    };
    let raw_obs = SpecObs { mem_read: Some((ea, 1u8)), ..spec_obs_base(s0.rip, ft) };
    let obs = spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, raw_obs);
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s0) == Some((s1, obs))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_alu_bin_spec);
        assert(spec_resolve_rm_concrete(s0, RegOrMem::Reg(2u8), Width::W8, ft) == Some((DstLoc::RegLoc(2u8), None)));
        assert(spec_read_operand_concrete(s0, Operand::Mem(maddr), Width::W8, false, ft) == Some((mb64, Some((ea, 1u8)))));
        assert(spec_read_loc_concrete(s0, DstLoc::RegLoc(2u8), Width::W8, false) == Some(old_dl));
        assert(spec_write_loc_concrete(s0, DstLoc::RegLoc(2u8), Width::W8, false, new_dl, f_eff, ft) == Some(s1)) by {
            reveal(spec_write_loc_concrete);
        };
    };
    crate::exec_proof::lemma_step_bytes_from_decode(code, code_base, ext, s0, inst, inst_len, s1, obs);
    crate::exec_proof::lemma_write_reg_len(s0.regs, 2u8, Width::W8, false, new_dl);
    assert((spec_reg64(s1, 2u8) & 0xffu64) == new_dl) by {
        reveal(spec_read_reg_concrete);
        reveal(spec_write_reg_concrete);
        assert((new_dl & 0xffu64) == new_dl) by (bit_vector)
            requires new_dl == (old_dl ^ mb64), mb64 <= 0xffu64, (old_dl & 0xffu64) == old_dl;
        assert(spec_extract_byte(new_dl, 0) == (new_dl & 0xffu64) as u8);
        assert(spec_reg_byte_index(2u8, Width::W8, false, 0) == 16);
        assert(s1.regs[16] == (new_dl & 0xffu64) as u8);
        let b0 = s1.regs[16];
        let b1 = s1.regs[17];
        let b2 = s1.regs[18];
        let b3 = s1.regs[19];
        let b4 = s1.regs[20];
        let b5 = s1.regs[21];
        let b6 = s1.regs[22];
        let b7 = s1.regs[23];
        assert((spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) & 0xffu64) == b0 as u64) by (bit_vector);
        assert((new_dl & 0xffu64) as u8 as u64 == new_dl) by (bit_vector)
            requires (new_dl & 0xffu64) == new_dl;
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 2u8 implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        crate::exec_proof::lemma_read_write_reg64_diff(s0.regs, 2u8, r, Width::W8, false, new_dl);
    };
    s1
}

/// Scalar helper: decode + step `mov byte [base + rax*1], dl` (`41 88 14 03` for `r11`).
pub proof fn lemma_decode_step_mov_byte_r11_rax_dl(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        ea == spec_reg64(s0, 11u8).wrapping_add(spec_reg64(s0, 0u8)),
        spec_mem_range_writable(s0, ea, 1),
        code[off] == 0x41u8,
        code[off + 1] == 0x88u8,
        code[off + 2] == 0x14u8,
        code[off + 3] == 0x03u8,
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.ymm == s0.ymm,
        s1.rip == s0.rip.wrapping_add(4u64),
        spec_perms_eq(s0, s1),
        s1.mem == s0.mem.insert(ea, (spec_reg64(s0, 2u8) & 0xffu64) as u8),
{
    let maddr = MemAddr { base: Some(11u8), index: Some((0u8, 1u8)), disp: 0i64, rip_rel: false };
    let inst = X86Inst::Mov {
        width: Width::W8,
        has_rex: true,
        dst: RegOrMem::Mem(maddr),
        src_op: Operand::Reg(2u8),
    };
    let ft = s0.rip.wrapping_add(4u64);
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x41u8));
    };
    assert(((0x41u8 & 0x08u8) != 0u8) == false
        && ((0x41u8 & 0x04u8) != 0u8) == false
        && ((0x41u8 & 0x02u8) != 0u8) == false
        && ((0x41u8 & 0x01u8) != 0u8) == true) by (bit_vector);
    lemma_modrm_sib_base_idx_disp(code, off + 2, false, false, true, 2u8, 11u8, 0u8, 0u8, 0u32);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 4usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_high);
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 4usize)));
    lemma_eval_addr_base_idx_disp(s0, 11u8, 0u8, 0i64, ft);
    let dl = (spec_reg64(s0, 2u8) & 0xffu64) as u8;
    assert(spec_read_reg_concrete(s0.regs, 2u8, Width::W8, true) == dl as u64) by {
        reveal(spec_read_reg_concrete);
        let b0 = s0.regs[16];
        let b1 = s0.regs[17];
        let b2 = s0.regs[18];
        let b3 = s0.regs[19];
        let b4 = s0.regs[20];
        let b5 = s0.regs[21];
        let b6 = s0.regs[22];
        let b7 = s0.regs[23];
        assert((spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) & 0xffu64) == b0 as u64) by (bit_vector);
        assert(spec_pack_u64(b0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == b0 as u64) by (bit_vector);
    };
    let s1 = SpecConcreteState { mem: s0.mem.insert(ea, dl), rip: ft, ..s0 };
    let raw_obs = SpecObs { mem_write: Some((ea, 1u8)), ..spec_obs_base(s0.rip, ft) };
    let obs = spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, raw_obs);
    assert(eval_inst_ext_spec(inst, 4u64, ext, s0) == Some((s1, obs))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
        reveal(spec_write_mem_concrete);
        assert(spec_mem_range_ok(s0.mem_writable, ea, Width::W8)) by {
            assert((ea as int) + 1 <= u64::MAX as int + 1);
            assert(s0.mem_writable[((ea as nat) + 0nat) as u64]);
            assert(s0.mem_writable[ea]);
        };
        assert(spec_extract_byte(dl as u64, 0) == dl) by (bit_vector);
        assert(spec_read_operand_concrete(s0, Operand::Reg(2u8), Width::W8, true, ft) == Some((dl as u64, None)));
        assert(spec_write_mem_concrete(s0, ea, Width::W8, dl as u64) == Some(s0.mem.insert(ea, dl)));
    };
    crate::exec_proof::lemma_step_bytes_from_decode(code, code_base, ext, s0, inst, 4usize, s1, obs);
    s1
}

/// Scalar helper: decode + step `mov byte [rsp + rax*1 + 0xa0], r10b` (`44 88 94 04 a0 00 00 00`).
pub proof fn lemma_decode_step_mov_byte_rsp_rax_d32_r10b(
    code: Seq<u8>,
    code_base: u64,
    off: int,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    d32: u32,
    ea: u64,
) -> (s1: SpecConcreteState)
    requires
        0 <= off && off + 8 <= code.len(),
        code.len() <= usize::MAX as int,
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        d32 < 0x8000_0000u32,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(off as u64),
        ea == spec_reg64(s0, 4u8).wrapping_add(spec_reg64(s0, 0u8)).wrapping_add(d32 as u64),
        spec_mem_range_writable(s0, ea, 1),
        code[off] == 0x44u8,
        code[off + 1] == 0x88u8,
        code[off + 2] == 0x94u8,
        code[off + 3] == 0x04u8,
        code[off + 4] == (d32 & 0xffu32) as u8,
        code[off + 5] == ((d32 >> 8u32) & 0xffu32) as u8,
        code[off + 6] == ((d32 >> 16u32) & 0xffu32) as u8,
        code[off + 7] == ((d32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs,
        s1.flags == s0.flags,
        s1.ymm == s0.ymm,
        s1.rip == s0.rip.wrapping_add(8u64),
        spec_perms_eq(s0, s1),
        s1.mem == s0.mem.insert(ea, (spec_reg64(s0, 10u8) & 0xffu64) as u8),
{
    let maddr = MemAddr { base: Some(4u8), index: Some((0u8, 1u8)), disp: d32 as i64, rip_rel: false };
    let inst = X86Inst::Mov {
        width: Width::W8,
        has_rex: true,
        dst: RegOrMem::Mem(maddr),
        src_op: Operand::Reg(10u8),
    };
    let ft = s0.rip.wrapping_add(8u64);
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false) == (off, false, false, false, false)) by {
        assert(!crate::decode_lemmas::spec_is_prefix(0x44u8));
    };
    assert(((0x44u8 & 0x08u8) != 0u8) == false
        && ((0x44u8 & 0x04u8) != 0u8) == true
        && ((0x44u8 & 0x02u8) != 0u8) == false
        && ((0x44u8 & 0x01u8) != 0u8) == false) by (bit_vector);
    lemma_sext_u32_small_eq(d32);
    lemma_modrm_sib_base_idx_disp(code, off + 2, true, false, false, 10u8, 4u8, 0u8, 2u8, d32);
    assert(spec_decode_after_prefixes(code, off, off, s0.rip, false, false) == Some((inst, 8usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(uws_x86_ct::isa::decoder::spec_decode_primary_high);
    };
    assert(spec_decode_x86_64(code, off, s0.rip) == Some((inst, 8usize)));
    lemma_eval_addr_base_idx_disp(s0, 4u8, 0u8, d32 as i64, ft);
    let r10b = (spec_reg64(s0, 10u8) & 0xffu64) as u8;
    assert(spec_read_reg_concrete(s0.regs, 10u8, Width::W8, true) == r10b as u64) by {
        reveal(spec_read_reg_concrete);
        let b0 = s0.regs[80];
        let b1 = s0.regs[81];
        let b2 = s0.regs[82];
        let b3 = s0.regs[83];
        let b4 = s0.regs[84];
        let b5 = s0.regs[85];
        let b6 = s0.regs[86];
        let b7 = s0.regs[87];
        assert((spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) & 0xffu64) == b0 as u64) by (bit_vector);
        assert(spec_pack_u64(b0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == b0 as u64) by (bit_vector);
    };
    let s1 = SpecConcreteState { mem: s0.mem.insert(ea, r10b), rip: ft, ..s0 };
    let raw_obs = SpecObs { mem_write: Some((ea, 1u8)), ..spec_obs_base(s0.rip, ft) };
    let obs = spec_attach_sink_obs_concrete(s0.mem_sink, s1.mem, raw_obs);
    assert(eval_inst_ext_spec(inst, 8u64, ext, s0) == Some((s1, obs))) by {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_mov_basic_spec);
        reveal(spec_write_loc_concrete);
        reveal(spec_write_mem_concrete);
        assert(spec_mem_range_ok(s0.mem_writable, ea, Width::W8)) by {
            assert((ea as int) + 1 <= u64::MAX as int + 1);
            assert(s0.mem_writable[((ea as nat) + 0nat) as u64]);
            assert(s0.mem_writable[ea]);
        };
        assert(spec_extract_byte(r10b as u64, 0) == r10b) by (bit_vector);
        assert(spec_read_operand_concrete(s0, Operand::Reg(10u8), Width::W8, true, ft) == Some((r10b as u64, None)));
        assert(spec_write_mem_concrete(s0, ea, Width::W8, r10b as u64) == Some(s0.mem.insert(ea, r10b)));
    };
    crate::exec_proof::lemma_step_bytes_from_decode(code, code_base, ext, s0, inst, 8usize, s1, obs);
    s1
}

/// Exact-byte helper for `0xC4` VEX3 `vpshufd` reg-reg (`c4 41/c1 79/7d 70 <modrm> <imm8>`).
pub proof fn lemma_decode_vex3_vpshufd_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    is_256: bool,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        code[off + 3] == 0x70u8,
        code[off + 4] == spec_modrm_byte(3u8, dst, src),
        code[off + 5] == imm,
        (b1 & 0x1fu8) == 1u8,
        (b2 & 0x03u8) == 1u8,
        ((b2 & 0x04u8) != 0u8) == is_256,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8,
        ((b1 & 0x80u8) == 0u8) == (dst >= 8u8),
        ((b1 & 0x20u8) == 0u8) == (src >= 8u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShuffleImm {
                op: SimdShuffleImmOp::Vpshufd,
                is_256,
                dst,
                src_is_mem: false,
                src_reg: src,
                src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                imm,
            }),
            6usize,
        )),
{
    let vex_r = dst >= 8u8;
    let vex_x = (b1 & 0x40u8) == 0u8;
    let vex_b = src >= 8u8;
    let vex_w = (b2 & 0x80u8) != 0u8;
    lemma_decode_vex3_payload(code, off, rip, b1, b2, 1u8, vex_r, vex_x, vex_b, vex_w, 0u8, is_256, 1u8);
    lemma_modrm_reg_reg(code, off + 4, vex_r, vex_x, vex_b, dst, src);
}

/// Exact-byte helper for `0xC4` VEX3 `vextracti128` reg-reg (`c4 e3 7d 39 <modrm> <imm8>`).
pub proof fn lemma_decode_vex3_vextracti128_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src < 8u8,
        code[off] == 0xc4u8,
        code[off + 1] == 0xe3u8,
        code[off + 2] == 0x7du8,
        code[off + 3] == 0x39u8,
        code[off + 4] == spec_modrm_byte(3u8, src, dst),
        code[off + 5] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::Vextracti128 {
                dst_is_mem: false,
                dst_reg: dst,
                dst_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
                src,
                imm,
            }),
            6usize,
        )),
{
    assert((0xe3u8 & 0x1fu8) == 3u8
        && ((0xe3u8 & 0x80u8) == 0u8) == false
        && ((0xe3u8 & 0x40u8) == 0u8) == false
        && ((0xe3u8 & 0x20u8) == 0u8) == false) by (bit_vector);
    assert(((0x7du8 & 0x80u8) != 0u8) == false
        && (((0x7du8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((0x7du8 & 0x04u8) != 0u8) == true
        && (0x7du8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex3_payload(code, off, rip, 0xe3u8, 0x7du8, 3u8, false, false, false, false, 0u8, true, 1u8);
    lemma_modrm_reg_reg(code, off + 4, false, false, false, src, dst);
}

} // verus!
