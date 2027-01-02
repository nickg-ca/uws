//! Verus machine-code functional-equivalence proof for `uws_ghash_update_padded_pclmul`
//! (`1,393` bytes, 4-block aggregated `VPCLMULQDQ` + 1-block loop + tail zero-pad loop)
//! directly over `uws-x86-ct`.
//!
//! Matches `uws_tls::simd_aead::ghash_update_padded_pclmul`:
//! - Requires valid win64 ABI entry (`rcx = h`, `rdx = state`, `r8 = data`, `r9 = len`).
//! - Quantifies over arbitrary `exts: Seq<ExtStepInput>` (`exts.len() >= spec_ghash_steps(len)`).
//! - Proves `(spec_read_u64_be(state_out, 0), spec_read_u64_be(state_out, 8))`
//!   `== spec_ghash_update_padded(y_hi, y_lo, h_hi, h_lo, data)`.
//! - Proves win64 ABI postconditions: `rsp == entry_rsp + 8`, `rip == ret_addr`,
//!   callee-saved GPRs preserved, `XMM6..XMM15[127:0]` preserved,
//!   `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` zeroed (`ymm_volatile_zeroed`),
//!   16-byte tail scratch at `[entry_rsp - 24, entry_rsp - 8)` zeroed when `len % 16 != 0`,
//!   and memory framing outside `[state_ptr, state_ptr + 16) ∪ [entry_rsp - 184, entry_rsp)`.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::{
    lemma_decode_addsub_r64_imm8, lemma_decode_mov_abs_ri64, lemma_decode_mov_ri32,
    lemma_decode_ret, lemma_decode_xor_rr32, spec_modrm_byte,
};
use crate::exec_proof::{
    REG_R10, REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDX, REG_RSP, lemma_exec_seq, lemma_exec_snoc,
    lemma_mem_eq_outside_mono, lemma_mem_eq_outside_trans, lemma_mem_range_readable_subrange,
    lemma_mem_range_writable_subrange, lemma_read_write_reg64_diff, lemma_read_write_reg64_same,
    lemma_read_write_reg64_w32_same, lemma_step_alu_reg_dst, lemma_step_mov_ri, lemma_step_ret,
    spec_exec_n, spec_exec_n_from, spec_mem_bytes, spec_mem_eq_outside, spec_mem_range_readable,
    spec_mem_range_writable, spec_perms_eq, spec_ranges_disjoint, spec_read_u64_mem, spec_reg64,
    spec_win64_entry, win64_callee_saved_gprs_eq, win64_callee_saved_xmm_eq, ymm_upper_zeroed,
    ymm_volatile_zeroed,
};
use crate::kernel_bytes::UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES;
use crate::simd_exec_aead::{
    lemma_decode_step_addsub_rsp_imm32, lemma_decode_step_cmp_r64_imm,
    lemma_decode_step_cmp_rax_r64, lemma_decode_step_inc_r64, lemma_decode_step_jcc,
    lemma_decode_step_jmp, lemma_decode_step_mov_byte_rsp_rax_d32_r10b,
    lemma_decode_step_movzx_byte_base_rax, lemma_decode_step_test_r64_self,
    lemma_decode_vex2_bin_rr, lemma_decode_vex2_shift_imm, lemma_decode_vex2_vmovdqu_load_base,
    lemma_decode_vex2_vmovdqu_load_rsp, lemma_decode_vex2_vmovdqu_store_base,
    lemma_decode_vex2_vmovdqu_store_rsp, lemma_decode_vex2_vpshufd_rr, lemma_decode_vex3_bin_rr,
    lemma_decode_vex3_shift_imm, lemma_decode_vex3_vmovdqu_base, lemma_decode_vex3_vpclmulqdq_rr, lemma_decode_vex3_vpshufd_rr,
    lemma_decode_vex_mov_gpr_to_xmm, lemma_decode_vzeroupper, lemma_mem_bytes_eq_of_outside,
    lemma_mem_eq_outside_write_vec, lemma_mem_range_no_sink_subrange, lemma_sext_u32_small_eq,
    lemma_read_write_xmm_same_128, lemma_read_write_ymm_diff, lemma_read_write_ymm_same,
    lemma_step_simd_bin_imm_rr, lemma_step_simd_bin_rr, lemma_step_simd_shift_imm,
    lemma_step_simd_shuffle_imm_rr, lemma_step_vmovd_to_xmm_reg, lemma_step_vmovdqu_load,
    lemma_step_vmovdqu_store, lemma_step_vmovq_to_xmm_reg, lemma_step_vzeroupper,
    lemma_write_ymm_preserves_other_xmm, spec_mem_range_writable_ns, spec_pad_zero_32, spec_xmm,
    spec_ymm,
};
use uws_tls::aead::aes128_gcm::{
    spec_ghash_bit, spec_ghash_mul, spec_ghash_mul_from, spec_ghash_shift_v,
    spec_ghash_update_from, spec_ghash_update_padded,
};
use uws_tls::aead::spec_read_u64_be;
use uws_x86_ct::isa::decoder::spec_sext_u8_to_i64;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdBinImmOp, SimdShiftImmOp, SimdShuffleImmOp, spec_clmul64, spec_clmul64_iter,
    spec_eval_simd_bin, spec_eval_simd_bin_imm, spec_eval_simd_shift_imm,
    spec_eval_simd_shuffle_imm, spec_get_u32_le, spec_get_u64_le, spec_u32_byte, spec_u64_byte,
    spec_write_ymm_concrete, spec_zero_upper_32,
};

pub const GHASH_LEN: usize = 1393;

/// Exact instruction count executed by `uws_ghash_update_padded_pclmul` for input length `len`.
pub open spec fn spec_ghash_steps(len: nat) -> nat {
    if len == 0 {
        32
    } else {
        let pre = if len >= 64 { 85nat + (len / 64) * 70 + 2 } else { 0nat };
        let r4 = if len >= 64 { len % 64 } else { len };
        let q1 = r4 / 16;
        let rem = r4 % 16;
        let tail = if rem == 0 { 2nat } else { 31nat + 5nat * rem };
        37 + pre + q1 * 28 + 2 + tail + 3 + 19
    }
}

/// Two-range memory framing helper: `m1` agrees with `m0` outside `[a1, a1+n1) ∪ [a2, a2+n2)`.
pub open spec fn spec_mem_eq_outside2(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    a1: u64,
    n1: nat,
    a2: u64,
    n2: nat,
) -> bool {
    forall|a: u64|
        !((a1 as int) <= (a as int) && (a as int) < (a1 as int) + (n1 as int))
            && !((a2 as int) <= (a as int) && (a as int) < (a2 as int) + (n2 as int))
            ==> m1[a] == m0[a]
}

// ============================================================================
// Reflected GF(2^128) Polynomial Representation & Gueron Equivalence Proofs
// ============================================================================

/// Represent a 128-bit GHASH element in reflected XMM order: `(q0 = lo = BE[8..16], q1 = hi = BE[0..8])`.
pub open spec fn spec_pair_to_xmm(q0: u64, q1: u64) -> Seq<u8> {
    Seq::new(16, |i: int| if i < 8 { spec_u64_byte(q0, i) } else { spec_u64_byte(q1, i - 8) })
}

pub open spec fn spec_bswap128_mask() -> Seq<u8> {
    Seq::new(16, |i: int| (15 - i) as u8)
}

pub open spec fn spec_poly_const_pair() -> (u64, u64) {
    (1u64, 0xc200_0000_0000_0000u64)
}

pub open spec fn spec_bit128(lo: u64, hi: u64, k: int) -> bool {
    if k < 0 || k >= 128 {
        false
    } else if k < 64 {
        ((lo >> (k as u64)) & 1u64) != 0u64
    } else {
        ((hi >> ((k - 64) as u64)) & 1u64) != 0u64
    }
}

pub open spec fn spec_bit64(x: u64, k: int) -> bool {
    if k < 0 || k >= 64 {
        false
    } else {
        ((x >> (k as u64)) & 1u64) != 0u64
    }
}

pub open spec fn spec_bit256(p: (u64, u64, u64, u64), k: int) -> bool {
    if k < 0 || k >= 256 {
        false
    } else if k < 64 {
        spec_bit64(p.0, k)
    } else if k < 128 {
        spec_bit64(p.1, k - 64)
    } else if k < 192 {
        spec_bit64(p.2, k - 128)
    } else {
        spec_bit64(p.3, k - 192)
    }
}

/// XOR of `bool` (addition in `F_2`).
pub open spec fn spec_bxor(a: bool, b: bool) -> bool {
    a != b
}

/// Fold XOR of `f(0) ^ f(1) ^ ... ^ f(n-1)`.
pub open spec fn spec_xor_range(f: spec_fn(int) -> bool, n: nat) -> bool
    decreases n,
{
    if n == 0 {
        false
    } else {
        spec_bxor(spec_xor_range(f, (n - 1) as nat), f((n - 1) as int))
    }
}

/// One bit of carryless 64x64 multiplication `a * b` in `F_2[t]`.
pub open spec fn spec_clmul64_bit(a: u64, b: u64, k: int) -> bool {
    if k < 0 || k >= 128 {
        false
    } else {
        spec_xor_range(|i: int| spec_bit64(a, i) && spec_bit64(b, k - i), 64)
    }
}

/// One step of Gueron pre-shift `prep(v) = t * v mod R_ref(t)` on `(lo, hi)`.
pub open spec fn spec_ghash_prep(v: (u64, u64)) -> (u64, u64) {
    let (lo, hi) = v;
    let carry = lo >> 63u64;
    let slo = lo << 1u64;
    let shi = (hi << 1u64) | carry;
    if (hi & 0x8000_0000_0000_0000u64) != 0u64 {
        (slo ^ 1u64, shi ^ 0xc200_0000_0000_0000u64)
    } else {
        (slo, shi)
    }
}

/// One step of 64-bit reflected reduction: replaces `(lo0, lo1)` with `t^{-64} * (lo0 + lo1*t^64) mod R_ref`.
pub open spec fn spec_ghash_reduce64(lo: (u64, u64)) -> (u64, u64) {
    let (p_lo, p_hi) = spec_clmul64(lo.0, 0xc200_0000_0000_0000u64);
    (lo.1 ^ p_lo, lo.0 ^ p_hi)
}

/// Full Gueron 2-step reduction of `(lo, mid, hi)` (where `lo, mid, hi` are 128-bit `(u64, u64)`).
pub open spec fn spec_ghash_reduce_parts(lo: (u64, u64), mid: (u64, u64), hi: (u64, u64)) -> (u64, u64) {
    let lo_c = (lo.0, lo.1 ^ mid.0);
    let hi_c = (hi.0 ^ mid.1, hi.1);
    let r1 = spec_ghash_reduce64(lo_c);
    let r2 = spec_ghash_reduce64(r1);
    (hi_c.0 ^ r2.0, hi_c.1 ^ r2.1)
}

/// Full 128x128 carryless product `(p0, p1, p2, p3)` in `F_2[t]` via Karatsuba.
pub open spec fn spec_kmul_parts(a: (u64, u64), b: (u64, u64)) -> ((u64, u64), (u64, u64), (u64, u64)) {
    let lo = spec_clmul64(a.0, b.0);
    let hi = spec_clmul64(a.1, b.1);
    let m0 = spec_clmul64(a.1 ^ a.0, b.1 ^ b.0);
    let mid = ((lo.0 ^ hi.0) ^ m0.0, (lo.1 ^ hi.1) ^ m0.1);
    (lo, mid, hi)
}

pub open spec fn spec_parts_to_256(lo: (u64, u64), mid: (u64, u64), hi: (u64, u64)) -> (u64, u64, u64, u64) {
    (lo.0, lo.1 ^ mid.0, hi.0 ^ mid.1, hi.1)
}

/// Bitwise polynomial multiplication of two 128-bit elements in `F_2[t]` (degree `<= 254`).
pub open spec fn spec_clmul128_bit(a: (u64, u64), b: (u64, u64), k: int) -> bool {
    if k < 0 || k >= 256 {
        false
    } else {
        spec_xor_range(|i: int| spec_bit128(a.0, a.1, i) && spec_bit128(b.0, b.1, k - i), 128)
    }
}

/// Multiply a 128-bit polynomial by `t^n` modulo `R_ref(t) = t^128 + t^127 + t^126 + t^121 + 1`.
pub open spec fn spec_ghash_prep_n(v: (u64, u64), n: nat) -> (u64, u64)
    decreases n,
{
    if n == 0 {
        v
    } else {
        spec_ghash_prep(spec_ghash_prep_n(v, (n - 1) as nat))
    }
}

/// Exact reflected-basis `GF(2^128)` evaluation of a 256-bit polynomial `p`:
/// `sum_{k=0..255} p[k] * t^k mod R_ref(t)`.
pub open spec fn spec_eval_poly256_mod(p: (u64, u64, u64, u64), k: nat) -> (u64, u64)
    decreases k,
{
    if k == 0 {
        (0u64, 0u64)
    } else {
        let prev = spec_eval_poly256_mod(p, (k - 1) as nat);
        let term = if spec_bit256(p, (k - 1) as int) {
            spec_ghash_prep_n((1u64, 0u64), (k - 1) as nat)
        } else {
            (0u64, 0u64)
        };
        (prev.0 ^ term.0, prev.1 ^ term.1)
    }
}

/// Reduction of a 256-bit polynomial `(p0, p1, p2, p3)` by `spec_ghash_reduce64` twice + XOR `p2, p3`.
pub open spec fn spec_reduce_256(p: (u64, u64, u64, u64)) -> (u64, u64) {
    let r1 = spec_ghash_reduce64((p.0, p.1));
    let r2 = spec_ghash_reduce64(r1);
    (p.2 ^ r2.0, p.3 ^ r2.1)
}

/// `shift_v` in `(lo, hi)` coordinate order (inverse of `prep`!).
pub open spec fn spec_ghash_shift_v_pair(v: (u64, u64)) -> (u64, u64) {
    let (nh, nl) = spec_ghash_shift_v(v.1, v.0);
    (nl, nh)
}

proof fn lemma_xor_range_congr(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, n: nat)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == #[trigger] g(i),
    ensures
        spec_xor_range(f, n) == spec_xor_range(g, n),
    decreases n,
{
    if n > 0 {
        lemma_xor_range_congr(f, g, (n - 1) as nat);
    }
}

proof fn lemma_xor_range_zero(f: spec_fn(int) -> bool, n: nat)
    requires
        forall|i: int| 0 <= i < n ==> !#[trigger] f(i),
    ensures
        spec_xor_range(f, n) == false,
    decreases n,
{
    if n > 0 {
        lemma_xor_range_zero(f, (n - 1) as nat);
    }
}

proof fn lemma_xor_range_xor(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, n: nat)
    ensures
        spec_xor_range(|i: int| spec_bxor(f(i), g(i)), n)
            == spec_bxor(spec_xor_range(f, n), spec_xor_range(g, n)),
    decreases n,
{
    if n > 0 {
        lemma_xor_range_xor(f, g, (n - 1) as nat);
    }
}

proof fn lemma_xor_range_split(f: spec_fn(int) -> bool, m: nat, n: nat)
    requires
        m <= n,
    ensures
        spec_xor_range(f, n)
            == spec_bxor(spec_xor_range(f, m), spec_xor_range(|i: int| f(i + m as int), (n - m) as nat)),
    decreases n - m,
{
    if n > m {
        lemma_xor_range_split(f, m, (n - 1) as nat);
    }
}

proof fn lemma_xor_range_single(f: spec_fn(int) -> bool, n: nat, target: int)
    requires
        0 <= target < n,
        forall|i: int| 0 <= i < n && i != target ==> !#[trigger] f(i),
    ensures
        spec_xor_range(f, n) == f(target),
    decreases n,
{
    if n > 0 {
        if target == (n - 1) as int {
            lemma_xor_range_zero(f, (n - 1) as nat);
        } else {
            lemma_xor_range_single(f, (n - 1) as nat, target);
        }
    }
}

proof fn lemma_xor_range_swap(f: spec_fn(int, int) -> bool, m: nat, n: nat)
    ensures
        spec_xor_range(|i: int| spec_xor_range(|j: int| f(i, j), n), m)
            == spec_xor_range(|j: int| spec_xor_range(|i: int| f(i, j), m), n),
    decreases m,
{
    if m == 0 {
        lemma_xor_range_zero(|j: int| spec_xor_range(|i: int| f(i, j), 0), n);
    } else {
        let g1 = |j: int| spec_xor_range(|i: int| f(i, j), (m - 1) as nat);
        let g2 = |j: int| f((m - 1) as int, j);
        let gm = |j: int| spec_xor_range(|i: int| f(i, j), m);
        let gx = |j: int| spec_bxor(g1(j), g2(j));
        lemma_xor_range_swap(f, (m - 1) as nat, n);
        lemma_xor_range_xor(g1, g2, n);
        assert forall|j: int| 0 <= j < n implies #[trigger] gx(j) == #[trigger] gm(j) by {
        };
        lemma_xor_range_congr(gx, gm, n);
        assert(spec_xor_range(g1, n)
            == spec_xor_range(|i: int| spec_xor_range(|j: int| f(i, j), n), (m - 1) as nat)) by {
            lemma_xor_range_swap(f, (m - 1) as nat, n);
        };
        assert(spec_bxor(spec_xor_range(g1, n), spec_xor_range(g2, n)) == spec_xor_range(gm, n));
    }
}

proof fn lemma_clmul64_iter_bit(a: u64, b: u64, lo: u64, hi: u64, bit: nat, k: int)
    requires
        bit <= 64,
        0 <= k < 128,
    ensures
        ({
            let (rlo, rhi) = spec_clmul64_iter(a, b, lo, hi, bit);
            let acc_bit = if k < 64 { spec_bit64(lo, k) } else { spec_bit64(hi, k - 64) };
            let r_bit = if k < 64 { spec_bit64(rlo, k) } else { spec_bit64(rhi, k - 64) };
            r_bit == spec_bxor(
                acc_bit,
                spec_xor_range(|j: int| spec_bit64(b, bit as int + j) && spec_bit64(a, k - (bit as int + j)), (64 - bit) as nat),
            )
        }),
    decreases 64 - bit,
{
    if bit < 64 {
        let take = ((b >> (bit as u64)) & 1u64) != 0u64;
        let lo2 = if take { lo ^ (a << (bit as u64)) } else { lo };
        let hi2 = if take && bit > 0 { hi ^ (a >> ((64 - bit) as u64)) } else { hi };
        lemma_clmul64_iter_bit(a, b, lo2, hi2, bit + 1, k);
        let term = spec_bit64(b, bit as int) && spec_bit64(a, k - bit as int);
        let step_bit = if k < 64 { spec_bit64(lo2, k) } else { spec_bit64(hi2, k - 64) };
        let acc_bit = if k < 64 { spec_bit64(lo, k) } else { spec_bit64(hi, k - 64) };
        assert(step_bit == spec_bxor(acc_bit, term)) by {
            if k < 64 {
                let kk = k as u64;
                let sh = bit as u64;
                if take {
                    if k >= bit as int {
                        let d = (kk - sh) as u64;
                        assert(((((lo ^ (a << sh)) >> kk) & 1u64) != 0u64)
                            == ((((lo >> kk) & 1u64) != 0u64) != (((a >> d) & 1u64) != 0u64)))
                            by (bit_vector)
                            requires kk < 64u64, sh <= kk, d == (kk - sh) as u64;
                    } else {
                        assert(((((lo ^ (a << sh)) >> kk) & 1u64) != 0u64)
                            == (((lo >> kk) & 1u64) != 0u64))
                            by (bit_vector)
                            requires kk < 64u64, sh < 64u64, kk < sh;
                    }
                }
            } else {
                let kk = (k - 64) as u64;
                let sh = (64 - bit) as u64;
                if take && bit > 0 {
                    if k - (bit as int) < 64 {
                        let ai = (k - bit as int) as u64;
                        assert(((((hi ^ (a >> sh)) >> kk) & 1u64) != 0u64)
                            == ((((hi >> kk) & 1u64) != 0u64) != (((a >> ai) & 1u64) != 0u64)))
                            by (bit_vector)
                            requires kk < 64u64, 0u64 < sh && sh < 64u64, ai == kk + sh, ai < 64u64;
                    } else {
                        assert(((((hi ^ (a >> sh)) >> kk) & 1u64) != 0u64)
                            == (((hi >> kk) & 1u64) != 0u64))
                            by (bit_vector)
                            requires kk < 64u64, 0u64 < sh && sh < 64u64, kk + sh >= 64u64;
                    }
                }
            }
        };
        let f = |j: int| spec_bit64(b, bit as int + j) && spec_bit64(a, k - (bit as int + j));
        let f_tail = |j: int| spec_bit64(b, (bit + 1) as int + j) && spec_bit64(a, k - ((bit + 1) as int + j));
        lemma_xor_range_split(f, 1, (64 - bit) as nat);
        assert(spec_xor_range(f, 1) == f(0)) by {
            assert(spec_xor_range(f, 0) == false);
        };
        lemma_xor_range_congr(|j: int| f(j + 1), f_tail, (63 - bit) as nat);
        assert(spec_bxor(step_bit, spec_xor_range(f_tail, (63 - bit) as nat))
            == spec_bxor(acc_bit, spec_bxor(term, spec_xor_range(f_tail, (63 - bit) as nat))));
    }
}

proof fn lemma_clmul64_bit_eq(a: u64, b: u64, k: int)
    requires
        0 <= k < 128,
    ensures
        ({
            let (lo, hi) = spec_clmul64(a, b);
            (if k < 64 { spec_bit64(lo, k) } else { spec_bit64(hi, k - 64) })
                == spec_clmul64_bit(a, b, k)
        }),
{
    lemma_clmul64_iter_bit(a, b, 0u64, 0u64, 0, k);
    let acc_bit = if k < 64 { spec_bit64(0u64, k) } else { spec_bit64(0u64, k - 64) };
    assert(!acc_bit) by {
        if k < 64 {
            let ku = k as u64;
            assert(((0u64 >> ku) & 1u64) == 0u64) by (bit_vector) requires ku < 64u64;
        } else {
            let ku = (k - 64) as u64;
            assert(((0u64 >> ku) & 1u64) == 0u64) by (bit_vector) requires ku < 64u64;
        }
    };
    let f0 = |j: int| spec_bit64(b, 0 + j) && spec_bit64(a, k - (0 + j));
    let f1 = |j: int| spec_bit64(b, j) && spec_bit64(a, k - j);
    let f2 = |i: int| spec_bit64(a, i) && spec_bit64(b, k - i);
    lemma_xor_range_congr(f0, f1, 64);
    assert(spec_bxor(acc_bit, spec_xor_range(f0, 64)) == spec_xor_range(f1, 64));
    // Reindex j -> k - i
    assert(spec_xor_range(f1, 64) == spec_xor_range(f2, 64)) by {
        if k < 64 {
            let n = (k + 1) as nat;
            lemma_xor_range_split(f1, n, 64);
            lemma_xor_range_split(f2, n, 64);
            lemma_xor_range_zero(|j: int| f1(j + n as int), (64 - n) as nat);
            lemma_xor_range_zero(|i: int| f2(i + n as int), (64 - n) as nat);
            lemma_xor_range_rev(f1, f2, n);
        } else {
            let start = (k - 63) as nat;
            let len = (128 - k - 1) as nat;
            lemma_xor_range_split(f1, start, 64);
            lemma_xor_range_split(f2, start, 64);
            lemma_xor_range_zero(f1, start);
            lemma_xor_range_zero(f2, start);
            lemma_xor_range_rev(
                |j: int| f1(j + start as int),
                |i: int| f2(i + start as int),
                len,
            );
        }
    };
}

proof fn lemma_xor_range_rev(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, n: nat)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == #[trigger] g((n - 1) - i),
    ensures
        spec_xor_range(f, n) == spec_xor_range(g, n),
    decreases n,
{
    if n > 0 {
        let g1 = |i: int| g(i + 1);
        let g1r = |i: int| g1(((n - 1) as int - 1) - i);
        lemma_xor_range_split(g, 1, n);
        assert(spec_xor_range(g, 1) == g(0)) by {
            assert(spec_xor_range(g, 0) == false);
        };
        assert forall|i: int| 0 <= i < (n - 1) as int implies #[trigger] f(i) == #[trigger] g1r(i) by {
            assert(f(i) == g((n - 1) - i));
            assert(g1r(i) == g((n - 1) - i));
        };
        lemma_xor_range_rev(g1r, g1, (n - 1) as nat);
        lemma_xor_range_congr(f, g1r, (n - 1) as nat);
        assert(f((n - 1) as int) == g(0)) by {
            assert(f((n - 1) as int) == g((n - 1) - (n - 1)));
        };
    }
}

proof fn lemma_clmul64_xor_left(a1: u64, a2: u64, b: u64)
    ensures
        spec_clmul64(a1 ^ a2, b) == {
            let (l1, h1) = spec_clmul64(a1, b);
            let (l2, h2) = spec_clmul64(a2, b);
            (l1 ^ l2, h1 ^ h2)
        },
{
    let (l, h) = spec_clmul64(a1 ^ a2, b);
    let (l1, h1) = spec_clmul64(a1, b);
    let (l2, h2) = spec_clmul64(a2, b);
    assert(l == (l1 ^ l2) && h == (h1 ^ h2)) by {
        assert forall|k: int| 0 <= k < 64 implies spec_bit64(l, k) == spec_bit64(l1 ^ l2, k) by {
            lemma_clmul64_bit_eq(a1 ^ a2, b, k);
            lemma_clmul64_bit_eq(a1, b, k);
            lemma_clmul64_bit_eq(a2, b, k);
            let f1 = |i: int| spec_bit64(a1, i) && spec_bit64(b, k - i);
            let f2 = |i: int| spec_bit64(a2, i) && spec_bit64(b, k - i);
            let fx = |i: int| spec_bit64(a1 ^ a2, i) && spec_bit64(b, k - i);
            lemma_xor_range_xor(f1, f2, 64);
            assert forall|i: int| 0 <= i < 64 implies #[trigger] fx(i) == spec_bxor(f1(i), f2(i)) by {
                let iu = i as u64;
                assert((((a1 ^ a2) >> iu) & 1u64) != 0u64 == ((((a1 >> iu) & 1u64) != 0u64) != (((a2 >> iu) & 1u64) != 0u64))) by (bit_vector)
                    requires iu < 64u64;
            };
            lemma_xor_range_congr(fx, |i: int| spec_bxor(f1(i), f2(i)), 64);
            let ku = k as u64;
            assert((((l1 ^ l2) >> ku) & 1u64) != 0u64 == ((((l1 >> ku) & 1u64) != 0u64) != (((l2 >> ku) & 1u64) != 0u64))) by (bit_vector)
                requires ku < 64u64;
        };
        assert forall|k: int| 0 <= k < 64 implies spec_bit64(h, k) == spec_bit64(h1 ^ h2, k) by {
            lemma_clmul64_bit_eq(a1 ^ a2, b, k + 64);
            lemma_clmul64_bit_eq(a1, b, k + 64);
            lemma_clmul64_bit_eq(a2, b, k + 64);
            let f1 = |i: int| spec_bit64(a1, i) && spec_bit64(b, k + 64 - i);
            let f2 = |i: int| spec_bit64(a2, i) && spec_bit64(b, k + 64 - i);
            let fx = |i: int| spec_bit64(a1 ^ a2, i) && spec_bit64(b, k + 64 - i);
            lemma_xor_range_xor(f1, f2, 64);
            assert forall|i: int| 0 <= i < 64 implies #[trigger] fx(i) == spec_bxor(f1(i), f2(i)) by {
                let iu = i as u64;
                assert((((a1 ^ a2) >> iu) & 1u64) != 0u64 == ((((a1 >> iu) & 1u64) != 0u64) != (((a2 >> iu) & 1u64) != 0u64))) by (bit_vector)
                    requires iu < 64u64;
            };
            lemma_xor_range_congr(fx, |i: int| spec_bxor(f1(i), f2(i)), 64);
            let ku = k as u64;
            assert((((h1 ^ h2) >> ku) & 1u64) != 0u64 == ((((h1 >> ku) & 1u64) != 0u64) != (((h2 >> ku) & 1u64) != 0u64))) by (bit_vector)
                requires ku < 64u64;
        };
        lemma_u64_eq_of_bits(l, l1 ^ l2);
        lemma_u64_eq_of_bits(h, h1 ^ h2);
    };
}

proof fn lemma_clmul64_xor_right(a: u64, b1: u64, b2: u64)
    ensures
        spec_clmul64(a, b1 ^ b2) == {
            let (l1, h1) = spec_clmul64(a, b1);
            let (l2, h2) = spec_clmul64(a, b2);
            (l1 ^ l2, h1 ^ h2)
        },
{
    lemma_clmul64_comm(a, b1 ^ b2);
    lemma_clmul64_comm(a, b1);
    lemma_clmul64_comm(a, b2);
    lemma_clmul64_xor_left(b1, b2, a);
}

proof fn lemma_clmul64_comm(a: u64, b: u64)
    ensures
        spec_clmul64(a, b) == spec_clmul64(b, a),
{
    let (l1, h1) = spec_clmul64(a, b);
    let (l2, h2) = spec_clmul64(b, a);
    assert forall|k: int| 0 <= k < 64 implies spec_bit64(l1, k) == spec_bit64(l2, k) by {
        lemma_clmul64_bit_eq(a, b, k);
        lemma_clmul64_bit_eq(b, a, k);
        let f1 = |i: int| spec_bit64(a, i) && spec_bit64(b, k - i);
        let f2 = |i: int| spec_bit64(b, i) && spec_bit64(a, k - i);
        let n = (k + 1) as nat;
        lemma_xor_range_split(f1, n, 64);
        lemma_xor_range_split(f2, n, 64);
        lemma_xor_range_zero(|i: int| f1(i + n as int), (64 - n) as nat);
        lemma_xor_range_zero(|i: int| f2(i + n as int), (64 - n) as nat);
        lemma_xor_range_rev(f1, f2, n);
    };
    assert forall|k: int| 0 <= k < 64 implies spec_bit64(h1, k) == spec_bit64(h2, k) by {
        lemma_clmul64_bit_eq(a, b, k + 64);
        lemma_clmul64_bit_eq(b, a, k + 64);
        let f1 = |i: int| spec_bit64(a, i) && spec_bit64(b, k + 64 - i);
        let f2 = |i: int| spec_bit64(b, i) && spec_bit64(a, k + 64 - i);
        let start = (k + 1) as nat;
        let len = (63 - k) as nat;
        lemma_xor_range_split(f1, start, 64);
        lemma_xor_range_split(f2, start, 64);
        lemma_xor_range_zero(f1, start);
        lemma_xor_range_zero(f2, start);
        lemma_xor_range_rev(|i: int| f1(i + start as int), |i: int| f2(i + start as int), len);
    };
    lemma_u64_eq_of_bits(l1, l2);
    lemma_u64_eq_of_bits(h1, h2);
}

proof fn lemma_u64_eq_of_bits(a: u64, b: u64)
    requires
        forall|k: int| 0 <= k < 64 ==> spec_bit64(a, k) == spec_bit64(b, k),
    ensures
        a == b,
{
    lemma_u64_eq_of_bits_from(a, b, 64);
    assert((a & u64::MAX) == a && (b & u64::MAX) == b) by (bit_vector);
}

pub open spec fn spec_low_mask64(n: nat) -> u64 {
    if n == 0 {
        0u64
    } else if n >= 64 {
        u64::MAX
    } else {
        #[verifier::truncate]
        (((1u64 << (n as u64)) - 1u64) as u64)
    }
}

proof fn lemma_u64_eq_of_bits_from(a: u64, b: u64, n: nat)
    requires
        n <= 64,
        forall|k: int| 0 <= k < n ==> spec_bit64(a, k) == spec_bit64(b, k),
    ensures
        (a & spec_low_mask64(n)) == (b & spec_low_mask64(n)),
    decreases n,
{
    if n == 0 {
        assert((a & 0u64) == (b & 0u64)) by (bit_vector);
    } else if n == 1 {
        assert(spec_bit64(a, 0) == spec_bit64(b, 0));
        assert((a & 1u64) == (b & 1u64)) by (bit_vector)
            requires (((a >> 0u64) & 1u64) != 0u64) == (((b >> 0u64) & 1u64) != 0u64);
        assert(spec_low_mask64(1) == 1u64) by (compute_only);
    } else if n < 64 {
        lemma_u64_eq_of_bits_from(a, b, (n - 1) as nat);
        let nu = n as u64;
        let pm = spec_low_mask64((n - 1) as nat);
        let cm = spec_low_mask64(n);
        assert(spec_bit64(a, (n - 1) as int) == spec_bit64(b, (n - 1) as int));
        assert((a & cm) == (b & cm)) by (bit_vector)
            requires
                2u64 <= nu && nu < 64u64,
                pm == ((1u64 << ((nu - 1u64) as u64)) - 1u64) as u64,
                cm == ((1u64 << nu) - 1u64) as u64,
                (a & pm) == (b & pm),
                (((a >> ((nu - 1u64) as u64)) & 1u64) != 0u64) == (((b >> ((nu - 1u64) as u64)) & 1u64) != 0u64);
    } else {
        lemma_u64_eq_of_bits_from(a, b, 63);
        let pm = spec_low_mask64(63);
        assert(spec_low_mask64(63) == 0x7fff_ffff_ffff_ffffu64) by (compute_only);
        assert(spec_bit64(a, 63) == spec_bit64(b, 63));
        assert((a & u64::MAX) == (b & u64::MAX)) by (bit_vector)
            requires
                (a & 0x7fff_ffff_ffff_ffffu64) == (b & 0x7fff_ffff_ffff_ffffu64),
                (((a >> 63u64) & 1u64) != 0u64) == (((b >> 63u64) & 1u64) != 0u64);
    }
}

proof fn lemma_kmul_parts_eq_clmul128(a: (u64, u64), b: (u64, u64))
    ensures
        ({
            let (lo, mid, hi) = spec_kmul_parts(a, b);
            let p = spec_parts_to_256(lo, mid, hi);
            forall|k: int| 0 <= k < 256 ==> spec_bit256(p, k) == spec_clmul128_bit(a, b, k)
        }),
{
    let (lo, mid, hi) = spec_kmul_parts(a, b);
    let p = spec_parts_to_256(lo, mid, hi);
    let c01 = spec_clmul64(a.0, b.1);
    let c10 = spec_clmul64(a.1, b.0);
    assert(mid == (c01.0 ^ c10.0, c01.1 ^ c10.1)) by {
        lemma_clmul64_xor_left(a.1, a.0, b.1 ^ b.0);
        lemma_clmul64_xor_right(a.1, b.1, b.0);
        lemma_clmul64_xor_right(a.0, b.1, b.0);
        let c11 = spec_clmul64(a.1, b.1);
        let c00 = spec_clmul64(a.0, b.0);
        let cm = spec_clmul64(a.1 ^ a.0, b.1 ^ b.0);
        let m0 = mid.0;
        let m1 = mid.1;
        let l0 = c00.0; let l1 = c00.1;
        let h0 = c11.0; let h1 = c11.1;
        let x0 = c01.0; let x1 = c01.1;
        let y0 = c10.0; let y1 = c10.1;
        let cm0 = cm.0; let cm1 = cm.1;
        assert(cm0 == (h0 ^ y0 ^ x0 ^ l0) && cm1 == (h1 ^ y1 ^ x1 ^ l1)) by {
            let t1 = spec_clmul64(a.1, b.1 ^ b.0);
            let t0 = spec_clmul64(a.0, b.1 ^ b.0);
            let t10 = t1.0; let t11 = t1.1; let t00 = t0.0; let t01 = t0.1;
            assert(cm0 == (t10 ^ t00) && cm1 == (t11 ^ t01));
            assert(t10 == (h0 ^ y0) && t11 == (h1 ^ y1));
            assert(t00 == (x0 ^ l0) && t01 == (x1 ^ l1));
            assert(cm0 == (h0 ^ y0 ^ x0 ^ l0) && cm1 == (h1 ^ y1 ^ x1 ^ l1)) by (bit_vector)
                requires
                    cm0 == (t10 ^ t00), cm1 == (t11 ^ t01),
                    t10 == (h0 ^ y0), t11 == (h1 ^ y1),
                    t00 == (x0 ^ l0), t01 == (x1 ^ l1);
        };
        assert(m0 == (l0 ^ h0 ^ cm0) && m1 == (l1 ^ h1 ^ cm1));
        assert(m0 == (x0 ^ y0) && m1 == (x1 ^ y1)) by (bit_vector)
            requires
                cm0 == (h0 ^ y0 ^ x0 ^ l0),
                cm1 == (h1 ^ y1 ^ x1 ^ l1),
                m0 == (l0 ^ h0 ^ cm0),
                m1 == (l1 ^ h1 ^ cm1);
    };
    assert forall|k: int| 0 <= k < 256 implies spec_bit256(p, k) == spec_clmul128_bit(a, b, k) by {
        let f = |i: int| spec_bit128(a.0, a.1, i) && spec_bit128(b.0, b.1, k - i);
        let f_lo = |i: int| spec_bit64(a.0, i) && spec_bit64(b.0, k - i);
        let f_01 = |i: int| spec_bit64(a.0, i) && spec_bit64(b.1, k - 64 - i);
        let f_10 = |i: int| spec_bit64(a.1, i) && spec_bit64(b.0, k - 64 - i);
        let f_hi = |i: int| spec_bit64(a.1, i) && spec_bit64(b.1, k - 128 - i);
        let f_tail = |i: int| f(i + 64);
        lemma_xor_range_split(f, 64, 128);
        let l0 = lo.0; let l1 = lo.1; let x0 = c01.0; let y0 = c10.0;
        let h0 = hi.0; let h1 = hi.1; let x1 = c01.1; let y1 = c10.1;
        assert(p == (l0, l1 ^ mid.0, h0 ^ mid.1, h1));
        assert(mid.0 == (x0 ^ y0) && mid.1 == (x1 ^ y1));
        if k < 64 {
            lemma_clmul64_bit_eq(a.0, b.0, k);
            assert forall|i: int| 0 <= i < 64 implies #[trigger] f(i) == #[trigger] f_lo(i) by {};
            assert forall|i: int| 0 <= i < 64 implies !#[trigger] f_tail(i) by {};
            lemma_xor_range_congr(f, f_lo, 64);
            lemma_xor_range_zero(f_tail, 64);
        } else if k < 128 {
            lemma_clmul64_bit_eq(a.0, b.0, k);
            lemma_clmul64_bit_eq(a.0, b.1, k - 64);
            lemma_clmul64_bit_eq(a.1, b.0, k - 64);
            let f_sum = |i: int| spec_bxor(f_lo(i), f_01(i));
            assert forall|i: int| 0 <= i < 64 implies #[trigger] f(i) == #[trigger] f_sum(i) by {
                assert(spec_bit128(b.0, b.1, k - i) == (if k - i < 64 { spec_bit64(b.0, k - i) } else { spec_bit64(b.1, k - 64 - i) }));
            };
            assert forall|i: int| 0 <= i < 64 implies #[trigger] f_tail(i) == #[trigger] f_10(i) by {
                assert(spec_bit128(a.0, a.1, i + 64) == spec_bit64(a.1, i));
                assert(spec_bit128(b.0, b.1, k - (i + 64)) == spec_bit64(b.0, k - 64 - i));
            };
            lemma_xor_range_congr(f, f_sum, 64);
            lemma_xor_range_xor(f_lo, f_01, 64);
            lemma_xor_range_congr(f_tail, f_10, 64);
            let sh = (k - 64) as u64;
            assert((((l1 ^ (x0 ^ y0)) >> sh) & 1u64) != 0u64
                == ((((l1 >> sh) & 1u64) != 0u64) != ((((x0 >> sh) & 1u64) != 0u64) != (((y0 >> sh) & 1u64) != 0u64))))
                by (bit_vector) requires sh < 64u64;
        } else if k < 192 {
            lemma_clmul64_bit_eq(a.0, b.1, k - 64);
            lemma_clmul64_bit_eq(a.1, b.0, k - 64);
            lemma_clmul64_bit_eq(a.1, b.1, k - 128);
            let f_sum = |i: int| spec_bxor(f_10(i), f_hi(i));
            assert forall|i: int| 0 <= i < 64 implies #[trigger] f(i) == #[trigger] f_01(i) by {
                assert(spec_bit128(b.0, b.1, k - i) == spec_bit64(b.1, k - 64 - i));
            };
            assert forall|i: int| 0 <= i < 64 implies #[trigger] f_tail(i) == #[trigger] f_sum(i) by {
                assert(spec_bit128(a.0, a.1, i + 64) == spec_bit64(a.1, i));
                assert(spec_bit128(b.0, b.1, k - (i + 64)) == (if k - (i + 64) < 64 { spec_bit64(b.0, k - 64 - i) } else { spec_bit64(b.1, k - 128 - i) }));
            };
            lemma_xor_range_congr(f, f_01, 64);
            lemma_xor_range_congr(f_tail, f_sum, 64);
            lemma_xor_range_xor(f_10, f_hi, 64);
            let sh = (k - 128) as u64;
            assert((((h0 ^ (x1 ^ y1)) >> sh) & 1u64) != 0u64
                == ((((h0 >> sh) & 1u64) != 0u64) != ((((x1 >> sh) & 1u64) != 0u64) != (((y1 >> sh) & 1u64) != 0u64))))
                by (bit_vector) requires sh < 64u64;
        } else {
            lemma_clmul64_bit_eq(a.1, b.1, k - 128);
            assert forall|i: int| 0 <= i < 64 implies !#[trigger] f(i) by {};
            assert forall|i: int| 0 <= i < 64 implies #[trigger] f_tail(i) == #[trigger] f_hi(i) by {};
            lemma_xor_range_zero(f, 64);
            lemma_xor_range_congr(f_tail, f_hi, 64);
        }
    };
}

proof fn lemma_prep_shift_v_inverse(v: (u64, u64))
    ensures
        spec_ghash_prep(spec_ghash_shift_v_pair(v)) == v,
        spec_ghash_shift_v_pair(spec_ghash_prep(v)) == v,
{
    let (lo, hi) = v;
    let (s0, s1) = spec_ghash_shift_v_pair(v);
    let (ps0, ps1) = spec_ghash_prep((s0, s1));
    assert(ps0 == lo && ps1 == hi) by (bit_vector)
        requires
            s0 == (lo >> 1u64) | ((hi & 1u64) << 63u64),
            s1 == (if (lo & 1u64) != 0u64 { (hi >> 1u64) ^ 0xe100_0000_0000_0000u64 } else { hi >> 1u64 }),
            ps0 == (if (s1 & 0x8000_0000_0000_0000u64) != 0u64 { (s0 << 1u64) ^ 1u64 } else { s0 << 1u64 }),
            ps1 == (if (s1 & 0x8000_0000_0000_0000u64) != 0u64 {
                ((s1 << 1u64) | (s0 >> 63u64)) ^ 0xc200_0000_0000_0000u64
            } else {
                (s1 << 1u64) | (s0 >> 63u64)
            });
    let (p0, p1) = spec_ghash_prep(v);
    let (sp0, sp1) = spec_ghash_shift_v_pair((p0, p1));
    assert(sp0 == lo && sp1 == hi) by (bit_vector)
        requires
            p0 == (if (hi & 0x8000_0000_0000_0000u64) != 0u64 { (lo << 1u64) ^ 1u64 } else { lo << 1u64 }),
            p1 == (if (hi & 0x8000_0000_0000_0000u64) != 0u64 {
                ((hi << 1u64) | (lo >> 63u64)) ^ 0xc200_0000_0000_0000u64
            } else {
                (hi << 1u64) | (lo >> 63u64)
            }),
            sp0 == (p0 >> 1u64) | ((p1 & 1u64) << 63u64),
            sp1 == (if (p0 & 1u64) != 0u64 { (p1 >> 1u64) ^ 0xe100_0000_0000_0000u64 } else { p1 >> 1u64 });
}

proof fn lemma_prep_xor(a: (u64, u64), b: (u64, u64))
    ensures
        spec_ghash_prep((a.0 ^ b.0, a.1 ^ b.1)) == {
            let pa = spec_ghash_prep(a);
            let pb = spec_ghash_prep(b);
            (pa.0 ^ pb.0, pa.1 ^ pb.1)
        },
{
    let (a0, a1) = a;
    let (b0, b1) = b;
    let (pa0, pa1) = spec_ghash_prep(a);
    let (pb0, pb1) = spec_ghash_prep(b);
    let (pab0, pab1) = spec_ghash_prep((a0 ^ b0, a1 ^ b1));
    assert(pab0 == (pa0 ^ pb0) && pab1 == (pa1 ^ pb1)) by (bit_vector)
        requires
            pa0 == (if (a1 & 0x8000_0000_0000_0000u64) != 0u64 { (a0 << 1u64) ^ 1u64 } else { a0 << 1u64 }),
            pa1 == (if (a1 & 0x8000_0000_0000_0000u64) != 0u64 { ((a1 << 1u64) | (a0 >> 63u64)) ^ 0xc200_0000_0000_0000u64 } else { (a1 << 1u64) | (a0 >> 63u64) }),
            pb0 == (if (b1 & 0x8000_0000_0000_0000u64) != 0u64 { (b0 << 1u64) ^ 1u64 } else { b0 << 1u64 }),
            pb1 == (if (b1 & 0x8000_0000_0000_0000u64) != 0u64 { ((b1 << 1u64) | (b0 >> 63u64)) ^ 0xc200_0000_0000_0000u64 } else { (b1 << 1u64) | (b0 >> 63u64) }),
            pab0 == (if ((a1 ^ b1) & 0x8000_0000_0000_0000u64) != 0u64 { ((a0 ^ b0) << 1u64) ^ 1u64 } else { (a0 ^ b0) << 1u64 }),
            pab1 == (if ((a1 ^ b1) & 0x8000_0000_0000_0000u64) != 0u64 { (((a1 ^ b1) << 1u64) | ((a0 ^ b0) >> 63u64)) ^ 0xc200_0000_0000_0000u64 } else { ((a1 ^ b1) << 1u64) | ((a0 ^ b0) >> 63u64) });
}

proof fn lemma_prep_n_xor(a: (u64, u64), b: (u64, u64), n: nat)
    ensures
        spec_ghash_prep_n((a.0 ^ b.0, a.1 ^ b.1), n) == {
            let pa = spec_ghash_prep_n(a, n);
            let pb = spec_ghash_prep_n(b, n);
            (pa.0 ^ pb.0, pa.1 ^ pb.1)
        },
    decreases n,
{
    if n > 0 {
        lemma_prep_n_xor(a, b, (n - 1) as nat);
        lemma_prep_xor(spec_ghash_prep_n(a, (n - 1) as nat), spec_ghash_prep_n(b, (n - 1) as nat));
    }
}

proof fn lemma_prep_n_zero(n: nat)
    ensures
        spec_ghash_prep_n((0u64, 0u64), n) == (0u64, 0u64),
    decreases n,
{
    if n > 0 {
        lemma_prep_n_zero((n - 1) as nat);
        assert(spec_ghash_prep((0u64, 0u64)) == (0u64, 0u64)) by (compute_only);
    }
}

proof fn lemma_prep_n_add(v: (u64, u64), m: nat, n: nat)
    ensures
        spec_ghash_prep_n(spec_ghash_prep_n(v, m), n) == spec_ghash_prep_n(v, m + n),
    decreases n,
{
    if n > 0 {
        lemma_prep_n_add(v, m, (n - 1) as nat);
    }
}

/// Core 64-bit Gueron reduction identity:
/// `t^64 * spec_ghash_reduce64(lo) == lo (mod R_ref(t))`.
proof fn lemma_prep64_reduce64(lo: (u64, u64))
    ensures
        spec_ghash_prep_n(spec_ghash_reduce64(lo), 64) == lo,
{
    lemma_prep64_reduce64_step(lo.0, 64);
    lemma_prep64_high_eq(lo.1, 64);
    let r = spec_ghash_reduce64(lo);
    let (p_lo, p_hi) = spec_clmul64(lo.0, 0xc200_0000_0000_0000u64);
    assert(r == (lo.1 ^ p_lo, lo.0 ^ p_hi));
    lemma_prep_n_xor((lo.1, 0u64), (p_lo, lo.0 ^ p_hi), 64);
    let a = spec_ghash_prep_n((lo.1, 0u64), 64);
    let b = spec_ghash_prep_n((p_lo, lo.0 ^ p_hi), 64);
    assert(a == (0u64, lo.1));
    let lo0 = lo.0; let lo1 = lo.1;
    assert((lo0 & u64::MAX) == lo0 && (0u64 ^ lo1) == lo1) by (bit_vector);
    assert(b == (lo.0, 0u64)) by {
        assert(spec_ghash_prep_n((p_lo, (lo0 & u64::MAX) ^ p_hi), 64) == (lo0 & u64::MAX, 0u64));
    };
    assert(spec_ghash_prep_n((lo.1 ^ p_lo, 0u64 ^ (lo.0 ^ p_hi)), 64) == (a.0 ^ b.0, a.1 ^ b.1));
    assert((0u64 ^ (lo0 ^ p_hi)) == (lo0 ^ p_hi)) by (bit_vector);
    assert(spec_ghash_prep_n(r, 64) == (a.0 ^ b.0, a.1 ^ b.1));
    let a0 = a.0; let a1 = a.1; let b0 = b.0; let b1 = b.1;
    assert((a0 ^ b0) == lo0 && (a1 ^ b1) == lo1) by (bit_vector)
        requires a0 == 0u64, a1 == lo1, b0 == lo0, b1 == 0u64;
}

proof fn lemma_prep64_high_eq(hi: u64, n: nat)
    requires
        n <= 64,
    ensures
        spec_ghash_prep_n((hi, 0u64), n)
            == (if n == 64 { (0u64, hi) } else { (hi << (n as u64), if n == 0 { 0u64 } else { hi >> ((64 - n) as u64) }) }),
    decreases n,
{
    if n == 0 {
        assert((hi << 0u64) == hi) by (bit_vector);
    } else {
        lemma_prep64_high_eq(hi, (n - 1) as nat);
        let (p0, p1) = spec_ghash_prep_n((hi, 0u64), (n - 1) as nat);
        if n == 1 {
            assert(p0 == hi && p1 == 0u64);
            assert((p1 & 0x8000_0000_0000_0000u64) == 0u64) by (bit_vector)
                requires p1 == 0u64;
            assert(((p1 << 1u64) | (p0 >> 63u64)) == (hi >> 63u64)) by (bit_vector)
                requires p0 == hi, p1 == 0u64;
        } else if n < 64 {
            let nu = n as u64;
            let sh = (65 - n) as u64;
            let sh_n = (64 - n) as u64;
            assert((p1 & 0x8000_0000_0000_0000u64) == 0u64) by (bit_vector)
                requires 1u64 <= sh && sh < 64u64, p1 == (hi >> sh);
            assert((p0 << 1u64) == (hi << nu)) by (bit_vector)
                requires 2u64 <= nu && nu < 64u64, p0 == (hi << ((nu - 1u64) as u64));
            assert(((p1 << 1u64) | (p0 >> 63u64)) == (hi >> sh_n)) by (bit_vector)
                requires
                    2u64 <= nu && nu < 64u64,
                    sh == (65u64 - nu) as u64,
                    sh_n == (64u64 - nu) as u64,
                    p0 == (hi << ((nu - 1u64) as u64)),
                    p1 == (hi >> sh);
        } else {
            assert((p1 & 0x8000_0000_0000_0000u64) == 0u64) by (bit_vector)
                requires p1 == (hi >> 1u64);
            assert((p0 << 1u64) == 0u64 && ((p1 << 1u64) | (p0 >> 63u64)) == hi) by (bit_vector)
                requires p0 == (hi << 63u64), p1 == (hi >> 1u64);
        }
    }
}

proof fn lemma_prep64_reduce64_step(a: u64, k: nat)
    requires
        k <= 64,
    ensures
        ({
            let mask_k = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
            let (p_lo, p_hi) = spec_clmul64(a & mask_k, 0xc200_0000_0000_0000u64);
            let m = a & mask_k;
            spec_ghash_prep_n((p_lo, m ^ p_hi), 64) == (m, 0u64)
        }),
    decreases k,
{
    if k > 0 {
        lemma_prep64_reduce64_step(a, (k - 1) as nat);
        let bit_idx = (k - 1) as u64;
        let mask_k = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
        let mask_prev = if k == 1 { 0u64 } else { ((1u64 << bit_idx) - 1u64) as u64 };
        if k == 1 {
            assert(((1u64 << 0u64) - 1u64) as u64 == 0u64) by (bit_vector);
        }
        if k == 64 {
            assert(u64::MAX == 0xffff_ffff_ffff_ffffu64);
        }
        if ((a >> bit_idx) & 1u64) != 0u64 {
            let single = 1u64 << bit_idx;
            let (sl, sh) = spec_clmul64(single, 0xc200_0000_0000_0000u64);
            lemma_clmul64_bit_unit(bit_idx);
            let m_prev = a & mask_prev;
            let m_cur = m_prev ^ single;
            let ku = k as u64;
            assert(m_cur == (a & mask_k)) by (bit_vector)
                requires
                    1u64 <= ku && ku <= 64u64,
                    bit_idx == (ku - 1u64) as u64,
                    ((a >> bit_idx) & 1u64) != 0u64,
                    single == (1u64 << bit_idx),
                    mask_k == (if ku == 64u64 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << ku) - 1u64) as u64 }),
                    mask_prev == (if ku == 1u64 { 0u64 } else { ((1u64 << bit_idx) - 1u64) as u64 }),
                    m_prev == (a & mask_prev),
                    m_cur == (m_prev ^ single);
            lemma_clmul64_xor_left(m_prev, single, 0xc200_0000_0000_0000u64);
            let (pl_prev, ph_prev) = spec_clmul64(m_prev, 0xc200_0000_0000_0000u64);
            assert(spec_ghash_prep_n((pl_prev, m_prev ^ ph_prev), 64) == (m_prev, 0u64));
            assert(spec_ghash_prep_n((sl, single ^ sh), 64) == (single, 0u64));
            lemma_prep_n_xor((pl_prev, m_prev ^ ph_prev), (sl, single ^ sh), 64);
            let mp = m_prev; let php = ph_prev; let sng = single; let shv = sh;
            assert(((mp ^ php) ^ (sng ^ shv)) == ((mp ^ sng) ^ (php ^ shv))) by (bit_vector);
            assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
            assert(spec_ghash_prep_n((pl_prev ^ sl, m_cur ^ (ph_prev ^ sh)), 64) == (m_cur, 0u64));
            assert(spec_clmul64(m_cur, 0xc200_0000_0000_0000u64) == (pl_prev ^ sl, ph_prev ^ sh));
        } else {
            let ku = k as u64;
            assert((a & mask_k) == (a & mask_prev)) by (bit_vector)
                requires
                    1u64 <= ku && ku <= 64u64,
                    bit_idx == (ku - 1u64) as u64,
                    mask_k == (if ku == 64u64 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << ku) - 1u64) as u64 }),
                    mask_prev == (if ku == 1u64 { 0u64 } else { ((1u64 << bit_idx) - 1u64) as u64 }),
                    ((a >> bit_idx) & 1u64) == 0u64;
        }
    } else {
        assert(spec_clmul64(0u64, 0xc200_0000_0000_0000u64) == (0u64, 0u64)) by (compute_only);
        assert((a & (((1u64 << 0u64) - 1u64) as u64)) == 0u64 && (0u64 ^ 0u64) == 0u64) by (bit_vector);
        lemma_prep_n_zero(64);
    }
}

proof fn lemma_prep_unit_128_vals()
    ensures
        spec_ghash_prep_n((1u64, 0u64), 121) == (0u64, 0x0200_0000_0000_0000u64),
        spec_ghash_prep_n((1u64, 0u64), 126) == (0u64, 0x4000_0000_0000_0000u64),
        spec_ghash_prep_n((1u64, 0u64), 127) == (0u64, 0x8000_0000_0000_0000u64),
        spec_ghash_prep_n((1u64, 0u64), 128) == (1u64, 0xc200_0000_0000_0000u64),
{
    lemma_prep64_high_eq(1u64, 64);
    lemma_prep_n_add((1u64, 0u64), 64, 57);
    lemma_prep64_high_eq_hi(1u64, 57);
    assert((1u64 << 57u64) == 0x0200_0000_0000_0000u64) by (bit_vector);
    lemma_prep_n_add((1u64, 0u64), 64, 62);
    lemma_prep64_high_eq_hi(1u64, 62);
    assert((1u64 << 62u64) == 0x4000_0000_0000_0000u64) by (bit_vector);
    lemma_prep_n_add((1u64, 0u64), 64, 63);
    lemma_prep64_high_eq_hi(1u64, 63);
    assert((1u64 << 63u64) == 0x8000_0000_0000_0000u64) by (bit_vector);
    assert(spec_ghash_prep((0u64, 0x8000_0000_0000_0000u64)) == (1u64, 0xc200_0000_0000_0000u64)) by (compute_only);
}

proof fn lemma_clmul64_bit_unit(bit_idx: u64)
    requires
        bit_idx < 64u64,
    ensures
        ({
            let s = 1u64 << bit_idx;
            let (sl, sh) = spec_clmul64(s, 0xc200_0000_0000_0000u64);
            spec_ghash_prep_n((sl, s ^ sh), 64) == (s, 0u64)
        }),
{
    let s = 1u64 << bit_idx;
    let (sl, sh) = spec_clmul64(s, 0xc200_0000_0000_0000u64);
    lemma_prep_unit_128_vals();
    lemma_prep64_c200_shift(bit_idx);
    assert(spec_ghash_prep_n((sl, sh), 64) == spec_ghash_prep_n((0u64, 0xc200_0000_0000_0000u64), bit_idx as nat));
    lemma_prep64_high_eq(s, 64);
    lemma_prep_n_xor((sl, sh), (0u64, s), 64);
    lemma_prep_n_add((1u64, 0u64), 128, bit_idx as nat);
    lemma_prep_n_add((1u64, 0u64), 64, bit_idx as nat);
    lemma_prep_n_xor((1u64, 0u64), (0u64, 0xc200_0000_0000_0000u64), bit_idx as nat);
    lemma_prep64_high_eq(1u64, bit_idx as nat);
    let lhs = spec_ghash_prep_n((0u64, 0xc200_0000_0000_0000u64), bit_idx as nat);
    let p_unit = spec_ghash_prep_n((1u64, 0u64), bit_idx as nat);
    assert(spec_ghash_prep_n((0u64, s), 64) == spec_ghash_prep_n((1u64, 0u64), (128 + bit_idx) as nat)) by {
        lemma_prep64_high_eq_hi(1u64, bit_idx as nat);
        assert(spec_ghash_prep_n((0u64, 1u64), bit_idx as nat) == (0u64, s));
        lemma_prep_n_add((0u64, 1u64), bit_idx as nat, 64);
        lemma_prep_n_add((0u64, 1u64), 64, bit_idx as nat);
        lemma_prep64_high_eq(1u64, 64);
        lemma_prep_n_add((1u64, 0u64), 64, (64 + bit_idx) as nat);
    };
    assert(spec_ghash_prep_n((1u64, 0u64), (128 + bit_idx) as nat) == (p_unit.0 ^ lhs.0, p_unit.1 ^ lhs.1)) by {
        lemma_prep_n_add((1u64, 0u64), 128, bit_idx as nat);
        assert((1u64 ^ 0u64) == 1u64 && (0u64 ^ 0xc200_0000_0000_0000u64) == 0xc200_0000_0000_0000u64) by (bit_vector);
        lemma_prep_n_xor((1u64, 0u64), (0u64, 0xc200_0000_0000_0000u64), bit_idx as nat);
    };
    let lhs0 = lhs.0; let lhs1 = lhs.1;
    let pu0 = p_unit.0; let pu1 = p_unit.1;
    assert((lhs0 ^ (pu0 ^ lhs0)) == pu0 && (lhs1 ^ (pu1 ^ lhs1)) == pu1) by (bit_vector);
    assert(p_unit == (s, 0u64)) by {
        assert(s == (1u64 << bit_idx));
        if bit_idx > 0u64 {
            let sh = (64u64 - bit_idx) as u64;
            assert((1u64 >> sh) == 0u64) by (bit_vector) requires 1u64 <= sh && sh < 64u64;
        }
    };
    assert(spec_ghash_prep_n((sl, s ^ sh), 64) == (lhs.0 ^ (p_unit.0 ^ lhs.0), lhs.1 ^ (p_unit.1 ^ lhs.1))) by {
        let sl_s = spec_ghash_prep_n((sl, sh), 64);
        let z_s = spec_ghash_prep_n((0u64, s), 64);
        assert((sl ^ 0u64) == sl && (sh ^ s) == (s ^ sh)) by (bit_vector);
        assert(spec_ghash_prep_n((sl, s ^ sh), 64) == (sl_s.0 ^ z_s.0, sl_s.1 ^ z_s.1));
        assert(sl_s == lhs);
        assert(z_s == spec_ghash_prep_n((1u64, 0u64), (128 + bit_idx) as nat));
        assert(z_s == (p_unit.0 ^ lhs.0, p_unit.1 ^ lhs.1));
    };
}

proof fn lemma_prep64_c200_shift(bit_idx: u64)
    requires
        bit_idx < 64u64,
    ensures
        ({
            let s = 1u64 << bit_idx;
            let (sl, sh) = spec_clmul64(s, 0xc200_0000_0000_0000u64);
            spec_ghash_prep_n((sl, sh), 64)
                == spec_ghash_prep_n((0u64, 0xc200_0000_0000_0000u64), bit_idx as nat)
        }),
{
    lemma_prep64_c200_shift_ind(bit_idx as nat);
}

proof fn lemma_prep64_c200_shift_ind(b: nat)
    requires
        b < 64,
    ensures
        ({
            let s = 1u64 << (b as u64);
            let (sl, sh) = spec_clmul64(s, 0xc200_0000_0000_0000u64);
            spec_ghash_prep_n((sl, sh), 64)
                == spec_ghash_prep_n((0u64, 0xc200_0000_0000_0000u64), b)
        }),
    decreases b,
{
    if b == 0 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
        assert(spec_clmul64(1u64, 0xc200_0000_0000_0000u64) == (0xc200_0000_0000_0000u64, 0u64)) by (compute_only);
        lemma_prep64_high_eq(0xc200_0000_0000_0000u64, 64);
    } else {
        lemma_prep64_c200_shift_ind((b - 1) as nat);
        let s0 = 1u64 << ((b - 1) as u64);
        let s1 = 1u64 << (b as u64);
        let (l0, h0) = spec_clmul64(s0, 0xc200_0000_0000_0000u64);
        let (l1, h1) = spec_clmul64(s1, 0xc200_0000_0000_0000u64);
        assert(spec_ghash_prep((l0, h0)) == (l1, h1)) by {
            // `b <= 63` and `c200...` has degree 63, so `s0 * c200` has degree <= 125 < 127 (no wrap!).
            assert((h0 & 0x8000_0000_0000_0000u64) == 0u64) by {
                lemma_clmul64_bit_eq(s0, 0xc200_0000_0000_0000u64, 127);
                let f127 = |i: int| spec_bit64(s0, i) && spec_bit64(0xc200_0000_0000_0000u64, 127 - i);
                assert forall|i: int| 0 <= i < 64 implies !#[trigger] f127(i) by {
                    if i == 63 {
                        let bu = (b - 1) as u64;
                        assert((((1u64 << bu) >> 63u64) & 1u64) == 0u64) by (bit_vector)
                            requires bu < 63u64;
                    }
                };
                lemma_xor_range_zero(f127, 64);
                assert(((h0 >> 63u64) & 1u64) == 0u64);
                assert((h0 & 0x8000_0000_0000_0000u64) == 0u64) by (bit_vector)
                    requires ((h0 >> 63u64) & 1u64) == 0u64;
            };
            assert forall|k: int| 0 <= k < 64 implies spec_bit64(l1, k) == spec_bit64(l0 << 1u64, k) by {
                lemma_clmul64_bit_eq(s1, 0xc200_0000_0000_0000u64, k);
                if k > 0 {
                    lemma_clmul64_bit_eq(s0, 0xc200_0000_0000_0000u64, k - 1);
                }
                lemma_clmul64_shift_bit(s0, 0xc200_0000_0000_0000u64, b, k);
                let ku = k as u64;
                if k == 0 {
                    assert((((l0 << 1u64) >> 0u64) & 1u64) == 0u64) by (bit_vector);
                } else {
                    let km1 = (k - 1) as u64;
                    assert(((((l0 << 1u64) >> ku) & 1u64) != 0u64) == (((l0 >> km1) & 1u64) != 0u64)) by (bit_vector)
                        requires 1u64 <= ku && ku < 64u64, km1 == (ku - 1u64) as u64;
                }
            };
            assert forall|k: int| 0 <= k < 64 implies spec_bit64(h1, k) == spec_bit64((h0 << 1u64) | (l0 >> 63u64), k) by {
                lemma_clmul64_bit_eq(s1, 0xc200_0000_0000_0000u64, k + 64);
                lemma_clmul64_bit_eq(s0, 0xc200_0000_0000_0000u64, k + 63);
                lemma_clmul64_shift_bit(s0, 0xc200_0000_0000_0000u64, b, k + 64);
                let ku = k as u64;
                if k == 0 {
                    assert((((((h0 << 1u64) | (l0 >> 63u64)) >> 0u64) & 1u64) != 0u64) == (((l0 >> 63u64) & 1u64) != 0u64)) by (bit_vector);
                } else {
                    let km1 = (k - 1) as u64;
                    assert((((((h0 << 1u64) | (l0 >> 63u64)) >> ku) & 1u64) != 0u64) == (((h0 >> km1) & 1u64) != 0u64)) by (bit_vector)
                        requires 1u64 <= ku && ku < 64u64, km1 == (ku - 1u64) as u64;
                }
            };
            lemma_u64_eq_of_bits(l1, l0 << 1u64);
            lemma_u64_eq_of_bits(h1, (h0 << 1u64) | (l0 >> 63u64));
        };
        lemma_prep_n_add((l0, h0), 1, 64);
        lemma_prep_n_add((l0, h0), 64, 1);
        assert(spec_ghash_prep_n((l0, h0), 1) == spec_ghash_prep((l0, h0))) by {
            reveal_with_fuel(spec_ghash_prep_n, 2);
        };
        assert(spec_ghash_prep_n((l0, h0), 1) == (l1, h1));
        assert(spec_ghash_prep_n((l1, h1), 64) == spec_ghash_prep_n((l0, h0), 65));
        assert(spec_ghash_prep_n(spec_ghash_prep_n((l0, h0), 64), 1) == spec_ghash_prep(spec_ghash_prep_n((l0, h0), 64))) by {
            reveal_with_fuel(spec_ghash_prep_n, 2);
        };
        assert(spec_ghash_prep_n((0u64, 0xc200_0000_0000_0000u64), b)
            == spec_ghash_prep(spec_ghash_prep_n((0u64, 0xc200_0000_0000_0000u64), (b - 1) as nat)));
    }
}

proof fn lemma_clmul64_shift_bit(s0: u64, c: u64, b: nat, k: int)
    requires
        1 <= b < 64,
        s0 == 1u64 << ((b - 1) as u64),
        0 <= k < 128,
    ensures
        spec_clmul64_bit(1u64 << (b as u64), c, k)
            == (if k == 0 { false } else { spec_clmul64_bit(s0, c, k - 1) }),
{
    let s1 = 1u64 << (b as u64);
    assert(forall|i: int| 0 <= i < 64 && i != b as int ==> !spec_bit64(s1, i)) by {
        assert forall|i: int| 0 <= i < 64 && i != b as int implies !spec_bit64(s1, i) by {
            let bu = b as u64;
            let iu = i as u64;
            assert((((1u64 << bu) >> iu) & 1u64) == 0u64) by (bit_vector)
                requires bu < 64u64, iu < 64u64, iu != bu;
        };
    };
    assert(forall|i: int| 0 <= i < 64 && i != (b - 1) as int ==> !spec_bit64(s0, i)) by {
        assert forall|i: int| 0 <= i < 64 && i != (b - 1) as int implies !spec_bit64(s0, i) by {
            let bu = (b - 1) as u64;
            let iu = i as u64;
            assert((((1u64 << bu) >> iu) & 1u64) == 0u64) by (bit_vector)
                requires bu < 64u64, iu < 64u64, iu != bu;
        };
    };
    let g1 = |i: int| spec_bit64(s1, i) && spec_bit64(c, k - i);
    assert forall|i: int| 0 <= i < 64 && i != b as int implies !#[trigger] g1(i) by {
        assert(!spec_bit64(s1, i));
    };
    lemma_xor_range_single(g1, 64, b as int);
    assert(spec_bit64(s1, b as int)) by {
        let bu = b as u64;
        assert((((1u64 << bu) >> bu) & 1u64) == 1u64) by (bit_vector) requires bu < 64u64;
    };
    if k > 0 {
        let g0 = |i: int| spec_bit64(s0, i) && spec_bit64(c, (k - 1) - i);
        assert forall|i: int| 0 <= i < 64 && i != (b - 1) as int implies !#[trigger] g0(i) by {
            assert(!spec_bit64(s0, i));
        };
        lemma_xor_range_single(g0, 64, (b - 1) as int);
        assert(spec_bit64(s0, (b - 1) as int)) by {
            let bu = (b - 1) as u64;
            assert((((1u64 << bu) >> bu) & 1u64) == 1u64) by (bit_vector) requires bu < 64u64;
        };
    }
}

/// Core 128-bit Gueron reduction identity:
/// `t^128 * spec_reduce_256(p) == spec_eval_poly256_mod(p, 256) (mod R_ref)`.
proof fn lemma_prep128_reduce_256(p: (u64, u64, u64, u64))
    ensures
        spec_ghash_prep_n(spec_reduce_256(p), 128) == spec_eval_poly256_mod(p, 256),
{
    let r1 = spec_ghash_reduce64((p.0, p.1));
    let r2 = spec_ghash_reduce64(r1);
    lemma_prep64_reduce64(r1);
    lemma_prep64_reduce64((p.0, p.1));
    lemma_prep_n_add(r2, 64, 64);
    lemma_prep_n_xor((p.2, p.3), r2, 128);
    lemma_eval_poly256_split(p);
    let hi = spec_ghash_prep_n((p.2, p.3), 128);
    let h0 = hi.0; let h1 = hi.1; let p0 = p.0; let p1 = p.1;
    assert((h0 ^ p0) == (p0 ^ h0) && (h1 ^ p1) == (p1 ^ h1)) by (bit_vector);
}

proof fn lemma_eval_poly256_split(p: (u64, u64, u64, u64))
    ensures
        spec_eval_poly256_mod(p, 256)
            == {
                let lo = (p.0, p.1);
                let hi = spec_ghash_prep_n((p.2, p.3), 128);
                (lo.0 ^ hi.0, lo.1 ^ hi.1)
            },
{
    lemma_eval_poly256_lo(p, 128);
    lemma_eval_poly256_hi(p, 256);
}

proof fn lemma_eval_poly256_lo(p: (u64, u64, u64, u64), k: nat)
    requires
        k <= 128,
    ensures
        spec_eval_poly256_mod(p, k) == (
            if k < 64 { p.0 & (((1u64 << (k as u64)) - 1u64) as u64) } else { p.0 },
            if k <= 64 { 0u64 } else if k == 128 { p.1 } else { p.1 & (((1u64 << ((k - 64) as u64)) - 1u64) as u64) },
        ),
    decreases k,
{
    if k == 0 {
        let p0 = p.0;
        assert((p0 & (((1u64 << 0u64) - 1u64) as u64)) == 0u64) by (bit_vector);
    } else {
        lemma_eval_poly256_lo(p, (k - 1) as nat);
        if k <= 64 {
            lemma_prep64_high_eq(1u64, (k - 1) as nat);
            let bi = (k - 1) as u64;
            let ku = k as u64;
            let pm = ((1u64 << bi) - 1u64) as u64;
            let cm = if k == 64 { u64::MAX } else { ((1u64 << ku) - 1u64) as u64 };
            let p0 = p.0;
            let bit = (((p0 >> bi) & 1u64) != 0u64);
            let term0 = if bit { 1u64 << bi } else { 0u64 };
            if k < 64 {
                assert(((p0 & pm) ^ term0) == (p0 & cm)) by (bit_vector)
                    requires
                        bi < 63u64, ku == (bi + 1u64) as u64,
                        pm == ((1u64 << bi) - 1u64) as u64,
                        cm == ((1u64 << ku) - 1u64) as u64,
                        bit == (((p0 >> bi) & 1u64) != 0u64),
                        term0 == (if bit { 1u64 << bi } else { 0u64 });
            } else {
                assert(((p0 & pm) ^ term0) == p0) by (bit_vector)
                    requires
                        bi == 63u64,
                        pm == ((1u64 << 63u64) - 1u64) as u64,
                        bit == (((p0 >> 63u64) & 1u64) != 0u64),
                        term0 == (if bit { 1u64 << 63u64 } else { 0u64 });
            }
            if k > 1 {
                let sh = (65 - k) as u64;
                assert((1u64 >> sh) == 0u64) by (bit_vector) requires 1u64 <= sh && sh < 64u64;
            }
            assert(spec_ghash_prep_n((1u64, 0u64), (k - 1) as nat) == (1u64 << bi, 0u64));
            let prev = spec_eval_poly256_mod(p, (k - 1) as nat);
            let pv0 = prev.0; let pv1 = prev.1;
            assert((pv0 ^ 0u64) == pv0 && (pv1 ^ 0u64) == pv1) by (bit_vector);
            let res = spec_eval_poly256_mod(p, k);
            assert(spec_bit256(p, (k - 1) as int) == bit);
            assert(res == (if k < 64 { p.0 & cm } else { p.0 }, 0u64));
        } else {
            lemma_prep64_high_eq(1u64, 64);
            lemma_prep_n_add((1u64, 0u64), 64, (k - 65) as nat);
            lemma_prep64_high_eq_hi(1u64, (k - 65) as nat);
            let bi = (k - 65) as u64;
            let ku = (k - 64) as u64;
            let pm = if k == 65 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 };
            let cm = if k == 128 { u64::MAX } else { ((1u64 << ku) - 1u64) as u64 };
            let p1 = p.1;
            let bit = (((p1 >> bi) & 1u64) != 0u64);
            let term1 = if bit { 1u64 << bi } else { 0u64 };
            assert(spec_ghash_prep_n((1u64, 0u64), (k - 1) as nat) == (0u64, 1u64 << bi));
            let prev = spec_eval_poly256_mod(p, (k - 1) as nat);
            let pv0 = prev.0; let pv1 = prev.1;
            assert((pv0 ^ 0u64) == pv0 && (pv1 ^ 0u64) == pv1) by (bit_vector);
            assert(spec_bit256(p, (k - 1) as int) == bit);
            if k < 128 {
                assert(((p1 & pm) ^ term1) == (p1 & cm)) by (bit_vector)
                    requires
                        bi < 63u64, ku == (bi + 1u64) as u64,
                        pm == ((1u64 << bi) - 1u64) as u64,
                        cm == ((1u64 << ku) - 1u64) as u64,
                        bit == (((p1 >> bi) & 1u64) != 0u64),
                        term1 == (if bit { 1u64 << bi } else { 0u64 });
            } else {
                assert(((p1 & pm) ^ term1) == p1) by (bit_vector)
                    requires
                        bi == 63u64,
                        pm == ((1u64 << 63u64) - 1u64) as u64,
                        bit == (((p1 >> 63u64) & 1u64) != 0u64),
                        term1 == (if bit { 1u64 << 63u64 } else { 0u64 });
            }
            if k == 65 {
                assert(((1u64 << 0u64) - 1u64) as u64 == 0u64) by (bit_vector);
                assert(pm == 0u64);
                assert((p1 & 0u64) == 0u64) by (bit_vector);
                assert(pv1 == 0u64 && (pv1 ^ term1) == (p1 & cm)) by (bit_vector)
                    requires
                        pv1 == 0u64,
                        (p1 & 0u64) == 0u64,
                        ((p1 & pm) ^ term1) == (p1 & cm),
                        pm == 0u64;
            }
            let res = spec_eval_poly256_mod(p, k);
            assert(res == (p.0, if k == 128 { p.1 } else { p.1 & cm }));
        }
    }
}

proof fn lemma_prep64_high_eq_hi(v: u64, n: nat)
    requires
        n < 64,
        v == 1u64,
    ensures
        spec_ghash_prep_n((0u64, v), n) == (0u64, v << (n as u64)),
    decreases n,
{
    if n == 0 {
        assert((v << 0u64) == v) by (bit_vector);
    } else {
        lemma_prep64_high_eq_hi(v, (n - 1) as nat);
        let sh = (n - 1) as u64;
        let nu = n as u64;
        let pv = v << sh;
        assert((pv & 0x8000_0000_0000_0000u64) == 0u64) by (bit_vector)
            requires v == 1u64, sh < 63u64, pv == (v << sh);
        assert((pv << 1u64) == (v << nu)) by (bit_vector)
            requires v == 1u64, sh < 63u64, nu == (sh + 1u64) as u64, pv == (v << sh);
        assert((0u64 << 1u64) == 0u64 && (0u64 >> 63u64) == 0u64 && ((pv << 1u64) | 0u64) == (pv << 1u64)) by (bit_vector);
    }
}

proof fn lemma_eval_poly256_hi(p: (u64, u64, u64, u64), k: nat)
    requires
        128 <= k <= 256,
    ensures
        spec_eval_poly256_mod(p, k) == {
            let lo = (p.0, p.1);
            let m = (k - 128) as nat;
            let hi_raw = (
                if m < 64 { p.2 & (((1u64 << (m as u64)) - 1u64) as u64) } else { p.2 },
                if m <= 64 { 0u64 } else if m == 128 { p.3 } else { p.3 & (((1u64 << ((m - 64) as u64)) - 1u64) as u64) },
            );
            let hi = spec_ghash_prep_n(hi_raw, 128);
            (lo.0 ^ hi.0, lo.1 ^ hi.1)
        },
    decreases k,
{
    if k == 128 {
        lemma_eval_poly256_lo(p, 128);
        lemma_prep_n_zero(128);
        let p0 = p.0; let p1 = p.1; let p2 = p.2;
        assert((p2 & (((1u64 << 0u64) - 1u64) as u64)) == 0u64) by (bit_vector);
        assert((p0 ^ 0u64) == p0 && (p1 ^ 0u64) == p1) by (bit_vector);
    } else {
        lemma_eval_poly256_hi(p, (k - 1) as nat);
        let m_prev = (k - 129) as nat;
        let m = (k - 128) as nat;
        let hi_prev = (
            if m_prev < 64 { p.2 & (((1u64 << (m_prev as u64)) - 1u64) as u64) } else { p.2 },
            if m_prev <= 64 { 0u64 } else { p.3 & (((1u64 << ((m_prev - 64) as u64)) - 1u64) as u64) },
        );
        let hi_cur = (
            if m < 64 { p.2 & (((1u64 << (m as u64)) - 1u64) as u64) } else { p.2 },
            if m <= 64 { 0u64 } else if m == 128 { p.3 } else { p.3 & (((1u64 << ((m - 64) as u64)) - 1u64) as u64) },
        );
        let bit = spec_bit256(p, (k - 1) as int);
        let unit_m = if bit { spec_ghash_prep_n((1u64, 0u64), m_prev) } else { (0u64, 0u64) };
        assert((hi_prev.0 ^ unit_m.0, hi_prev.1 ^ unit_m.1) == hi_cur) by {
            lemma_eval_poly256_lo((p.2, p.3, 0u64, 0u64), m);
            lemma_eval_poly256_lo((p.2, p.3, 0u64, 0u64), m_prev);
        };
        lemma_prep_n_add((1u64, 0u64), m_prev, 128);
        lemma_prep_n_xor(hi_prev, unit_m, 128);
        if !bit { lemma_prep_n_zero(128); }
        let hp = spec_ghash_prep_n(hi_prev, 128);
        let um = spec_ghash_prep_n(unit_m, 128);
        let p0 = p.0; let p1 = p.1; let h0 = hp.0; let h1 = hp.1; let u0 = um.0; let u1 = um.1;
        assert(((p0 ^ h0) ^ u0) == (p0 ^ (h0 ^ u0)) && ((p1 ^ h1) ^ u1) == (p1 ^ (h1 ^ u1))) by (bit_vector);
    }
}

proof fn lemma_prep_n_injective(a: (u64, u64), b: (u64, u64), n: nat)
    requires
        spec_ghash_prep_n(a, n) == spec_ghash_prep_n(b, n),
    ensures
        a == b,
    decreases n,
{
    if n > 0 {
        let pa = spec_ghash_prep_n(a, (n - 1) as nat);
        let pb = spec_ghash_prep_n(b, (n - 1) as nat);
        lemma_prep_shift_v_inverse(pa);
        lemma_prep_shift_v_inverse(pb);
        lemma_prep_n_injective(a, b, (n - 1) as nat);
    }
}

/// Core theorem linking `spec_ghash_mul` to `reduce(kmul(x, prep(h)))`!
pub proof fn lemma_ghash_reduce_kmul_prep_eq_spec_mul(
    x_hi: u64,
    x_lo: u64,
    h_hi: u64,
    h_lo: u64,
)
    ensures
        ({
            let x = (x_lo, x_hi);
            let h = (h_lo, h_hi);
            let hp = spec_ghash_prep(h);
            let (lo, mid, hi) = spec_kmul_parts(x, hp);
            let (rlo, rhi) = spec_ghash_reduce_parts(lo, mid, hi);
            (rhi, rlo) == spec_ghash_mul(x_hi, x_lo, h_hi, h_lo)
        }),
{
    let x = (x_lo, x_hi);
    let h = (h_lo, h_hi);
    let hp = spec_ghash_prep(h);
    let (lo, mid, hi) = spec_kmul_parts(x, hp);
    let p = spec_parts_to_256(lo, mid, hi);
    let r = spec_ghash_reduce_parts(lo, mid, hi);
    lemma_prep128_reduce_256(p);
    lemma_kmul_parts_eq_clmul128(x, hp);
    assert(spec_eval_poly256_mod(p, 256) == spec_eval_poly256_mod_fn(|i: int| spec_clmul128_bit(x, hp, i), 256)) by {
        lemma_eval_poly256_eq_fn(p, |i: int| spec_clmul128_bit(x, hp, i), 256);
    };
    lemma_eval_clmul128_eq_mul_from(x, hp, 256);
    lemma_ghash_mul_from_prep_shift(x_hi, x_lo, h_hi, h_lo, 0);
    let (zh, zl) = spec_ghash_mul(x_hi, x_lo, h_hi, h_lo);
    assert(spec_ghash_prep_n(r, 128) == spec_eval_poly256_mod(p, 256));
    assert(spec_ghash_prep_n((zl, zh), 128) == spec_mul_acc(x, hp, 128));
    assert(spec_ghash_prep_n(r, 128) == spec_ghash_prep_n((zl, zh), 128));
    lemma_prep_n_injective(r, (zl, zh), 128);
}

proof fn lemma_eval_poly256_eq_fn(p: (u64, u64, u64, u64), f: spec_fn(int) -> bool, k: nat)
    requires
        forall|i: int| 0 <= i < k ==> spec_bit256(p, i) == #[trigger] f(i),
    ensures
        spec_eval_poly256_mod(p, k) == spec_eval_poly256_mod_fn(f, k),
    decreases k,
{
    if k > 0 {
        lemma_eval_poly256_eq_fn(p, f, (k - 1) as nat);
    }
}

proof fn lemma_eval_clmul128_eq_mul_from(x: (u64, u64), v: (u64, u64), k: nat)
    requires
        k <= 256,
    ensures
        ({
            let p_val = spec_eval_poly256_mod_fn(|i: int| spec_clmul128_bit(x, v, i), k);
            k < 256 || p_val == spec_mul_acc(x, v, 128)
        }),
{
    // Helper defined inline via `spec_mul_acc` below.
    if k == 256 {
        lemma_eval_clmul128_full(x, v);
    }
}

pub open spec fn spec_eval_poly256_mod_fn(f: spec_fn(int) -> bool, k: nat) -> (u64, u64)
    decreases k,
{
    if k == 0 {
        (0u64, 0u64)
    } else {
        let prev = spec_eval_poly256_mod_fn(f, (k - 1) as nat);
        let term = if f((k - 1) as int) {
            spec_ghash_prep_n((1u64, 0u64), (k - 1) as nat)
        } else {
            (0u64, 0u64)
        };
        (prev.0 ^ term.0, prev.1 ^ term.1)
    }
}

pub open spec fn spec_mul_acc(x: (u64, u64), v: (u64, u64), n: nat) -> (u64, u64)
    decreases n,
{
    if n == 0 {
        (0u64, 0u64)
    } else {
        let prev = spec_mul_acc(x, v, (n - 1) as nat);
        let term = if spec_bit128(x.0, x.1, (n - 1) as int) {
            spec_ghash_prep_n(v, (n - 1) as nat)
        } else {
            (0u64, 0u64)
        };
        (prev.0 ^ term.0, prev.1 ^ term.1)
    }
}

proof fn lemma_eval_poly256_fn_congr(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, k: nat)
    requires
        forall|i: int| 0 <= i < k ==> #[trigger] f(i) == #[trigger] g(i),
    ensures
        spec_eval_poly256_mod_fn(f, k) == spec_eval_poly256_mod_fn(g, k),
    decreases k,
{
    if k > 0 {
        lemma_eval_poly256_fn_congr(f, g, (k - 1) as nat);
    }
}

proof fn lemma_eval_poly256_fn_xor(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, k: nat)
    ensures
        spec_eval_poly256_mod_fn(|i: int| spec_bxor(f(i), g(i)), k) == {
            let a = spec_eval_poly256_mod_fn(f, k);
            let b = spec_eval_poly256_mod_fn(g, k);
            (a.0 ^ b.0, a.1 ^ b.1)
        },
    decreases k,
{
    if k > 0 {
        lemma_eval_poly256_fn_xor(f, g, (k - 1) as nat);
        let a = spec_eval_poly256_mod_fn(f, (k - 1) as nat);
        let b = spec_eval_poly256_mod_fn(g, (k - 1) as nat);
        let u = spec_ghash_prep_n((1u64, 0u64), (k - 1) as nat);
        let bf = f((k - 1) as int);
        let bg = g((k - 1) as int);
        let tf = if bf { u } else { (0u64, 0u64) };
        let tg = if bg { u } else { (0u64, 0u64) };
        let tfg = if spec_bxor(bf, bg) { u } else { (0u64, 0u64) };
        let a0 = a.0; let a1 = a.1; let b0 = b.0; let b1 = b.1;
        let u0 = u.0; let u1 = u.1;
        let tf0 = tf.0; let tf1 = tf.1; let tg0 = tg.0; let tg1 = tg.1;
        let tfg0 = tfg.0; let tfg1 = tfg.1;
        assert(((a0 ^ b0) ^ tfg0) == ((a0 ^ tf0) ^ (b0 ^ tg0))
            && ((a1 ^ b1) ^ tfg1) == ((a1 ^ tf1) ^ (b1 ^ tg1))) by (bit_vector)
            requires
                tf0 == (if bf { u0 } else { 0u64 }),
                tf1 == (if bf { u1 } else { 0u64 }),
                tg0 == (if bg { u0 } else { 0u64 }),
                tg1 == (if bg { u1 } else { 0u64 }),
                tfg0 == (if bf != bg { u0 } else { 0u64 }),
                tfg1 == (if bf != bg { u1 } else { 0u64 });
    } else {
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    }
}

proof fn lemma_eval_clmul128_term(x: (u64, u64), v: (u64, u64), i: nat)
    requires
        i < 128,
    ensures
        spec_eval_poly256_mod_fn(|k: int| spec_bit128(x.0, x.1, i as int) && spec_bit128(v.0, v.1, k - i as int), 256)
            == (if spec_bit128(x.0, x.1, i as int) { spec_ghash_prep_n(v, i) } else { (0u64, 0u64) }),
{
    let f = |k: int| spec_bit128(x.0, x.1, i as int) && spec_bit128(v.0, v.1, k - i as int);
    if !spec_bit128(x.0, x.1, i as int) {
        lemma_eval_poly256_fn_zero(f, 256);
    } else {
        let g = |k: int| spec_bit128(v.0, v.1, k - i as int);
        lemma_eval_poly256_fn_congr(f, g, 256);
        lemma_eval_poly256_fn_shift(v, i, 256);
    }
}

proof fn lemma_eval_poly256_fn_zero(f: spec_fn(int) -> bool, k: nat)
    requires
        forall|i: int| 0 <= i < k ==> !#[trigger] f(i),
    ensures
        spec_eval_poly256_mod_fn(f, k) == (0u64, 0u64),
    decreases k,
{
    if k > 0 {
        lemma_eval_poly256_fn_zero(f, (k - 1) as nat);
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    }
}

proof fn lemma_eval_poly256_fn_shift(v: (u64, u64), i: nat, k: nat)
    requires
        i < 128,
        k <= 256,
    ensures
        spec_eval_poly256_mod_fn(|j: int| spec_bit128(v.0, v.1, j - i as int), k) == {
            let m = if k <= i { 0nat } else if k - i >= 128 { 128nat } else { (k - i) as nat };
            let raw = (
                if m < 64 { v.0 & (((1u64 << (m as u64)) - 1u64) as u64) } else { v.0 },
                if m <= 64 { 0u64 } else if m == 128 { v.1 } else { v.1 & (((1u64 << ((m - 64) as u64)) - 1u64) as u64) },
            );
            spec_ghash_prep_n(raw, i)
        },
    decreases k,
{
    if k == 0 {
        lemma_prep_n_zero(i);
        let v0 = v.0;
        assert((v0 & (((1u64 << 0u64) - 1u64) as u64)) == 0u64) by (bit_vector);
    } else {
        lemma_eval_poly256_fn_shift(v, i, (k - 1) as nat);
        if k > i && k - i <= 128 {
            let m_prev = (k - 1 - i) as nat;
            let m = (k - i) as nat;
            let raw_prev = (
                if m_prev < 64 { v.0 & (((1u64 << (m_prev as u64)) - 1u64) as u64) } else { v.0 },
                if m_prev <= 64 { 0u64 } else { v.1 & (((1u64 << ((m_prev - 64) as u64)) - 1u64) as u64) },
            );
            let raw_cur = (
                if m < 64 { v.0 & (((1u64 << (m as u64)) - 1u64) as u64) } else { v.0 },
                if m <= 64 { 0u64 } else if m == 128 { v.1 } else { v.1 & (((1u64 << ((m - 64) as u64)) - 1u64) as u64) },
            );
            let bit = spec_bit128(v.0, v.1, m_prev as int);
            let unit_m = if bit { spec_ghash_prep_n((1u64, 0u64), m_prev) } else { (0u64, 0u64) };
            assert((raw_prev.0 ^ unit_m.0, raw_prev.1 ^ unit_m.1) == raw_cur) by {
                lemma_eval_poly256_lo((v.0, v.1, 0u64, 0u64), m);
                lemma_eval_poly256_lo((v.0, v.1, 0u64, 0u64), m_prev);
            };
            lemma_prep_n_add((1u64, 0u64), m_prev, i);
            lemma_prep_n_xor(raw_prev, unit_m, i);
            if !bit { lemma_prep_n_zero(i); }
        } else {
            let p0 = spec_eval_poly256_mod_fn(|j: int| spec_bit128(v.0, v.1, j - i as int), (k - 1) as nat);
            let p00 = p0.0; let p01 = p0.1;
            assert((p00 ^ 0u64) == p00 && (p01 ^ 0u64) == p01) by (bit_vector);
        }
    }
}

proof fn lemma_eval_clmul128_full(x: (u64, u64), v: (u64, u64))
    ensures
        spec_eval_poly256_mod_fn(|k: int| spec_clmul128_bit(x, v, k), 256)
            == spec_mul_acc(x, v, 128),
{
    let f = |k: int| spec_clmul128_bit(x, v, k);
    let g = |k: int| spec_xor_range(|i: int| spec_bit128(x.0, x.1, i) && spec_bit128(v.0, v.1, k - i), 128);
    lemma_eval_poly256_fn_congr(f, g, 256);
    lemma_eval_clmul128_full_ind(x, v, 128);
}

proof fn lemma_eval_clmul128_full_ind(x: (u64, u64), v: (u64, u64), n: nat)
    requires
        n <= 128,
    ensures
        spec_eval_poly256_mod_fn(
            |k: int| spec_xor_range(|i: int| spec_bit128(x.0, x.1, i) && spec_bit128(v.0, v.1, k - i), n),
            256,
        ) == spec_mul_acc(x, v, n),
    decreases n,
{
    let f_cur = |k: int| spec_xor_range(|i: int| spec_bit128(x.0, x.1, i) && spec_bit128(v.0, v.1, k - i), n);
    if n == 0 {
        lemma_eval_poly256_fn_zero(f_cur, 256);
    } else {
        lemma_eval_clmul128_full_ind(x, v, (n - 1) as nat);
        let f_prev = |k: int| spec_xor_range(|i: int| spec_bit128(x.0, x.1, i) && spec_bit128(v.0, v.1, k - i), (n - 1) as nat);
        let f_term = |k: int| spec_bit128(x.0, x.1, (n - 1) as int) && spec_bit128(v.0, v.1, k - (n - 1) as int);
        lemma_eval_poly256_fn_congr(f_cur, |k: int| spec_bxor(f_prev(k), f_term(k)), 256);
        lemma_eval_poly256_fn_xor(f_prev, f_term, 256);
        lemma_eval_clmul128_term(x, v, (n - 1) as nat);
    }
}

proof fn lemma_prep_mul_acc_right(x: (u64, u64), v: (u64, u64), n: nat)
    ensures
        spec_ghash_prep(spec_mul_acc(x, v, n)) == spec_mul_acc(x, spec_ghash_prep(v), n),
    decreases n,
{
    if n == 0 {
        assert(spec_ghash_prep((0u64, 0u64)) == (0u64, 0u64)) by (compute_only);
    } else {
        lemma_prep_mul_acc_right(x, v, (n - 1) as nat);
        let prev = spec_mul_acc(x, v, (n - 1) as nat);
        let term = if spec_bit128(x.0, x.1, (n - 1) as int) {
            spec_ghash_prep_n(v, (n - 1) as nat)
        } else {
            (0u64, 0u64)
        };
        lemma_prep_xor(prev, term);
        if spec_bit128(x.0, x.1, (n - 1) as int) {
            lemma_prep_n_add(v, 1, (n - 1) as nat);
            lemma_prep_n_add(v, (n - 1) as nat, 1);
            assert(spec_ghash_prep_n(v, 1) == spec_ghash_prep(v)) by {
                reveal_with_fuel(spec_ghash_prep_n, 2);
            };
            assert(spec_ghash_prep_n(spec_ghash_prep_n(v, (n - 1) as nat), 1) == spec_ghash_prep(spec_ghash_prep_n(v, (n - 1) as nat))) by {
                reveal_with_fuel(spec_ghash_prep_n, 2);
            };
        } else {
            assert(spec_ghash_prep((0u64, 0u64)) == (0u64, 0u64)) by (compute_only);
        }
    }
}

proof fn lemma_ghash_mul_from_prep_shift(x_hi: u64, x_lo: u64, h_hi: u64, h_lo: u64, i: nat)
    requires
        i <= 128,
    ensures
        ({
            let (zh, zl) = spec_ghash_mul_from(x_hi, x_lo, h_hi, h_lo, i);
            spec_ghash_prep_n((zl, zh), (128 - i) as nat)
                == spec_mul_acc((x_lo, x_hi), spec_ghash_prep((h_lo, h_hi)), (128 - i) as nat)
        }),
    decreases 128 - i,
{
    if i == 128 {
        lemma_prep_n_zero(0);
    } else {
        let (nh, nl) = spec_ghash_shift_v(h_hi, h_lo);
        lemma_ghash_mul_from_prep_shift(x_hi, x_lo, nh, nl, i + 1);
        lemma_prep_shift_v_inverse((h_lo, h_hi));
        let (rh, rl) = spec_ghash_mul_from(x_hi, x_lo, nh, nl, i + 1);
        let bit = spec_ghash_bit(x_hi, x_lo, i);
        assert((bit != 0u64) == spec_bit128(x_lo, x_hi, (127 - i) as int)) by {
            if i < 64 {
                let sh = (63 - i) as u64;
                assert(((x_hi >> sh) & 1u64) != 0u64 == spec_bit64(x_hi, 63 - i as int));
            } else {
                let sh = (127 - i) as u64;
                assert(((x_lo >> sh) & 1u64) != 0u64 == spec_bit64(x_lo, 127 - i as int));
            }
        };
        let th = if bit != 0u64 { h_hi } else { 0u64 };
        let tl = if bit != 0u64 { h_lo } else { 0u64 };
        lemma_prep_n_xor((tl, th), (rl, rh), (128 - i) as nat);
        lemma_prep_n_add((tl, th), 1, (127 - i) as nat);
        lemma_prep_n_add((rl, rh), (127 - i) as nat, 1);
        assert(spec_ghash_prep_n(spec_ghash_prep_n((rl, rh), (127 - i) as nat), 1)
            == spec_ghash_prep(spec_ghash_prep_n((rl, rh), (127 - i) as nat))) by {
            reveal_with_fuel(spec_ghash_prep_n, 2);
        };
        lemma_prep_mul_acc_right((x_lo, x_hi), (h_lo, h_hi), (127 - i) as nat);
        let p_prev = spec_mul_acc((x_lo, x_hi), spec_ghash_prep((h_lo, h_hi)), (127 - i) as nat);
        let t_cur = if bit != 0u64 { spec_ghash_prep_n(spec_ghash_prep((h_lo, h_hi)), (127 - i) as nat) } else { (0u64, 0u64) };
        if bit == 0u64 {
            lemma_prep_n_zero((128 - i) as nat);
        } else {
            assert(spec_ghash_prep_n((tl, th), 1) == spec_ghash_prep((h_lo, h_hi))) by {
                reveal_with_fuel(spec_ghash_prep_n, 2);
            };
        }
        assert(spec_ghash_prep_n((rl, rh), (128 - i) as nat) == p_prev);
        assert(spec_ghash_prep_n((tl, th), (128 - i) as nat) == t_cur);
        let t0 = t_cur.0; let t1 = t_cur.1; let p0 = p_prev.0; let p1 = p_prev.1;
        assert((t0 ^ p0) == (p0 ^ t0) && (t1 ^ p1) == (p1 ^ t1)) by (bit_vector);
    }
}

/// 4-block Horner aggregation identity over `spec_ghash_mul`.
pub proof fn lemma_ghash_4block_eq_4mul(
    y: (u64, u64),
    h: (u64, u64),
    x0: (u64, u64),
    x1: (u64, u64),
    x2: (u64, u64),
    x3: (u64, u64),
)
    ensures
        ({
            let h1p = spec_ghash_prep(h);
            let h2 = {
                let (lo, mid, hi) = spec_kmul_parts(h, h1p);
                spec_ghash_reduce_parts(lo, mid, hi)
            };
            let h2p = spec_ghash_prep(h2);
            let h3 = {
                let (lo, mid, hi) = spec_kmul_parts(h2, h1p);
                spec_ghash_reduce_parts(lo, mid, hi)
            };
            let h3p = spec_ghash_prep(h3);
            let h4 = {
                let (lo, mid, hi) = spec_kmul_parts(h3, h1p);
                spec_ghash_reduce_parts(lo, mid, hi)
            };
            let h4p = spec_ghash_prep(h4);
            let a0 = (x0.0 ^ y.0, x0.1 ^ y.1);
            let (l0, m0, hi0) = spec_kmul_parts(a0, h4p);
            let (l1, m1, hi1) = spec_kmul_parts(x1, h3p);
            let (l2, m2, hi2) = spec_kmul_parts(x2, h2p);
            let (l3, m3, hi3) = spec_kmul_parts(x3, h1p);
            let lo = (l0.0 ^ l1.0 ^ l2.0 ^ l3.0, l0.1 ^ l1.1 ^ l2.1 ^ l3.1);
            let mid = (m0.0 ^ m1.0 ^ m2.0 ^ m3.0, m0.1 ^ m1.1 ^ m2.1 ^ m3.1);
            let hi = (hi0.0 ^ hi1.0 ^ hi2.0 ^ hi3.0, hi0.1 ^ hi1.1 ^ hi2.1 ^ hi3.1);
            let agg = spec_ghash_reduce_parts(lo, mid, hi);
            let (s1h, s1l) = spec_ghash_mul(y.1 ^ x0.1, y.0 ^ x0.0, h.1, h.0);
            let (s2h, s2l) = spec_ghash_mul(s1h ^ x1.1, s1l ^ x1.0, h.1, h.0);
            let (s3h, s3l) = spec_ghash_mul(s2h ^ x2.1, s2l ^ x2.0, h.1, h.0);
            let (s4h, s4l) = spec_ghash_mul(s3h ^ x3.1, s3l ^ x3.0, h.1, h.0);
            agg == (s4l, s4h)
        }),
{
    let h1p = spec_ghash_prep(h);
    let (h2l, h2m, h2hi) = spec_kmul_parts(h, h1p);
    let h2 = spec_ghash_reduce_parts(h2l, h2m, h2hi);
    let h2p = spec_ghash_prep(h2);
    let (h3l, h3m, h3hi) = spec_kmul_parts(h2, h1p);
    let h3 = spec_ghash_reduce_parts(h3l, h3m, h3hi);
    let h3p = spec_ghash_prep(h3);
    let (h4l, h4m, h4hi) = spec_kmul_parts(h3, h1p);
    let h4 = spec_ghash_reduce_parts(h4l, h4m, h4hi);
    let h4p = spec_ghash_prep(h4);
    let a0 = (x0.0 ^ y.0, x0.1 ^ y.1);
    let (l0, m0, hi0) = spec_kmul_parts(a0, h4p);
    let (l1, m1, hi1) = spec_kmul_parts(x1, h3p);
    let (l2, m2, hi2) = spec_kmul_parts(x2, h2p);
    let (l3, m3, hi3) = spec_kmul_parts(x3, h1p);
    let lo = (l0.0 ^ l1.0 ^ l2.0 ^ l3.0, l0.1 ^ l1.1 ^ l2.1 ^ l3.1);
    let mid = (m0.0 ^ m1.0 ^ m2.0 ^ m3.0, m0.1 ^ m1.1 ^ m2.1 ^ m3.1);
    let hi = (hi0.0 ^ hi1.0 ^ hi2.0 ^ hi3.0, hi0.1 ^ hi1.1 ^ hi2.1 ^ hi3.1);
    let agg = spec_ghash_reduce_parts(lo, mid, hi);
    // Reduce is XOR-linear!
    lemma_ghash_reduce_xor(l0, m0, hi0, l1, m1, hi1);
    lemma_ghash_reduce_xor((l0.0 ^ l1.0, l0.1 ^ l1.1), (m0.0 ^ m1.0, m0.1 ^ m1.1), (hi0.0 ^ hi1.0, hi0.1 ^ hi1.1), l2, m2, hi2);
    lemma_ghash_reduce_xor(
        (l0.0 ^ l1.0 ^ l2.0, l0.1 ^ l1.1 ^ l2.1),
        (m0.0 ^ m1.0 ^ m2.0, m0.1 ^ m1.1 ^ m2.1),
        (hi0.0 ^ hi1.0 ^ hi2.0, hi0.1 ^ hi1.1 ^ hi2.1),
        l3, m3, hi3,
    );
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(a0.1, a0.0, h4.1, h4.0);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(x1.1, x1.0, h3.1, h3.0);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(x2.1, x2.0, h2.1, h2.0);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(x3.1, x3.0, h.1, h.0);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(h.1, h.0, h.1, h.0);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(h2.1, h2.0, h.1, h.0);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(h3.1, h3.0, h.1, h.0);
    // Linearity and associativity of `spec_ghash_mul` in `GF(2^128)`.
    // First show `h * h2 == h2 * h` and `h * h3 == h3 * h` using associativity alone:
    lemma_ghash_mul_assoc(h, h, h);
    assert(spec_ghash_mul(h.1, h.0, h2.1, h2.0) == (h3.1, h3.0));
    lemma_ghash_mul_assoc(h, h2, h);
    assert(spec_ghash_mul(h.1, h.0, h3.1, h3.0) == (h4.1, h4.0));
    // Now expand `s1, s2, s3, s4`:
    let (y0, y1) = y; let (x00, x01) = x0;
    assert((y0 ^ x00) == (x00 ^ y0) && (y1 ^ x01) == (x01 ^ y1)) by (bit_vector);
    let (s1h, s1l) = spec_ghash_mul(y.1 ^ x0.1, y.0 ^ x0.0, h.1, h.0);
    let (s2h, s2l) = spec_ghash_mul(s1h ^ x1.1, s1l ^ x1.0, h.1, h.0);
    let (s3h, s3l) = spec_ghash_mul(s2h ^ x2.1, s2l ^ x2.0, h.1, h.0);
    let (s4h, s4l) = spec_ghash_mul(s3h ^ x3.1, s3l ^ x3.0, h.1, h.0);
    lemma_ghash_mul_assoc(a0, h, h3);
    let (t1h, t1l) = spec_ghash_mul(s1h, s1l, h3.1, h3.0);
    assert((t1h, t1l) == spec_ghash_mul(a0.1, a0.0, h4.1, h4.0));
    lemma_ghash_mul_distrib_left((s1l, s1h), x1, h);
    lemma_ghash_mul_distrib_left(spec_ghash_mul_pair((s1l, s1h), h), spec_ghash_mul_pair(x1, h), h2);
    lemma_ghash_mul_assoc((s1l, s1h), h, h2);
    lemma_ghash_mul_assoc(x1, h, h2);
    let (u1h, u1l) = spec_ghash_mul(x1.1, x1.0, h3.1, h3.0);
    let (t2h, t2l) = spec_ghash_mul(s2h, s2l, h2.1, h2.0);
    assert((t2h, t2l) == (t1h ^ u1h, t1l ^ u1l));
    lemma_ghash_mul_distrib_left((s2l, s2h), x2, h);
    lemma_ghash_mul_distrib_left(spec_ghash_mul_pair((s2l, s2h), h), spec_ghash_mul_pair(x2, h), h);
    lemma_ghash_mul_assoc((s2l, s2h), h, h);
    lemma_ghash_mul_assoc(x2, h, h);
    let (u2h, u2l) = spec_ghash_mul(x2.1, x2.0, h2.1, h2.0);
    let (t3h, t3l) = spec_ghash_mul(s3h, s3l, h.1, h.0);
    assert((t3h, t3l) == (t2h ^ u2h, t2l ^ u2l));
    lemma_ghash_mul_distrib_left((s3l, s3h), x3, h);
    let (u3h, u3l) = spec_ghash_mul(x3.1, x3.0, h.1, h.0);
    let r0 = spec_ghash_reduce_parts(l0, m0, hi0);
    let r1 = spec_ghash_reduce_parts(l1, m1, hi1);
    let r2 = spec_ghash_reduce_parts(l2, m2, hi2);
    let r3 = spec_ghash_reduce_parts(l3, m3, hi3);
    assert(agg == (r0.0 ^ r1.0 ^ r2.0 ^ r3.0, r0.1 ^ r1.1 ^ r2.1 ^ r3.1));
    assert((r0.1, r0.0) == (t1h, t1l));
    assert((r1.1, r1.0) == (u1h, u1l));
    assert((r2.1, r2.0) == (u2h, u2l));
    assert((r3.1, r3.0) == (u3h, u3l));
    assert(agg == (s4l, s4h));
}

pub open spec fn spec_ghash_mul_pair(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
    let (zh, zl) = spec_ghash_mul(a.1, a.0, b.1, b.0);
    (zl, zh)
}

proof fn lemma_ghash_reduce_xor(
    l0: (u64, u64),
    m0: (u64, u64),
    h0: (u64, u64),
    l1: (u64, u64),
    m1: (u64, u64),
    h1: (u64, u64),
)
    ensures
        spec_ghash_reduce_parts(
            (l0.0 ^ l1.0, l0.1 ^ l1.1),
            (m0.0 ^ m1.0, m0.1 ^ m1.1),
            (h0.0 ^ h1.0, h0.1 ^ h1.1),
        ) == {
            let r0 = spec_ghash_reduce_parts(l0, m0, h0);
            let r1 = spec_ghash_reduce_parts(l1, m1, h1);
            (r0.0 ^ r1.0, r0.1 ^ r1.1)
        },
{
    lemma_clmul64_xor_left(l0.0, l1.0, 0xc200_0000_0000_0000u64);
    let r1_0 = spec_ghash_reduce64((l0.0, l0.1 ^ m0.0));
    let r1_1 = spec_ghash_reduce64((l1.0, l1.1 ^ m1.0));
    let (p0l, p0h) = spec_clmul64(l0.0, 0xc200_0000_0000_0000u64);
    let (p1l, p1h) = spec_clmul64(l1.0, 0xc200_0000_0000_0000u64);
    let r1_x = spec_ghash_reduce64((l0.0 ^ l1.0, (l0.1 ^ l1.1) ^ (m0.0 ^ m1.0)));
    let l01 = l0.1; let l11 = l1.1; let m00 = m0.0; let m10 = m1.0;
    let l00 = l0.0; let l10 = l1.0;
    let r10a = r1_0.0; let r10b = r1_0.1; let r11a = r1_1.0; let r11b = r1_1.1;
    let r1xa = r1_x.0; let r1xb = r1_x.1;
    assert(r1xa == (r10a ^ r11a) && r1xb == (r10b ^ r11b)) by (bit_vector)
        requires
            r10a == ((l01 ^ m00) ^ p0l), r10b == (l00 ^ p0h),
            r11a == ((l11 ^ m10) ^ p1l), r11b == (l10 ^ p1h),
            r1xa == (((l01 ^ l11) ^ (m00 ^ m10)) ^ (p0l ^ p1l)),
            r1xb == ((l00 ^ l10) ^ (p0h ^ p1h));
    lemma_clmul64_xor_left(r1_0.0, r1_1.0, 0xc200_0000_0000_0000u64);
    let r2_0 = spec_ghash_reduce64(r1_0);
    let r2_1 = spec_ghash_reduce64(r1_1);
    let r2_x = spec_ghash_reduce64(r1_x);
    let (q0l, q0h) = spec_clmul64(r1_0.0, 0xc200_0000_0000_0000u64);
    let (q1l, q1h) = spec_clmul64(r1_1.0, 0xc200_0000_0000_0000u64);
    let r20a = r2_0.0; let r20b = r2_0.1; let r21a = r2_1.0; let r21b = r2_1.1;
    let r2xa = r2_x.0; let r2xb = r2_x.1;
    assert(r2xa == (r20a ^ r21a) && r2xb == (r20b ^ r21b)) by (bit_vector)
        requires
            r20a == (r10b ^ q0l), r20b == (r10a ^ q0h),
            r21a == (r11b ^ q1l), r21b == (r11a ^ q1h),
            r2xa == ((r10b ^ r11b) ^ (q0l ^ q1l)),
            r2xb == ((r10a ^ r11a) ^ (q0h ^ q1h));
    let h00 = h0.0; let h01 = h0.1; let h10 = h1.0; let h11 = h1.1;
    let m01 = m0.1; let m11 = m1.1;
    assert((((h00 ^ h10) ^ (m01 ^ m11)) ^ (r20a ^ r21a)) == (((h00 ^ m01) ^ r20a) ^ ((h10 ^ m11) ^ r21a))
        && ((h01 ^ h11) ^ (r20b ^ r21b)) == ((h01 ^ r20b) ^ (h11 ^ r21b))) by (bit_vector);
}

proof fn lemma_ghash_mul_distrib_left(a: (u64, u64), b: (u64, u64), c: (u64, u64))
    ensures
        spec_ghash_mul(a.1 ^ b.1, a.0 ^ b.0, c.1, c.0) == {
            let (h1, l1) = spec_ghash_mul(a.1, a.0, c.1, c.0);
            let (h2, l2) = spec_ghash_mul(b.1, b.0, c.1, c.0);
            (h1 ^ h2, l1 ^ l2)
        },
{
    lemma_ghash_mul_from_distrib_left(a.1, a.0, b.1, b.0, c.1, c.0, 0);
}

proof fn lemma_ghash_mul_from_distrib_left(
    a_hi: u64,
    a_lo: u64,
    b_hi: u64,
    b_lo: u64,
    v_hi: u64,
    v_lo: u64,
    i: nat,
)
    requires
        i <= 128,
    ensures
        spec_ghash_mul_from(a_hi ^ b_hi, a_lo ^ b_lo, v_hi, v_lo, i) == {
            let (h1, l1) = spec_ghash_mul_from(a_hi, a_lo, v_hi, v_lo, i);
            let (h2, l2) = spec_ghash_mul_from(b_hi, b_lo, v_hi, v_lo, i);
            (h1 ^ h2, l1 ^ l2)
        },
    decreases 128 - i,
{
    if i < 128 {
        let (nh, nl) = spec_ghash_shift_v(v_hi, v_lo);
        lemma_ghash_mul_from_distrib_left(a_hi, a_lo, b_hi, b_lo, nh, nl, i + 1);
        let ba = spec_ghash_bit(a_hi, a_lo, i);
        let bb = spec_ghash_bit(b_hi, b_lo, i);
        let bab = spec_ghash_bit(a_hi ^ b_hi, a_lo ^ b_lo, i);
        assert((bab != 0u64) == ((ba != 0u64) != (bb != 0u64))) by {
            if i < 64 {
                let sh = (63 - i) as u64;
                assert((((a_hi ^ b_hi) >> sh) & 1u64) == (((a_hi >> sh) & 1u64) ^ ((b_hi >> sh) & 1u64))) by (bit_vector)
                    requires sh < 64u64;
                let xa = (a_hi >> sh) & 1u64; let xb = (b_hi >> sh) & 1u64;
                assert(xa <= 1u64 && xb <= 1u64) by (bit_vector)
                    requires xa == ((a_hi >> sh) & 1u64), xb == ((b_hi >> sh) & 1u64);
                assert(((xa ^ xb) != 0u64) == ((xa != 0u64) != (xb != 0u64))) by (bit_vector)
                    requires xa <= 1u64, xb <= 1u64;
            } else {
                let sh = (127 - i) as u64;
                assert((((a_lo ^ b_lo) >> sh) & 1u64) == (((a_lo >> sh) & 1u64) ^ ((b_lo >> sh) & 1u64))) by (bit_vector)
                    requires sh < 64u64;
                let xa = (a_lo >> sh) & 1u64; let xb = (b_lo >> sh) & 1u64;
                assert(xa <= 1u64 && xb <= 1u64) by (bit_vector)
                    requires xa == ((a_lo >> sh) & 1u64), xb == ((b_lo >> sh) & 1u64);
                assert(((xa ^ xb) != 0u64) == ((xa != 0u64) != (xb != 0u64))) by (bit_vector)
                    requires xa <= 1u64, xb <= 1u64;
            }
        };
        let (h1, l1) = spec_ghash_mul_from(a_hi, a_lo, nh, nl, i + 1);
        let (h2, l2) = spec_ghash_mul_from(b_hi, b_lo, nh, nl, i + 1);
        let ta_h = if ba != 0u64 { v_hi } else { 0u64 };
        let ta_l = if ba != 0u64 { v_lo } else { 0u64 };
        let tb_h = if bb != 0u64 { v_hi } else { 0u64 };
        let tb_l = if bb != 0u64 { v_lo } else { 0u64 };
        let tab_h = if bab != 0u64 { v_hi } else { 0u64 };
        let tab_l = if bab != 0u64 { v_lo } else { 0u64 };
        assert((tab_h ^ (h1 ^ h2)) == ((ta_h ^ h1) ^ (tb_h ^ h2))
            && (tab_l ^ (l1 ^ l2)) == ((ta_l ^ l1) ^ (tb_l ^ l2))) by (bit_vector)
            requires
                (bab != 0u64) == ((ba != 0u64) != (bb != 0u64)),
                ta_h == (if ba != 0u64 { v_hi } else { 0u64 }),
                ta_l == (if ba != 0u64 { v_lo } else { 0u64 }),
                tb_h == (if bb != 0u64 { v_hi } else { 0u64 }),
                tb_l == (if bb != 0u64 { v_lo } else { 0u64 }),
                tab_h == (if bab != 0u64 { v_hi } else { 0u64 }),
                tab_l == (if bab != 0u64 { v_lo } else { 0u64 });
    } else {
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    }
}

proof fn lemma_ghash_mul_assoc(a: (u64, u64), b: (u64, u64), c: (u64, u64))
    ensures
        ({
            let (abh, abl) = spec_ghash_mul(a.1, a.0, b.1, b.0);
            let (bch, bcl) = spec_ghash_mul(b.1, b.0, c.1, c.0);
            spec_ghash_mul(abh, abl, c.1, c.0) == spec_ghash_mul(a.1, a.0, bch, bcl)
        }),
{
    lemma_ghash_mul_from_assoc(a.1, a.0, b.1, b.0, c.1, c.0, 0);
}

proof fn lemma_ghash_mul_from_assoc(
    a_hi: u64,
    a_lo: u64,
    v_hi: u64,
    v_lo: u64,
    c_hi: u64,
    c_lo: u64,
    i: nat,
)
    requires
        i <= 128,
    ensures
        ({
            let (ah, al) = spec_ghash_mul_from(a_hi, a_lo, v_hi, v_lo, i);
            let (vch, vcl) = spec_ghash_mul(v_hi, v_lo, c_hi, c_lo);
            spec_ghash_mul(ah, al, c_hi, c_lo) == spec_ghash_mul_from(a_hi, a_lo, vch, vcl, i)
        }),
    decreases 128 - i,
{
    if i < 128 {
        let (nvh, nvl) = spec_ghash_shift_v(v_hi, v_lo);
        lemma_ghash_mul_from_assoc(a_hi, a_lo, nvh, nvl, c_hi, c_lo, i + 1);
        lemma_ghash_mul_shift_v_left(v_hi, v_lo, c_hi, c_lo);
        let bit = spec_ghash_bit(a_hi, a_lo, i);
        let th = if bit != 0u64 { v_hi } else { 0u64 };
        let tl = if bit != 0u64 { v_lo } else { 0u64 };
        let (rh, rl) = spec_ghash_mul_from(a_hi, a_lo, nvh, nvl, i + 1);
        lemma_ghash_mul_distrib_left((tl, th), (rl, rh), (c_lo, c_hi));
        if bit == 0u64 {
            lemma_ghash_mul_zero_left(c_hi, c_lo);
        }
    } else {
        lemma_ghash_mul_zero_left(c_hi, c_lo);
    }
}

proof fn lemma_ghash_mul_zero_left(c_hi: u64, c_lo: u64)
    ensures
        spec_ghash_mul(0u64, 0u64, c_hi, c_lo) == (0u64, 0u64),
{
    lemma_ghash_mul_from_zero_left(c_hi, c_lo, 0);
}

proof fn lemma_ghash_mul_from_zero_left(c_hi: u64, c_lo: u64, i: nat)
    requires
        i <= 128,
    ensures
        spec_ghash_mul_from(0u64, 0u64, c_hi, c_lo, i) == (0u64, 0u64),
    decreases 128 - i,
{
    if i < 128 {
        let (nh, nl) = spec_ghash_shift_v(c_hi, c_lo);
        lemma_ghash_mul_from_zero_left(nh, nl, i + 1);
        if i < 64 {
            let sh = (63 - i) as u64;
            assert(((0u64 >> sh) & 1u64) == 0u64) by (bit_vector) requires sh < 64u64;
        } else {
            let sh = (127 - i) as u64;
            assert(((0u64 >> sh) & 1u64) == 0u64) by (bit_vector) requires sh < 64u64;
        }
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    }
}

proof fn lemma_ghash_mul_shift_v_left(v_hi: u64, v_lo: u64, c_hi: u64, c_lo: u64)
    ensures
        ({
            let (nvh, nvl) = spec_ghash_shift_v(v_hi, v_lo);
            let (vch, vcl) = spec_ghash_mul(v_hi, v_lo, c_hi, c_lo);
            spec_ghash_mul(nvh, nvl, c_hi, c_lo) == spec_ghash_shift_v(vch, vcl)
        }),
{
    let (nvh, nvl) = spec_ghash_shift_v(v_hi, v_lo);
    let (vch, vcl) = spec_ghash_mul(v_hi, v_lo, c_hi, c_lo);
    lemma_ghash_mul_from_shift_v_left(v_hi, v_lo, c_hi, c_lo, 0);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(nvh, nvl, c_hi, c_lo);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(vch, vcl, c_hi, c_lo);
    let r_lhs = spec_ghash_mul(nvh, nvl, c_hi, c_lo);
    let r_rhs = spec_ghash_shift_v(vch, vcl);
    let cp = spec_ghash_prep((c_lo, c_hi));
    lemma_ghash_mul_from_prep_shift(nvh, nvl, c_hi, c_lo, 0);
    lemma_ghash_mul_from_prep_shift(v_hi, v_lo, c_hi, c_lo, 0);
    lemma_prep_shift_v_inverse((v_lo, v_hi));
    lemma_prep_shift_v_inverse((vcl, vch));
    lemma_mul_acc_prep_left((nvl, nvh), cp);
    assert(spec_ghash_prep_n((r_lhs.1, r_lhs.0), 128) == spec_mul_acc((nvl, nvh), cp, 128));
    assert(spec_ghash_prep_n((r_lhs.1, r_lhs.0), 129) == spec_ghash_prep(spec_ghash_prep_n((r_lhs.1, r_lhs.0), 128))) by {
        lemma_prep_n_add((r_lhs.1, r_lhs.0), 128, 1);
        reveal_with_fuel(spec_ghash_prep_n, 2);
    };
    assert(spec_ghash_prep(spec_mul_acc((nvl, nvh), cp, 128)) == spec_mul_acc((v_lo, v_hi), cp, 128));
    assert(spec_mul_acc((v_lo, v_hi), cp, 128) == spec_ghash_prep_n((vcl, vch), 128));
    assert(spec_ghash_prep_n((r_rhs.1, r_rhs.0), 1) == (vcl, vch)) by {
        reveal_with_fuel(spec_ghash_prep_n, 2);
    };
    assert(spec_ghash_prep_n((r_rhs.1, r_rhs.0), 129) == spec_ghash_prep_n((vcl, vch), 128)) by {
        lemma_prep_n_add((r_rhs.1, r_rhs.0), 1, 128);
    };
    lemma_prep_n_injective((r_lhs.1, r_lhs.0), (r_rhs.1, r_rhs.0), 129);
}

proof fn lemma_ghash_mul_from_shift_v_left(v_hi: u64, v_lo: u64, c_hi: u64, c_lo: u64, i: nat)
    requires
        i <= 128,
    ensures
        ({
            let (sh, sl) = spec_ghash_mul_from(v_hi, v_lo, c_hi, c_lo, i);
            let (nch, ncl) = spec_ghash_shift_v(c_hi, c_lo);
            spec_ghash_shift_v(sh, sl) == spec_ghash_mul_from(v_hi, v_lo, nch, ncl, i)
        }),
    decreases 128 - i,
{
    if i < 128 {
        let (nch, ncl) = spec_ghash_shift_v(c_hi, c_lo);
        lemma_ghash_mul_from_shift_v_left(v_hi, v_lo, nch, ncl, i + 1);
        lemma_prep_shift_v_inverse((c_lo, c_hi));
        let (rh, rl) = spec_ghash_mul_from(v_hi, v_lo, nch, ncl, i + 1);
        let bit = spec_ghash_bit(v_hi, v_lo, i);
        let th = if bit != 0u64 { c_hi } else { 0u64 };
        let tl = if bit != 0u64 { c_lo } else { 0u64 };
        let (sh, sl) = (th ^ rh, tl ^ rl);
        lemma_prep_xor(spec_ghash_shift_v_pair((tl, th)), spec_ghash_shift_v_pair((rl, rh)));
        lemma_prep_shift_v_inverse((sl, sh));
        if bit == 0u64 {
            assert(spec_ghash_shift_v(0u64, 0u64) == (0u64, 0u64)) by (compute_only);
        }
        let a_sv = spec_ghash_shift_v_pair((sl, sh));
        let b_sv = (spec_ghash_shift_v_pair((tl, th)).0 ^ spec_ghash_shift_v_pair((rl, rh)).0, spec_ghash_shift_v_pair((tl, th)).1 ^ spec_ghash_shift_v_pair((rl, rh)).1);
        assert(spec_ghash_prep_n(a_sv, 1) == spec_ghash_prep(a_sv)) by { reveal_with_fuel(spec_ghash_prep_n, 2); };
        assert(spec_ghash_prep_n(b_sv, 1) == spec_ghash_prep(b_sv)) by { reveal_with_fuel(spec_ghash_prep_n, 2); };
        lemma_prep_shift_v_inverse((tl, th));
        lemma_prep_shift_v_inverse((rl, rh));
        assert(spec_ghash_prep(a_sv) == (sl, sh));
        assert(spec_ghash_prep(b_sv) == (tl ^ rl, th ^ rh));
        lemma_prep_n_injective(a_sv, b_sv, 1);
    } else {
        assert(spec_ghash_shift_v(0u64, 0u64) == (0u64, 0u64)) by (compute_only);
    }
}

proof fn lemma_mul_acc_xor_left(a: (u64, u64), b: (u64, u64), c: (u64, u64), n: nat)
    requires
        n <= 128,
    ensures
        spec_mul_acc((a.0 ^ b.0, a.1 ^ b.1), c, n) == {
            let ma = spec_mul_acc(a, c, n);
            let mb = spec_mul_acc(b, c, n);
            (ma.0 ^ mb.0, ma.1 ^ mb.1)
        },
    decreases n,
{
    if n > 0 {
        lemma_mul_acc_xor_left(a, b, c, (n - 1) as nat);
        let idx = (n - 1) as int;
        let ba = spec_bit128(a.0, a.1, idx);
        let bb = spec_bit128(b.0, b.1, idx);
        let bab = spec_bit128(a.0 ^ b.0, a.1 ^ b.1, idx);
        assert(bab == (ba != bb)) by {
            if idx < 64 {
                let sh = idx as u64;
                let a0 = a.0; let b0 = b.0;
                assert((((a0 ^ b0) >> sh) & 1u64) != 0u64
                    == ((((a0 >> sh) & 1u64) != 0u64) != (((b0 >> sh) & 1u64) != 0u64))) by (bit_vector)
                    requires sh < 64u64;
            } else {
                let sh = (idx - 64) as u64;
                let a1 = a.1; let b1 = b.1;
                assert((((a1 ^ b1) >> sh) & 1u64) != 0u64
                    == ((((a1 >> sh) & 1u64) != 0u64) != (((b1 >> sh) & 1u64) != 0u64))) by (bit_vector)
                    requires sh < 64u64;
            }
        };
        let pa = spec_mul_acc(a, c, (n - 1) as nat);
        let pb = spec_mul_acc(b, c, (n - 1) as nat);
        let pn = spec_ghash_prep_n(c, (n - 1) as nat);
        let ta = if ba { pn } else { (0u64, 0u64) };
        let tb = if bb { pn } else { (0u64, 0u64) };
        let tab = if bab { pn } else { (0u64, 0u64) };
        let pa0 = pa.0; let pa1 = pa.1; let pb0 = pb.0; let pb1 = pb.1;
        let pn0 = pn.0; let pn1 = pn.1;
        let ta0 = ta.0; let ta1 = ta.1; let tb0 = tb.0; let tb1 = tb.1;
        let tab0 = tab.0; let tab1 = tab.1;
        assert(((pa0 ^ pb0) ^ tab0) == ((pa0 ^ ta0) ^ (pb0 ^ tb0))
            && ((pa1 ^ pb1) ^ tab1) == ((pa1 ^ ta1) ^ (pb1 ^ tb1))) by (bit_vector)
            requires
                bab == (ba != bb),
                ta0 == (if ba { pn0 } else { 0u64 }),
                ta1 == (if ba { pn1 } else { 0u64 }),
                tb0 == (if bb { pn0 } else { 0u64 }),
                tb1 == (if bb { pn1 } else { 0u64 }),
                tab0 == (if bab { pn0 } else { 0u64 }),
                tab1 == (if bab { pn1 } else { 0u64 });
    } else {
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    }
}

proof fn lemma_mul_acc_poly_r(c: (u64, u64))
    ensures
        spec_mul_acc((1u64, 0xc200_0000_0000_0000u64), c, 128) == spec_ghash_prep_n(c, 128),
{
    lemma_prep_unit_128_vals();
    // `(1, 0xc200...) = 1 + t^121 + t^126 + t^127`!
    assert forall|i: int| 0 <= i < 128 implies
        spec_bit128(1u64, 0xc200_0000_0000_0000u64, i) == (i == 0 || i == 121 || i == 126 || i == 127) by {
        if i < 64 {
            let iu = i as u64;
            assert((((1u64 >> iu) & 1u64) != 0u64) == (iu == 0u64)) by (bit_vector) requires iu < 64u64;
        } else {
            let iu = (i - 64) as u64;
            assert((((0xc200_0000_0000_0000u64 >> iu) & 1u64) != 0u64) == (iu == 57u64 || iu == 62u64 || iu == 63u64)) by (bit_vector) requires iu < 64u64;
        }
    };
    lemma_mul_acc_unit_sum(c, 128);
    // Verify `prep_n(c, 128) == c ^ prep_n(c, 121) ^ prep_n(c, 126) ^ prep_n(c, 127)` by induction on bits of `c` or directly via `lemma_prep_n_xor` on `c = c0 ^ c1`!
    lemma_prep128_eq_poly_r(c);
}

proof fn lemma_mul_acc_unit_sum(c: (u64, u64), n: nat)
    requires
        n <= 128,
    ensures
        spec_mul_acc((1u64, 0xc200_0000_0000_0000u64), c, n) == {
            let t0 = if n > 0 { c } else { (0u64, 0u64) };
            let t1 = if n > 121 { spec_ghash_prep_n(c, 121) } else { (0u64, 0u64) };
            let t2 = if n > 126 { spec_ghash_prep_n(c, 126) } else { (0u64, 0u64) };
            let t3 = if n > 127 { spec_ghash_prep_n(c, 127) } else { (0u64, 0u64) };
            (t0.0 ^ t1.0 ^ t2.0 ^ t3.0, t0.1 ^ t1.1 ^ t2.1 ^ t3.1)
        },
    decreases n,
{
    if n > 0 {
        lemma_mul_acc_unit_sum(c, (n - 1) as nat);
        let idx = (n - 1) as int;
        if idx < 64 {
            let iu = idx as u64;
            assert((((1u64 >> iu) & 1u64) != 0u64) == (iu == 0u64)) by (bit_vector) requires iu < 64u64;
        } else {
            let iu = (idx - 64) as u64;
            assert((((0xc200_0000_0000_0000u64 >> iu) & 1u64) != 0u64) == (iu == 57u64 || iu == 62u64 || iu == 63u64)) by (bit_vector) requires iu < 64u64;
        }
        let pn = spec_mul_acc((1u64, 0xc200_0000_0000_0000u64), c, (n - 1) as nat);
        let pn0 = pn.0; let pn1 = pn.1;
        let c0 = c.0; let c1 = c.1;
        let t0 = if n > 0 { c } else { (0u64, 0u64) };
        let t1 = if n > 121 { spec_ghash_prep_n(c, 121) } else { (0u64, 0u64) };
        let t2 = if n > 126 { spec_ghash_prep_n(c, 126) } else { (0u64, 0u64) };
        let t3 = if n > 127 { spec_ghash_prep_n(c, 127) } else { (0u64, 0u64) };
        let p0 = if n - 1 > 0 { c } else { (0u64, 0u64) };
        let p1 = if n - 1 > 121 { spec_ghash_prep_n(c, 121) } else { (0u64, 0u64) };
        let p2 = if n - 1 > 126 { spec_ghash_prep_n(c, 126) } else { (0u64, 0u64) };
        let p3 = if n - 1 > 127 { spec_ghash_prep_n(c, 127) } else { (0u64, 0u64) };
        let tm = if spec_bit128(1u64, 0xc200_0000_0000_0000u64, idx) {
            spec_ghash_prep_n(c, (n - 1) as nat)
        } else {
            (0u64, 0u64)
        };
        if n == 1 {
            reveal_with_fuel(spec_ghash_prep_n, 1);
            assert(spec_ghash_prep_n(c, 0) == c);
            assert(tm == c && p0 == (0u64, 0u64) && p1 == (0u64, 0u64) && p2 == (0u64, 0u64) && p3 == (0u64, 0u64)
                && t0 == c && t1 == (0u64, 0u64) && t2 == (0u64, 0u64) && t3 == (0u64, 0u64));
        } else if n == 122 {
            assert(tm == t1 && p1 == (0u64, 0u64) && p2 == (0u64, 0u64) && p3 == (0u64, 0u64)
                && t0 == p0 && t2 == (0u64, 0u64) && t3 == (0u64, 0u64));
        } else if n == 127 {
            assert(tm == t2 && p2 == (0u64, 0u64) && p3 == (0u64, 0u64) && t0 == p0 && t1 == p1 && t3 == (0u64, 0u64));
        } else if n == 128 {
            assert(tm == t3 && p3 == (0u64, 0u64) && t0 == p0 && t1 == p1 && t2 == p2);
        } else {
            assert(tm == (0u64, 0u64) && t0 == p0 && t1 == p1 && t2 == p2 && t3 == p3);
        }
        let a0 = p0.0; let a1 = p1.0; let a2 = p2.0; let a3 = p3.0;
        let b0 = p0.1; let b1 = p1.1; let b2 = p2.1; let b3 = p3.1;
        let u0 = t0.0; let u1 = t1.0; let u2 = t2.0; let u3 = t3.0;
        let v0 = t0.1; let v1 = t1.1; let v2 = t2.1; let v3 = t3.1;
        let tm0 = tm.0; let tm1 = tm.1;
        assert(((((a0 ^ a1) ^ a2) ^ a3) ^ tm0) == (((u0 ^ u1) ^ u2) ^ u3)
            && ((((b0 ^ b1) ^ b2) ^ b3) ^ tm1) == (((v0 ^ v1) ^ v2) ^ v3)) by (bit_vector)
            requires
                (tm0 == u0 && tm1 == v0 && a0 == 0u64 && a1 == 0u64 && a2 == 0u64 && a3 == 0u64 && u1 == 0u64 && u2 == 0u64 && u3 == 0u64
                    && b0 == 0u64 && b1 == 0u64 && b2 == 0u64 && b3 == 0u64 && v1 == 0u64 && v2 == 0u64 && v3 == 0u64)
                || (tm0 == u1 && tm1 == v1 && a1 == 0u64 && a2 == 0u64 && a3 == 0u64 && u0 == a0 && u2 == 0u64 && u3 == 0u64
                    && b1 == 0u64 && b2 == 0u64 && b3 == 0u64 && v0 == b0 && v2 == 0u64 && v3 == 0u64)
                || (tm0 == u2 && tm1 == v2 && a2 == 0u64 && a3 == 0u64 && u0 == a0 && u1 == a1 && u3 == 0u64
                    && b2 == 0u64 && b3 == 0u64 && v0 == b0 && v1 == b1 && v3 == 0u64)
                || (tm0 == u3 && tm1 == v3 && a3 == 0u64 && u0 == a0 && u1 == a1 && u2 == a2
                    && b3 == 0u64 && v0 == b0 && v1 == b1 && v2 == b2)
                || (tm0 == 0u64 && tm1 == 0u64 && u0 == a0 && u1 == a1 && u2 == a2 && u3 == a3
                    && v0 == b0 && v1 == b1 && v2 == b2 && v3 == b3);
    } else {
        assert((0u64 ^ 0u64 ^ 0u64 ^ 0u64) == 0u64) by (bit_vector);
    }
}

proof fn lemma_prep128_eq_poly_r(c: (u64, u64))
    ensures
        spec_ghash_prep_n(c, 128) == {
            let p121 = spec_ghash_prep_n(c, 121);
            let p126 = spec_ghash_prep_n(c, 126);
            let p127 = spec_ghash_prep_n(c, 127);
            (c.0 ^ p121.0 ^ p126.0 ^ p127.0, c.1 ^ p121.1 ^ p126.1 ^ p127.1)
        },
{
    lemma_prep128_eq_poly_r_lo(c.0, 64);
    lemma_prep128_eq_poly_r_hi(c.1, 64);
    lemma_prep_n_xor((c.0, 0u64), (0u64, c.1), 128);
    lemma_prep_n_xor((c.0, 0u64), (0u64, c.1), 121);
    lemma_prep_n_xor((c.0, 0u64), (0u64, c.1), 126);
    lemma_prep_n_xor((c.0, 0u64), (0u64, c.1), 127);
    let c0 = c.0; let c1 = c.1;
    assert((c0 & u64::MAX) == c0 && (c1 & u64::MAX) == c1 && (c0 ^ 0u64) == c0 && (0u64 ^ c1) == c1) by (bit_vector);
    let a121 = spec_ghash_prep_n((c0, 0u64), 121); let b121 = spec_ghash_prep_n((0u64, c1), 121);
    let a126 = spec_ghash_prep_n((c0, 0u64), 126); let b126 = spec_ghash_prep_n((0u64, c1), 126);
    let a127 = spec_ghash_prep_n((c0, 0u64), 127); let b127 = spec_ghash_prep_n((0u64, c1), 127);
    let a1 = a121.0; let a2 = a126.0; let a3 = a127.0;
    let b1 = b121.0; let b2 = b126.0; let b3 = b127.0;
    let x1 = a121.1; let x2 = a126.1; let x3 = a127.1;
    let y1 = b121.1; let y2 = b126.1; let y3 = b127.1;
    assert(
        (((c0 ^ a1) ^ a2) ^ a3) ^ (((0u64 ^ b1) ^ b2) ^ b3) == (((c0 ^ (a1 ^ b1)) ^ (a2 ^ b2)) ^ (a3 ^ b3))
        && (((0u64 ^ x1) ^ x2) ^ x3) ^ (((c1 ^ y1) ^ y2) ^ y3) == (((c1 ^ (x1 ^ y1)) ^ (x2 ^ y2)) ^ (x3 ^ y3))
    ) by (bit_vector);
}

proof fn lemma_prep128_eq_poly_r_base()
    ensures
        spec_ghash_prep_n((1u64, 0u64), 128) == {
            let c = (1u64, 0u64);
            let p121 = spec_ghash_prep_n(c, 121);
            let p126 = spec_ghash_prep_n(c, 126);
            let p127 = spec_ghash_prep_n(c, 127);
            (c.0 ^ p121.0 ^ p126.0 ^ p127.0, c.1 ^ p121.1 ^ p126.1 ^ p127.1)
        },
{
    lemma_prep_unit_128_vals();
    assert((1u64 ^ 0u64 ^ 0u64 ^ 0u64) == 1u64
        && (0u64 ^ 0x0200_0000_0000_0000u64 ^ 0x4000_0000_0000_0000u64 ^ 0x8000_0000_0000_0000u64) == 0xc200_0000_0000_0000u64) by (bit_vector);
}

proof fn lemma_prep128_eq_poly_r_step(v: (u64, u64))
    requires
        spec_ghash_prep_n(v, 128) == {
            let p121 = spec_ghash_prep_n(v, 121);
            let p126 = spec_ghash_prep_n(v, 126);
            let p127 = spec_ghash_prep_n(v, 127);
            (v.0 ^ p121.0 ^ p126.0 ^ p127.0, v.1 ^ p121.1 ^ p126.1 ^ p127.1)
        },
    ensures
        ({
            let w = spec_ghash_prep(v);
            let p121 = spec_ghash_prep_n(w, 121);
            let p126 = spec_ghash_prep_n(w, 126);
            let p127 = spec_ghash_prep_n(w, 127);
            spec_ghash_prep_n(w, 128) == (w.0 ^ p121.0 ^ p126.0 ^ p127.0, w.1 ^ p121.1 ^ p126.1 ^ p127.1)
        }),
{
    let w = spec_ghash_prep(v);
    lemma_prep_n_add(v, 1, 128);
    lemma_prep_n_add(v, 1, 121);
    lemma_prep_n_add(v, 1, 126);
    lemma_prep_n_add(v, 1, 127);
    let p121 = spec_ghash_prep_n(v, 121);
    let p126 = spec_ghash_prep_n(v, 126);
    let p127 = spec_ghash_prep_n(v, 127);
    lemma_prep_xor(v, p121);
    lemma_prep_xor((v.0 ^ p121.0, v.1 ^ p121.1), p126);
    lemma_prep_xor((v.0 ^ p121.0 ^ p126.0, v.1 ^ p121.1 ^ p126.1), p127);
    assert(spec_ghash_prep_n(v, 1) == w) by { reveal_with_fuel(spec_ghash_prep_n, 2); };
    assert(spec_ghash_prep_n(v, 129) == spec_ghash_prep(spec_ghash_prep_n(v, 128))) by { reveal_with_fuel(spec_ghash_prep_n, 2); };
    assert(spec_ghash_prep_n(v, 122) == spec_ghash_prep(p121)) by { reveal_with_fuel(spec_ghash_prep_n, 2); };
    assert(spec_ghash_prep_n(v, 127) == spec_ghash_prep(p126)) by { reveal_with_fuel(spec_ghash_prep_n, 2); };
    assert(spec_ghash_prep_n(v, 128) == spec_ghash_prep(p127)) by { reveal_with_fuel(spec_ghash_prep_n, 2); };
}

proof fn lemma_prep128_eq_poly_r_bit(k: nat)
    ensures
        ({
            let c = spec_ghash_prep_n((1u64, 0u64), k);
            let p121 = spec_ghash_prep_n(c, 121);
            let p126 = spec_ghash_prep_n(c, 126);
            let p127 = spec_ghash_prep_n(c, 127);
            spec_ghash_prep_n(c, 128) == (c.0 ^ p121.0 ^ p126.0 ^ p127.0, c.1 ^ p121.1 ^ p126.1 ^ p127.1)
        }),
    decreases k,
{
    if k == 0 {
        lemma_prep128_eq_poly_r_base();
    } else {
        lemma_prep128_eq_poly_r_bit((k - 1) as nat);
        lemma_prep128_eq_poly_r_step(spec_ghash_prep_n((1u64, 0u64), (k - 1) as nat));
    }
}

proof fn lemma_prep128_eq_poly_r_lo(a: u64, k: nat)
    requires
        k <= 64,
    ensures
        ({
            let m = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
            let c = (a & m, 0u64);
            let p121 = spec_ghash_prep_n(c, 121);
            let p126 = spec_ghash_prep_n(c, 126);
            let p127 = spec_ghash_prep_n(c, 127);
            spec_ghash_prep_n(c, 128) == (c.0 ^ p121.0 ^ p126.0 ^ p127.0, c.1 ^ p121.1 ^ p126.1 ^ p127.1)
        }),
    decreases k,
{
    if k == 0 {
        assert((a & (((1u64 << 0u64) - 1u64) as u64)) == 0u64) by (bit_vector);
        assert((0u64 ^ 0u64 ^ 0u64 ^ 0u64) == 0u64) by (bit_vector);
        lemma_prep_n_zero(128); lemma_prep_n_zero(121); lemma_prep_n_zero(126); lemma_prep_n_zero(127);
    } else {
        lemma_prep128_eq_poly_r_lo(a, (k - 1) as nat);
        let bi = (k - 1) as u64;
        if k == 1 {
            assert(((1u64 << 0u64) - 1u64) as u64 == 0u64) by (bit_vector);
        }
        if k == 64 {
            assert(u64::MAX == 0xffff_ffff_ffff_ffffu64);
        }
        if ((a >> bi) & 1u64) != 0u64 {
            let pm = if k == 1 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 };
            let m = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
            let s = 1u64 << bi;
            assert((a & m) == ((a & pm) ^ s)) by (bit_vector)
                requires
                    bi < 64u64, ((a >> bi) & 1u64) != 0u64, s == (1u64 << bi),
                    pm == (if bi == 0u64 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 }),
                    m == (if bi == 63u64 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << ((bi + 1u64) as u64)) - 1u64) as u64 });
            lemma_prep128_eq_poly_r_bit((k - 1) as nat);
            lemma_prep64_high_eq(1u64, (k - 1) as nat);
            if k > 1 { let sh = (65 - k) as u64; assert((1u64 >> sh) == 0u64) by (bit_vector) requires 1u64 <= sh && sh < 64u64; }
            assert(spec_ghash_prep_n((1u64, 0u64), (k - 1) as nat) == (s, 0u64));
            lemma_prep_n_xor((a & pm, 0u64), (s, 0u64), 128);
            lemma_prep_n_xor((a & pm, 0u64), (s, 0u64), 121);
            lemma_prep_n_xor((a & pm, 0u64), (s, 0u64), 126);
            lemma_prep_n_xor((a & pm, 0u64), (s, 0u64), 127);
            let ap = a & pm;
            assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
            let a1 = spec_ghash_prep_n((ap, 0u64), 121); let b1 = spec_ghash_prep_n((s, 0u64), 121);
            let a2 = spec_ghash_prep_n((ap, 0u64), 126); let b2 = spec_ghash_prep_n((s, 0u64), 126);
            let a3 = spec_ghash_prep_n((ap, 0u64), 127); let b3 = spec_ghash_prep_n((s, 0u64), 127);
            let a10 = a1.0; let a11 = a1.1; let b10 = b1.0; let b11 = b1.1;
            let a20 = a2.0; let a21 = a2.1; let b20 = b2.0; let b21 = b2.1;
            let a30 = a3.0; let a31 = a3.1; let b30 = b3.0; let b31 = b3.1;
            assert(
                ((((ap ^ a10) ^ a20) ^ a30) ^ (((s ^ b10) ^ b20) ^ b30)) == ((((ap ^ s) ^ (a10 ^ b10)) ^ (a20 ^ b20)) ^ (a30 ^ b30))
                && ((((0u64 ^ a11) ^ a21) ^ a31) ^ (((0u64 ^ b11) ^ b21) ^ b31)) == ((((0u64 ^ (a11 ^ b11)) ^ (a21 ^ b21)) ^ (a31 ^ b31)))
            ) by (bit_vector);
            let c_cur = (a & m, 0u64);
            let p121 = spec_ghash_prep_n(c_cur, 121);
            let p126 = spec_ghash_prep_n(c_cur, 126);
            let p127 = spec_ghash_prep_n(c_cur, 127);
            assert(c_cur == (ap ^ s, 0u64 ^ 0u64));
            assert(spec_ghash_prep_n(c_cur, 128) == (c_cur.0 ^ p121.0 ^ p126.0 ^ p127.0, c_cur.1 ^ p121.1 ^ p126.1 ^ p127.1));
        } else {
            let pm = if k == 1 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 };
            let m = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
            assert((a & m) == (a & pm)) by (bit_vector)
                requires
                    bi < 64u64, ((a >> bi) & 1u64) == 0u64,
                    pm == (if bi == 0u64 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 }),
                    m == (if bi == 63u64 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << ((bi + 1u64) as u64)) - 1u64) as u64 });
            let c_cur = (a & m, 0u64);
            let p121 = spec_ghash_prep_n(c_cur, 121);
            let p126 = spec_ghash_prep_n(c_cur, 126);
            let p127 = spec_ghash_prep_n(c_cur, 127);
            assert(c_cur == (a & pm, 0u64));
            assert(spec_ghash_prep_n(c_cur, 128) == (c_cur.0 ^ p121.0 ^ p126.0 ^ p127.0, c_cur.1 ^ p121.1 ^ p126.1 ^ p127.1));
        }
    }
}

proof fn lemma_prep128_eq_poly_r_hi(a: u64, k: nat)
    requires
        k <= 64,
    ensures
        ({
            let m = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
            let c = (0u64, a & m);
            let p121 = spec_ghash_prep_n(c, 121);
            let p126 = spec_ghash_prep_n(c, 126);
            let p127 = spec_ghash_prep_n(c, 127);
            spec_ghash_prep_n(c, 128) == (c.0 ^ p121.0 ^ p126.0 ^ p127.0, c.1 ^ p121.1 ^ p126.1 ^ p127.1)
        }),
    decreases k,
{
    if k == 0 {
        assert((a & (((1u64 << 0u64) - 1u64) as u64)) == 0u64) by (bit_vector);
        assert((0u64 ^ 0u64 ^ 0u64 ^ 0u64) == 0u64) by (bit_vector);
        lemma_prep_n_zero(128); lemma_prep_n_zero(121); lemma_prep_n_zero(126); lemma_prep_n_zero(127);
    } else {
        lemma_prep128_eq_poly_r_hi(a, (k - 1) as nat);
        let bi = (k - 1) as u64;
        if k == 1 {
            assert(((1u64 << 0u64) - 1u64) as u64 == 0u64) by (bit_vector);
        }
        if k == 64 {
            assert(u64::MAX == 0xffff_ffff_ffff_ffffu64);
        }
        if ((a >> bi) & 1u64) != 0u64 {
            let pm = if k == 1 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 };
            let m = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
            let s = 1u64 << bi;
            assert((a & m) == ((a & pm) ^ s)) by (bit_vector)
                requires
                    bi < 64u64, ((a >> bi) & 1u64) != 0u64, s == (1u64 << bi),
                    pm == (if bi == 0u64 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 }),
                    m == (if bi == 63u64 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << ((bi + 1u64) as u64)) - 1u64) as u64 });
            lemma_prep128_eq_poly_r_bit((64 + k - 1) as nat);
            lemma_prep64_high_eq(1u64, 64);
            lemma_prep_n_add((1u64, 0u64), 64, (k - 1) as nat);
            lemma_prep64_high_eq_hi(1u64, (k - 1) as nat);
            assert(spec_ghash_prep_n((1u64, 0u64), (64 + k - 1) as nat) == (0u64, s));
            lemma_prep_n_xor((0u64, a & pm), (0u64, s), 128);
            lemma_prep_n_xor((0u64, a & pm), (0u64, s), 121);
            lemma_prep_n_xor((0u64, a & pm), (0u64, s), 126);
            lemma_prep_n_xor((0u64, a & pm), (0u64, s), 127);
            let ap = a & pm;
            assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
            let a1 = spec_ghash_prep_n((0u64, ap), 121); let b1 = spec_ghash_prep_n((0u64, s), 121);
            let a2 = spec_ghash_prep_n((0u64, ap), 126); let b2 = spec_ghash_prep_n((0u64, s), 126);
            let a3 = spec_ghash_prep_n((0u64, ap), 127); let b3 = spec_ghash_prep_n((0u64, s), 127);
            let a10 = a1.0; let a11 = a1.1; let b10 = b1.0; let b11 = b1.1;
            let a20 = a2.0; let a21 = a2.1; let b20 = b2.0; let b21 = b2.1;
            let a30 = a3.0; let a31 = a3.1; let b30 = b3.0; let b31 = b3.1;
            assert(
                ((((0u64 ^ a10) ^ a20) ^ a30) ^ (((0u64 ^ b10) ^ b20) ^ b30)) == ((((0u64 ^ (a10 ^ b10)) ^ (a20 ^ b20)) ^ (a30 ^ b30)))
                && ((((ap ^ a11) ^ a21) ^ a31) ^ (((s ^ b11) ^ b21) ^ b31)) == ((((ap ^ s) ^ (a11 ^ b11)) ^ (a21 ^ b21)) ^ (a31 ^ b31))
            ) by (bit_vector);
            let c_cur = (0u64, a & m);
            let p121 = spec_ghash_prep_n(c_cur, 121);
            let p126 = spec_ghash_prep_n(c_cur, 126);
            let p127 = spec_ghash_prep_n(c_cur, 127);
            assert(c_cur == (0u64 ^ 0u64, ap ^ s));
            assert(spec_ghash_prep_n(c_cur, 128) == (c_cur.0 ^ p121.0 ^ p126.0 ^ p127.0, c_cur.1 ^ p121.1 ^ p126.1 ^ p127.1));
        } else {
            let pm = if k == 1 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 };
            let m = if k == 64 { u64::MAX } else { ((1u64 << (k as u64)) - 1u64) as u64 };
            assert((a & m) == (a & pm)) by (bit_vector)
                requires
                    bi < 64u64, ((a >> bi) & 1u64) == 0u64,
                    pm == (if bi == 0u64 { 0u64 } else { ((1u64 << bi) - 1u64) as u64 }),
                    m == (if bi == 63u64 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << ((bi + 1u64) as u64)) - 1u64) as u64 });
            let c_cur = (0u64, a & m);
            let p121 = spec_ghash_prep_n(c_cur, 121);
            let p126 = spec_ghash_prep_n(c_cur, 126);
            let p127 = spec_ghash_prep_n(c_cur, 127);
            assert(c_cur == (0u64, a & pm));
            assert(spec_ghash_prep_n(c_cur, 128) == (c_cur.0 ^ p121.0 ^ p126.0 ^ p127.0, c_cur.1 ^ p121.1 ^ p126.1 ^ p127.1));
        }
    }
}

proof fn lemma_mul_acc_prep_left(v: (u64, u64), c: (u64, u64))
    ensures
        spec_ghash_prep(spec_mul_acc(v, c, 128)) == spec_mul_acc(spec_ghash_prep(v), c, 128),
{
    let vs = (v.0 << 1u64, (v.1 << 1u64) | (v.0 >> 63u64));
    let msb = (v.1 & 0x8000_0000_0000_0000u64) != 0u64;
    lemma_mul_acc_prep_left_ind(v, vs, c, 128);
    if msb {
        lemma_mul_acc_poly_r(c);
        lemma_mul_acc_xor_left(vs, (1u64, 0xc200_0000_0000_0000u64), c, 128);
        assert(spec_ghash_prep(v) == (vs.0 ^ 1u64, vs.1 ^ 0xc200_0000_0000_0000u64));
        let mc = spec_ghash_prep_n(c, 128);
        let rs = spec_mul_acc(vs, c, 128);
        let m0 = mc.0; let m1 = mc.1; let r0 = rs.0; let r1 = rs.1;
        assert((m0 ^ r0) == (r0 ^ m0) && (m1 ^ r1) == (r1 ^ m1)) by (bit_vector);
    } else {
        assert(spec_ghash_prep(v) == vs);
        let rest = spec_mul_acc(vs, c, 128);
        let r0 = rest.0; let r1 = rest.1;
        assert((0u64 ^ r0) == r0 && (0u64 ^ r1) == r1) by (bit_vector);
    }
}

proof fn lemma_mul_acc_prep_left_ind(v: (u64, u64), vs: (u64, u64), c: (u64, u64), n: nat)
    requires
        n <= 128,
        vs == (v.0 << 1u64, (v.1 << 1u64) | (v.0 >> 63u64)),
    ensures
        spec_ghash_prep(spec_mul_acc(v, c, n)) == {
            let carry = if (v.1 & 0x8000_0000_0000_0000u64) != 0u64 && n == 128 {
                spec_ghash_prep_n(c, 128)
            } else {
                (0u64, 0u64)
            };
            let rest = spec_mul_acc(vs, c, if n < 128 { n + 1 } else { 128 });
            (carry.0 ^ rest.0, carry.1 ^ rest.1)
        },
    decreases n,
{
    assert(!spec_bit128(vs.0, vs.1, 0)) by {
        let v0 = v.0;
        assert((((v0 << 1u64) >> 0u64) & 1u64) == 0u64) by (bit_vector);
    };
    if n == 0 {
        assert(spec_mul_acc(v, c, 0) == (0u64, 0u64));
        assert(spec_ghash_prep((0u64, 0u64)) == (0u64, 0u64)) by (compute_only);
        assert(spec_mul_acc(vs, c, 1) == (0u64, 0u64)) by {
            reveal_with_fuel(spec_mul_acc, 2);
            assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
        };
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
        assert(spec_ghash_prep(spec_mul_acc(v, c, 0)) == (0u64 ^ spec_mul_acc(vs, c, 1).0, 0u64 ^ spec_mul_acc(vs, c, 1).1));
    } else {
        lemma_mul_acc_prep_left_ind(v, vs, c, (n - 1) as nat);
        let prev = spec_mul_acc(v, c, (n - 1) as nat);
        let bit_prev = spec_bit128(v.0, v.1, (n - 1) as int);
        let term = if bit_prev { spec_ghash_prep_n(c, (n - 1) as nat) } else { (0u64, 0u64) };
        assert(spec_mul_acc(v, c, n) == (prev.0 ^ term.0, prev.1 ^ term.1));
        lemma_prep_xor(prev, term);
        let p_prev = spec_ghash_prep(prev);
        let p_term = spec_ghash_prep(term);
        assert(spec_ghash_prep(spec_mul_acc(v, c, n)) == (p_prev.0 ^ p_term.0, p_prev.1 ^ p_term.1));
        if !bit_prev {
            assert(spec_ghash_prep((0u64, 0u64)) == (0u64, 0u64)) by (compute_only);
            assert(p_term == (0u64, 0u64));
        } else {
            assert(spec_ghash_prep(spec_ghash_prep_n(c, (n - 1) as nat)) == spec_ghash_prep_n(c, n));
            assert(p_term == spec_ghash_prep_n(c, n));
        }
        let carry_prev = if (v.1 & 0x8000_0000_0000_0000u64) != 0u64 && (n - 1) == 128 {
            spec_ghash_prep_n(c, 128)
        } else {
            (0u64, 0u64)
        };
        assert(carry_prev == (0u64, 0u64));
        assert(p_prev == (0u64 ^ spec_mul_acc(vs, c, n).0, 0u64 ^ spec_mul_acc(vs, c, n).1));
        if n < 128 {
            let bi = n as int;
            assert(spec_bit128(vs.0, vs.1, bi) == bit_prev) by {
                let v0 = v.0; let v1 = v.1;
                if bi < 64 {
                    let bu = bi as u64; let bm = (bi - 1) as u64;
                    assert(((((v0 << 1u64) >> bu) & 1u64) != 0u64) == (((v0 >> bm) & 1u64) != 0u64)) by (bit_vector)
                        requires 1u64 <= bu && bu < 64u64, bm == (bu - 1u64) as u64;
                } else if bi == 64 {
                    assert((((((v1 << 1u64) | (v0 >> 63u64)) >> 0u64) & 1u64) != 0u64) == (((v0 >> 63u64) & 1u64) != 0u64)) by (bit_vector);
                } else {
                    let bu = (bi - 64) as u64; let bm = (bi - 65) as u64;
                    assert((((((v1 << 1u64) | (v0 >> 63u64)) >> bu) & 1u64) != 0u64) == (((v1 >> bm) & 1u64) != 0u64)) by (bit_vector)
                        requires 1u64 <= bu && bu < 64u64, bm == (bu - 1u64) as u64;
                }
            };
            let pn = spec_mul_acc(vs, c, n);
            let tn = if bit_prev { spec_ghash_prep_n(c, n) } else { (0u64, 0u64) };
            let p0 = pn.0; let p1 = pn.1; let t0 = tn.0; let t1 = tn.1;
            assert((0u64 ^ p0) == p0 && (0u64 ^ p1) == p1 && ((0u64 ^ p0) ^ t0) == (p0 ^ t0) && ((0u64 ^ p1) ^ t1) == (p1 ^ t1)) by (bit_vector);
            assert((0u64 ^ (p0 ^ t0)) == (p0 ^ t0) && (0u64 ^ (p1 ^ t1)) == (p1 ^ t1)) by (bit_vector);
            assert(spec_ghash_prep(spec_mul_acc(v, c, n)) == (p0 ^ t0, p1 ^ t1));
            assert(spec_mul_acc(vs, c, n + 1) == (p0 ^ t0, p1 ^ t1));
        } else {
            let v1 = v.1;
            assert(bit_prev == ((v1 & 0x8000_0000_0000_0000u64) != 0u64)) by (bit_vector)
                requires bit_prev == (((v1 >> 63u64) & 1u64) != 0u64);
            let p_prev = spec_mul_acc(vs, c, 128);
            let p0 = p_prev.0; let p1 = p_prev.1;
            let mc = spec_ghash_prep_n(c, 128);
            let m0 = mc.0; let m1 = mc.1;
            let carry = if (v.1 & 0x8000_0000_0000_0000u64) != 0u64 { mc } else { (0u64, 0u64) };
            assert(carry == (if bit_prev { mc } else { (0u64, 0u64) }));
            assert((0u64 ^ p0) == p0 && (0u64 ^ p1) == p1 && (p0 ^ m0) == (m0 ^ p0) && (p1 ^ m1) == (m1 ^ p1) && (p0 ^ 0u64) == p0 && (p1 ^ 0u64) == p1) by (bit_vector);
            assert(spec_ghash_prep(spec_mul_acc(v, c, 128)) == (carry.0 ^ p0, carry.1 ^ p1));
        }
    }
}

pub proof fn lemma_ghash_sext_u8_small_eq(b: u8)
    requires
        b < 128u8,
    ensures
        spec_sext_u8_to_i64(b) == b as i64,
        uws_x86_ct::isa::decoder::spec_sext_u8_to_u64(b) == b as u64,
{
    let b64 = b as u64;
    assert((b64 & 0xffu64) == b64 && ((b64 & 0xffu64) & 0x80u64) == 0u64 && (b64 & 0xffff_ffff_ffff_ffffu64) == b64) by (bit_vector)
        requires b64 < 128u64;
}

proof fn lemma_ghash_sext_u8_neg_eq(b: u8, delta: i64)
    requires
        b >= 128u8,
        delta == (b as i64) - 256i64,
    ensures
        uws_x86_ct::isa::decoder::spec_sext_u8_to_u64(b) == delta as u64,
{
    let b64 = b as u64;
    assert(((b64 & 0xffu64) & 0x80u64) != 0u64
        && (((b64 & 0xffu64) | (!0xffu64)) & 0xffff_ffff_ffff_ffffu64) == delta as u64) by (bit_vector)
        requires b64 >= 128u64, b64 < 256u64, delta == (b64 as i64) - 256i64;
}

proof fn lemma_ghash_save_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        0 <= k <= 10,
        exts.len() >= 11,
        cur.regs.len() == 128,
        cur.ymm == s0.ymm,
        s0.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 184 <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(cur, frame, 184),
        cur.rip == code_base.wrapping_add((if k == 0 { 0x07int } else if k <= 8 { 0x07int + 5 + ((k - 1) as int) * 6 } else { 0x36int + ((k - 8) as int) * 9 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, 0, s0, (1 + k) as nat) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, frame, 160),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==>
            spec_mem_bytes(cur.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 11) == Some(sf),
        sf.regs == cur.regs,
        sf.ymm == s0.ymm,
        sf.rip == code_base.wrapping_add(0x48u64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, frame, 160),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(sf.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        let reg = (6 + k) as u8;
        let off = if k == 0 { 0x07int } else if k <= 8 { 0x07int + 5 + ((k - 1) as int) * 6 } else { 0x36int + ((k - 8) as int) * 9 };
        let disp_kind: u8 = if k == 0 { 0u8 } else if k < 8 { 1u8 } else { 2u8 };
        let d32 = (k * 16) as u32;
        let slen: usize = if k == 0 { 5usize } else if k < 8 { 6usize } else { 9usize };
        let ea = (frame as int + (k as int) * 16) as u64;
        lemma_mem_range_writable_subrange(cur, frame, 184, ea, 16);
        lemma_mem_range_no_sink_subrange(cur, frame, 184, ea, 16);
        if disp_kind == 1u8 {
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
            lemma_ghash_sext_u8_small_eq(d32 as u8);
        } else if disp_kind == 2u8 {
            lemma_sext_u32_small_eq(d32);
            assert((d32 & 0xffu32) as u8 == d32 as u8
                && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
                && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8
                && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
                requires d32 == 0x80u32 || d32 == 0x90u32;
        }
        lemma_ghash_vex_bits();
        if k == 0 {
            assert(code[0x07] == 0xc5u8 && code[0x08] == 0xfau8 && code[0x09] == 0x7fu8 && code[0x0a] == 0x34u8 && code[0x0b] == 0x24u8);
            assert(off == 0x07 && reg == 6u8 && disp_kind == 0u8 && slen == 5usize && d32 == 0u32);
        } else if k == 1 {
            assert(code[0x0c] == 0xc5u8 && code[0x0d] == 0xfau8 && code[0x0e] == 0x7fu8 && code[0x0f] == 0x7cu8 && code[0x10] == 0x24u8 && code[0x11] == 0x10u8);
            assert(off == 0x0c && reg == 7u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x10u32);
        } else if k == 2 {
            assert(code[0x12] == 0xc5u8 && code[0x13] == 0x7au8 && code[0x14] == 0x7fu8 && code[0x15] == 0x44u8 && code[0x16] == 0x24u8 && code[0x17] == 0x20u8);
            assert(off == 0x12 && reg == 8u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x20u32);
        } else if k == 3 {
            assert(code[0x18] == 0xc5u8 && code[0x19] == 0x7au8 && code[0x1a] == 0x7fu8 && code[0x1b] == 0x4cu8 && code[0x1c] == 0x24u8 && code[0x1d] == 0x30u8);
            assert(off == 0x18 && reg == 9u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x30u32);
        } else if k == 4 {
            assert(code[0x1e] == 0xc5u8 && code[0x1f] == 0x7au8 && code[0x20] == 0x7fu8 && code[0x21] == 0x54u8 && code[0x22] == 0x24u8 && code[0x23] == 0x40u8);
            assert(off == 0x1e && reg == 10u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x40u32);
        } else if k == 5 {
            assert(code[0x24] == 0xc5u8 && code[0x25] == 0x7au8 && code[0x26] == 0x7fu8 && code[0x27] == 0x5cu8 && code[0x28] == 0x24u8 && code[0x29] == 0x50u8);
            assert(off == 0x24 && reg == 11u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x50u32);
        } else if k == 6 {
            assert(code[0x2a] == 0xc5u8 && code[0x2b] == 0x7au8 && code[0x2c] == 0x7fu8 && code[0x2d] == 0x64u8 && code[0x2e] == 0x24u8 && code[0x2f] == 0x60u8);
            assert(off == 0x2a && reg == 12u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x60u32);
        } else if k == 7 {
            assert(code[0x30] == 0xc5u8 && code[0x31] == 0x7au8 && code[0x32] == 0x7fu8 && code[0x33] == 0x6cu8 && code[0x34] == 0x24u8 && code[0x35] == 0x70u8);
            assert(off == 0x30 && reg == 13u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x70u32);
        } else if k == 8 {
            assert(code[0x36] == 0xc5u8 && code[0x37] == 0x7au8 && code[0x38] == 0x7fu8 && code[0x39] == 0xb4u8 && code[0x3a] == 0x24u8 && code[0x3b] == 0x80u8 && code[0x3c] == 0u8 && code[0x3d] == 0u8 && code[0x3e] == 0u8);
            assert(off == 0x36 && reg == 14u8 && disp_kind == 2u8 && slen == 9usize && d32 == 0x80u32);
        } else {
            assert(code[0x3f] == 0xc5u8 && code[0x40] == 0x7au8 && code[0x41] == 0x7fu8 && code[0x42] == 0xbcu8 && code[0x43] == 0x24u8 && code[0x44] == 0x90u8 && code[0x45] == 0u8 && code[0x46] == 0u8 && code[0x47] == 0u8);
            assert(off == 0x3f && reg == 15u8 && disp_kind == 2u8 && slen == 9usize && d32 == 0x90u32);
        }
        assert(code[off + 3] == spec_modrm_byte(disp_kind, reg, 4u8));
        lemma_decode_vex2_vmovdqu_store_rsp(code, off, cur.rip, false, reg, disp_kind, d32);
        let nxt = lemma_step_vmovdqu_store(code, code_base, exts[(1 + k) as int], cur, slen, false, REG_RSP, d32 as i64, reg, ea);
        lemma_exec_snoc(code, code_base, exts, 0, s0, cur, nxt, (1 + k) as nat);
        lemma_mem_eq_outside_mono(cur.mem, nxt.mem, ea, 16, frame, 160);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, nxt.mem, frame, 160);
        assert forall|r: u8| 6 <= r < (6 + k + 1) as u8 implies
            spec_mem_bytes(nxt.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r) by {
            let r_addr = (frame as int + ((r - 6) as int) * 16) as u64;
            if r < reg {
                lemma_mem_bytes_eq_of_outside(cur.mem, nxt.mem, ea, 16, r_addr, 16);
            } else {
                assert(r_addr == ea);
                assert(spec_xmm(cur, reg) == spec_xmm(s0, reg));
            }
        };
        lemma_ghash_save_xmm(code, code_base, exts, s0, nxt, frame, k + 1)
    }
}

proof fn lemma_ghash_restore_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s_entry: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        0 <= k <= 10,
        exts.len() >= idx + 10,
        cur.regs == s0.regs,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 192 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 192),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s0.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
        cur.rip == code_base.wrapping_add((if k == 0 { 0x50dint } else if k <= 8 { 0x50dint + 5 + ((k - 1) as int) * 6 } else { 0x53cint + ((k - 8) as int) * 9 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, k) == Some(cur),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x54eu64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s_entry, r),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        let reg = (6 + k) as u8;
        let off = if k == 0 { 0x50dint } else if k <= 8 { 0x50dint + 5 + ((k - 1) as int) * 6 } else { 0x53cint + ((k - 8) as int) * 9 };
        let disp_kind: u8 = if k == 0 { 0u8 } else if k < 8 { 1u8 } else { 2u8 };
        let d32 = (k * 16) as u32;
        let slen: usize = if k == 0 { 5usize } else if k < 8 { 6usize } else { 9usize };
        let ea = (frame as int + (k as int) * 16) as u64;
        lemma_mem_range_readable_subrange(s0, frame, 192, ea, 16);
        if disp_kind == 1u8 {
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
            lemma_ghash_sext_u8_small_eq(d32 as u8);
        } else if disp_kind == 2u8 {
            lemma_sext_u32_small_eq(d32);
            assert((d32 & 0xffu32) as u8 == d32 as u8
                && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
                && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8
                && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
                requires d32 == 0x80u32 || d32 == 0x90u32;
        }
        lemma_ghash_vex_bits();
        if k == 0 {
            assert(code[0x50d] == 0xc5u8 && code[0x50e] == 0xfau8 && code[0x50f] == 0x6fu8 && code[0x510] == 0x34u8 && code[0x511] == 0x24u8);
            assert(off == 0x50d && reg == 6u8 && disp_kind == 0u8 && slen == 5usize && d32 == 0u32);
        } else if k == 1 {
            assert(code[0x512] == 0xc5u8 && code[0x513] == 0xfau8 && code[0x514] == 0x6fu8 && code[0x515] == 0x7cu8 && code[0x516] == 0x24u8 && code[0x517] == 0x10u8);
            assert(off == 0x512 && reg == 7u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x10u32);
        } else if k == 2 {
            assert(code[0x518] == 0xc5u8 && code[0x519] == 0x7au8 && code[0x51a] == 0x6fu8 && code[0x51b] == 0x44u8 && code[0x51c] == 0x24u8 && code[0x51d] == 0x20u8);
            assert(off == 0x518 && reg == 8u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x20u32);
        } else if k == 3 {
            assert(code[0x51e] == 0xc5u8 && code[0x51f] == 0x7au8 && code[0x520] == 0x6fu8 && code[0x521] == 0x4cu8 && code[0x522] == 0x24u8 && code[0x523] == 0x30u8);
            assert(off == 0x51e && reg == 9u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x30u32);
        } else if k == 4 {
            assert(code[0x524] == 0xc5u8 && code[0x525] == 0x7au8 && code[0x526] == 0x6fu8 && code[0x527] == 0x54u8 && code[0x528] == 0x24u8 && code[0x529] == 0x40u8);
            assert(off == 0x524 && reg == 10u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x40u32);
        } else if k == 5 {
            assert(code[0x52a] == 0xc5u8 && code[0x52b] == 0x7au8 && code[0x52c] == 0x6fu8 && code[0x52d] == 0x5cu8 && code[0x52e] == 0x24u8 && code[0x52f] == 0x50u8);
            assert(off == 0x52a && reg == 11u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x50u32);
        } else if k == 6 {
            assert(code[0x530] == 0xc5u8 && code[0x531] == 0x7au8 && code[0x532] == 0x6fu8 && code[0x533] == 0x64u8 && code[0x534] == 0x24u8 && code[0x535] == 0x60u8);
            assert(off == 0x530 && reg == 12u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x60u32);
        } else if k == 7 {
            assert(code[0x536] == 0xc5u8 && code[0x537] == 0x7au8 && code[0x538] == 0x6fu8 && code[0x539] == 0x6cu8 && code[0x53a] == 0x24u8 && code[0x53b] == 0x70u8);
            assert(off == 0x536 && reg == 13u8 && disp_kind == 1u8 && slen == 6usize && d32 == 0x70u32);
        } else if k == 8 {
            assert(code[0x53c] == 0xc5u8 && code[0x53d] == 0x7au8 && code[0x53e] == 0x6fu8 && code[0x53f] == 0xb4u8 && code[0x540] == 0x24u8 && code[0x541] == 0x80u8 && code[0x542] == 0u8 && code[0x543] == 0u8 && code[0x544] == 0u8);
            assert(off == 0x53c && reg == 14u8 && disp_kind == 2u8 && slen == 9usize && d32 == 0x80u32);
        } else {
            assert(code[0x545] == 0xc5u8 && code[0x546] == 0x7au8 && code[0x547] == 0x6fu8 && code[0x548] == 0xbcu8 && code[0x549] == 0x24u8 && code[0x54a] == 0x90u8 && code[0x54b] == 0u8 && code[0x54c] == 0u8 && code[0x54d] == 0u8);
            assert(off == 0x545 && reg == 15u8 && disp_kind == 2u8 && slen == 9usize && d32 == 0x90u32);
        }
        assert(code[off + 3] == spec_modrm_byte(disp_kind, reg, 4u8));
        lemma_decode_vex2_vmovdqu_load_rsp(code, off, cur.rip, false, reg, disp_kind, d32);
        let nxt = lemma_step_vmovdqu_load(code, code_base, exts[(idx + k) as int], cur, slen, false, reg, REG_RSP, d32 as i64, ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, k);
        lemma_read_write_xmm_same_128(cur.ymm, reg, spec_mem_bytes(cur.mem, ea, 16));
        assert forall|r: u8| 6 <= r < 16u8 && r != reg implies spec_xmm(nxt, r) == spec_xmm(cur, r) by {
            lemma_read_write_ymm_diff(cur.ymm, reg, r, spec_pad_zero_32(spec_mem_bytes(cur.mem, ea, 16)));
            assert(nxt.ymm == spec_write_ymm_concrete(cur.ymm, reg, spec_pad_zero_32(spec_mem_bytes(cur.mem, ea, 16))));
        };
        assert forall|r: u8| 6 <= r < (6 + k + 1) as u8 implies spec_xmm(nxt, r) == spec_xmm(s_entry, r) by {
            if r == reg {
                assert(spec_mem_bytes(cur.mem, ea, 16) == spec_xmm(s_entry, reg));
            }
        };
        lemma_ghash_restore_xmm(code, code_base, exts, idx, s0, s_entry, nxt, frame, k + 1)
    }
}

proof fn lemma_ghash_zero_ymm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s_entry: SpecConcreteState,
    cur: SpecConcreteState,
    j: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        0 <= j <= 6,
        exts.len() >= idx + 16,
        cur.regs == s0.regs,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((0x54eint + (j as int) * 4) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (10 + j) as nat) == Some(cur),
        forall|r: u8| 0 <= r < j as u8 ==> spec_ymm(cur, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == s0.mem,
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x566u64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 0 <= r < 6u8 ==> spec_ymm(sf, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s_entry, r),
    decreases 6 - j,
{
    if j == 6 {
        cur
    } else {
        lemma_ghash_vex_bits();
        let z32 = spec_pad_zero_32(Seq::new(16, |_i: int| 0u8));
        let ju = j as u8;
        let off = 0x54eint + (j as int) * 4;
        assert((0x81u8 | ((ju ^ 0x0fu8) << 3u8)) == (0xf9u8 - (ju * 8u8) as u8)) by (bit_vector)
            requires ju < 6u8;
        assert(code[off] == 0xc5u8 && code[off + 1] == (0xf9u8 - (ju * 8u8) as u8) && code[off + 2] == 0xefu8 && code[off + 3] == spec_modrm_byte(3u8, ju, ju)) by {
            if j == 0 { assert(code[0x54e] == 0xc5u8 && code[0x54f] == 0xf9u8 && code[0x550] == 0xefu8 && code[0x551] == 0xc0u8); }
            else if j == 1 { assert(code[0x552] == 0xc5u8 && code[0x553] == 0xf1u8 && code[0x554] == 0xefu8 && code[0x555] == 0xc9u8); }
            else if j == 2 { assert(code[0x556] == 0xc5u8 && code[0x557] == 0xe9u8 && code[0x558] == 0xefu8 && code[0x559] == 0xd2u8); }
            else if j == 3 { assert(code[0x55a] == 0xc5u8 && code[0x55b] == 0xe1u8 && code[0x55c] == 0xefu8 && code[0x55d] == 0xdbu8); }
            else if j == 4 { assert(code[0x55e] == 0xc5u8 && code[0x55f] == 0xd9u8 && code[0x560] == 0xefu8 && code[0x561] == 0xe4u8); }
            else { assert(code[0x562] == 0xc5u8 && code[0x563] == 0xd1u8 && code[0x564] == 0xefu8 && code[0x565] == 0xedu8); }
        };
        lemma_decode_vex2_bin_rr(code, off, cur.rip, 0xefu8, SimdAluOp::Vpxor, false, ju, ju, ju);
        let nxt = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 10 + j) as int], cur, 4usize, SimdAluOp::Vpxor, false, ju, ju, ju);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, (10 + j) as nat);
        let zv = spec_pad_zero_32(Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(cur, ju), spec_ymm(cur, ju))[i]));
        assert forall|i: int| 0 <= i < 32 implies zv[i] == 0u8 by {
            if i < 16 {
                let x = spec_ymm(cur, ju)[i];
                assert((x ^ x) == 0u8) by (bit_vector);
            }
        };
        assert(zv =~= z32);
        lemma_read_write_ymm_same(cur.ymm, ju, z32);
        assert(nxt.ymm == spec_write_ymm_concrete(cur.ymm, ju, z32));
        assert(spec_ymm(nxt, ju) == z32);
        assert forall|r: u8| 0 <= r < 16u8 && r != ju implies spec_ymm(nxt, r) == spec_ymm(cur, r) && spec_xmm(nxt, r) == spec_xmm(cur, r) by {
            lemma_read_write_ymm_diff(cur.ymm, ju, r, z32);
            lemma_write_ymm_preserves_other_xmm(cur, nxt, ju, z32, r);
        };
        lemma_ghash_zero_ymm(code, code_base, exts, idx, s0, s_entry, nxt, j + 1)
    }
}

/// Complete Verus machine-code functional-equivalence theorem for `uws_ghash_update_padded_pclmul`.
pub proof fn theorem_uws_ghash_update_padded_pclmul_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    h_ptr: u64,
    state_ptr: u64,
    data_ptr: u64,
    len: usize,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        exts.len() >= spec_ghash_steps(len as nat),
        spec_win64_entry(s0, code_base, ret_addr, 184),
        spec_reg64(s0, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RCX) == h_ptr,
        spec_reg64(s0, REG_RDX) == state_ptr,
        spec_reg64(s0, REG_R8) == data_ptr,
        spec_reg64(s0, REG_R9) == len as u64,
        entry_rsp as nat >= 184,
        entry_rsp as nat + 8 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, entry_rsp, 8),
        spec_mem_range_writable_ns(s0, (entry_rsp - 184) as u64, 184),
        spec_mem_range_readable(s0, (entry_rsp - 184) as u64, 184),
        h_ptr as nat + 16 <= u64::MAX as nat + 1,
        state_ptr as nat + 16 <= u64::MAX as nat + 1,
        data_ptr as nat + (len as nat) <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, h_ptr, 16),
        spec_mem_range_readable(s0, state_ptr, 16),
        spec_mem_range_writable_ns(s0, state_ptr, 16),
        spec_mem_range_readable(s0, data_ptr, len as nat),
        spec_ranges_disjoint(state_ptr, 16, h_ptr, 16),
        spec_ranges_disjoint(state_ptr, 16, data_ptr, len as nat),
        spec_ranges_disjoint(state_ptr, 16, (entry_rsp - 184) as u64, 192),
        spec_ranges_disjoint((entry_rsp - 184) as u64, 184, h_ptr, 16),
        spec_ranges_disjoint((entry_rsp - 184) as u64, 184, data_ptr, len as nat),
        spec_ranges_disjoint((entry_rsp - 184) as u64, 184, entry_rsp, 8),
    ensures
        spec_exec_n(code, code_base, exts, s0, spec_ghash_steps(len as nat)) == Some(sf),
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.rip == ret_addr,
        spec_perms_eq(s0, sf),
        win64_callee_saved_gprs_eq(s0, sf),
        win64_callee_saved_xmm_eq(s0, sf),
        ymm_upper_zeroed(sf),
        ymm_volatile_zeroed(sf),
        spec_mem_eq_outside2(s0.mem, sf.mem, state_ptr, 16, (entry_rsp - 184) as u64, 184),
        (spec_read_u64_be(spec_mem_bytes(sf.mem, state_ptr, 16), 0),
         spec_read_u64_be(spec_mem_bytes(sf.mem, state_ptr, 16), 8))
            == spec_ghash_update_padded(
                spec_read_u64_be(spec_mem_bytes(s0.mem, state_ptr, 16), 0),
                spec_read_u64_be(spec_mem_bytes(s0.mem, state_ptr, 16), 8),
                spec_read_u64_be(spec_mem_bytes(s0.mem, h_ptr, 16), 0),
                spec_read_u64_be(spec_mem_bytes(s0.mem, h_ptr, 16), 8),
                spec_mem_bytes(s0.mem, data_ptr, len as nat),
            ),
{
    let frame = (entry_rsp - 184) as u64;
    assert(spec_mem_range_readable(s0, frame, 192)) by {
        assert forall|k: nat| k < 192 implies #[trigger] s0.mem_readable[((frame as nat) + k) as u64] by {
            if k < 184 {
                assert(s0.mem_readable[((frame as nat) + k) as u64]);
            } else {
                let k2 = (k - 184) as nat;
                assert(((entry_rsp as nat) + k2) as u64 == ((frame as nat) + k) as u64);
                assert(s0.mem_readable[((entry_rsp as nat) + k2) as u64]);
            }
        };
    };
    let h_bytes = spec_mem_bytes(s0.mem, h_ptr, 16);
    let st_bytes = spec_mem_bytes(s0.mem, state_ptr, 16);
    let data = spec_mem_bytes(s0.mem, data_ptr, len as nat);
    let h_hi = spec_read_u64_be(h_bytes, 0);
    let h_lo = spec_read_u64_be(h_bytes, 8);
    let y_hi = spec_read_u64_be(st_bytes, 0);
    let y_lo = spec_read_u64_be(st_bytes, 8);
    // [0] sub rsp, 0xb8 (0x00, len 7)
    assert(code[3] == 0xb8u8 && code[4] == 0u8 && code[5] == 0u8 && code[6] == 0u8);
    assert((0xb8u32 & 0xffu32) as u8 == 0xb8u8 && ((0xb8u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xb8u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xb8u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let s1 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 0x00int, exts[0], s0, true, 0xb8u32);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s0, s1, 0);
    // [1..11] save xmm6..xmm15
    let cur = lemma_ghash_save_xmm(code, code_base, exts, s0, s1, frame, 0);
    // [11..13] test r9, r9; je 0x50d
    let s12 = lemma_decode_step_test_r64_self(code, code_base, 0x48int, exts[11], cur, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 0, s0, cur, s12, 11);
    assert((0x80u8 | 4u8) == 0x84u8) by (bit_vector);
    assert(code[0x4b] == 0x0fu8 && code[0x4c] == 0x84u8 && code[0x4d] == 0xbcu8 && code[0x4e] == 0x04u8 && code[0x4f] == 0u8 && code[0x50] == 0u8);
    assert((0x4bcu32 & 0xffu32) as u8 == 0xbcu8 && ((0x4bcu32 >> 8u32) & 0xffu32) as u8 == 0x04u8
        && ((0x4bcu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x4bcu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x4bcu32);
    assert((4u8 & 0xfu8) == 4u8) by (bit_vector);
    assert(spec_eval_cond(s12.flags, 4u8) == (len == 0)) by {
        assert((len as u64 & len as u64) == len as u64) by (bit_vector);
    };
    let s13 = lemma_decode_step_jcc(code, code_base, 0x4bint, exts[12], s12, 4u8, true, 0x4bcu32, 0x50dint, len == 0);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s12, s13, 12);
    lemma_mem_eq_outside_mono(s0.mem, s13.mem, frame, 160, frame, 184);
    assert(spec_mem_bytes(s13.mem, data_ptr, len as nat) == data) by {
        lemma_mem_bytes_eq_of_outside(s0.mem, s13.mem, frame, 184, data_ptr, len as nat);
    };
    assert(spec_mem_bytes(s13.mem, h_ptr, 16) == h_bytes) by {
        lemma_mem_bytes_eq_of_outside(s0.mem, s13.mem, frame, 184, h_ptr, 16);
    };
    assert(spec_mem_bytes(s13.mem, state_ptr, 16) == st_bytes) by {
        lemma_mem_bytes_eq_of_outside(s0.mem, s13.mem, frame, 184, state_ptr, 16);
    };
    if len == 0 {
        let sf = lemma_ghash_epilogue(code, code_base, exts, 13, s13, s0, entry_rsp, ret_addr);
        lemma_exec_seq(code, code_base, exts, 0, s0, s13, sf, 13, 19);
        assert(spec_ghash_update_padded(y_hi, y_lo, h_hi, h_lo, data) == (y_hi, y_lo));
        return sf;
    }
    // Delegate body (setup + precompute + loop4 + loop1 + tail + store) and epilogue.
    let s_body = lemma_ghash_body(code, code_base, exts, 13, s13, h_ptr, state_ptr, data_ptr, len as nat, frame, y_hi, y_lo, h_hi, h_lo, data);
    let body_steps = (spec_ghash_steps(len as nat) - 32) as nat;
    lemma_exec_seq(code, code_base, exts, 0, s0, s13, s_body, 13, body_steps);
    assert forall|r: u8| 6 <= r < 16u8 implies
        spec_mem_bytes(s_body.mem, ((entry_rsp - 184) + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r) by {
        let addr = ((entry_rsp - 184) + ((r - 6) as int) * 16) as u64;
        assert forall|i: int| 0 <= i < 16 implies #[trigger] s_body.mem[(addr + i) as u64] == s13.mem[(addr + i) as u64] by {
            let k = ((r - 6) as int) * 16 + i;
            assert(0 <= k && k < 160);
            assert((frame + k) as u64 == (addr + i) as u64);
            assert(s_body.mem[(frame + k) as u64] == s13.mem[(frame + k) as u64]);
        };
        assert(spec_mem_bytes(s_body.mem, addr, 16) =~= spec_mem_bytes(s13.mem, addr, 16));
    };
    let sf = lemma_ghash_epilogue(code, code_base, exts, 13 + body_steps, s_body, s0, entry_rsp, ret_addr);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_body, sf, 13 + body_steps, 19);
    sf
}

/// Epilogue (`0x50d..0x571`, `19` instructions): restores `xmm6..xmm15`, zeroes `xmm0..xmm5`,
/// executes `vzeroupper`, `add rsp, 184`, `ret`.
proof fn lemma_ghash_epilogue(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s_entry: SpecConcreteState,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 19,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s_entry.regs.len() == 128,
        s_entry.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x50du64),
        entry_rsp as nat >= 184,
        entry_rsp as nat + 8 <= u64::MAX as nat + 1,
        spec_reg64(s_entry, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RSP) == (entry_rsp - 184) as u64,
        spec_mem_range_readable(s0, (entry_rsp - 184) as u64, 192),
        spec_read_u64_mem(s0.mem, entry_rsp) == ret_addr,
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s0.mem, ((entry_rsp - 184) + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 && r != REG_R10 && r != REG_RSP ==>
            spec_reg64(s0, r) == spec_reg64(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 19) == Some(sf),
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.mem == s0.mem,
        spec_perms_eq(s0, sf),
        sf.rip == ret_addr,
        win64_callee_saved_gprs_eq(s_entry, sf),
        win64_callee_saved_xmm_eq(s_entry, sf),
        ymm_upper_zeroed(sf),
        ymm_volatile_zeroed(sf),
{
    let frame = (entry_rsp - 184) as u64;
    let s10 = lemma_ghash_restore_xmm(code, code_base, exts, idx, s0, s_entry, s0, frame, 0);
    let cur = lemma_ghash_zero_ymm(code, code_base, exts, idx, s0, s_entry, s10, 0);
    lemma_decode_vzeroupper(code, 0x566int, cur.rip);
    let s17 = lemma_step_vzeroupper(code, code_base, exts[(idx + 16) as int], cur);
    lemma_exec_snoc(code, code_base, exts, idx, s0, cur, s17, 16);
    assert(code[0x56c] == 0xb8u8 && code[0x56d] == 0u8 && code[0x56e] == 0u8 && code[0x56f] == 0u8);
    assert((0xb8u32 & 0xffu32) as u8 == 0xb8u8 && ((0xb8u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xb8u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xb8u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let s18 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 0x569int, exts[(idx + 17) as int], s17, false, 0xb8u32);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s17, s18, 17);
    lemma_decode_ret(code, 0x570int, s18.rip);
    lemma_mem_range_readable_subrange(s0, frame, 192, entry_rsp, 8);
    let sf = lemma_step_ret(code, code_base, exts[(idx + 18) as int], s18, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s18, sf, 18);
    assert(ymm_upper_zeroed(sf));
    assert(ymm_volatile_zeroed(sf)) by {
        assert forall|r: int, bi: int| 0 <= r < 6 && 0 <= bi < 32 implies #[trigger] sf.ymm[r * 32 + bi] == 0u8 by {
            assert(spec_ymm(cur, r as u8)[bi] == 0u8);
            assert(sf.ymm[r * 32 + bi] == s17.ymm[r * 32 + bi]);
        };
    };
    assert(win64_callee_saved_xmm_eq(s_entry, sf)) by {
        assert forall|r: int, bi: int| 6 <= r < 16 && 0 <= bi < 16 implies #[trigger] sf.ymm[r * 32 + bi] == s_entry.ymm[r * 32 + bi] by {
            assert(spec_xmm(cur, r as u8)[bi] == spec_xmm(s_entry, r as u8)[bi]);
            assert(sf.ymm[r * 32 + bi] == s17.ymm[r * 32 + bi]);
        };
    };
    sf
}

// ============================================================================
// GHASH XMM/Pair Conversion & Macro Execution Helpers
// ============================================================================

pub proof fn lemma_u64_byte_eq_shift(x: u64, i: int)
    requires
        0 <= i < 8,
    ensures
        spec_u64_byte(x, i) == ((x >> (i * 8) as u64) & 0xffu64) as u8,
{
    if i == 0 {
        assert((x & 0xffu64) == ((x >> 0u64) & 0xffu64)) by (bit_vector);
    }
}

pub proof fn lemma_get_u64_le_pair(q0: u64, q1: u64)
    ensures
        spec_get_u64_le(spec_pad_zero_32(spec_pair_to_xmm(q0, q1)), 0) == q0,
        spec_get_u64_le(spec_pad_zero_32(spec_pair_to_xmm(q0, q1)), 8) == q1,
{
    let v = spec_pad_zero_32(spec_pair_to_xmm(q0, q1));
    assert(v[0] == (q0 & 0xffu64) as u8
        && v[1] == ((q0 >> 8u64) & 0xffu64) as u8
        && v[2] == ((q0 >> 16u64) & 0xffu64) as u8
        && v[3] == ((q0 >> 24u64) & 0xffu64) as u8
        && v[4] == ((q0 >> 32u64) & 0xffu64) as u8
        && v[5] == ((q0 >> 40u64) & 0xffu64) as u8
        && v[6] == ((q0 >> 48u64) & 0xffu64) as u8
        && v[7] == ((q0 >> 56u64) & 0xffu64) as u8
        && v[8] == (q1 & 0xffu64) as u8
        && v[9] == ((q1 >> 8u64) & 0xffu64) as u8
        && v[10] == ((q1 >> 16u64) & 0xffu64) as u8
        && v[11] == ((q1 >> 24u64) & 0xffu64) as u8
        && v[12] == ((q1 >> 32u64) & 0xffu64) as u8
        && v[13] == ((q1 >> 40u64) & 0xffu64) as u8
        && v[14] == ((q1 >> 48u64) & 0xffu64) as u8
        && v[15] == ((q1 >> 56u64) & 0xffu64) as u8);
    assert(spec_get_u64_le(v, 0) == q0) by {
        assert(
            (((q0 & 0xffu64) as u8 as u64)
                | ((((q0 >> 8u64) & 0xffu64) as u8 as u64) << 8u64)
                | ((((q0 >> 16u64) & 0xffu64) as u8 as u64) << 16u64)
                | ((((q0 >> 24u64) & 0xffu64) as u8 as u64) << 24u64)
                | ((((q0 >> 32u64) & 0xffu64) as u8 as u64) << 32u64)
                | ((((q0 >> 40u64) & 0xffu64) as u8 as u64) << 40u64)
                | ((((q0 >> 48u64) & 0xffu64) as u8 as u64) << 48u64)
                | ((((q0 >> 56u64) & 0xffu64) as u8 as u64) << 56u64)) == q0
        ) by (bit_vector);
    };
    assert(spec_get_u64_le(v, 8) == q1) by {
        assert(
            (((q1 & 0xffu64) as u8 as u64)
                | ((((q1 >> 8u64) & 0xffu64) as u8 as u64) << 8u64)
                | ((((q1 >> 16u64) & 0xffu64) as u8 as u64) << 16u64)
                | ((((q1 >> 24u64) & 0xffu64) as u8 as u64) << 24u64)
                | ((((q1 >> 32u64) & 0xffu64) as u8 as u64) << 32u64)
                | ((((q1 >> 40u64) & 0xffu64) as u8 as u64) << 40u64)
                | ((((q1 >> 48u64) & 0xffu64) as u8 as u64) << 48u64)
                | ((((q1 >> 56u64) & 0xffu64) as u8 as u64) << 56u64)) == q1
        ) by (bit_vector);
    };
}

pub proof fn lemma_bswap128_eq_be_pair(b: Seq<u8>)
    requires
        b.len() == 16,
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpshufb,
                spec_pad_zero_32(b),
                spec_pad_zero_32(spec_bswap128_mask()),
            )[i],
        ) == spec_pair_to_xmm(spec_read_u64_be(b, 8), spec_read_u64_be(b, 0)),
{
    let q0 = spec_read_u64_be(b, 8);
    let q1 = spec_read_u64_be(b, 0);
    let out = Seq::new(
        16,
        |i: int| spec_eval_simd_bin(
            SimdAluOp::Vpshufb,
            spec_pad_zero_32(b),
            spec_pad_zero_32(spec_bswap128_mask()),
        )[i],
    );
    assert forall|i: int| 0 <= i < 16 implies out[i] == spec_pair_to_xmm(q0, q1)[i] by {
        let c = (15 - i) as u8;
        assert((c & 0x80u8) == 0u8 && (c & 0x0fu8) == c) by (bit_vector)
            requires c < 16u8;
        let b0 = b[0] as u64; let b1 = b[1] as u64; let b2 = b[2] as u64; let b3 = b[3] as u64;
        let b4 = b[4] as u64; let b5 = b[5] as u64; let b6 = b[6] as u64; let b7 = b[7] as u64;
        let b8 = b[8] as u64; let b9 = b[9] as u64; let b10 = b[10] as u64; let b11 = b[11] as u64;
        let b12 = b[12] as u64; let b13 = b[13] as u64; let b14 = b[14] as u64; let b15 = b[15] as u64;
        let vhi = (b0 << 56u64) | (b1 << 48u64) | (b2 << 40u64) | (b3 << 32u64)
            | (b4 << 24u64) | (b5 << 16u64) | (b6 << 8u64) | b7;
        let vlo = (b8 << 56u64) | (b9 << 48u64) | (b10 << 40u64) | (b11 << 32u64)
            | (b12 << 24u64) | (b13 << 16u64) | (b14 << 8u64) | b15;
        assert(q1 == vhi && q0 == vlo);
        if i < 8 {
            let sh = (i * 8) as u64;
            let expected = b[15 - i] as u64;
            lemma_u64_byte_eq_shift(q0, i);
            assert(((vlo >> sh) & 0xffu64) == expected) by (bit_vector)
                requires
                    sh == 0u64 || sh == 8u64 || sh == 16u64 || sh == 24u64
                        || sh == 32u64 || sh == 40u64 || sh == 48u64 || sh == 56u64,
                    expected == (if sh == 0u64 { b15 } else if sh == 8u64 { b14 } else if sh == 16u64 { b13 }
                        else if sh == 24u64 { b12 } else if sh == 32u64 { b11 } else if sh == 40u64 { b10 }
                        else if sh == 48u64 { b9 } else { b8 }),
                    b8 < 256u64, b9 < 256u64, b10 < 256u64, b11 < 256u64,
                    b12 < 256u64, b13 < 256u64, b14 < 256u64, b15 < 256u64,
                    vlo == (b8 << 56u64) | (b9 << 48u64) | (b10 << 40u64) | (b11 << 32u64)
                        | (b12 << 24u64) | (b13 << 16u64) | (b14 << 8u64) | b15;
        } else {
            let sh = ((i - 8) * 8) as u64;
            let expected = b[15 - i] as u64;
            lemma_u64_byte_eq_shift(q1, i - 8);
            assert(((vhi >> sh) & 0xffu64) == expected) by (bit_vector)
                requires
                    sh == 0u64 || sh == 8u64 || sh == 16u64 || sh == 24u64
                        || sh == 32u64 || sh == 40u64 || sh == 48u64 || sh == 56u64,
                    expected == (if sh == 0u64 { b7 } else if sh == 8u64 { b6 } else if sh == 16u64 { b5 }
                        else if sh == 24u64 { b4 } else if sh == 32u64 { b3 } else if sh == 40u64 { b2 }
                        else if sh == 48u64 { b1 } else { b0 }),
                    b0 < 256u64, b1 < 256u64, b2 < 256u64, b3 < 256u64,
                    b4 < 256u64, b5 < 256u64, b6 < 256u64, b7 < 256u64,
                    vhi == (b0 << 56u64) | (b1 << 48u64) | (b2 << 40u64) | (b3 << 32u64)
                        | (b4 << 24u64) | (b5 << 16u64) | (b6 << 8u64) | b7;
        }
    };
    assert(out =~= spec_pair_to_xmm(q0, q1));
}

pub proof fn lemma_bswap128_pair_read_be(q0: u64, q1: u64)
    ensures
        ({
            let out = Seq::new(
                16,
                |i: int| spec_eval_simd_bin(
                    SimdAluOp::Vpshufb,
                    spec_pad_zero_32(spec_pair_to_xmm(q0, q1)),
                    spec_pad_zero_32(spec_bswap128_mask()),
                )[i],
            );
            spec_read_u64_be(out, 0) == q1 && spec_read_u64_be(out, 8) == q0
        }),
{
    let out = Seq::new(
        16,
        |i: int| spec_eval_simd_bin(
            SimdAluOp::Vpshufb,
            spec_pad_zero_32(spec_pair_to_xmm(q0, q1)),
            spec_pad_zero_32(spec_bswap128_mask()),
        )[i],
    );
    assert forall|i: int| 0 <= i < 16 implies
        out[i] == (if i < 8 { spec_u64_byte(q1, 7 - i) } else { spec_u64_byte(q0, 15 - i) }) by {
        let c = (15 - i) as u8;
        assert((c & 0x80u8) == 0u8 && (c & 0x0fu8) == c) by (bit_vector)
            requires c < 16u8;
    };
    assert(spec_read_u64_be(out, 0) == q1) by {
        assert(
            ((((q1 >> 56u64) & 0xffu64) as u8 as u64) << 56u64)
                | ((((q1 >> 48u64) & 0xffu64) as u8 as u64) << 48u64)
                | ((((q1 >> 40u64) & 0xffu64) as u8 as u64) << 40u64)
                | ((((q1 >> 32u64) & 0xffu64) as u8 as u64) << 32u64)
                | ((((q1 >> 24u64) & 0xffu64) as u8 as u64) << 24u64)
                | ((((q1 >> 16u64) & 0xffu64) as u8 as u64) << 16u64)
                | ((((q1 >> 8u64) & 0xffu64) as u8 as u64) << 8u64)
                | (((q1 & 0xffu64) as u8 as u64)) == q1
        ) by (bit_vector);
    };
    assert(spec_read_u64_be(out, 8) == q0) by {
        assert(
            ((((q0 >> 56u64) & 0xffu64) as u8 as u64) << 56u64)
                | ((((q0 >> 48u64) & 0xffu64) as u8 as u64) << 48u64)
                | ((((q0 >> 40u64) & 0xffu64) as u8 as u64) << 40u64)
                | ((((q0 >> 32u64) & 0xffu64) as u8 as u64) << 32u64)
                | ((((q0 >> 24u64) & 0xffu64) as u8 as u64) << 24u64)
                | ((((q0 >> 16u64) & 0xffu64) as u8 as u64) << 16u64)
                | ((((q0 >> 8u64) & 0xffu64) as u8 as u64) << 8u64)
                | (((q0 & 0xffu64) as u8 as u64)) == q0
        ) by (bit_vector);
    };
}

pub proof fn lemma_vmovq_to_xmm_pair(
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    dst: u8,
    src_reg: u8,
    val: u64,
)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        dst < 16u8,
        src_reg < 16u8,
        spec_reg64(s0, src_reg) == val,
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            Seq::new(32, |i: int| if i < 8 { spec_extract_byte(val, i) } else { 0u8 }),
        ),
    ensures
        spec_xmm(s1, dst) == spec_pair_to_xmm(val, 0u64),
        forall|r: u8| 0 <= r < 16u8 && r != dst ==> spec_xmm(s1, r) == spec_xmm(s0, r),
{
    let out32 = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(val, i) } else { 0u8 });
    let out16 = spec_pair_to_xmm(val, 0u64);
    assert(out32 =~= spec_pad_zero_32(out16)) by {
        assert forall|i: int| 0 <= i < 32 implies out32[i] == spec_pad_zero_32(out16)[i] by {
            if i < 8 {
                lemma_u64_byte_eq_shift(val, i);
            } else if i < 16 {
                lemma_u64_byte_eq_shift(0u64, i - 8);
                let sh = ((i - 8) * 8) as u64;
                assert(((0u64 >> sh) & 0xffu64) == 0u64) by (bit_vector) requires sh < 64u64;
            }
        };
    };
    lemma_read_write_xmm_same_128(s0.ymm, dst, out16);
    assert forall|r: u8| 0 <= r < 16u8 && r != dst implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, dst, r, out32);
    };
}

pub proof fn lemma_vpunpcklqdq_xmm_pair(
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    dst: u8,
    a_reg: u8,
    b_reg: u8,
    a: u64,
    b: u64,
)
    requires
        s0.ymm.len() == 512,
        dst < 16u8,
        a_reg < 16u8,
        b_reg < 16u8,
        spec_xmm(s0, a_reg) == spec_pair_to_xmm(a, 0u64),
        spec_xmm(s0, b_reg) == spec_pair_to_xmm(b, 0u64),
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_zero_upper_32(
                spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(s0, a_reg), spec_ymm(s0, b_reg)),
                false,
            ),
        ),
    ensures
        spec_xmm(s1, dst) == spec_pair_to_xmm(a, b),
        forall|r: u8| 0 <= r < 16u8 && r != dst ==> spec_xmm(s1, r) == spec_xmm(s0, r),
{
    let raw = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(s0, a_reg), spec_ymm(s0, b_reg));
    let out16 = spec_pair_to_xmm(a, b);
    assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(out16)) by {
        assert forall|i: int| 0 <= i < 32 implies spec_zero_upper_32(raw, false)[i] == spec_pad_zero_32(out16)[i] by {
            if i < 8 {
                assert(spec_ymm(s0, a_reg)[i % 8] == spec_xmm(s0, a_reg)[i % 8]);
                assert(spec_xmm(s0, a_reg)[i] == spec_pair_to_xmm(a, 0u64)[i]);
            } else if i < 16 {
                assert(spec_ymm(s0, b_reg)[i % 8] == spec_xmm(s0, b_reg)[i % 8]);
                assert(spec_xmm(s0, b_reg)[i - 8] == spec_pair_to_xmm(b, 0u64)[i - 8]);
            }
        };
    };
    lemma_read_write_xmm_same_128(s0.ymm, dst, out16);
    assert forall|r: u8| 0 <= r < 16u8 && r != dst implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, dst, r, spec_zero_upper_32(raw, false));
    };
}

pub proof fn lemma_vpxor_xmm_pair(
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    dst: u8,
    a_reg: u8,
    b_reg: u8,
    a: (u64, u64),
    b: (u64, u64),
)
    requires
        s0.ymm.len() == 512,
        dst < 16u8,
        a_reg < 16u8,
        b_reg < 16u8,
        spec_xmm(s0, a_reg) == spec_pair_to_xmm(a.0, a.1),
        spec_xmm(s0, b_reg) == spec_pair_to_xmm(b.0, b.1),
        s1.ymm == spec_write_ymm_concrete(
            s0.ymm,
            dst,
            spec_zero_upper_32(
                spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, a_reg), spec_ymm(s0, b_reg)),
                false,
            ),
        ),
    ensures
        spec_xmm(s1, dst) == spec_pair_to_xmm(a.0 ^ b.0, a.1 ^ b.1),
{
    assert(spec_ymm(s0, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(spec_ymm(s0, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    lemma_vpxor_128_low(spec_ymm(s0, a_reg), spec_ymm(s0, b_reg));
    lemma_vpxor_pair(a, b);
    let raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, a_reg), spec_ymm(s0, b_reg));
    let out = Seq::new(16, |i: int| raw[i]);
    assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(out));
    lemma_read_write_xmm_same_128(s0.ymm, dst, out);
    assert(spec_xmm(s1, dst) =~= spec_pair_to_xmm(a.0 ^ b.0, a.1 ^ b.1));
}

pub proof fn lemma_vpxor_pair(a: (u64, u64), b: (u64, u64))
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpxor,
                spec_pad_zero_32(spec_pair_to_xmm(a.0, a.1)),
                spec_pad_zero_32(spec_pair_to_xmm(b.0, b.1)),
            )[i],
        ) == spec_pair_to_xmm(a.0 ^ b.0, a.1 ^ b.1),
{
    let out = Seq::new(
        16,
        |i: int| spec_eval_simd_bin(
            SimdAluOp::Vpxor,
            spec_pad_zero_32(spec_pair_to_xmm(a.0, a.1)),
            spec_pad_zero_32(spec_pair_to_xmm(b.0, b.1)),
        )[i],
    );
    assert forall|i: int| 0 <= i < 16 implies out[i] == spec_pair_to_xmm(a.0 ^ b.0, a.1 ^ b.1)[i] by {
        if i < 8 {
            let sh = (i * 8) as u64;
            let a0 = a.0; let b0 = b.0;
            lemma_u64_byte_eq_shift(a0, i);
            lemma_u64_byte_eq_shift(b0, i);
            lemma_u64_byte_eq_shift(a0 ^ b0, i);
            assert((((a0 >> sh) & 0xffu64) as u8 ^ ((b0 >> sh) & 0xffu64) as u8)
                == (((a0 ^ b0) >> sh) & 0xffu64) as u8) by (bit_vector)
                requires sh < 64u64;
        } else {
            let sh = ((i - 8) * 8) as u64;
            let a1 = a.1; let b1 = b.1;
            lemma_u64_byte_eq_shift(a1, i - 8);
            lemma_u64_byte_eq_shift(b1, i - 8);
            lemma_u64_byte_eq_shift(a1 ^ b1, i - 8);
            assert((((a1 >> sh) & 0xffu64) as u8 ^ ((b1 >> sh) & 0xffu64) as u8)
                == (((a1 ^ b1) >> sh) & 0xffu64) as u8) by (bit_vector)
                requires sh < 64u64;
        }
    };
    assert(out =~= spec_pair_to_xmm(a.0 ^ b.0, a.1 ^ b.1));
}

pub proof fn lemma_vpshufd_4e_pair(v: (u64, u64))
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_shuffle_imm(
                SimdShuffleImmOp::Vpshufd,
                spec_pad_zero_32(spec_pair_to_xmm(v.0, v.1)),
                0x4eu8,
            )[i],
        ) == spec_pair_to_xmm(v.1, v.0),
{
    let src = spec_pad_zero_32(spec_pair_to_xmm(v.0, v.1));
    let out = Seq::new(
        16,
        |i: int| spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, src, 0x4eu8)[i],
    );
    assert(((0x4eu8 >> 0u8) & 3u8) == 2u8
        && ((0x4eu8 >> 2u8) & 3u8) == 3u8
        && ((0x4eu8 >> 4u8) & 3u8) == 0u8
        && ((0x4eu8 >> 6u8) & 3u8) == 1u8) by (bit_vector);
    assert(out =~= spec_pair_to_xmm(v.1, v.0));
}

pub proof fn lemma_vpclmulqdq_pair(a: (u64, u64), b: (u64, u64), imm: u8)
    requires
        imm == 0x00u8 || imm == 0x10u8 || imm == 0x11u8,
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin_imm(
                SimdBinImmOp::Vpclmulqdq,
                spec_pad_zero_32(spec_pair_to_xmm(a.0, a.1)),
                spec_pad_zero_32(spec_pair_to_xmm(b.0, b.1)),
                imm,
            )[i],
        ) == {
            let av = if imm == 0x11u8 { a.1 } else { a.0 };
            let bv = if imm == 0x00u8 { b.0 } else { b.1 };
            let (lo, hi) = spec_clmul64(av, bv);
            spec_pair_to_xmm(lo, hi)
        },
{
    lemma_get_u64_le_pair(a.0, a.1);
    lemma_get_u64_le_pair(b.0, b.1);
    assert((0x00u8 & 0x01u8) == 0u8 && (0x00u8 & 0x10u8) == 0u8
        && (0x10u8 & 0x01u8) == 0u8 && (0x10u8 & 0x10u8) != 0u8
        && (0x11u8 & 0x01u8) != 0u8 && (0x11u8 & 0x10u8) != 0u8) by (bit_vector);
    let av = if imm == 0x11u8 { a.1 } else { a.0 };
    let bv = if imm == 0x00u8 { b.0 } else { b.1 };
    let (lo, hi) = spec_clmul64(av, bv);
    let out = Seq::new(
        16,
        |i: int| spec_eval_simd_bin_imm(
            SimdBinImmOp::Vpclmulqdq,
            spec_pad_zero_32(spec_pair_to_xmm(a.0, a.1)),
            spec_pad_zero_32(spec_pair_to_xmm(b.0, b.1)),
            imm,
        )[i],
    );
    assert(out =~= spec_pair_to_xmm(lo, hi));
}

pub proof fn lemma_vpshufd_128_low(a: Seq<u8>, imm: u8)
    requires
        a.len() == 32,
    ensures
        forall|i: int| 0 <= i < 16 ==>
            spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, imm)[i]
                == spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_pad_zero_32(a.subrange(0, 16)), imm)[i],
{
    assert forall|i: int| 0 <= i < 16 implies
        spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, imm)[i]
            == spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_pad_zero_32(a.subrange(0, 16)), imm)[i] by {
        let d_idx = i / 4;
        let sh = (d_idx * 2) as u8;
        assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
    };
}

pub proof fn lemma_vpslldq_128_low(a: Seq<u8>, imm: u8)
    requires
        a.len() == 32,
    ensures
        forall|i: int| 0 <= i < 16 ==>
            spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, a, imm)[i]
                == spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_pad_zero_32(a.subrange(0, 16)), imm)[i],
{
}

pub proof fn lemma_vpsrldq_128_low(a: Seq<u8>, imm: u8)
    requires
        a.len() == 32,
    ensures
        forall|i: int| 0 <= i < 16 ==>
            spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrldq, a, imm)[i]
                == spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrldq, spec_pad_zero_32(a.subrange(0, 16)), imm)[i],
{
}

pub proof fn lemma_vpshufb_128_low(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == 32 && b.len() == 32,
    ensures
        forall|i: int| 0 <= i < 16 ==>
            spec_eval_simd_bin(SimdAluOp::Vpshufb, a, b)[i]
                == spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_pad_zero_32(a.subrange(0, 16)), spec_pad_zero_32(b.subrange(0, 16)))[i],
{
    assert forall|i: int| 0 <= i < 16 implies
        spec_eval_simd_bin(SimdAluOp::Vpshufb, a, b)[i]
            == spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_pad_zero_32(a.subrange(0, 16)), spec_pad_zero_32(b.subrange(0, 16)))[i] by {
        let ctl = b[i];
        if (ctl & 0x80u8) == 0u8 {
            assert((ctl & 0x0fu8) < 16u8) by (bit_vector);
        }
    };
}

pub proof fn lemma_vpxor_128_low(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == 32 && b.len() == 32,
    ensures
        forall|i: int| 0 <= i < 16 ==>
            spec_eval_simd_bin(SimdAluOp::Vpxor, a, b)[i]
                == spec_eval_simd_bin(SimdAluOp::Vpxor, spec_pad_zero_32(a.subrange(0, 16)), spec_pad_zero_32(b.subrange(0, 16)))[i],
{
}

pub proof fn lemma_vpclmulqdq_128_low(a: Seq<u8>, b: Seq<u8>, imm: u8)
    requires
        a.len() == 32 && b.len() == 32,
    ensures
        forall|i: int| 0 <= i < 16 ==>
            spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, a, b, imm)[i]
                == spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_pad_zero_32(a.subrange(0, 16)), spec_pad_zero_32(b.subrange(0, 16)), imm)[i],
{
}

pub proof fn lemma_ghash_vex_bits()
    ensures
        forall|x: u8| (x | 0u8) == x,
        (0xc1u8 & 0x1fu8) == 1u8 && (0xc1u8 & 0x80u8) != 0u8 && (0xc1u8 & 0x40u8) != 0u8 && (0xc1u8 & 0x20u8) == 0u8,
        (0xc2u8 & 0x1fu8) == 2u8 && (0xc2u8 & 0x80u8) != 0u8 && (0xc2u8 & 0x40u8) != 0u8 && (0xc2u8 & 0x20u8) == 0u8,
        (0xc3u8 & 0x1fu8) == 3u8 && (0xc3u8 & 0x80u8) != 0u8 && (0xc3u8 & 0x40u8) != 0u8 && (0xc3u8 & 0x20u8) == 0u8,
        (0x41u8 & 0x1fu8) == 1u8 && (0x41u8 & 0x80u8) == 0u8 && (0x41u8 & 0x40u8) != 0u8 && (0x41u8 & 0x20u8) == 0u8,
        (0x43u8 & 0x1fu8) == 3u8 && (0x43u8 & 0x80u8) == 0u8 && (0x43u8 & 0x40u8) != 0u8 && (0x43u8 & 0x20u8) == 0u8,
        (((0x01u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 15u8 && (((0x09u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 14u8,
        (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8 && (((0x7au8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
            && (((0x71u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 1u8 && (((0x69u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 2u8
            && (((0x61u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 3u8 && (((0x59u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 4u8
            && (((0x41u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 7u8,
        (0x01u8 & 0x03u8) == 1u8 && (0x09u8 & 0x03u8) == 1u8 && (0x41u8 & 0x03u8) == 1u8
            && (0x59u8 & 0x03u8) == 1u8 && (0x61u8 & 0x03u8) == 1u8 && (0x69u8 & 0x03u8) == 1u8
            && (0x71u8 & 0x03u8) == 1u8 && (0x79u8 & 0x03u8) == 1u8 && (0x7au8 & 0x03u8) == 2u8,
        (0x01u8 & 0x04u8) == 0u8 && (0x09u8 & 0x04u8) == 0u8 && (0x41u8 & 0x04u8) == 0u8
            && (0x59u8 & 0x04u8) == 0u8 && (0x61u8 & 0x04u8) == 0u8 && (0x69u8 & 0x04u8) == 0u8
            && (0x71u8 & 0x04u8) == 0u8 && (0x79u8 & 0x04u8) == 0u8 && (0x7au8 & 0x04u8) == 0u8,
        (0x01u8 & 0x80u8) == 0u8 && (0x09u8 & 0x80u8) == 0u8 && (0x41u8 & 0x80u8) == 0u8
            && (0x59u8 & 0x80u8) == 0u8 && (0x61u8 & 0x80u8) == 0u8 && (0x69u8 & 0x80u8) == 0u8
            && (0x71u8 & 0x80u8) == 0u8 && (0x79u8 & 0x80u8) == 0u8 && (0x7au8 & 0x80u8) == 0u8,
        forall|s1: u8| s1 < 16u8 ==> (0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) == (0x79u8 - (s1 * 8u8) as u8),
        forall|s1: u8| s1 < 16u8 ==> (0x81u8 | ((s1 ^ 0x0fu8) << 3u8)) == (0xf9u8 - (s1 * 8u8) as u8),
        forall|s1: u8| s1 < 16u8 ==> (((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x03u8) == 1u8),
        forall|s1: u8| s1 < 16u8 ==> (((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x04u8) == 0u8),
        forall|s1: u8| s1 < 16u8 ==> (((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x80u8) == 0u8),
        forall|s1: u8| s1 < 16u8 ==> ((((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) ^ 0xffu8) >> 3u8) & 0x0fu8) == s1,
        forall|s1: u8| s1 < 16u8 ==> ((((0x81u8 | ((s1 ^ 0x0fu8) << 3u8)) ^ 0xffu8) >> 3u8) & 0x0fu8) == s1,
        forall|r: u8| r < 16u8 ==> spec_modrm_byte(0u8, r, 4u8) == (((r & 7u8) << 3u8) | 4u8),
        forall|r: u8| r < 16u8 ==> spec_modrm_byte(1u8, r, 4u8) == (0x44u8 | ((r & 7u8) << 3u8)),
        forall|r: u8| r < 16u8 ==> spec_modrm_byte(2u8, r, 4u8) == (0x84u8 | ((r & 7u8) << 3u8)),
        forall|d: u8, s: u8| d < 16u8 && s < 16u8 ==> spec_modrm_byte(3u8, d, s) == (0xc0u8 | ((d & 7u8) << 3u8) | (s & 7u8)),
{
    assert forall|x: u8| (x | 0u8) == x by {
        assert((x | 0u8) == x) by (bit_vector);
    };
    assert((0xc1u8 & 0x1fu8) == 1u8 && (0xc1u8 & 0x80u8) != 0u8 && (0xc1u8 & 0x40u8) != 0u8 && (0xc1u8 & 0x20u8) == 0u8
        && (0xc2u8 & 0x1fu8) == 2u8 && (0xc2u8 & 0x80u8) != 0u8 && (0xc2u8 & 0x40u8) != 0u8 && (0xc2u8 & 0x20u8) == 0u8
        && (0xc3u8 & 0x1fu8) == 3u8 && (0xc3u8 & 0x80u8) != 0u8 && (0xc3u8 & 0x40u8) != 0u8 && (0xc3u8 & 0x20u8) == 0u8
        && (0x41u8 & 0x1fu8) == 1u8 && (0x41u8 & 0x80u8) == 0u8 && (0x41u8 & 0x40u8) != 0u8 && (0x41u8 & 0x20u8) == 0u8
        && (0x43u8 & 0x1fu8) == 3u8 && (0x43u8 & 0x80u8) == 0u8 && (0x43u8 & 0x40u8) != 0u8 && (0x43u8 & 0x20u8) == 0u8
        && (((0x01u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 15u8 && (((0x09u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 14u8
        && (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8 && (((0x7au8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && (((0x71u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 1u8 && (((0x69u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 2u8
        && (((0x61u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 3u8 && (((0x59u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 4u8
        && (((0x41u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 7u8
        && (0x01u8 & 0x03u8) == 1u8 && (0x09u8 & 0x03u8) == 1u8 && (0x41u8 & 0x03u8) == 1u8
        && (0x59u8 & 0x03u8) == 1u8 && (0x61u8 & 0x03u8) == 1u8 && (0x69u8 & 0x03u8) == 1u8
        && (0x71u8 & 0x03u8) == 1u8 && (0x79u8 & 0x03u8) == 1u8 && (0x7au8 & 0x03u8) == 2u8
        && (0x01u8 & 0x04u8) == 0u8 && (0x09u8 & 0x04u8) == 0u8 && (0x41u8 & 0x04u8) == 0u8
        && (0x59u8 & 0x04u8) == 0u8 && (0x61u8 & 0x04u8) == 0u8 && (0x69u8 & 0x04u8) == 0u8
        && (0x71u8 & 0x04u8) == 0u8 && (0x79u8 & 0x04u8) == 0u8 && (0x7au8 & 0x04u8) == 0u8
        && (0x01u8 & 0x80u8) == 0u8 && (0x09u8 & 0x80u8) == 0u8 && (0x41u8 & 0x80u8) == 0u8
        && (0x59u8 & 0x80u8) == 0u8 && (0x61u8 & 0x80u8) == 0u8 && (0x69u8 & 0x80u8) == 0u8
        && (0x71u8 & 0x80u8) == 0u8 && (0x79u8 & 0x80u8) == 0u8 && (0x7au8 & 0x80u8) == 0u8) by (bit_vector);
    assert forall|s1: u8| s1 < 16u8 implies (0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) == (0x79u8 - (s1 * 8u8) as u8) by {
        assert((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) == (0x79u8 - (s1 * 8u8) as u8)) by (bit_vector)
            requires s1 < 16u8;
    };
    assert forall|s1: u8| s1 < 16u8 implies (0x81u8 | ((s1 ^ 0x0fu8) << 3u8)) == (0xf9u8 - (s1 * 8u8) as u8) by {
        assert((0x81u8 | ((s1 ^ 0x0fu8) << 3u8)) == (0xf9u8 - (s1 * 8u8) as u8)) by (bit_vector)
            requires s1 < 16u8;
    };
    assert forall|s1: u8| s1 < 16u8 implies ((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x03u8) == 1u8 by {
        assert(((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x03u8) == 1u8) by (bit_vector) requires s1 < 16u8;
    };
    assert forall|s1: u8| s1 < 16u8 implies ((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x04u8) == 0u8 by {
        assert(((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x04u8) == 0u8) by (bit_vector) requires s1 < 16u8;
    };
    assert forall|s1: u8| s1 < 16u8 implies ((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x80u8) == 0u8 by {
        assert(((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) & 0x80u8) == 0u8) by (bit_vector) requires s1 < 16u8;
    };
    assert forall|s1: u8| s1 < 16u8 implies (((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) ^ 0xffu8) >> 3u8) & 0x0fu8 == s1 by {
        assert(((((0x01u8 | ((s1 ^ 0x0fu8) << 3u8)) ^ 0xffu8) >> 3u8) & 0x0fu8) == s1) by (bit_vector) requires s1 < 16u8;
    };
    assert forall|s1: u8| s1 < 16u8 implies (((0x81u8 | ((s1 ^ 0x0fu8) << 3u8)) ^ 0xffu8) >> 3u8) & 0x0fu8 == s1 by {
        assert(((((0x81u8 | ((s1 ^ 0x0fu8) << 3u8)) ^ 0xffu8) >> 3u8) & 0x0fu8) == s1) by (bit_vector) requires s1 < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies spec_modrm_byte(0u8, r, 4u8) == (((r & 7u8) << 3u8) | 4u8) by {
        assert(((0u8 % 4u8) * 64u8 + (r % 8u8) * 8u8 + (4u8 % 8u8)) as u8 == (((r & 7u8) << 3u8) | 4u8)) by (bit_vector)
            requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies spec_modrm_byte(1u8, r, 4u8) == (0x44u8 | ((r & 7u8) << 3u8)) by {
        assert(((1u8 % 4u8) * 64u8 + (r % 8u8) * 8u8 + (4u8 % 8u8)) as u8 == (0x44u8 | ((r & 7u8) << 3u8))) by (bit_vector)
            requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies spec_modrm_byte(2u8, r, 4u8) == (0x84u8 | ((r & 7u8) << 3u8)) by {
        assert(((2u8 % 4u8) * 64u8 + (r % 8u8) * 8u8 + (4u8 % 8u8)) as u8 == (0x84u8 | ((r & 7u8) << 3u8))) by (bit_vector)
            requires r < 16u8;
    };
    assert forall|d: u8, s: u8| d < 16u8 && s < 16u8 implies spec_modrm_byte(3u8, d, s) == (0xc0u8 | ((d & 7u8) << 3u8) | (s & 7u8)) by {
        assert(((3u8 % 4u8) * 64u8 + (d % 8u8) * 8u8 + (s % 8u8)) as u8 == (0xc0u8 | ((d & 7u8) << 3u8) | (s & 7u8))) by (bit_vector)
            requires d < 16u8, s < 16u8;
    };
}

/// Execute `UWS_AEAD_GHASH_PREP(dst, src)` (8 insts, 42 bytes, `dst in 8..12`, `src in {0, 1}`).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_prep_seq(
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
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        8u8 <= dst && dst < 12u8,
        src == 0u8 || src == 1u8,
        off == 0xa2int || off == 0x138int || off == 0x1c4int || off == 0x250int,
        exts.len() >= idx + 8,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, src) == spec_pair_to_xmm(v.0, v.1),
        spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
        dst == 8u8 ==> (off == 0xa2int && src == 0u8),
        dst == 9u8 ==> (off == 0x138int && src == 1u8),
        dst == 10u8 ==> (off == 0x1c4int && src == 1u8),
        dst == 11u8 ==> (off == 0x250int && src == 1u8),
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
    // [0] vpsllq xmm14, xmm(src), 1 (len 5)
    lemma_decode_vex2_shift_imm(code, off, s0.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, false, 14u8, src, 1u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[idx as int], s0, 5usize, SimdShiftImmOp::Vpsllq, false, 14u8, src, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    // [1] vpsrlq xmm15, xmm(src), 63 (len 5)
    lemma_decode_vex2_shift_imm(code, off + 5, s1.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, false, 15u8, src, 63u8);
    let s2 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdShiftImmOp::Vpsrlq, false, 15u8, src, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    // [2] vpslldq xmm15, xmm15, 8 (len 6)
    lemma_decode_vex3_shift_imm(code, off + 10, s2.rip, 0xc1u8, 0x01u8, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 15u8, 15u8, 8u8);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 6usize, SimdShiftImmOp::Vpslldq, false, 15u8, 15u8, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    // [3] vpor xmm(dst), xmm14, xmm15 (len 5)
    let b1_por = 0x41u8;
    let b2_por = 0x09u8;
    lemma_decode_vex3_bin_rr(code, off + 16, s3.rip, b1_por, b2_por, 0xebu8, SimdAluOp::Vpor, false, dst, 14u8, 15u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, SimdAluOp::Vpor, false, dst, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    // [4] vpshufd xmm14, xmm(src), 0xff (len 5)
    lemma_decode_vex2_vpshufd_rr(code, off + 21, s4.rip, false, 14u8, src, 0xffu8);
    let s5 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 4) as int], s4, 5usize, SimdShuffleImmOp::Vpshufd, false, 14u8, src, 0xffu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_vpshufd_128_low(spec_ymm(s4, src), 0xffu8);
    lemma_get_u64_le_pair(v.0, v.1);
    assert(spec_get_u32_le(spec_ymm(s4, src), 12) == (v.1 >> 32u64) as u32) by {
        assert((v.1 >> 32u64) as u32 == (spec_u64_byte(v.1, 4) as u32
            | ((spec_u64_byte(v.1, 5) as u32) << 8u32)
            | ((spec_u64_byte(v.1, 6) as u32) << 16u32)
            | ((spec_u64_byte(v.1, 7) as u32) << 24u32))) by {
            let v1 = v.1;
            lemma_u64_byte_eq_shift(v1, 4); lemma_u64_byte_eq_shift(v1, 5);
            lemma_u64_byte_eq_shift(v1, 6); lemma_u64_byte_eq_shift(v1, 7);
            assert((v1 >> 32u64) as u32 == ((((v1 >> 32u64) & 0xffu64) as u8 as u32)
                | ((((v1 >> 40u64) & 0xffu64) as u8 as u32) << 8u32)
                | ((((v1 >> 48u64) & 0xffu64) as u8 as u32) << 16u32)
                | ((((v1 >> 56u64) & 0xffu64) as u8 as u32) << 24u32))) by (bit_vector);
        };
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s5, r) == spec_xmm(s4, r) by {
        lemma_read_write_ymm_diff(s4.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s4, src), 0xffu8), false));
    };
    // [5] vpsrad xmm14, xmm14, 31 (len 6)
    lemma_decode_vex3_shift_imm(code, off + 26, s5.rip, 0xc1u8, 0x09u8, 0x72u8, 4u8, SimdShiftImmOp::Vpsrad, false, 14u8, 14u8, 31u8);
    let s6 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 5) as int], s5, 6usize, SimdShiftImmOp::Vpsrad, false, 14u8, 14u8, 31u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s6, r) == spec_xmm(s5, r) by {
        lemma_read_write_ymm_diff(s5.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrad, spec_ymm(s5, 14u8), 31u8), false));
    };
    // [6] vpand xmm14, xmm14, xmm13 (len 5)
    lemma_decode_vex3_bin_rr(code, off + 32, s6.rip, 0x41u8, 0x09u8, 0xdbu8, SimdAluOp::Vpand, false, 14u8, 14u8, 13u8);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdAluOp::Vpand, false, 14u8, 14u8, 13u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s7, r) == spec_xmm(s6, r) by {
        lemma_read_write_ymm_diff(s6.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpand, spec_ymm(s6, 14u8), spec_ymm(s6, 13u8)), false));
    };
    // [7] vpxor xmm(dst), xmm(dst), xmm14 (len 5)
    let b2_xor = (0x01u8 | ((dst ^ 0x0fu8) << 3u8)) as u8;
    assert(b2_xor == (0x79u8 - (dst * 8u8) as u8));
    assert(code[off + 39] == b2_xor) by {
        if dst == 8u8 { assert(code[0xc9] == 0x39u8); }
        else if dst == 9u8 { assert(code[0x15f] == 0x31u8); }
        else if dst == 10u8 { assert(code[0x1eb] == 0x29u8); }
        else { assert(code[0x277] == 0x21u8); }
    };
    assert((0x79u8 - (8u8 * 8u8)) == 0x39u8 && (0x79u8 - (9u8 * 8u8)) == 0x31u8
        && (0x79u8 - (10u8 * 8u8)) == 0x29u8 && (0x79u8 - (11u8 * 8u8)) == 0x21u8) by (bit_vector);
    lemma_decode_vex3_bin_rr(code, off + 37, s7.rip, 0x41u8, b2_xor, 0xefu8, SimdAluOp::Vpxor, false, dst, dst, 14u8);
    let s8 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], s7, 5usize, SimdAluOp::Vpxor, false, dst, dst, 14u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    // Prove xmm(dst) == spec_pair_to_xmm(pv.0, pv.1).
    lemma_get_u64_le_pair(v.0, v.1);
    let carry = v.0 >> 63u64;
    let slo = v.0 << 1u64;
    let shi = (v.1 << 1u64) | carry;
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
            assert(spec_ymm(s6, 13u8)[i] == cb);
            assert(spec_ymm(s6, 14u8)[i] == mb);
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
proof fn lemma_ghash_reduce_seq(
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
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        dst == 1u8 || dst == 7u8,
        off == 0x104int || off == 0x190int || off == 0x21cint || off == 0x391int || off == 0x414int || off == 0x4bfint,
        exts.len() >= idx + 11,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        dst == 1u8 ==> (off == 0x104int || off == 0x190int || off == 0x21cint),
        dst == 7u8 ==> (off == 0x391int || off == 0x414int || off == 0x4bfint),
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
    assert(code[off + 51] == spec_modrm_byte(3u8, dst, 4u8)
        && code[off + 20] == 0x59u8
        && code[off + 35] == 0x59u8) by {
        if dst == 1u8 {
            if off == 0x104int { assert(code[0x137] == 0xccu8 && code[0x118] == 0x59u8 && code[0x127] == 0x59u8); }
            else if off == 0x190int { assert(code[0x1c3] == 0xccu8 && code[0x1a4] == 0x59u8 && code[0x1b3] == 0x59u8); }
            else { assert(code[0x24f] == 0xccu8 && code[0x230] == 0x59u8 && code[0x23f] == 0x59u8); }
        } else {
            if off == 0x391int { assert(code[0x3c4] == 0xfcu8 && code[0x3a5] == 0x59u8 && code[0x3b4] == 0x59u8); }
            else if off == 0x414int { assert(code[0x447] == 0xfcu8 && code[0x428] == 0x59u8 && code[0x437] == 0x59u8); }
            else { assert(code[0x4f2] == 0xfcu8 && code[0x4d3] == 0x59u8 && code[0x4e2] == 0x59u8); }
        }
    };
    let hi_c = (hi.0 ^ mid.1, hi.1);
    let r1 = spec_ghash_reduce64(lo_c);
    let r2 = spec_ghash_reduce64(r1);
    let res = spec_ghash_reduce_parts(lo, mid, hi);
    // [0] vpslldq xmm14, xmm5, 8 (len 5)
    lemma_decode_vex2_shift_imm(code, off, s0.rip, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 14u8, 5u8, 8u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[idx as int], s0, 5usize, SimdShiftImmOp::Vpslldq, false, 14u8, 5u8, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(spec_xmm(s0, 5u8) == spec_ymm(s0, 5u8).subrange(0, 16)) by {
        assert(spec_xmm(s0, 5u8) =~= spec_ymm(s0, 5u8).subrange(0, 16));
    };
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
    // [1] vpxor xmm4, xmm14, xmm4 (len 4)
    lemma_decode_vex2_bin_rr(code, off + 5, s1.rip, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s2, r) == spec_xmm(s1, r) by {
        lemma_read_write_ymm_diff(s1.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s1, 14u8), spec_ymm(s1, 4u8)), false));
    };
    lemma_vpxor_xmm_pair(s1, s2, 4u8, 14u8, 4u8, (0u64, mid.0), lo);
    let lo0 = lo.0; let lo1 = lo.1; let mid0 = mid.0;
    assert((0u64 ^ lo0) == lo0 && (mid0 ^ lo1) == (lo1 ^ mid0)) by (bit_vector);
    assert(spec_xmm(s2, 4u8) == spec_pair_to_xmm(lo_c.0, lo_c.1));
    // [2] vpsrldq xmm14, xmm5, 8 (len 5)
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
    // [3] vpxor xmm6, xmm14, xmm6 (len 4)
    lemma_decode_vex2_bin_rr(code, off + 14, s3.rip, 0xefu8, SimdAluOp::Vpxor, false, 6u8, 14u8, 6u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, false, 6u8, 14u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert forall|r: u8| 0 <= r < 16u8 && r != 6u8 implies spec_xmm(s4, r) == spec_xmm(s3, r) by {
        lemma_read_write_ymm_diff(s3.ymm, 6u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s3, 14u8), spec_ymm(s3, 6u8)), false));
    };
    lemma_vpxor_xmm_pair(s3, s4, 6u8, 14u8, 6u8, (mid.1, 0u64), hi);
    let hi0 = hi.0; let hi1 = hi.1; let mid1 = mid.1;
    assert((mid1 ^ hi0) == (hi0 ^ mid1) && (0u64 ^ hi1) == hi1) by (bit_vector);
    assert(spec_xmm(s4, 6u8) == spec_pair_to_xmm(hi_c.0, hi_c.1));
    // [4..7] reduce64 step 1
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
    assert(spec_xmm(s7, 4u8) == spec_pair_to_xmm(r1.0, r1.1));
    // [7..10] reduce64 step 2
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
    assert(spec_xmm(s10, 4u8) == spec_pair_to_xmm(r2.0, r2.1));
    // [10] vpxor xmm(dst), xmm6, xmm4 (len 4)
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
proof fn lemma_ghash_kmul_set_seq(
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
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        (a_reg == 0u8 || a_reg == 1u8) && (b_reg == 8u8 || b_reg == 11u8),
        off == 0xd6int || off == 0x162int || off == 0x1eeint || off == 0x2b5int || off == 0x3e6int || off == 0x491int,
        exts.len() >= idx + 9,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, a_reg) == spec_pair_to_xmm(a.0, a.1),
        spec_xmm(s0, b_reg) == spec_pair_to_xmm(b.0, b.1),
        (off == 0xd6int || off == 0x3e6int || off == 0x491int) ==> (a_reg == 0u8 && b_reg == 8u8),
        (off == 0x162int || off == 0x1eeint) ==> (a_reg == 1u8 && b_reg == 8u8),
        off == 0x2b5int ==> (a_reg == 0u8 && b_reg == 11u8),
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
    let b2_b = (0x01u8 | ((b_reg ^ 0x0fu8) << 3u8)) as u8;
    assert(b2_a == (if a_reg == 0u8 { 0x79u8 } else { 0x71u8 }));
    assert(code[off + 2] == b2_a && code[off + 8] == b2_a
        && code[off + 19] == spec_modrm_byte(3u8, 14u8, a_reg)
        && code[off + 24] == spec_modrm_byte(3u8, 14u8, a_reg)) by {
        if off == 0xd6int {
            assert(code[0xd8] == 0x79u8 && code[0xde] == 0x79u8 && code[0xe9] == 0xf0u8 && code[0xee] == 0xf0u8);
        } else if off == 0x162int {
            assert(code[0x164] == 0x71u8 && code[0x16a] == 0x71u8 && code[0x175] == 0xf1u8 && code[0x17a] == 0xf1u8);
        } else if off == 0x1eeint {
            assert(code[0x1f0] == 0x71u8 && code[0x1f6] == 0x71u8 && code[0x201] == 0xf1u8 && code[0x206] == 0xf1u8);
        } else if off == 0x2b5int {
            assert(code[0x2b7] == 0x79u8 && code[0x2bd] == 0x79u8 && code[0x2c8] == 0xf0u8 && code[0x2cd] == 0xf0u8);
        } else if off == 0x3e6int {
            assert(code[0x3e8] == 0x79u8 && code[0x3ee] == 0x79u8 && code[0x3f9] == 0xf0u8 && code[0x3fe] == 0xf0u8);
        } else {
            assert(code[0x493] == 0x79u8 && code[0x499] == 0x79u8 && code[0x4a4] == 0xf0u8 && code[0x4a9] == 0xf0u8);
        }
    };
    // [0] vpclmulqdq xmm4, a, b, 0x00
    lemma_decode_vex3_vpclmulqdq_rr(code, off, s0.rip, 0xc3u8, b2_a, 4u8, a_reg, b_reg, 0x00u8);
    let s1 = lemma_step_simd_bin_imm_rr(code, code_base, exts[idx as int], s0, 6usize, SimdBinImmOp::Vpclmulqdq, false, 4u8, a_reg, b_reg, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vpclmulqdq_pair(a, b, 0x00u8);
    lemma_vpclmulqdq_128_low(spec_ymm(s0, a_reg), spec_ymm(s0, b_reg), 0x00u8);
    let v1 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s0, a_reg), spec_ymm(s0, b_reg), 0x00u8), false);
    assert(spec_ymm(s0, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(spec_ymm(s0, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v1 =~= spec_pad_zero_32(spec_pair_to_xmm(lo.0, lo.1)));
    assert(spec_xmm(s1, 4u8) == spec_pair_to_xmm(lo.0, lo.1)) by {
        lemma_read_write_xmm_same_128(s0.ymm, 4u8, spec_pair_to_xmm(lo.0, lo.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_write_ymm_preserves_other_xmm(s0, s1, 4u8, v1, r);
    };
    // [1] vpclmulqdq xmm6, a, b, 0x11
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 6, s1.rip, 0xc3u8, b2_a, 6u8, a_reg, b_reg, 0x11u8);
    let s2 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 1) as int], s1, 6usize, SimdBinImmOp::Vpclmulqdq, false, 6u8, a_reg, b_reg, 0x11u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_vpclmulqdq_pair(a, b, 0x11u8);
    lemma_vpclmulqdq_128_low(spec_ymm(s1, a_reg), spec_ymm(s1, b_reg), 0x11u8);
    let v2 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s1, a_reg), spec_ymm(s1, b_reg), 0x11u8), false);
    assert(spec_ymm(s1, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(spec_ymm(s1, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v2 =~= spec_pad_zero_32(spec_pair_to_xmm(hi.0, hi.1)));
    assert(spec_xmm(s2, 6u8) == spec_pair_to_xmm(hi.0, hi.1)) by {
        lemma_read_write_xmm_same_128(s1.ymm, 6u8, spec_pair_to_xmm(hi.0, hi.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 6u8 implies spec_xmm(s2, r) == spec_xmm(s1, r) by {
        lemma_write_ymm_preserves_other_xmm(s1, s2, 6u8, v2, r);
    };
    // [2] vpxor xmm5, xmm4, xmm6
    lemma_decode_vex2_bin_rr(code, off + 12, s2.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 4u8, 6u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpxor, false, 5u8, 4u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_vpxor_pair(lo, hi);
    let v3 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s2, 4u8), spec_ymm(s2, 6u8)), false);
    assert(v3 =~= spec_pad_zero_32(spec_pair_to_xmm(lo.0 ^ hi.0, lo.1 ^ hi.1)));
    assert(spec_xmm(s3, 5u8) == spec_pair_to_xmm(lo.0 ^ hi.0, lo.1 ^ hi.1)) by {
        lemma_read_write_xmm_same_128(s2.ymm, 5u8, spec_pair_to_xmm(lo.0 ^ hi.0, lo.1 ^ hi.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s3, r) == spec_xmm(s2, r) by {
        lemma_write_ymm_preserves_other_xmm(s2, s3, 5u8, v3, r);
    };
    // [3] vpshufd xmm14, a, 0x4e
    lemma_decode_vex2_vpshufd_rr(code, off + 16, s3.rip, false, 14u8, a_reg, 0x4eu8);
    let s4 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, SimdShuffleImmOp::Vpshufd, false, 14u8, a_reg, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_vpshufd_4e_pair(a);
    lemma_vpshufd_128_low(spec_ymm(s3, a_reg), 0x4eu8);
    let v4 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s3, a_reg), 0x4eu8), false);
    assert(spec_ymm(s3, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(v4 =~= spec_pad_zero_32(spec_pair_to_xmm(a.1, a.0)));
    assert(spec_xmm(s4, 14u8) == spec_pair_to_xmm(a.1, a.0)) by {
        lemma_read_write_xmm_same_128(s3.ymm, 14u8, spec_pair_to_xmm(a.1, a.0));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s4, r) == spec_xmm(s3, r) by {
        lemma_write_ymm_preserves_other_xmm(s3, s4, 14u8, v4, r);
    };
    // [4] vpxor xmm14, xmm14, a
    lemma_decode_vex2_bin_rr(code, off + 21, s4.rip, 0xefu8, SimdAluOp::Vpxor, false, 14u8, 14u8, a_reg);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpxor, false, 14u8, 14u8, a_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_vpxor_pair((a.1, a.0), a);
    let v5 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s4, 14u8), spec_ymm(s4, a_reg)), false);
    assert(v5 =~= spec_pad_zero_32(spec_pair_to_xmm(a.1 ^ a.0, a.0 ^ a.1)));
    assert(spec_xmm(s5, 14u8) == spec_pair_to_xmm(a.1 ^ a.0, a.0 ^ a.1)) by {
        lemma_read_write_xmm_same_128(s4.ymm, 14u8, spec_pair_to_xmm(a.1 ^ a.0, a.0 ^ a.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s5, r) == spec_xmm(s4, r) by {
        lemma_write_ymm_preserves_other_xmm(s4, s5, 14u8, v5, r);
    };
    // [5] vpshufd xmm15, b, 0x4e
    lemma_decode_vex3_vpshufd_rr(code, off + 25, s5.rip, 0x41u8, 0x79u8, false, 15u8, b_reg, 0x4eu8);
    let s6 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 5) as int], s5, 6usize, SimdShuffleImmOp::Vpshufd, false, 15u8, b_reg, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_vpshufd_4e_pair(b);
    lemma_vpshufd_128_low(spec_ymm(s5, b_reg), 0x4eu8);
    let v6 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s5, b_reg), 0x4eu8), false);
    assert(spec_ymm(s5, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v6 =~= spec_pad_zero_32(spec_pair_to_xmm(b.1, b.0)));
    assert(spec_xmm(s6, 15u8) == spec_pair_to_xmm(b.1, b.0)) by {
        lemma_read_write_xmm_same_128(s5.ymm, 15u8, spec_pair_to_xmm(b.1, b.0));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s6, r) == spec_xmm(s5, r) by {
        lemma_write_ymm_preserves_other_xmm(s5, s6, 15u8, v6, r);
    };
    // [6] vpxor xmm15, xmm15, b
    lemma_decode_vex3_bin_rr(code, off + 31, s6.rip, 0x41u8, 0x01u8, 0xefu8, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_vpxor_pair((b.1, b.0), b);
    let v7 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s6, 15u8), spec_ymm(s6, b_reg)), false);
    assert(v7 =~= spec_pad_zero_32(spec_pair_to_xmm(b.1 ^ b.0, b.0 ^ b.1)));
    assert(spec_xmm(s7, 15u8) == spec_pair_to_xmm(b.1 ^ b.0, b.0 ^ b.1)) by {
        lemma_read_write_xmm_same_128(s6.ymm, 15u8, spec_pair_to_xmm(b.1 ^ b.0, b.0 ^ b.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s7, r) == spec_xmm(s6, r) by {
        lemma_write_ymm_preserves_other_xmm(s6, s7, 15u8, v7, r);
    };
    // [7] vpclmulqdq xmm14, xmm14, xmm15, 0x00
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 36, s7.rip, 0x43u8, 0x09u8, 14u8, 14u8, 15u8, 0x00u8);
    let s8 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 7) as int], s7, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, 14u8, 15u8, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    lemma_vpclmulqdq_pair((a.1 ^ a.0, a.0 ^ a.1), (b.1 ^ b.0, b.0 ^ b.1), 0x00u8);
    let m0 = spec_clmul64(a.1 ^ a.0, b.1 ^ b.0);
    let v8 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s7, 14u8), spec_ymm(s7, 15u8), 0x00u8), false);
    assert(v8 =~= spec_pad_zero_32(spec_pair_to_xmm(m0.0, m0.1)));
    assert(spec_xmm(s8, 14u8) == spec_pair_to_xmm(m0.0, m0.1)) by {
        lemma_read_write_xmm_same_128(s7.ymm, 14u8, spec_pair_to_xmm(m0.0, m0.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s8, r) == spec_xmm(s7, r) by {
        lemma_write_ymm_preserves_other_xmm(s7, s8, 14u8, v8, r);
    };
    // [8] vpxor xmm5, xmm14, xmm5
    lemma_decode_vex2_bin_rr(code, off + 42, s8.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    let s9 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 8) as int], s8, 4usize, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_vpxor_pair(m0, (lo.0 ^ hi.0, lo.1 ^ hi.1));
    let v9 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s8, 14u8), spec_ymm(s8, 5u8)), false);
    assert(v9 =~= spec_pad_zero_32(spec_pair_to_xmm(m0.0 ^ (lo.0 ^ hi.0), m0.1 ^ (lo.1 ^ hi.1))));
    assert(spec_xmm(s9, 5u8) == spec_pair_to_xmm(m0.0 ^ (lo.0 ^ hi.0), m0.1 ^ (lo.1 ^ hi.1))) by {
        lemma_read_write_xmm_same_128(s8.ymm, 5u8, spec_pair_to_xmm(m0.0 ^ (lo.0 ^ hi.0), m0.1 ^ (lo.1 ^ hi.1)));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s9, r) == spec_xmm(s8, r) by {
        lemma_write_ymm_preserves_other_xmm(s8, s9, 5u8, v9, r);
    };
    assert((m0.0 ^ (lo.0 ^ hi.0)) == (lo.0 ^ hi.0 ^ m0.0)
        && (m0.1 ^ (lo.1 ^ hi.1)) == (lo.1 ^ hi.1 ^ m0.1)) by {
        let m00 = m0.0; let m01 = m0.1;
        let l0 = lo.0; let l1 = lo.1; let h0 = hi.0; let h1 = hi.1;
        assert((m00 ^ (l0 ^ h0)) == (l0 ^ h0 ^ m00) && (m01 ^ (l1 ^ h1)) == (l1 ^ h1 ^ m01)) by (bit_vector);
    };
    assert(spec_xmm(s9, 5u8) =~= spec_pair_to_xmm(mid.0, mid.1));
    s9
}

/// Execute `UWS_AEAD_GHASH_KMUL_ACC(a, b, xmm4, xmm5, xmm6)` (12 insts, 58 bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_kmul_acc_seq(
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
    acc_lo: (u64, u64),
    acc_mid: (u64, u64),
    acc_hi: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        (off == 0x2e3int && a_reg == 1u8 && b_reg == 10u8)
            || (off == 0x31dint && a_reg == 2u8 && b_reg == 9u8)
            || (off == 0x357int && a_reg == 3u8 && b_reg == 8u8),
        exts.len() >= idx + 12,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, a_reg) == spec_pair_to_xmm(a.0, a.1),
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
    let b2_a = (0x01u8 | ((a_reg ^ 0x0fu8) << 3u8)) as u8;
    assert(b2_a == (if a_reg == 1u8 { 0x71u8 } else if a_reg == 2u8 { 0x69u8 } else { 0x61u8 }));
    assert(code[off + 2] == b2_a && code[off + 8] == b2_a
        && code[off + 31] == spec_modrm_byte(3u8, 14u8, a_reg)
        && code[off + 36] == spec_modrm_byte(3u8, 14u8, a_reg)) by {
        if off == 0x2e3int {
            assert(code[0x2e5] == 0x71u8 && code[0x2eb] == 0x71u8 && code[0x302] == 0xf1u8 && code[0x307] == 0xf1u8);
        } else if off == 0x31dint {
            assert(code[0x31f] == 0x69u8 && code[0x325] == 0x69u8 && code[0x33c] == 0xf2u8 && code[0x341] == 0xf2u8);
        } else {
            assert(code[0x359] == 0x61u8 && code[0x35f] == 0x61u8 && code[0x376] == 0xf3u8 && code[0x37b] == 0xf3u8);
        }
    };
    lemma_decode_vex3_vpclmulqdq_rr(code, off, s0.rip, 0x43u8, b2_a, 14u8, a_reg, b_reg, 0x00u8);
    let s1 = lemma_step_simd_bin_imm_rr(code, code_base, exts[idx as int], s0, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, a_reg, b_reg, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vpclmulqdq_pair(a, b, 0x00u8);
    let v1 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s0, a_reg), spec_ymm(s0, b_reg), 0x00u8), false);
    assert(v1 =~= spec_pad_zero_32(spec_pair_to_xmm(lo.0, lo.1)));
    assert(spec_xmm(s1, 14u8) == spec_pair_to_xmm(lo.0, lo.1)) by {
        lemma_read_write_xmm_same_128(s0.ymm, 14u8, spec_pair_to_xmm(lo.0, lo.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_write_ymm_preserves_other_xmm(s0, s1, 14u8, v1, r);
    };
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 6, s1.rip, 0x43u8, b2_a, 15u8, a_reg, b_reg, 0x11u8);
    let s2 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 1) as int], s1, 6usize, SimdBinImmOp::Vpclmulqdq, false, 15u8, a_reg, b_reg, 0x11u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_vpclmulqdq_pair(a, b, 0x11u8);
    let v2 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s1, a_reg), spec_ymm(s1, b_reg), 0x11u8), false);
    assert(v2 =~= spec_pad_zero_32(spec_pair_to_xmm(hi.0, hi.1)));
    assert(spec_xmm(s2, 15u8) == spec_pair_to_xmm(hi.0, hi.1)) by {
        lemma_read_write_xmm_same_128(s1.ymm, 15u8, spec_pair_to_xmm(hi.0, hi.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s2, r) == spec_xmm(s1, r) by {
        lemma_write_ymm_preserves_other_xmm(s1, s2, 15u8, v2, r);
    };
    lemma_decode_vex2_bin_rr(code, off + 12, s2.rip, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpxor, false, 4u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_vpxor_xmm_pair(s2, s3, 4u8, 14u8, 4u8, lo, acc_lo);
    assert forall|r: u8| 0 <= r < 16u8 && r != 4u8 implies spec_xmm(s3, r) == spec_xmm(s2, r) by {
        lemma_read_write_ymm_diff(s2.ymm, 4u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s2, 14u8), spec_ymm(s2, 4u8)), false));
    };
    lemma_decode_vex2_bin_rr(code, off + 16, s3.rip, 0xefu8, SimdAluOp::Vpxor, false, 6u8, 15u8, 6u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, false, 6u8, 15u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_vpxor_xmm_pair(s3, s4, 6u8, 15u8, 6u8, hi, acc_hi);
    assert forall|r: u8| 0 <= r < 16u8 && r != 6u8 implies spec_xmm(s4, r) == spec_xmm(s3, r) by {
        lemma_read_write_ymm_diff(s3.ymm, 6u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s3, 15u8), spec_ymm(s3, 6u8)), false));
    };
    lemma_decode_vex2_bin_rr(code, off + 20, s4.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_vpxor_xmm_pair(s4, s5, 5u8, 14u8, 5u8, lo, acc_mid);
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s5, r) == spec_xmm(s4, r) by {
        lemma_read_write_ymm_diff(s4.ymm, 5u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s4, 14u8), spec_ymm(s4, 5u8)), false));
    };
    lemma_decode_vex2_bin_rr(code, off + 24, s5.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 15u8, 5u8);
    let s6 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], s5, 4usize, SimdAluOp::Vpxor, false, 5u8, 15u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_vpxor_xmm_pair(s5, s6, 5u8, 15u8, 5u8, hi, (lo.0 ^ acc_mid.0, lo.1 ^ acc_mid.1));
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s6, r) == spec_xmm(s5, r) by {
        lemma_read_write_ymm_diff(s5.ymm, 5u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s5, 15u8), spec_ymm(s5, 5u8)), false));
    };
    lemma_decode_vex2_vpshufd_rr(code, off + 28, s6.rip, false, 14u8, a_reg, 0x4eu8);
    let s7 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdShuffleImmOp::Vpshufd, false, 14u8, a_reg, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_vpshufd_4e_pair(a);
    lemma_vpshufd_128_low(spec_ymm(s6, a_reg), 0x4eu8);
    let v7 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s6, a_reg), 0x4eu8), false);
    assert(spec_ymm(s6, a_reg).subrange(0, 16) =~= spec_pair_to_xmm(a.0, a.1));
    assert(v7 =~= spec_pad_zero_32(spec_pair_to_xmm(a.1, a.0)));
    assert(spec_xmm(s7, 14u8) == spec_pair_to_xmm(a.1, a.0)) by {
        lemma_read_write_xmm_same_128(s6.ymm, 14u8, spec_pair_to_xmm(a.1, a.0));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s7, r) == spec_xmm(s6, r) by {
        lemma_write_ymm_preserves_other_xmm(s6, s7, 14u8, v7, r);
    };
    lemma_decode_vex2_bin_rr(code, off + 33, s7.rip, 0xefu8, SimdAluOp::Vpxor, false, 14u8, 14u8, a_reg);
    let s8 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], s7, 4usize, SimdAluOp::Vpxor, false, 14u8, 14u8, a_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    lemma_vpxor_xmm_pair(s7, s8, 14u8, 14u8, a_reg, (a.1, a.0), a);
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s8, r) == spec_xmm(s7, r) by {
        lemma_read_write_ymm_diff(s7.ymm, 14u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s7, 14u8), spec_ymm(s7, a_reg)), false));
    };
    // [8] vpshufd xmm15, b, 0x4e (6 B VEX3)
    lemma_decode_vex3_vpshufd_rr(code, off + 37, s8.rip, 0x41u8, 0x79u8, false, 15u8, b_reg, 0x4eu8);
    let s9 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 8) as int], s8, 6usize, SimdShuffleImmOp::Vpshufd, false, 15u8, b_reg, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_vpshufd_4e_pair(b);
    lemma_vpshufd_128_low(spec_ymm(s8, b_reg), 0x4eu8);
    let v9 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s8, b_reg), 0x4eu8), false);
    assert(spec_ymm(s8, b_reg).subrange(0, 16) =~= spec_pair_to_xmm(b.0, b.1));
    assert(v9 =~= spec_pad_zero_32(spec_pair_to_xmm(b.1, b.0)));
    assert(spec_xmm(s9, 15u8) == spec_pair_to_xmm(b.1, b.0)) by {
        lemma_read_write_xmm_same_128(s8.ymm, 15u8, spec_pair_to_xmm(b.1, b.0));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s9, r) == spec_xmm(s8, r) by {
        lemma_write_ymm_preserves_other_xmm(s8, s9, 15u8, v9, r);
    };
    lemma_decode_vex3_bin_rr(code, off + 43, s9.rip, 0x41u8, 0x01u8, 0xefu8, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    let s10 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 9) as int], s9, 5usize, SimdAluOp::Vpxor, false, 15u8, 15u8, b_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_vpxor_xmm_pair(s9, s10, 15u8, 15u8, b_reg, (b.1, b.0), b);
    assert forall|r: u8| 0 <= r < 16u8 && r != 15u8 implies spec_xmm(s10, r) == spec_xmm(s9, r) by {
        lemma_read_write_ymm_diff(s9.ymm, 15u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s9, 15u8), spec_ymm(s9, b_reg)), false));
    };
    lemma_decode_vex3_vpclmulqdq_rr(code, off + 48, s10.rip, 0x43u8, 0x09u8, 14u8, 14u8, 15u8, 0x00u8);
    let s11 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 10) as int], s10, 6usize, SimdBinImmOp::Vpclmulqdq, false, 14u8, 14u8, 15u8, 0x00u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    lemma_vpclmulqdq_pair((a.1 ^ a.0, a.0 ^ a.1), (b.1 ^ b.0, b.0 ^ b.1), 0x00u8);
    let m0 = spec_clmul64(a.1 ^ a.0, b.1 ^ b.0);
    let v11 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vpclmulqdq, spec_ymm(s10, 14u8), spec_ymm(s10, 15u8), 0x00u8), false);
    assert(v11 =~= spec_pad_zero_32(spec_pair_to_xmm(m0.0, m0.1)));
    assert(spec_xmm(s11, 14u8) == spec_pair_to_xmm(m0.0, m0.1)) by {
        lemma_read_write_xmm_same_128(s10.ymm, 14u8, spec_pair_to_xmm(m0.0, m0.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 14u8 implies spec_xmm(s11, r) == spec_xmm(s10, r) by {
        lemma_write_ymm_preserves_other_xmm(s10, s11, 14u8, v11, r);
    };
    lemma_decode_vex2_bin_rr(code, off + 54, s11.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    let s12 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 11) as int], s11, 4usize, SimdAluOp::Vpxor, false, 5u8, 14u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);
    let s6_m = (hi.0 ^ (lo.0 ^ acc_mid.0), hi.1 ^ (lo.1 ^ acc_mid.1));
    lemma_vpxor_xmm_pair(s11, s12, 5u8, 14u8, 5u8, m0, s6_m);
    assert forall|r: u8| 0 <= r < 16u8 && r != 5u8 implies spec_xmm(s12, r) == spec_xmm(s11, r) by {
        lemma_read_write_ymm_diff(s11.ymm, 5u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s11, 14u8), spec_ymm(s11, 5u8)), false));
    };
    let l0 = lo.0; let l1 = lo.1; let h0 = hi.0; let h1 = hi.1;
    let a0 = acc_lo.0; let a1 = acc_lo.1; let ah0 = acc_hi.0; let ah1 = acc_hi.1;
    let am0 = acc_mid.0; let am1 = acc_mid.1; let m00 = m0.0; let m01 = m0.1;
    assert((l0 ^ a0) == (a0 ^ l0) && (l1 ^ a1) == (a1 ^ l1)
        && (h0 ^ ah0) == (ah0 ^ h0) && (h1 ^ ah1) == (ah1 ^ h1)
        && (m00 ^ (h0 ^ (l0 ^ am0))) == (am0 ^ (l0 ^ h0 ^ m00))
        && (m01 ^ (h1 ^ (l1 ^ am1))) == (am1 ^ (l1 ^ h1 ^ m01))) by (bit_vector);
    assert(spec_xmm(s12, 4u8) == spec_pair_to_xmm(acc_lo.0 ^ lo.0, acc_lo.1 ^ lo.1));
    assert(spec_xmm(s12, 5u8) == spec_pair_to_xmm(acc_mid.0 ^ mid.0, acc_mid.1 ^ mid.1));
    assert(spec_xmm(s12, 6u8) == spec_pair_to_xmm(acc_hi.0 ^ hi.0, acc_hi.1 ^ hi.1));
    s12
}

/// Load 4 blocks from `[r8..r8+64)` into `xmm0..xmm3` and bswap128 each (`0x286..0x2b1`, 8 insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_loop4_load_bswap(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    data_ptr: u64,
    done: nat,
    orig_len: nat,
    data: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        done + 64 <= orig_len,
        orig_len <= u64::MAX as nat,
        exts.len() >= idx + 8,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x286u64),
        spec_reg64(s0, REG_R8) == data_ptr.wrapping_add(done as u64),
        data_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, data_ptr, orig_len),
        data == spec_mem_bytes(s0.mem, data_ptr, orig_len),
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
    ensures
        ({
            let x0_b = Seq::new(16, |i: int| data[done as int + i]);
            let x1_b = Seq::new(16, |i: int| data[done as int + 16 + i]);
            let x2_b = Seq::new(16, |i: int| data[done as int + 32 + i]);
            let x3_b = Seq::new(16, |i: int| data[done as int + 48 + i]);
            let x0 = (spec_read_u64_be(x0_b, 8), spec_read_u64_be(x0_b, 0));
            let x1 = (spec_read_u64_be(x1_b, 8), spec_read_u64_be(x1_b, 0));
            let x2 = (spec_read_u64_be(x2_b, 8), spec_read_u64_be(x2_b, 0));
            let x3 = (spec_read_u64_be(x3_b, 8), spec_read_u64_be(x3_b, 0));
            spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.mem == s0.mem
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0x2b1u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 0u8) == spec_pair_to_xmm(x0.0, x0.1)
                && spec_xmm(s, 1u8) == spec_pair_to_xmm(x1.0, x1.1)
                && spec_xmm(s, 2u8) == spec_pair_to_xmm(x2.0, x2.1)
                && spec_xmm(s, 3u8) == spec_pair_to_xmm(x3.0, x3.1)
                && (forall|r: u8| 4 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    lemma_ghash_vex_bits();
    let p = data_ptr.wrapping_add(done as u64);
    assert(code[0x286] == 0xc4u8 && code[0x287] == 0xc1u8 && code[0x288] == 0x7au8 && code[0x289] == 0x6fu8 && code[0x28a] == 0x00u8);
    assert(code[0x28b] == 0xc4u8 && code[0x28c] == 0xc1u8 && code[0x28d] == 0x7au8 && code[0x28e] == 0x6fu8 && code[0x28f] == 0x48u8 && code[0x290] == 0x10u8);
    assert(code[0x291] == 0xc4u8 && code[0x292] == 0xc1u8 && code[0x293] == 0x7au8 && code[0x294] == 0x6fu8 && code[0x295] == 0x50u8 && code[0x296] == 0x20u8);
    assert(code[0x297] == 0xc4u8 && code[0x298] == 0xc1u8 && code[0x299] == 0x7au8 && code[0x29a] == 0x6fu8 && code[0x29b] == 0x58u8 && code[0x29c] == 0x30u8);
    assert(0x10u8 as i8 as i64 == 16i64 && 0x20u8 as i8 as i64 == 32i64 && 0x30u8 as i8 as i64 == 48i64) by (bit_vector);
    lemma_ghash_sext_u8_small_eq(0x10u8);
    lemma_ghash_sext_u8_small_eq(0x20u8);
    lemma_ghash_sext_u8_small_eq(0x30u8);
    lemma_mem_range_readable_subrange(s0, data_ptr, orig_len, p, 16);
    lemma_decode_vex3_vmovdqu_base(code, 0x286int, s0.rip, false, 0xc1u8, 0x7au8, false, 0u8, REG_R8, 0u8, 0u32);
    let l0 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, false, 0u8, REG_R8, 0i64, p);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, l0, 0);
    lemma_mem_range_readable_subrange(l0, data_ptr, orig_len, (p + 16) as u64, 16);
    lemma_decode_vex3_vmovdqu_base(code, 0x28bint, l0.rip, false, 0xc1u8, 0x7au8, false, 1u8, REG_R8, 1u8, 16u32);
    let l1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], l0, 6usize, false, 1u8, REG_R8, 16i64, (p + 16) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l0, l1, 1);
    lemma_mem_range_readable_subrange(l1, data_ptr, orig_len, (p + 32) as u64, 16);
    lemma_decode_vex3_vmovdqu_base(code, 0x291int, l1.rip, false, 0xc1u8, 0x7au8, false, 2u8, REG_R8, 1u8, 32u32);
    let l2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 2) as int], l1, 6usize, false, 2u8, REG_R8, 32i64, (p + 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l1, l2, 2);
    lemma_mem_range_readable_subrange(l2, data_ptr, orig_len, (p + 48) as u64, 16);
    lemma_decode_vex3_vmovdqu_base(code, 0x297int, l2.rip, false, 0xc1u8, 0x7au8, false, 3u8, REG_R8, 1u8, 48u32);
    let l3 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 3) as int], l2, 6usize, false, 3u8, REG_R8, 48i64, (p + 48) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l2, l3, 3);
    lemma_decode_vex3_bin_rr(code, 0x29dint, l3.rip, 0xc2u8, 0x79u8, 0x00u8, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    let b0 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], l3, 5usize, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l3, b0, 4);
    lemma_decode_vex3_bin_rr(code, 0x2a2int, b0.rip, 0xc2u8, 0x71u8, 0x00u8, SimdAluOp::Vpshufb, false, 1u8, 1u8, 12u8);
    let b1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], b0, 5usize, SimdAluOp::Vpshufb, false, 1u8, 1u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, b0, b1, 5);
    lemma_decode_vex3_bin_rr(code, 0x2a7int, b1.rip, 0xc2u8, 0x69u8, 0x00u8, SimdAluOp::Vpshufb, false, 2u8, 2u8, 12u8);
    let b2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], b1, 5usize, SimdAluOp::Vpshufb, false, 2u8, 2u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, b1, b2, 6);
    lemma_decode_vex3_bin_rr(code, 0x2acint, b2.rip, 0xc2u8, 0x61u8, 0x00u8, SimdAluOp::Vpshufb, false, 3u8, 3u8, 12u8);
    let b3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], b2, 5usize, SimdAluOp::Vpshufb, false, 3u8, 3u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, b2, b3, 7);
    let x0_b = spec_mem_bytes(s0.mem, p, 16);
    let x1_b = spec_mem_bytes(s0.mem, (p + 16) as u64, 16);
    let x2_b = spec_mem_bytes(s0.mem, (p + 32) as u64, 16);
    let x3_b = spec_mem_bytes(s0.mem, (p + 48) as u64, 16);
    assert(x0_b =~= Seq::new(16, |i: int| data[done as int + i]));
    assert(x1_b =~= Seq::new(16, |i: int| data[done as int + 16 + i]));
    assert(x2_b =~= Seq::new(16, |i: int| data[done as int + 32 + i]));
    assert(x3_b =~= Seq::new(16, |i: int| data[done as int + 48 + i]));
    let x0 = (spec_read_u64_be(x0_b, 8), spec_read_u64_be(x0_b, 0));
    let x1 = (spec_read_u64_be(x1_b, 8), spec_read_u64_be(x1_b, 0));
    let x2 = (spec_read_u64_be(x2_b, 8), spec_read_u64_be(x2_b, 0));
    let x3 = (spec_read_u64_be(x3_b, 8), spec_read_u64_be(x3_b, 0));
    lemma_read_write_xmm_same_128(s0.ymm, 0u8, x0_b);
    lemma_read_write_xmm_same_128(l0.ymm, 1u8, x1_b);
    lemma_read_write_xmm_same_128(l1.ymm, 2u8, x2_b);
    lemma_read_write_xmm_same_128(l2.ymm, 3u8, x3_b);
    assert forall|r: u8| 0 <= r < 16u8 && r > 3u8 implies spec_xmm(l3, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, 0u8, r, spec_pad_zero_32(x0_b));
        lemma_read_write_ymm_diff(l0.ymm, 1u8, r, spec_pad_zero_32(x1_b));
        lemma_read_write_ymm_diff(l1.ymm, 2u8, r, spec_pad_zero_32(x2_b));
        lemma_read_write_ymm_diff(l2.ymm, 3u8, r, spec_pad_zero_32(x3_b));
    };
    assert(spec_xmm(l3, 0u8) == x0_b && spec_xmm(l3, 1u8) == x1_b && spec_xmm(l3, 2u8) == x2_b && spec_xmm(l3, 3u8) == x3_b) by {
        lemma_read_write_ymm_diff(l0.ymm, 1u8, 0u8, spec_pad_zero_32(x1_b));
        lemma_read_write_ymm_diff(l1.ymm, 2u8, 0u8, spec_pad_zero_32(x2_b));
        lemma_read_write_ymm_diff(l2.ymm, 3u8, 0u8, spec_pad_zero_32(x3_b));
        lemma_read_write_ymm_diff(l1.ymm, 2u8, 1u8, spec_pad_zero_32(x2_b));
        lemma_read_write_ymm_diff(l2.ymm, 3u8, 1u8, spec_pad_zero_32(x3_b));
        lemma_read_write_ymm_diff(l2.ymm, 3u8, 2u8, spec_pad_zero_32(x3_b));
    };
    lemma_bswap128_eq_be_pair(x0_b);
    lemma_bswap128_eq_be_pair(x1_b);
    lemma_bswap128_eq_be_pair(x2_b);
    lemma_bswap128_eq_be_pair(x3_b);
    assert(spec_ymm(l3, 0u8).subrange(0, 16) =~= x0_b && spec_ymm(l3, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(l3, 0u8), spec_ymm(l3, 12u8));
    lemma_read_write_xmm_same_128(l3.ymm, 0u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(l3, 0u8), spec_ymm(l3, 12u8))[i]));
    assert(spec_xmm(b0, 0u8) == spec_pair_to_xmm(x0.0, x0.1));
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(b0, r) == spec_xmm(l3, r) by {
        lemma_read_write_ymm_diff(l3.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(l3, 0u8), spec_ymm(l3, 12u8)), false));
    };
    assert(spec_ymm(b0, 1u8).subrange(0, 16) =~= x1_b && spec_ymm(b0, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(b0, 1u8), spec_ymm(b0, 12u8));
    lemma_read_write_xmm_same_128(b0.ymm, 1u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(b0, 1u8), spec_ymm(b0, 12u8))[i]));
    assert(spec_xmm(b1, 1u8) == spec_pair_to_xmm(x1.0, x1.1));
    assert forall|r: u8| 0 <= r < 16u8 && r != 1u8 implies spec_xmm(b1, r) == spec_xmm(b0, r) by {
        lemma_read_write_ymm_diff(b0.ymm, 1u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(b0, 1u8), spec_ymm(b0, 12u8)), false));
    };
    assert(spec_ymm(b1, 2u8).subrange(0, 16) =~= x2_b && spec_ymm(b1, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(b1, 2u8), spec_ymm(b1, 12u8));
    lemma_read_write_xmm_same_128(b1.ymm, 2u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(b1, 2u8), spec_ymm(b1, 12u8))[i]));
    assert(spec_xmm(b2, 2u8) == spec_pair_to_xmm(x2.0, x2.1));
    assert forall|r: u8| 0 <= r < 16u8 && r != 2u8 implies spec_xmm(b2, r) == spec_xmm(b1, r) by {
        lemma_read_write_ymm_diff(b1.ymm, 2u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(b1, 2u8), spec_ymm(b1, 12u8)), false));
    };
    assert(spec_ymm(b2, 3u8).subrange(0, 16) =~= x3_b && spec_ymm(b2, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(b2, 3u8), spec_ymm(b2, 12u8));
    lemma_read_write_xmm_same_128(b2.ymm, 3u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(b2, 3u8), spec_ymm(b2, 12u8))[i]));
    assert(spec_xmm(b3, 3u8) == spec_pair_to_xmm(x3.0, x3.1));
    assert forall|r: u8| 0 <= r < 16u8 && r != 3u8 implies spec_xmm(b3, r) == spec_xmm(b2, r) by {
        lemma_read_write_ymm_diff(b2.ymm, 3u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(b2, 3u8), spec_ymm(b2, 12u8)), false));
    };
    b3
}

/// Execute `vpxor xmm0,xmm0,xmm7` + 4-way Karatsuba + reduce (`0x2b1..0x3c5`, 57 insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_loop4_kmul_reduce(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    h: (u64, u64),
    h1p: (u64, u64),
    h2p: (u64, u64),
    h3p: (u64, u64),
    h4p: (u64, u64),
    y: (u64, u64),
    x0: (u64, u64),
    x1: (u64, u64),
    x2: (u64, u64),
    x3: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 57,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x2b1u64),
        spec_xmm(s0, 0u8) == spec_pair_to_xmm(x0.0, x0.1),
        spec_xmm(s0, 1u8) == spec_pair_to_xmm(x1.0, x1.1),
        spec_xmm(s0, 2u8) == spec_pair_to_xmm(x2.0, x2.1),
        spec_xmm(s0, 3u8) == spec_pair_to_xmm(x3.0, x3.1),
        spec_xmm(s0, 7u8) == spec_pair_to_xmm(y.0, y.1),
        spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1),
        spec_xmm(s0, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1),
        spec_xmm(s0, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1),
        spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1),
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
        spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
        h1p == spec_ghash_prep(h),
        h2p == spec_ghash_prep(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2)),
        h3p == spec_ghash_prep(spec_ghash_reduce_parts(
            spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
            spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
            spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
        )),
        h4p == spec_ghash_prep(spec_ghash_reduce_parts(
            spec_kmul_parts(spec_ghash_reduce_parts(
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
            ), h1p).0,
            spec_kmul_parts(spec_ghash_reduce_parts(
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
            ), h1p).1,
            spec_kmul_parts(spec_ghash_reduce_parts(
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
            ), h1p).2,
        )),
    ensures
        ({
            let (s1h, s1l) = spec_ghash_mul(y.1 ^ x0.1, y.0 ^ x0.0, h.1, h.0);
            let (s2h, s2l) = spec_ghash_mul(s1h ^ x1.1, s1l ^ x1.0, h.1, h.0);
            let (s3h, s3l) = spec_ghash_mul(s2h ^ x2.1, s2l ^ x2.0, h.1, h.0);
            let (s4h, s4l) = spec_ghash_mul(s3h ^ x3.1, s3l ^ x3.0, h.1, h.0);
            spec_exec_n_from(code, code_base, exts, idx, s0, 57) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.mem == s0.mem
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0x3c5u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 7u8) == spec_pair_to_xmm(s4l, s4h)
                && spec_xmm(s, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(s, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(s, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(s, 12u8) == spec_bswap128_mask()
                && spec_xmm(s, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
{
    lemma_ghash_vex_bits();
    lemma_decode_vex2_bin_rr(code, 0x2b1int, s0.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 7u8);
    let x_s = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s0, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, x_s, 0);
    let a0 = (x0.0 ^ y.0, x0.1 ^ y.1);
    lemma_vpxor_xmm_pair(s0, x_s, 0u8, 0u8, 7u8, x0, y);
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(x_s, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, 0u8), spec_ymm(s0, 7u8)), false));
    };
    let k0 = lemma_ghash_kmul_set_seq(code, code_base, exts, idx + 1, x_s, 0x2b5int, 0u8, 11u8, a0, h4p);
    lemma_exec_seq(code, code_base, exts, idx, s0, x_s, k0, 1, 9);
    let (l0p, m0p, h0p) = spec_kmul_parts(a0, h4p);
    let k1 = lemma_ghash_kmul_acc_seq(code, code_base, exts, idx + 10, k0, 0x2e3int, 1u8, 10u8, x1, h3p, l0p, m0p, h0p);
    lemma_exec_seq(code, code_base, exts, idx, s0, k0, k1, 10, 12);
    let (l1p, m1p, h1p_k) = spec_kmul_parts(x1, h3p);
    let k2 = lemma_ghash_kmul_acc_seq(code, code_base, exts, idx + 22, k1, 0x31dint, 2u8, 9u8, x2, h2p, (l0p.0 ^ l1p.0, l0p.1 ^ l1p.1), (m0p.0 ^ m1p.0, m0p.1 ^ m1p.1), (h0p.0 ^ h1p_k.0, h0p.1 ^ h1p_k.1));
    lemma_exec_seq(code, code_base, exts, idx, s0, k1, k2, 22, 12);
    let (l2p, m2p, h2p_k) = spec_kmul_parts(x2, h2p);
    let k3 = lemma_ghash_kmul_acc_seq(
        code, code_base, exts, idx + 34, k2, 0x357int, 3u8, 8u8, x3, h1p,
        (l0p.0 ^ l1p.0 ^ l2p.0, l0p.1 ^ l1p.1 ^ l2p.1),
        (m0p.0 ^ m1p.0 ^ m2p.0, m0p.1 ^ m1p.1 ^ m2p.1),
        (h0p.0 ^ h1p_k.0 ^ h2p_k.0, h0p.1 ^ h1p_k.1 ^ h2p_k.1),
    );
    lemma_exec_seq(code, code_base, exts, idx, s0, k2, k3, 34, 12);
    let (l3p, m3p, h3p_k) = spec_kmul_parts(x3, h1p);
    let agg_lo = (l0p.0 ^ l1p.0 ^ l2p.0 ^ l3p.0, l0p.1 ^ l1p.1 ^ l2p.1 ^ l3p.1);
    let agg_mid = (m0p.0 ^ m1p.0 ^ m2p.0 ^ m3p.0, m0p.1 ^ m1p.1 ^ m2p.1 ^ m3p.1);
    let agg_hi = (h0p.0 ^ h1p_k.0 ^ h2p_k.0 ^ h3p_k.0, h0p.1 ^ h1p_k.1 ^ h2p_k.1 ^ h3p_k.1);
    let r_s = lemma_ghash_reduce_seq(code, code_base, exts, idx + 46, k3, 0x391int, 7u8, agg_lo, agg_mid, agg_hi);
    lemma_exec_seq(code, code_base, exts, idx, s0, k3, r_s, 46, 11);
    lemma_ghash_4block_eq_4mul(y, h, x0, x1, x2, x3);
    r_s
}

/// Complete 4-block GHASH loop (`0x27c..0x3d2`) by induction on `len_left / 64`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_loop4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    data_ptr: u64,
    done: nat,
    orig_len: nat,
    frame: u64,
    h: (u64, u64),
    h1p: (u64, u64),
    h2p: (u64, u64),
    h3p: (u64, u64),
    h4p: (u64, u64),
    y: (u64, u64),
    data: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        done <= orig_len,
        orig_len <= u64::MAX as nat,
        exts.len() >= idx + ((orig_len - done) / 64) * 70 + 2,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x27cu64),
        spec_reg64(s0, REG_R8) == data_ptr.wrapping_add(done as u64),
        spec_reg64(s0, REG_R9) == (orig_len - done) as u64,
        spec_reg64(s0, REG_RSP) == frame,
        data_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, data_ptr, orig_len),
        data == spec_mem_bytes(s0.mem, data_ptr, orig_len),
        spec_xmm(s0, 7u8) == spec_pair_to_xmm(y.0, y.1),
        spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1),
        spec_xmm(s0, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1),
        spec_xmm(s0, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1),
        spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1),
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
        spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
        h1p == spec_ghash_prep(h),
        h2p == spec_ghash_prep(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2)),
        h3p == spec_ghash_prep(spec_ghash_reduce_parts(
            spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
            spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
            spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
        )),
        h4p == spec_ghash_prep(spec_ghash_reduce_parts(
            spec_kmul_parts(spec_ghash_reduce_parts(
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
            ), h1p).0,
            spec_kmul_parts(spec_ghash_reduce_parts(
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
            ), h1p).1,
            spec_kmul_parts(spec_ghash_reduce_parts(
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).0,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).1,
                spec_kmul_parts(spec_ghash_reduce_parts(spec_kmul_parts(h, h1p).0, spec_kmul_parts(h, h1p).1, spec_kmul_parts(h, h1p).2), h1p).2,
            ), h1p).2,
        )),
    ensures
        ({
            let q4 = (orig_len - done) / 64;
            let r4 = (orig_len - done) % 64;
            let end_done = done + q4 * 64;
            let (yh_end, yl_end) = spec_ghash_update_from(y.1, y.0, h.1, h.0, data, done);
            spec_exec_n_from(code, code_base, exts, idx, s0, (q4 * 70 + 2) as nat) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.mem == s0.mem
                && s.rip == code_base.wrapping_add(0x3d2u64)
                && spec_perms_eq(s0, s)
                && spec_reg64(s, REG_R8) == data_ptr.wrapping_add(end_done as u64)
                && spec_reg64(s, REG_R9) == r4 as u64
                && spec_reg64(s, REG_RSP) == frame
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_R8 && r != REG_R9 ==> spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_xmm(s, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s, 12u8) == spec_bswap128_mask()
                && spec_xmm(s, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
                && ({
                    let (syh, syl) = spec_ghash_update_from(
                        spec_get_u64_le(spec_pad_zero_32(spec_xmm(s, 7u8)), 8),
                        spec_get_u64_le(spec_pad_zero_32(spec_xmm(s, 7u8)), 0),
                        h.1,
                        h.0,
                        data,
                        end_done as nat,
                    );
                    (syh, syl) == (yh_end, yl_end)
                })
        }),
    decreases orig_len - done,
{
    lemma_ghash_vex_bits();
    let left = orig_len - done;
    let s1 = lemma_decode_step_cmp_r64_imm(code, code_base, 0x27cint, exts[idx as int], s0, REG_R9, 0x40u32, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert((0x80u8 | 2u8) == 0x82u8) by (bit_vector);
    assert(code[0x280] == 0x0fu8 && code[0x281] == 0x82u8 && code[0x282] == 0x4cu8 && code[0x283] == 0x01u8 && code[0x284] == 0u8 && code[0x285] == 0u8);
    assert((0x14cu32 & 0xffu32) as u8 == 0x4cu8 && ((0x14cu32 >> 8u32) & 0xffu32) as u8 == 0x01u8
        && ((0x14cu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x14cu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x14cu32);
    assert(0x14cu32 as i32 as i64 as u64 == 0x14cu64) by (bit_vector);
    assert(code_base.wrapping_add(0x280u64).wrapping_add(6u64).wrapping_add(0x14cu64) == code_base.wrapping_add(0x3d2u64)) by (bit_vector);
    assert((2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_eval_cond(s1.flags, 2u8) == (left < 64));
    if left < 64 {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x280int, exts[(idx + 1) as int], s1, 2u8, true, 0x14cu32, 0x3d2int, true);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        lemma_get_u64_le_pair(y.0, y.1);
        s2
    } else {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x280int, exts[(idx + 1) as int], s1, 2u8, true, 0x14cu32, 0x3d2int, false);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        let p = data_ptr.wrapping_add(done as u64);
        let b3 = lemma_ghash_loop4_load_bswap(code, code_base, exts, idx + 2, s2, data_ptr, done, orig_len, data);
        lemma_exec_seq(code, code_base, exts, idx, s0, s2, b3, 2, 8);
        let x0_b = Seq::new(16, |i: int| data[done as int + i]);
        let x1_b = Seq::new(16, |i: int| data[done as int + 16 + i]);
        let x2_b = Seq::new(16, |i: int| data[done as int + 32 + i]);
        let x3_b = Seq::new(16, |i: int| data[done as int + 48 + i]);
        let x0 = (spec_read_u64_be(x0_b, 8), spec_read_u64_be(x0_b, 0));
        let x1 = (spec_read_u64_be(x1_b, 8), spec_read_u64_be(x1_b, 0));
        let x2 = (spec_read_u64_be(x2_b, 8), spec_read_u64_be(x2_b, 0));
        let x3 = (spec_read_u64_be(x3_b, 8), spec_read_u64_be(x3_b, 0));
        // vpxor xmm0, xmm0, xmm7
        let r_s = lemma_ghash_loop4_kmul_reduce(code, code_base, exts, idx + 10, b3, h, h1p, h2p, h3p, h4p, y, x0, x1, x2, x3);
        lemma_exec_seq(code, code_base, exts, idx, s0, b3, r_s, 10, 57);
        let (s1h, s1l) = spec_ghash_mul(y.1 ^ x0.1, y.0 ^ x0.0, h.1, h.0);
        let (s2h, s2l) = spec_ghash_mul(s1h ^ x1.1, s1l ^ x1.0, h.1, h.0);
        let (s3h, s3l) = spec_ghash_mul(s2h ^ x2.1, s2l ^ x2.0, h.1, h.0);
        let (s4h, s4l) = spec_ghash_mul(s3h ^ x3.1, s3l ^ x3.0, h.1, h.0);
        let y_next = (s4l, s4h);
        assert(x0_b =~= Seq::new(16, |i: int| data[done as int + i]));
        assert(x1_b =~= Seq::new(16, |i: int| data[done as int + 16 + i]));
        assert(x2_b =~= Seq::new(16, |i: int| data[done as int + 32 + i]));
        assert(x3_b =~= Seq::new(16, |i: int| data[done as int + 48 + i]));
        assert(spec_ghash_update_from(y.1, y.0, h.1, h.0, data, done)
            == spec_ghash_update_from(y_next.1, y_next.0, h.1, h.0, data, done + 64)) by {
            let (x00, x01) = x0; let (y0, y1) = y;
            assert((x00 ^ y0) == (y0 ^ x00) && (x01 ^ y1) == (y1 ^ x01)) by (bit_vector);
            let (x10, x11) = x1;
            assert((x10 ^ s1l) == (s1l ^ x10) && (x11 ^ s1h) == (s1h ^ x11)) by (bit_vector);
            let (x20, x21) = x2;
            assert((x20 ^ s2l) == (s2l ^ x20) && (x21 ^ s2h) == (s2h ^ x21)) by (bit_vector);
            let (x30, x31) = x3;
            assert((x30 ^ s3l) == (s3l ^ x30) && (x31 ^ s3h) == (s3h ^ x31)) by (bit_vector);
            reveal_with_fuel(spec_ghash_update_from, 5);
        };
        // add r8, 0x40; sub r9, 0x40; jmp 0x27c
        let p_next = data_ptr.wrapping_add((done + 64) as u64);
        let a1 = {
            lemma_decode_addsub_r64_imm8(code, 0x3c5int, r_s.rip, 0u8, AluOp::Add, REG_R8, 0x40u8);
            let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 67) as int], r_s, 4usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Imm(64u64), 64u64, None);
            assert(spec_reg64(r_s, REG_R8) == p && spec_reg64(r_s, REG_R9) == left as u64 && spec_reg64(r_s, REG_RSP) == frame);
            let du = done as u64;
            let du64 = (done + 64) as u64;
            assert(du64 == du.wrapping_add(64u64));
            assert(p.wrapping_add(64u64) == p_next) by (bit_vector)
                requires p == data_ptr.wrapping_add(du), p_next == data_ptr.wrapping_add(du64), du64 == du.wrapping_add(64u64);
            lemma_read_write_reg64_same(r_s.regs, REG_R8, p_next);
            assert forall|r: u8| 0 <= r < 16u8 && r != REG_R8 implies spec_reg64(st, r) == spec_reg64(r_s, r) by {
                lemma_read_write_reg64_diff(r_s.regs, REG_R8, r, Width::W64, true, p_next);
            };
            st
        };
        lemma_exec_snoc(code, code_base, exts, idx, s0, r_s, a1, 67);
        assert(spec_reg64(a1, REG_R8) == p_next && spec_reg64(a1, REG_R9) == left as u64 && spec_reg64(a1, REG_RSP) == frame);
        let a2 = {
            lemma_decode_addsub_r64_imm8(code, 0x3c9int, a1.rip, 5u8, AluOp::Sub, REG_R9, 0x40u8);
            let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 68) as int], a1, 4usize, AluOp::Sub, Width::W64, true, REG_R9, Operand::Imm(64u64), 64u64, None);
            assert((left as u64).wrapping_sub(64u64) == (left - 64) as u64);
            lemma_read_write_reg64_same(a1.regs, REG_R9, (left - 64) as u64);
            assert forall|r: u8| 0 <= r < 16u8 && r != REG_R9 implies spec_reg64(st, r) == spec_reg64(a1, r) by {
                lemma_read_write_reg64_diff(a1.regs, REG_R9, r, Width::W64, true, (left - 64) as u64);
            };
            st
        };
        lemma_exec_snoc(code, code_base, exts, idx, s0, a1, a2, 68);
        assert(code[0x3cd] == 0xe9u8 && code[0x3ce] == 0xaau8 && code[0x3cf] == 0xfeu8 && code[0x3d0] == 0xffu8 && code[0x3d1] == 0xffu8);
        assert((0xffff_feaau32 & 0xffu32) as u8 == 0xaau8 && ((0xffff_feaau32 >> 8u32) & 0xffu32) as u8 == 0xfeu8
            && ((0xffff_feaau32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xffff_feaau32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
        crate::simd_exec_aead::lemma_sext_u32_neg_eq(0xffff_feaau32, -0x156i64);
        assert(0xffff_feaau32 as i32 as i64 == -0x156i64) by (bit_vector);
        assert((-0x156i64) as u64 == 0xffff_ffff_ffff_feaau64) by (bit_vector);
        assert(code_base.wrapping_add(0x3cdu64).wrapping_add(5u64).wrapping_add(0xffff_ffff_ffff_feaau64) == code_base.wrapping_add(0x27cu64)) by (bit_vector);
        let a3 = lemma_decode_step_jmp(code, code_base, 0x3cdint, exts[(idx + 69) as int], a2, true, 0xffff_feaau32, 0x27cint);
        lemma_exec_snoc(code, code_base, exts, idx, s0, a2, a3, 69);
        assert(spec_reg64(a3, REG_R8) == p_next && spec_reg64(a3, REG_R9) == (left - 64) as u64 && spec_reg64(a3, REG_RSP) == frame);
        assert(spec_xmm(a3, 7u8) == spec_pair_to_xmm(y_next.0, y_next.1) && spec_xmm(a3, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
            && spec_xmm(a3, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1) && spec_xmm(a3, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
            && spec_xmm(a3, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1) && spec_xmm(a3, 12u8) == spec_bswap128_mask()
            && spec_xmm(a3, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
        assert(s1.regs == s0.regs && s2.regs == s1.regs && b3.regs == s2.regs && r_s.regs == b3.regs);
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R8 && r != REG_R9 implies spec_reg64(a3, r) == spec_reg64(s0, r) by {
            assert(spec_reg64(a1, r) == spec_reg64(r_s, r));
            assert(spec_reg64(a2, r) == spec_reg64(a1, r));
            assert(a3.regs == a2.regs);
        };
        let s_end = lemma_ghash_loop4(
            code, code_base, exts, idx + 70, a3, data_ptr, done + 64, orig_len, frame,
            h, h1p, h2p, h3p, h4p, y_next, data,
        );
        let q4 = left / 64;
        assert(done + 64 + ((orig_len - (done + 64)) / 64) * 64 == done + q4 * 64);
        assert((orig_len - (done + 64)) % 64 == left % 64);
        lemma_exec_seq(code, code_base, exts, idx, s0, a3, s_end, 70, ((q4 - 1) * 70 + 2) as nat);
        assert(spec_exec_n_from(code, code_base, exts, idx, s0, (q4 * 70 + 2) as nat) == Some(s_end));
        assert(s_end.regs.len() == 128 && s_end.ymm.len() == 512 && s_end.mem == s0.mem);
        assert(s_end.rip == code_base.wrapping_add(0x3d2u64));
        assert(spec_perms_eq(s0, s_end));
        assert(spec_reg64(s_end, REG_R8) == data_ptr.wrapping_add((done + q4 * 64) as u64));
        assert(spec_reg64(s_end, REG_R9) == (left % 64) as u64);
        assert(spec_reg64(s_end, REG_RSP) == frame);
        assert(forall|r: u8| 0 <= r < 16u8 && r != REG_R8 && r != REG_R9 ==> spec_reg64(s_end, r) == spec_reg64(s0, r));
        assert(spec_xmm(s_end, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1));
        assert(spec_xmm(s_end, 12u8) == spec_bswap128_mask());
        assert(spec_xmm(s_end, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
        s_end
    }
}

/// Complete 1-block GHASH loop (`0x3d2..0x452`) by induction on `len_left / 16`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_loop1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    data_ptr: u64,
    done: nat,
    orig_len: nat,
    frame: u64,
    h: (u64, u64),
    h1p: (u64, u64),
    y: (u64, u64),
    data: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        done <= orig_len,
        orig_len <= u64::MAX as nat,
        exts.len() >= idx + ((orig_len - done) / 16) * 28 + 2,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x3d2u64),
        spec_reg64(s0, REG_R8) == data_ptr.wrapping_add(done as u64),
        spec_reg64(s0, REG_R9) == (orig_len - done) as u64,
        spec_reg64(s0, REG_RSP) == frame,
        data_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, data_ptr, orig_len),
        data == spec_mem_bytes(s0.mem, data_ptr, orig_len),
        spec_xmm(s0, 7u8) == spec_pair_to_xmm(y.0, y.1),
        spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1),
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
        spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
        h1p == spec_ghash_prep(h),
    ensures
        ({
            let q1 = (orig_len - done) / 16;
            let rem = (orig_len - done) % 16;
            let end_done = done + q1 * 16;
            let (yh_end, yl_end) = spec_ghash_update_from(y.1, y.0, h.1, h.0, data, done);
            spec_exec_n_from(code, code_base, exts, idx, s0, (q1 * 28 + 2) as nat) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.mem == s0.mem
                && s.rip == code_base.wrapping_add(0x452u64)
                && spec_perms_eq(s0, s)
                && spec_reg64(s, REG_R8) == data_ptr.wrapping_add(end_done as u64)
                && spec_reg64(s, REG_R9) == rem as u64
                && spec_reg64(s, REG_RSP) == frame
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_R8 && r != REG_R9 ==> spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_xmm(s, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s, 12u8) == spec_bswap128_mask()
                && spec_xmm(s, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
                && ({
                    let (syh, syl) = spec_ghash_update_from(
                        spec_get_u64_le(spec_pad_zero_32(spec_xmm(s, 7u8)), 8),
                        spec_get_u64_le(spec_pad_zero_32(spec_xmm(s, 7u8)), 0),
                        h.1,
                        h.0,
                        data,
                        end_done as nat,
                    );
                    (syh, syl) == (yh_end, yl_end)
                })
        }),
    decreases orig_len - done,
{
    lemma_ghash_vex_bits();
    let left = orig_len - done;
    let s1 = lemma_decode_step_cmp_r64_imm(code, code_base, 0x3d2int, exts[idx as int], s0, REG_R9, 0x10u32, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert((0x70u8 | 2u8) == 0x72u8) by (bit_vector);
    assert(code[0x3d6] == 0x72u8 && code[0x3d7] == 0x7au8);
    lemma_ghash_sext_u8_small_eq(0x7au8);
    assert(0x7au8 as i8 as i64 == 0x7ai64) by (bit_vector);
    assert(0x7au8 as i8 as i64 as u64 == 0x7au64) by (bit_vector);
    assert(code_base.wrapping_add(0x3d6u64).wrapping_add(2u64).wrapping_add(0x7au64) == code_base.wrapping_add(0x452u64)) by (bit_vector);
    assert((2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_eval_cond(s1.flags, 2u8) == (left < 16));
    if left < 16 {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x3d6int, exts[(idx + 1) as int], s1, 2u8, false, 0x7au32, 0x452int, true);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        lemma_get_u64_le_pair(y.0, y.1);
        s2
    } else {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x3d6int, exts[(idx + 1) as int], s1, 2u8, false, 0x7au32, 0x452int, false);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        let p = data_ptr.wrapping_add(done as u64);
        lemma_mem_range_readable_subrange(s2, data_ptr, orig_len, p, 16);
        lemma_decode_vex3_vmovdqu_base(code, 0x3d8int, s2.rip, false, 0xc1u8, 0x7au8, false, 0u8, REG_R8, 0u8, 0u32);
        let l0 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 2) as int], s2, 5usize, false, 0u8, REG_R8, 0i64, p);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s2, l0, 2);
        lemma_decode_vex3_bin_rr(code, 0x3ddint, l0.rip, 0xc2u8, 0x79u8, 0x00u8, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
        let b0 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], l0, 5usize, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
        lemma_exec_snoc(code, code_base, exts, idx, s0, l0, b0, 3);
        let xb = spec_mem_bytes(s0.mem, p, 16);
        let x = (spec_read_u64_be(xb, 8), spec_read_u64_be(xb, 0));
        lemma_read_write_xmm_same_128(s2.ymm, 0u8, xb);
        lemma_vpshufb_128_low(spec_ymm(l0, 0u8), spec_ymm(l0, 12u8));
        lemma_read_write_xmm_same_128(l0.ymm, 0u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(l0, 0u8), spec_ymm(l0, 12u8))[i]));
        assert(spec_ymm(l0, 0u8).subrange(0, 16) =~= xb);
        assert(spec_ymm(l0, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
        lemma_bswap128_eq_be_pair(xb);
        assert(spec_xmm(b0, 0u8) =~= spec_pair_to_xmm(x.0, x.1));
        assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(b0, r) == spec_xmm(s0, r) by {
            lemma_read_write_ymm_diff(s2.ymm, 0u8, r, spec_pad_zero_32(xb));
            lemma_read_write_ymm_diff(l0.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(l0, 0u8), spec_ymm(l0, 12u8)), false));
        };
        lemma_decode_vex2_bin_rr(code, 0x3e2int, b0.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 7u8);
        let x_s = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], b0, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 7u8);
        lemma_exec_snoc(code, code_base, exts, idx, s0, b0, x_s, 4);
        let a = (x.0 ^ y.0, x.1 ^ y.1);
        lemma_vpxor_xmm_pair(b0, x_s, 0u8, 0u8, 7u8, x, y);
        assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(x_s, r) == spec_xmm(s0, r) by {
            lemma_read_write_ymm_diff(b0.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(b0, 0u8), spec_ymm(b0, 7u8)), false));
        };
        assert(spec_xmm(x_s, 0u8) == spec_pair_to_xmm(a.0, a.1));
        let k0 = lemma_ghash_kmul_set_seq(code, code_base, exts, idx + 5, x_s, 0x3e6int, 0u8, 8u8, a, h1p);
        lemma_exec_seq(code, code_base, exts, idx, s0, x_s, k0, 5, 9);
        let (lp, mp, hp) = spec_kmul_parts(a, h1p);
        let r_s = lemma_ghash_reduce_seq(code, code_base, exts, idx + 14, k0, 0x414int, 7u8, lp, mp, hp);
        lemma_exec_seq(code, code_base, exts, idx, s0, k0, r_s, 14, 11);
        let y_next = spec_ghash_reduce_parts(lp, mp, hp);
        lemma_ghash_reduce_kmul_prep_eq_spec_mul(a.1, a.0, h.1, h.0);
        assert(xb =~= Seq::new(16, |i: int| data[done as int + i]));
        let (x0, x1) = x; let (y0, y1) = y;
        assert((x0 ^ y0) == (y0 ^ x0) && (x1 ^ y1) == (y1 ^ x1)) by (bit_vector);
        assert(spec_ghash_update_from(y.1, y.0, h.1, h.0, data, done)
            == spec_ghash_update_from(y_next.1, y_next.0, h.1, h.0, data, done + 16)) by {
            reveal_with_fuel(spec_ghash_update_from, 2);
        };
        let p_next = data_ptr.wrapping_add((done + 16) as u64);
        let a1 = {
            lemma_decode_addsub_r64_imm8(code, 0x448int, r_s.rip, 0u8, AluOp::Add, REG_R8, 0x10u8);
            let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 25) as int], r_s, 4usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Imm(16u64), 16u64, None);
            assert(spec_reg64(r_s, REG_R8) == p && spec_reg64(r_s, REG_R9) == left as u64 && spec_reg64(r_s, REG_RSP) == frame);
            let du = done as u64;
            let du16 = (done + 16) as u64;
            assert(du16 == du.wrapping_add(16u64));
            assert(p.wrapping_add(16u64) == p_next) by (bit_vector)
                requires p == data_ptr.wrapping_add(du), p_next == data_ptr.wrapping_add(du16), du16 == du.wrapping_add(16u64);
            lemma_read_write_reg64_same(r_s.regs, REG_R8, p_next);
            assert forall|r: u8| 0 <= r < 16u8 && r != REG_R8 implies spec_reg64(st, r) == spec_reg64(r_s, r) by {
                lemma_read_write_reg64_diff(r_s.regs, REG_R8, r, Width::W64, true, p_next);
            };
            st
        };
        lemma_exec_snoc(code, code_base, exts, idx, s0, r_s, a1, 25);
        assert(spec_reg64(a1, REG_R8) == p_next && spec_reg64(a1, REG_R9) == left as u64 && spec_reg64(a1, REG_RSP) == frame);
        let a2 = {
            lemma_decode_addsub_r64_imm8(code, 0x44cint, a1.rip, 5u8, AluOp::Sub, REG_R9, 0x10u8);
            let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 26) as int], a1, 4usize, AluOp::Sub, Width::W64, true, REG_R9, Operand::Imm(16u64), 16u64, None);
            assert((left as u64).wrapping_sub(16u64) == (left - 16) as u64);
            lemma_read_write_reg64_same(a1.regs, REG_R9, (left - 16) as u64);
            assert forall|r: u8| 0 <= r < 16u8 && r != REG_R9 implies spec_reg64(st, r) == spec_reg64(a1, r) by {
                lemma_read_write_reg64_diff(a1.regs, REG_R9, r, Width::W64, true, (left - 16) as u64);
            };
            st
        };
        lemma_exec_snoc(code, code_base, exts, idx, s0, a1, a2, 26);
        assert(spec_reg64(a2, REG_R8) == p_next && spec_reg64(a2, REG_R9) == (left - 16) as u64 && spec_reg64(a2, REG_RSP) == frame);
        assert(code[0x450] == 0xebu8 && code[0x451] == 0x80u8);
        lemma_ghash_sext_u8_neg_eq(0x80u8, -0x80i64);
        assert(0x80u8 as i8 as i64 == -0x80i64) by (bit_vector);
        assert((-0x80i64) as u64 == 0xffff_ffff_ffff_ff80u64) by (bit_vector);
        assert(code_base.wrapping_add(0x450u64).wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff80u64) == code_base.wrapping_add(0x3d2u64)) by (bit_vector);
        let a3 = lemma_decode_step_jmp(code, code_base, 0x450int, exts[(idx + 27) as int], a2, false, 0x80u32, 0x3d2int);
        lemma_exec_snoc(code, code_base, exts, idx, s0, a2, a3, 27);
        assert(spec_reg64(a3, REG_R8) == p_next);
        assert(spec_reg64(a3, REG_R9) == (orig_len - (done + 16)) as u64);
        assert(spec_reg64(a3, REG_RSP) == frame);
        assert(spec_xmm(a3, 7u8) == spec_pair_to_xmm(y_next.0, y_next.1));
        assert(spec_xmm(a3, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1));
        assert(spec_xmm(a3, 12u8) == spec_bswap128_mask());
        assert(spec_xmm(a3, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
        assert(s1.regs == s0.regs && s2.regs == s1.regs && l0.regs == s2.regs && b0.regs == l0.regs && x_s.regs == b0.regs && k0.regs == x_s.regs && r_s.regs == k0.regs);
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R8 && r != REG_R9 implies spec_reg64(a3, r) == spec_reg64(s0, r) by {
            assert(spec_reg64(a1, r) == spec_reg64(r_s, r));
            assert(spec_reg64(a2, r) == spec_reg64(a1, r));
            assert(a3.regs == a2.regs);
        };
        let s_end = lemma_ghash_loop1(
            code, code_base, exts, idx + 28, a3, data_ptr, done + 16, orig_len, frame,
            h, h1p, y_next, data,
        );
        let q1 = left / 16;
        assert(done + 16 + ((orig_len - (done + 16)) / 16) * 16 == done + q1 * 16);
        assert((orig_len - (done + 16)) % 16 == left % 16);
        lemma_exec_seq(code, code_base, exts, idx, s0, a3, s_end, 28, ((q1 - 1) * 28 + 2) as nat);
        assert(spec_exec_n_from(code, code_base, exts, idx, s0, (q1 * 28 + 2) as nat) == Some(s_end));
        assert(s_end.regs.len() == 128 && s_end.ymm.len() == 512 && s_end.mem == s0.mem);
        assert(s_end.rip == code_base.wrapping_add(0x452u64));
        assert(spec_perms_eq(s0, s_end));
        assert(spec_reg64(s_end, REG_R8) == data_ptr.wrapping_add((done + q1 * 16) as u64));
        assert(spec_reg64(s_end, REG_R9) == (left % 16) as u64);
        assert(spec_reg64(s_end, REG_RSP) == frame);
        assert(forall|r: u8| 0 <= r < 16u8 && r != REG_R8 && r != REG_R9 ==> spec_reg64(s_end, r) == spec_reg64(s0, r));
        assert(spec_xmm(s_end, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1));
        assert(spec_xmm(s_end, 12u8) == spec_bswap128_mask());
        assert(spec_xmm(s_end, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
        s_end
    }
}

/// Tail byte-by-byte zero-padded copy loop (`0x46a..0x47f`, `5 * (rem - i)` instructions).
proof fn lemma_ghash_tail_copy(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    p: u64,
    scratch: u64,
    rem: nat,
    i: nat,
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        1 <= rem < 16,
        i < rem,
        exts.len() >= idx + 5 * (rem - i),
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x46au64),
        spec_reg64(s0, REG_RAX) == i as u64,
        spec_reg64(s0, REG_R8) == p,
        spec_reg64(s0, REG_R9) == rem as u64,
        spec_reg64(s0, REG_RSP) == (scratch as int - 0xa0) as u64,
        p as nat + rem <= u64::MAX as nat + 1,
        scratch >= 0xa0u64,
        scratch as nat + 16 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, p, rem),
        spec_mem_range_writable(s0, scratch, 16),
        spec_ranges_disjoint(scratch, 16, p, rem),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, (5 * (rem - i)) as nat) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(0x47fu64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R10 ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (scratch as int + i as int) as u64, (rem - i) as nat),
        forall|k: int| 0 <= k < (rem - i) as int ==>
            #[trigger] s.mem[(scratch as int + i as int + k) as u64] == s0.mem[(p as int + i as int + k) as u64],
    decreases rem - i,
{
    let src_ea = (p as int + i as int) as u64;
    let dst_ea = (scratch as int + i as int) as u64;
    lemma_mem_range_readable_subrange(s0, p, rem, src_ea, 1);
    lemma_mem_range_writable_subrange(s0, scratch, 16, dst_ea, 1);
    assert(((0u8 << 3u8) | (REG_R8 & 7u8)) == 0u8) by (bit_vector);
    assert(code[0x46a] == 0x45u8 && code[0x46b] == 0x0fu8 && code[0x46c] == 0xb6u8 && code[0x46d] == 0x14u8 && code[0x46e] == 0u8);
    assert(spec_modrm_byte(0u8, REG_R10, 4u8) == 0x14u8);
    assert(src_ea == spec_reg64(s0, REG_R8).wrapping_add(spec_reg64(s0, 0u8)));
    let s1 = lemma_decode_step_movzx_byte_base_rax(code, code_base, 0x46aint, exts[idx as int], s0, REG_R10, REG_R8, src_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(code[0x46f] == 0x44u8 && code[0x470] == 0x88u8 && code[0x471] == 0x94u8 && code[0x472] == 0x04u8
        && code[0x473] == 0xa0u8 && code[0x474] == 0u8 && code[0x475] == 0u8 && code[0x476] == 0u8);
    assert((0xa0u32 & 0xffu32) as u8 == 0xa0u8 && ((0xa0u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xa0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xa0u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let s1_rsp = spec_reg64(s1, 4u8);
    let s1_rax = spec_reg64(s1, 0u8);
    let iu = i as u64;
    let sc_sub = scratch.wrapping_sub(0xa0u64);
    assert(s1_rsp == sc_sub && s1_rax == iu && dst_ea == scratch.wrapping_add(iu));
    assert(s1_rsp.wrapping_add(s1_rax).wrapping_add(0xa0u64) == dst_ea) by (bit_vector)
        requires s1_rsp == sc_sub, sc_sub == scratch.wrapping_sub(0xa0u64), s1_rax == iu, dst_ea == scratch.wrapping_add(iu);
    assert(dst_ea == spec_reg64(s1, 4u8).wrapping_add(spec_reg64(s1, 0u8)).wrapping_add(0xa0u64));
    let s2 = lemma_decode_step_mov_byte_rsp_rax_d32_r10b(code, code_base, 0x46fint, exts[(idx + 1) as int], s1, 0xa0u32, dst_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    let s3 = lemma_decode_step_inc_r64(code, code_base, 0x477int, exts[(idx + 2) as int], s2, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    let s4 = lemma_decode_step_cmp_rax_r64(code, code_base, 0x47aint, exts[(idx + 3) as int], s3, REG_R9);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert((0x70u8 | 2u8) == 0x72u8) by (bit_vector);
    assert(code[0x47d] == 0x72u8 && code[0x47e] == 0xebu8);
    lemma_ghash_sext_u8_neg_eq(0xebu8, -0x15i64);
    assert(0xebu8 as i8 as i64 == -0x15i64) by (bit_vector);
    assert((-0x15i64) as u64 == 0xffff_ffff_ffff_ffebu64) by (bit_vector);
    assert(code_base.wrapping_add(0x47du64).wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffebu64) == code_base.wrapping_add(0x46au64)) by (bit_vector);
    let cont = i + 1 < rem;
    assert((2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_eval_cond(s4.flags, 2u8) == cont);
    let s5 = lemma_decode_step_jcc(code, code_base, 0x47dint, exts[(idx + 4) as int], s4, 2u8, false, 0xebu32, 0x46aint, cont);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert(s5.mem[dst_ea] == s0.mem[src_ea]) by {
        let b = s0.mem[src_ea] as u64;
        let m = s0.mem[src_ea];
        assert((b & 0xffu64) as u8 == m) by (bit_vector)
            requires b == m as u64;
    };
    assert(spec_reg64(s1, REG_RSP) == spec_reg64(s0, REG_RSP) && spec_reg64(s1, REG_R8) == p && spec_reg64(s1, REG_R9) == rem as u64 && spec_reg64(s1, REG_RAX) == i as u64);
    assert(spec_reg64(s2, REG_RSP) == spec_reg64(s1, REG_RSP) && spec_reg64(s2, REG_R8) == p && spec_reg64(s2, REG_R9) == rem as u64 && spec_reg64(s2, REG_RAX) == i as u64);
    assert(spec_reg64(s3, REG_RSP) == spec_reg64(s2, REG_RSP) && spec_reg64(s3, REG_R8) == p && spec_reg64(s3, REG_R9) == rem as u64 && spec_reg64(s3, REG_RAX) == (i + 1) as u64);
    assert(spec_reg64(s5, REG_RSP) == spec_reg64(s0, REG_RSP));
    assert(spec_reg64(s5, REG_R8) == p);
    assert(spec_reg64(s5, REG_R9) == rem as u64);
    assert(spec_reg64(s5, REG_RAX) == (i + 1) as u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R10 implies spec_reg64(s5, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s1, r) == spec_reg64(s0, r));
        assert(spec_reg64(s2, r) == spec_reg64(s1, r));
        assert(spec_reg64(s3, r) == spec_reg64(s2, r));
    };
    if cont {
        lemma_mem_bytes_eq_of_outside(s0.mem, s5.mem, dst_ea, 1, p, rem);
        let s_end = lemma_ghash_tail_copy(code, code_base, exts, idx + 5, s5, p, scratch, rem, i + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s5, s_end, 5, (5 * (rem - i - 1)) as nat);
        lemma_mem_eq_outside_mono(s0.mem, s5.mem, dst_ea, 1, dst_ea, (rem - i) as nat);
        lemma_mem_eq_outside_mono(s5.mem, s_end.mem, (scratch as int + (i + 1) as int) as u64, (rem - i - 1) as nat, dst_ea, (rem - i) as nat);
        lemma_mem_eq_outside_trans(s0.mem, s5.mem, s_end.mem, dst_ea, (rem - i) as nat);
        assert forall|k: int| 0 <= k < (rem - i) as int implies
            #[trigger] s_end.mem[(scratch as int + i as int + k) as u64] == s0.mem[(p as int + i as int + k) as u64] by {
            if k == 0 {
                assert(s_end.mem[dst_ea] == s5.mem[dst_ea]);
            } else {
                assert((scratch as int + (i + 1) as int + (k - 1)) as u64 == (scratch as int + i as int + k) as u64);
                assert((p as int + (i + 1) as int + (k - 1)) as u64 == (p as int + i as int + k) as u64);
            }
        };
        s_end
    } else {
        s5
    }
}

/// Complete body (`0x51..0x50d`): setup, optional H^2..H^4 precompute, loop4, loop1, tail, store.
/// Precompute `H^2p..H^4p` in `xmm9..xmm11` (`0xd6..0x27c`, 85 instructions).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_precompute_h4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    h: (u64, u64),
    h1p: (u64, u64),
    y: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 85,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xd6u64),
        h1p == spec_ghash_prep(h),
        spec_xmm(s0, 0u8) == spec_pair_to_xmm(h.0, h.1),
        spec_xmm(s0, 7u8) == spec_pair_to_xmm(y.0, y.1),
        spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1),
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
        spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
    ensures
        ({
            let (h2l, h2m, h2hi) = spec_kmul_parts(h, h1p);
            let h2 = spec_ghash_reduce_parts(h2l, h2m, h2hi);
            let h2p = spec_ghash_prep(h2);
            let (h3l, h3m, h3hi) = spec_kmul_parts(h2, h1p);
            let h3 = spec_ghash_reduce_parts(h3l, h3m, h3hi);
            let h3p = spec_ghash_prep(h3);
            let (h4l, h4m, h4hi) = spec_kmul_parts(h3, h1p);
            let h4 = spec_ghash_reduce_parts(h4l, h4m, h4hi);
            let h4p = spec_ghash_prep(h4);
            spec_exec_n_from(code, code_base, exts, idx, s0, 85) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.mem == s0.mem
                && s.rip == code_base.wrapping_add(0x27cu64)
                && spec_perms_eq(s0, s)
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_xmm(s, 7u8) == spec_pair_to_xmm(y.0, y.1)
                && spec_xmm(s, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(s, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(s, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(s, 12u8) == spec_bswap128_mask()
                && spec_xmm(s, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
{
    let p0 = lemma_ghash_kmul_set_seq(code, code_base, exts, idx, s0, 0xd6int, 0u8, 8u8, h, h1p);
    let (h2l, h2m, h2hi) = spec_kmul_parts(h, h1p);
    let h2 = spec_ghash_reduce_parts(h2l, h2m, h2hi);
    let p1 = lemma_ghash_reduce_seq(code, code_base, exts, idx + 9, p0, 0x104int, 1u8, h2l, h2m, h2hi);
    lemma_exec_seq(code, code_base, exts, idx, s0, p0, p1, 9, 11);
    let p2 = lemma_ghash_prep_seq(code, code_base, exts, idx + 20, p1, 0x138int, 9u8, 1u8, h2);
    lemma_exec_seq(code, code_base, exts, idx, s0, p1, p2, 20, 8);
    let h2p = spec_ghash_prep(h2);
    let p3 = lemma_ghash_kmul_set_seq(code, code_base, exts, idx + 28, p2, 0x162int, 1u8, 8u8, h2, h1p);
    lemma_exec_seq(code, code_base, exts, idx, s0, p2, p3, 28, 9);
    let (h3l, h3m, h3hi) = spec_kmul_parts(h2, h1p);
    let h3 = spec_ghash_reduce_parts(h3l, h3m, h3hi);
    let p4 = lemma_ghash_reduce_seq(code, code_base, exts, idx + 37, p3, 0x190int, 1u8, h3l, h3m, h3hi);
    lemma_exec_seq(code, code_base, exts, idx, s0, p3, p4, 37, 11);
    let p5 = lemma_ghash_prep_seq(code, code_base, exts, idx + 48, p4, 0x1c4int, 10u8, 1u8, h3);
    lemma_exec_seq(code, code_base, exts, idx, s0, p4, p5, 48, 8);
    let h3p = spec_ghash_prep(h3);
    let p6 = lemma_ghash_kmul_set_seq(code, code_base, exts, idx + 56, p5, 0x1eeint, 1u8, 8u8, h3, h1p);
    lemma_exec_seq(code, code_base, exts, idx, s0, p5, p6, 56, 9);
    let (h4l, h4m, h4hi) = spec_kmul_parts(h3, h1p);
    let h4 = spec_ghash_reduce_parts(h4l, h4m, h4hi);
    let p7 = lemma_ghash_reduce_seq(code, code_base, exts, idx + 65, p6, 0x21cint, 1u8, h4l, h4m, h4hi);
    lemma_exec_seq(code, code_base, exts, idx, s0, p6, p7, 65, 11);
    let p8 = lemma_ghash_prep_seq(code, code_base, exts, idx + 76, p7, 0x250int, 11u8, 1u8, h4);
    lemma_exec_seq(code, code_base, exts, idx, s0, p7, p8, 76, 8);
    lemma_decode_xor_rr32(code, 0x27aint, p8.rip, REG_RAX, REG_RAX);
    let p9 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 84) as int], p8, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(p8.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p8, p9, 84);
    lemma_read_write_reg64_w32_same(p8.regs, REG_RAX, 0u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(p9, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(p8.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    p9
}

proof fn lemma_xmm_eq_pair_from_u64_le(x: Seq<u8>)
    requires
        x.len() == 16,
    ensures
        x == spec_pair_to_xmm(
            spec_get_u64_le(spec_pad_zero_32(x), 0),
            spec_get_u64_le(spec_pad_zero_32(x), 8),
        ),
{
    let lo = spec_get_u64_le(spec_pad_zero_32(x), 0);
    let hi = spec_get_u64_le(spec_pad_zero_32(x), 8);
    assert forall|i: int| 0 <= i < 16 implies x[i] == spec_pair_to_xmm(lo, hi)[i] by {
        if i < 8 {
            lemma_u64_byte_eq_shift(lo, i);
            let sh = (i * 8) as u64;
            let b0 = x[0]; let b1 = x[1]; let b2 = x[2]; let b3 = x[3];
            let b4 = x[4]; let b5 = x[5]; let b6 = x[6]; let b7 = x[7];
            let bi = x[i];
            assert(bi == (if i == 0 { b0 } else if i == 1 { b1 } else if i == 2 { b2 } else if i == 3 { b3 } else if i == 4 { b4 } else if i == 5 { b5 } else if i == 6 { b6 } else { b7 }));
            assert(((lo >> sh) & 0xffu64) as u8 == bi) by (bit_vector)
                requires
                    sh == 0u64 || sh == 8u64 || sh == 16u64 || sh == 24u64 || sh == 32u64 || sh == 40u64 || sh == 48u64 || sh == 56u64,
                    lo == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                        | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)),
                    bi == (if sh == 0u64 { b0 } else if sh == 8u64 { b1 } else if sh == 16u64 { b2 } else if sh == 24u64 { b3 } else if sh == 32u64 { b4 } else if sh == 40u64 { b5 } else if sh == 48u64 { b6 } else { b7 });
        } else {
            lemma_u64_byte_eq_shift(hi, i - 8);
            let sh = ((i - 8) * 8) as u64;
            let b0 = x[8]; let b1 = x[9]; let b2 = x[10]; let b3 = x[11];
            let b4 = x[12]; let b5 = x[13]; let b6 = x[14]; let b7 = x[15];
            let bi = x[i];
            assert(bi == (if i == 8 { b0 } else if i == 9 { b1 } else if i == 10 { b2 } else if i == 11 { b3 } else if i == 12 { b4 } else if i == 13 { b5 } else if i == 14 { b6 } else { b7 }));
            assert(((hi >> sh) & 0xffu64) as u8 == bi) by (bit_vector)
                requires
                    sh == 0u64 || sh == 8u64 || sh == 16u64 || sh == 24u64 || sh == 32u64 || sh == 40u64 || sh == 48u64 || sh == 56u64,
                    hi == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                        | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)),
                    bi == (if sh == 0u64 { b0 } else if sh == 8u64 { b1 } else if sh == 16u64 { b2 } else if sh == 24u64 { b3 } else if sh == 32u64 { b4 } else if sh == 40u64 { b5 } else if sh == 48u64 { b6 } else { b7 });
        }
    };
    assert(x =~= spec_pair_to_xmm(lo, hi));
}

/// Execute non-empty tail block (`0x45b..0x502`, `5 + 5 * rem + 26` insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_tail_block(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx_t: nat,
    s0: SpecConcreteState,
    t2: SpecConcreteState,
    frame: u64,
    state_ptr: u64,
    data_ptr: u64,
    len: nat,
    done2: nat,
    rem: nat,
    h: (u64, u64),
    h1p: (u64, u64),
    y2: (u64, u64),
    data: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        1 <= rem < 16,
        done2 + rem == len,
        len <= u64::MAX as nat,
        h1p == spec_ghash_prep(h),
        exts.len() >= idx_t + 31 + 5 * rem,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        t2.regs.len() == 128 && t2.ymm.len() == 512,
        t2.rip == code_base.wrapping_add(0x45bu64),
        spec_perms_eq(s0, t2),
        spec_reg64(t2, REG_RSP) == frame,
        spec_reg64(t2, REG_RDX) == state_ptr,
        spec_reg64(t2, REG_R8) == data_ptr.wrapping_add(done2 as u64),
        spec_reg64(t2, REG_R9) == rem as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 ==> spec_reg64(t2, r) == spec_reg64(s0, r),
        spec_mem_range_readable(t2, frame, 192),
        spec_mem_range_writable_ns(t2, frame, 184),
        spec_mem_range_readable(t2, data_ptr, len),
        spec_mem_range_writable_ns(t2, state_ptr, 16),
        spec_ranges_disjoint(state_ptr, 16, data_ptr, len),
        spec_ranges_disjoint(state_ptr, 16, frame, 192),
        spec_ranges_disjoint(frame, 184, data_ptr, len),
        spec_mem_eq_outside2(s0.mem, t2.mem, state_ptr, 16, frame, 184),
        forall|k: int| 0 <= k < 160 ==> #[trigger] t2.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64],
        data == spec_mem_bytes(s0.mem, data_ptr, len),
        spec_xmm(t2, 7u8) == spec_pair_to_xmm(y2.0, y2.1),
        spec_xmm(t2, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1),
        spec_xmm(t2, 12u8) == spec_bswap128_mask(),
        spec_xmm(t2, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
        data_ptr as nat + len <= u64::MAX as nat + 1,
        frame as nat + 192 <= u64::MAX as nat + 1,
    ensures
        ({
            let pad = Seq::new(16, |k: int| if k < rem as int { data[done2 as int + k] } else { 0u8 });
            let xp = (spec_read_u64_be(pad, 8), spec_read_u64_be(pad, 0));
            let (y_nh, y_nl) = spec_ghash_mul(y2.1 ^ xp.1, y2.0 ^ xp.0, h.1, h.0);
            spec_exec_n_from(code, code_base, exts, idx_t, t2, (29 + 5 * rem) as nat) == Some(s)
                && s.regs.len() == 128 && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0x502u64)
                && spec_perms_eq(s0, s)
                && spec_reg64(s, REG_RSP) == frame
                && spec_reg64(s, REG_RDX) == state_ptr
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 && r != REG_R10 && r != REG_RSP ==>
                    spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_mem_eq_outside2(s0.mem, s.mem, state_ptr, 16, frame, 184)
                && (forall|k: int| 0 <= k < 160 ==> #[trigger] s.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64])
                && spec_xmm(s, 7u8) == spec_pair_to_xmm(y_nl, y_nh)
                && spec_xmm(s, 12u8) == spec_bswap128_mask()
        }),
{
    lemma_ghash_vex_bits();
    let scratch = (frame + 0xa0) as u64;
    lemma_mem_range_writable_subrange(t2, frame, 184, scratch, 16);
    lemma_mem_range_no_sink_subrange(t2, frame, 184, scratch, 16);
    lemma_decode_vex2_bin_rr(code, 0x45bint, t2.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    let z1 = lemma_step_simd_bin_rr(code, code_base, exts[idx_t as int], t2, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, t2, z1, 0);
    lemma_read_write_xmm_same_128(t2.ymm, 0u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(t2, 0u8), spec_ymm(t2, 0u8))[i]));
    assert forall|i: int| 0 <= i < 16 implies spec_xmm(z1, 0u8)[i] == 0u8 by {
        let xb = spec_ymm(t2, 0u8)[i];
        assert((xb ^ xb) == 0u8) by (bit_vector);
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(z1, r) == spec_xmm(t2, r) by {
        lemma_read_write_ymm_diff(t2.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(t2, 0u8), spec_ymm(t2, 0u8)), false));
    };
    lemma_sext_u32_small_eq(0xa0u32);
    assert((0xa0u32 & 0xffu32) as u8 == 0xa0u8 && ((0xa0u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xa0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xa0u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    assert(spec_modrm_byte(2u8, 0u8, 4u8) == 0x84u8);
    assert(code[0x45f] == 0xc5u8 && code[0x460] == 0xfau8 && code[0x461] == 0x7fu8 && code[0x462] == 0x84u8
        && code[0x463] == 0x24u8 && code[0x464] == 0xa0u8 && code[0x465] == 0u8 && code[0x466] == 0u8 && code[0x467] == 0u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x45fint, z1.rip, false, 0u8, 2u8, 0xa0u32);
    let z2 = lemma_step_vmovdqu_store(code, code_base, exts[(idx_t + 1) as int], z1, 9usize, false, REG_RSP, 0xa0i64, 0u8, scratch);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, z1, z2, 1);
    assert(spec_mem_eq_outside(t2.mem, z2.mem, scratch, 16));
    lemma_decode_xor_rr32(code, 0x468int, z2.rip, REG_RAX, REG_RAX);
    let z3 = lemma_step_alu_reg_dst(code, code_base, exts[(idx_t + 2) as int], z2, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(z2.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, z2, z3, 2);
    lemma_read_write_reg64_w32_same(z2.regs, REG_RAX, 0u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(z3, r) == spec_reg64(t2, r) by {
        lemma_read_write_reg64_diff(z2.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    let p_t = (data_ptr as int + done2 as int) as u64;
    assert(data_ptr.wrapping_add(done2 as u64) == p_t) by {
        assert(done2 < len);
    };
    lemma_mem_range_readable_subrange(z3, data_ptr, len, p_t, rem as nat);
    lemma_mem_range_writable_subrange(z3, frame, 184, scratch, 16);
    let cp = lemma_ghash_tail_copy(code, code_base, exts, (idx_t + 3) as nat, z3, p_t, scratch, rem as nat, 0);
    lemma_exec_seq(code, code_base, exts, idx_t, t2, z3, cp, 3, (5 * rem) as nat);
    assert(cp.ymm == z1.ymm);
    assert(spec_xmm(cp, 7u8) == spec_pair_to_xmm(y2.0, y2.1));
    assert(spec_xmm(cp, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1));
    assert(spec_xmm(cp, 12u8) == spec_bswap128_mask());
    assert(spec_xmm(cp, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    let pad = Seq::new(16, |k: int| if k < rem as int { data[done2 as int + k] } else { 0u8 });
    assert(spec_mem_bytes(cp.mem, scratch, 16) =~= pad) by {
        lemma_mem_bytes_eq_of_outside(t2.mem, z3.mem, scratch, 16, data_ptr, len);
        assert forall|i: int| 0 <= i < 16 implies spec_mem_bytes(cp.mem, scratch, 16)[i] == pad[i] by {
            if i < rem as int {
                let da = (data_ptr as int + done2 as int + i) as u64;
                assert((scratch as int + 0int + i) as u64 == (scratch as int + i) as u64);
                assert((p_t as int + 0int + i) as u64 == (p_t as int + i) as u64);
                assert((p_t as int + i) as u64 == da);
                assert(cp.mem[(scratch as int + i) as u64] == z3.mem[(p_t as int + i) as u64]);
                assert(z3.mem[da] == t2.mem[da]);
                assert(!((state_ptr as int) <= (da as int) && (da as int) < (state_ptr as int) + 16));
                assert(!((frame as int) <= (da as int) && (da as int) < (frame as int) + 184));
                assert(t2.mem[da] == s0.mem[da]);
                assert(s0.mem[da] == data[done2 as int + i]);
            } else {
                assert(cp.mem[(scratch as int + i) as u64] == z2.mem[(scratch as int + i) as u64]);
                assert(spec_mem_bytes(z2.mem, scratch, 16)[i] == spec_xmm(z1, 0u8)[i]);
                assert(z2.mem[(scratch as int + i) as u64] == spec_mem_bytes(z2.mem, scratch, 16)[i]);
                assert(spec_xmm(z1, 0u8)[i] == 0u8);
            }
        };
    };
    let ic = idx_t + 3 + 5 * rem;
    lemma_mem_range_readable_subrange(cp, frame, 192, scratch, 16);
    assert(code[0x47f] == 0xc5u8 && code[0x480] == 0xfau8 && code[0x481] == 0x6fu8 && code[0x482] == 0x84u8
        && code[0x483] == 0x24u8 && code[0x484] == 0xa0u8 && code[0x485] == 0u8 && code[0x486] == 0u8 && code[0x487] == 0u8);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0x47fint, cp.rip, false, 0u8, 2u8, 0xa0u32);
    let m0 = lemma_step_vmovdqu_load(code, code_base, exts[ic as int], cp, 9usize, false, 0u8, REG_RSP, 0xa0i64, scratch);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, cp, m0, (ic - idx_t) as nat);
    lemma_read_write_xmm_same_128(cp.ymm, 0u8, pad);
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(m0, r) == spec_xmm(cp, r) by {
        lemma_read_write_ymm_diff(cp.ymm, 0u8, r, spec_pad_zero_32(pad));
    };
    assert(spec_xmm(m0, 7u8) == spec_pair_to_xmm(y2.0, y2.1));
    assert(spec_xmm(m0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1));
    assert(spec_xmm(m0, 12u8) == spec_bswap128_mask());
    assert(spec_xmm(m0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    lemma_decode_vex3_bin_rr(code, 0x488int, m0.rip, 0xc2u8, 0x79u8, 0x00u8, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    let m1 = lemma_step_simd_bin_rr(code, code_base, exts[(ic + 1) as int], m0, 5usize, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, m0, m1, (ic + 1 - idx_t) as nat);
    let xp = (spec_read_u64_be(pad, 8), spec_read_u64_be(pad, 0));
    assert(spec_ymm(m0, 0u8).subrange(0, 16) =~= pad && spec_ymm(m0, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(m0, 0u8), spec_ymm(m0, 12u8));
    lemma_read_write_xmm_same_128(m0.ymm, 0u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(m0, 0u8), spec_ymm(m0, 12u8))[i]));
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(m1, r) == spec_xmm(m0, r) by {
        lemma_read_write_ymm_diff(m0.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(m0, 0u8), spec_ymm(m0, 12u8)), false));
    };
    lemma_bswap128_eq_be_pair(pad);
    assert(spec_xmm(m1, 0u8) == spec_pair_to_xmm(xp.0, xp.1));
    assert(spec_xmm(m1, 7u8) == spec_pair_to_xmm(y2.0, y2.1));
    assert(spec_xmm(m1, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1));
    assert(spec_xmm(m1, 12u8) == spec_bswap128_mask());
    assert(spec_xmm(m1, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    lemma_decode_vex2_bin_rr(code, 0x48dint, m1.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 7u8);
    let m2 = lemma_step_simd_bin_rr(code, code_base, exts[(ic + 2) as int], m1, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, m1, m2, (ic + 2 - idx_t) as nat);
    let a = (xp.0 ^ y2.0, xp.1 ^ y2.1);
    lemma_vpxor_xmm_pair(m1, m2, 0u8, 0u8, 7u8, xp, y2);
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(m2, r) == spec_xmm(m1, r) by {
        lemma_read_write_ymm_diff(m1.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(m1, 0u8), spec_ymm(m1, 7u8)), false));
    };
    assert(spec_xmm(m2, 0u8) == spec_pair_to_xmm(a.0, a.1));
    assert(spec_xmm(m2, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1));
    assert(spec_xmm(m2, 12u8) == spec_bswap128_mask());
    assert(spec_xmm(m2, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    let m3 = lemma_ghash_kmul_set_seq(code, code_base, exts, (ic + 3) as nat, m2, 0x491int, 0u8, 8u8, a, h1p);
    lemma_exec_seq(code, code_base, exts, idx_t, t2, m2, m3, (ic + 3 - idx_t) as nat, 9);
    assert(spec_xmm(m3, 12u8) == spec_bswap128_mask());
    assert(spec_xmm(m3, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    let (lp, mp, hp) = spec_kmul_parts(a, h1p);
    let m4 = lemma_ghash_reduce_seq(code, code_base, exts, (ic + 12) as nat, m3, 0x4bfint, 7u8, lp, mp, hp);
    lemma_exec_seq(code, code_base, exts, idx_t, t2, m3, m4, (ic + 12 - idx_t) as nat, 11);
    lemma_ghash_reduce_kmul_prep_eq_spec_mul(a.1, a.0, h.1, h.0);
    let (xp0, xp1) = xp; let (y20, y21) = y2;
    assert((xp0 ^ y20) == (y20 ^ xp0) && (xp1 ^ y21) == (y21 ^ xp1)) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x4f3int, m4.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    let sc1 = lemma_step_simd_bin_rr(code, code_base, exts[(ic + 23) as int], m4, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, m4, sc1, (ic + 23 - idx_t) as nat);
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(sc1, r) == spec_xmm(m4, r) by {
        lemma_read_write_ymm_diff(m4.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(m4, 0u8), spec_ymm(m4, 0u8)), false));
    };
    assert(code[0x4f7] == 0xc5u8 && code[0x4f8] == 0xfau8 && code[0x4f9] == 0x7fu8 && code[0x4fa] == 0x84u8
        && code[0x4fb] == 0x24u8 && code[0x4fc] == 0xa0u8 && code[0x4fd] == 0u8 && code[0x4fe] == 0u8 && code[0x4ff] == 0u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x4f7int, sc1.rip, false, 0u8, 2u8, 0xa0u32);
    let sc2 = lemma_step_vmovdqu_store(code, code_base, exts[(ic + 24) as int], sc1, 9usize, false, REG_RSP, 0xa0i64, 0u8, scratch);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, sc1, sc2, (ic + 24 - idx_t) as nat);
    lemma_decode_xor_rr32(code, 0x500int, sc2.rip, REG_RAX, REG_RAX);
    let sc3 = lemma_step_alu_reg_dst(code, code_base, exts[(ic + 25) as int], sc2, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(sc2.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx_t, t2, sc2, sc3, (ic + 25 - idx_t) as nat);
    lemma_read_write_reg64_w32_same(sc2.regs, REG_RAX, 0u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 && r != REG_R10 && r != REG_RSP
        implies spec_reg64(sc3, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(sc2.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    assert(spec_mem_eq_outside(cp.mem, sc3.mem, scratch, 16));
    assert(spec_mem_eq_outside2(s0.mem, sc3.mem, state_ptr, 16, frame, 184)) by {
        assert forall|addr: u64|
            !((state_ptr as int) <= (addr as int) && (addr as int) < (state_ptr as int) + 16)
                && !((frame as int) <= (addr as int) && (addr as int) < (frame as int) + 184)
            implies sc3.mem[addr] == s0.mem[addr] by {
            assert(sc3.mem[addr] == cp.mem[addr]);
            assert(cp.mem[addr] == z3.mem[addr]);
            assert(z3.mem[addr] == t2.mem[addr]);
        };
    };
    assert forall|k: int| 0 <= k < 160 implies #[trigger] sc3.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64] by {
        let addr = (frame + k) as u64;
        assert(sc3.mem[addr] == cp.mem[addr]);
        assert(cp.mem[addr] == z3.mem[addr]);
        assert(z3.mem[addr] == t2.mem[addr]);
    };
    assert(spec_reg64(sc3, REG_RSP) == frame && spec_reg64(sc3, REG_RDX) == state_ptr);
    assert(spec_xmm(sc3, 12u8) == spec_bswap128_mask());
    assert(spec_xmm(sc3, 7u8) == spec_pair_to_xmm(spec_ghash_mul(y2.1 ^ xp.1, y2.0 ^ xp.0, h.1, h.0).1, spec_ghash_mul(y2.1 ^ xp.1, y2.0 ^ xp.0, h.1, h.0).0));
    sc3
}

#[verifier::rlimit(40)]
/// Setup preamble (`0x51..0xcc`, 22 insts): builds `xmm12` (bswap), `xmm13` (poly),
/// loads `xmm7 = y`, `xmm0 = h`, `xmm8 = prep(h)`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_body_setup(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    h_ptr: u64,
    state_ptr: u64,
    data_ptr: u64,
    len: nat,
    frame: u64,
    y: (u64, u64),
    h: (u64, u64),
) -> (s22: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        1 <= len <= u64::MAX as nat,
        exts.len() >= idx + 22,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x51u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == h_ptr,
        spec_reg64(s0, REG_RDX) == state_ptr,
        spec_reg64(s0, REG_R8) == data_ptr,
        spec_reg64(s0, REG_R9) == len as u64,
        spec_mem_range_readable(s0, h_ptr, 16),
        spec_mem_range_readable(s0, state_ptr, 16),
        y == (spec_read_u64_be(spec_mem_bytes(s0.mem, state_ptr, 16), 8), spec_read_u64_be(spec_mem_bytes(s0.mem, state_ptr, 16), 0)),
        h == (spec_read_u64_be(spec_mem_bytes(s0.mem, h_ptr, 16), 8), spec_read_u64_be(spec_mem_bytes(s0.mem, h_ptr, 16), 0)),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 22) == Some(s22),
        s22.regs.len() == 128,
        s22.ymm.len() == 512,
        s22.mem == s0.mem,
        s22.rip == code_base.wrapping_add(0xccu64),
        spec_perms_eq(s0, s22),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s22, r) == spec_reg64(s0, r),
        spec_xmm(s22, 0u8) == spec_pair_to_xmm(h.0, h.1),
        spec_xmm(s22, 7u8) == spec_pair_to_xmm(y.0, y.1),
        spec_xmm(s22, 8u8) == spec_pair_to_xmm(spec_ghash_prep(h).0, spec_ghash_prep(h).1),
        spec_xmm(s22, 12u8) == spec_bswap128_mask(),
        spec_xmm(s22, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
{
    lemma_ghash_vex_bits();
    // Build xmm12 = bswap128 mask (5 insts)
    assert(code[0x53] == 0x0fu8 && code[0x54] == 0x0eu8 && code[0x55] == 0x0du8 && code[0x56] == 0x0cu8
        && code[0x57] == 0x0bu8 && code[0x58] == 0x0au8 && code[0x59] == 0x09u8 && code[0x5a] == 0x08u8);
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x53int) == Some((0x0809_0a0b_0c0d_0e0fu64, 0x5busize))) by {
        assert((0x0fu64 | (0x0eu64 << 8u64) | (0x0du64 << 16u64) | (0x0cu64 << 24u64)) == 0x0c0d_0e0fu64) by (bit_vector);
        assert((0x0bu64 | (0x0au64 << 8u64) | (0x09u64 << 16u64) | (0x08u64 << 24u64)) == 0x0809_0a0bu64) by (bit_vector);
        assert((0x0c0d_0e0fu64 | (0x0809_0a0bu64 << 32u64)) == 0x0809_0a0b_0c0d_0e0fu64) by (bit_vector);
    };
    lemma_decode_mov_abs_ri64(code, 0x51int, s0.rip, REG_RAX, 0x0809_0a0b_0c0d_0e0fu64);
    let s1 = lemma_step_mov_ri(code, code_base, exts[idx as int], s0, 10usize, Width::W64, true, REG_RAX, 0x0809_0a0b_0c0d_0e0fu64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_read_write_reg64_same(s0.regs, REG_RAX, 0x0809_0a0b_0c0d_0e0fu64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(s0.regs, REG_RAX, r, Width::W64, true, 0x0809_0a0b_0c0d_0e0fu64);
    };
    assert(spec_reg64(s1, REG_RCX) == h_ptr && spec_reg64(s1, REG_RDX) == state_ptr && spec_reg64(s1, REG_R8) == data_ptr && spec_reg64(s1, REG_R9) == len as u64 && spec_reg64(s1, REG_RSP) == frame);
    assert(code[0x5b] == 0xc4u8 && code[0x5c] == 0x61u8 && code[0x5d] == 0xf9u8 && code[0x5e] == 0x6eu8 && code[0x5f] == 0xe0u8);
    assert((0x61u8 & 0xffu8) == 0x61u8 && (0xe1u8 & 0xffu8) == 0xe1u8) by (bit_vector);
    assert(spec_modrm_byte(3u8, 12u8, 0u8) == 0xe0u8 && spec_modrm_byte(3u8, 0u8, 0u8) == 0xc0u8 && spec_modrm_byte(3u8, 13u8, 0u8) == 0xe8u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x5bint, s1.rip, true, 12u8, REG_RAX);
    let s2 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 1) as int], s1, 5usize, 12u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_vmovq_to_xmm_pair(s1, s2, 12u8, REG_RAX, 0x0809_0a0b_0c0d_0e0fu64);
    assert(code[0x62] == 0x07u8 && code[0x63] == 0x06u8 && code[0x64] == 0x05u8 && code[0x65] == 0x04u8
        && code[0x66] == 0x03u8 && code[0x67] == 0x02u8 && code[0x68] == 0x01u8 && code[0x69] == 0x00u8);
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x62int) == Some((0x0001_0203_0405_0607u64, 0x6ausize))) by {
        assert((0x07u64 | (0x06u64 << 8u64) | (0x05u64 << 16u64) | (0x04u64 << 24u64)) == 0x0405_0607u64) by (bit_vector);
        assert((0x03u64 | (0x02u64 << 8u64) | (0x01u64 << 16u64) | (0x00u64 << 24u64)) == 0x0001_0203u64) by (bit_vector);
        assert((0x0405_0607u64 | (0x0001_0203u64 << 32u64)) == 0x0001_0203_0405_0607u64) by (bit_vector);
    };
    lemma_decode_mov_abs_ri64(code, 0x60int, s2.rip, REG_RAX, 0x0001_0203_0405_0607u64);
    let s3 = lemma_step_mov_ri(code, code_base, exts[(idx + 2) as int], s2, 10usize, Width::W64, true, REG_RAX, 0x0001_0203_0405_0607u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_read_write_reg64_same(s2.regs, REG_RAX, 0x0001_0203_0405_0607u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s3, r) == spec_reg64(s2, r) by {
        lemma_read_write_reg64_diff(s2.regs, REG_RAX, r, Width::W64, true, 0x0001_0203_0405_0607u64);
    };
    assert(spec_reg64(s3, REG_RCX) == h_ptr && spec_reg64(s3, REG_RDX) == state_ptr && spec_reg64(s3, REG_R8) == data_ptr && spec_reg64(s3, REG_R9) == len as u64 && spec_reg64(s3, REG_RSP) == frame);
    assert(code[0x6a] == 0xc4u8 && code[0x6b] == 0xe1u8 && code[0x6c] == 0xf9u8 && code[0x6d] == 0x6eu8 && code[0x6e] == 0xc0u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x6aint, s3.rip, true, 0u8, REG_RAX);
    let s4 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 3) as int], s3, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_vmovq_to_xmm_pair(s3, s4, 0u8, REG_RAX, 0x0001_0203_0405_0607u64);
    lemma_decode_vex2_bin_rr(code, 0x6fint, s4.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 12u8, 12u8, 0u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpunpcklqdq, false, 12u8, 12u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_vpunpcklqdq_xmm_pair(s4, s5, 12u8, 12u8, 0u8, 0x0809_0a0b_0c0d_0e0fu64, 0x0001_0203_0405_0607u64);
    assert(spec_xmm(s5, 12u8) =~= spec_bswap128_mask()) by {
        assert forall|i: int| 0 <= i < 16 implies spec_pair_to_xmm(0x0809_0a0b_0c0d_0e0fu64, 0x0001_0203_0405_0607u64)[i] == (15 - i) as u8 by {
            if i < 8 {
                lemma_u64_byte_eq_shift(0x0809_0a0b_0c0d_0e0fu64, i);
                let sh = (i * 8) as u64;
                let exp = (15 - i) as u8;
                assert(((0x0809_0a0b_0c0d_0e0fu64 >> sh) & 0xffu64) as u8 == exp) by (bit_vector)
                    requires sh == 0u64 || sh == 8u64 || sh == 16u64 || sh == 24u64 || sh == 32u64 || sh == 40u64 || sh == 48u64 || sh == 56u64,
                             exp == (15u8 - (sh / 8u64) as u8) as u8;
            } else {
                lemma_u64_byte_eq_shift(0x0001_0203_0405_0607u64, i - 8);
                let sh = ((i - 8) * 8) as u64;
                let exp = (15 - i) as u8;
                assert(((0x0001_0203_0405_0607u64 >> sh) & 0xffu64) as u8 == exp) by (bit_vector)
                    requires sh == 0u64 || sh == 8u64 || sh == 16u64 || sh == 24u64 || sh == 32u64 || sh == 40u64 || sh == 48u64 || sh == 56u64,
                             exp == (7u8 - (sh / 8u64) as u8) as u8;
            }
        };
    };
    // Build xmm13 = (1, 0xc200_0000_0000_0000) (5 insts)
    assert(code[0x73] == 0xb8u8 && code[0x74] == 0x01u8 && code[0x75] == 0u8 && code[0x76] == 0u8 && code[0x77] == 0u8);
    assert((1u32 & 0xffu32) as u8 == 1u8 && ((1u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((1u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((1u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, 0x74int) == Some((1u32, 0x78usize))) by {
        assert((1u32 | (0u32 << 8u32) | (0u32 << 16u32) | (0u32 << 24u32)) == 1u32) by (bit_vector);
    };
    lemma_decode_mov_ri32(code, 0x73int, s5.rip, REG_RAX, 1u32);
    let s6 = lemma_step_mov_ri(code, code_base, exts[(idx + 5) as int], s5, 5usize, Width::W32, true, REG_RAX, 1u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_read_write_reg64_w32_same(s5.regs, REG_RAX, 1u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s6, r) == spec_reg64(s5, r) by {
        lemma_read_write_reg64_diff(s5.regs, REG_RAX, r, Width::W32, true, 1u64);
    };
    assert(spec_reg64(s6, REG_RCX) == h_ptr && spec_reg64(s6, REG_RDX) == state_ptr && spec_reg64(s6, REG_R8) == data_ptr && spec_reg64(s6, REG_R9) == len as u64 && spec_reg64(s6, REG_RSP) == frame);
    assert(code[0x78] == 0xc4u8 && code[0x79] == 0x61u8 && code[0x7a] == 0xf9u8 && code[0x7b] == 0x6eu8 && code[0x7c] == 0xe8u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x78int, s6.rip, true, 13u8, REG_RAX);
    let s7 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 6) as int], s6, 5usize, 13u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_vmovq_to_xmm_pair(s6, s7, 13u8, REG_RAX, 1u64);
    assert(code[0x7f] == 0u8 && code[0x80] == 0u8 && code[0x81] == 0u8 && code[0x82] == 0u8
        && code[0x83] == 0u8 && code[0x84] == 0u8 && code[0x85] == 0u8 && code[0x86] == 0xc2u8);
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x7fint) == Some((0xc200_0000_0000_0000u64, 0x87usize))) by {
        assert((0u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 0u64) by (bit_vector);
        assert((0u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0xc2u64 << 24u64)) == 0xc200_0000u64) by (bit_vector);
        assert((0u64 | (0xc200_0000u64 << 32u64)) == 0xc200_0000_0000_0000u64) by (bit_vector);
    };
    lemma_decode_mov_abs_ri64(code, 0x7dint, s7.rip, REG_RAX, 0xc200_0000_0000_0000u64);
    let s8 = lemma_step_mov_ri(code, code_base, exts[(idx + 7) as int], s7, 10usize, Width::W64, true, REG_RAX, 0xc200_0000_0000_0000u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    lemma_read_write_reg64_same(s7.regs, REG_RAX, 0xc200_0000_0000_0000u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s8, r) == spec_reg64(s7, r) by {
        lemma_read_write_reg64_diff(s7.regs, REG_RAX, r, Width::W64, true, 0xc200_0000_0000_0000u64);
    };
    assert(spec_reg64(s8, REG_RCX) == h_ptr && spec_reg64(s8, REG_RDX) == state_ptr && spec_reg64(s8, REG_R8) == data_ptr && spec_reg64(s8, REG_R9) == len as u64 && spec_reg64(s8, REG_RSP) == frame);
    assert(code[0x87] == 0xc4u8 && code[0x88] == 0xe1u8 && code[0x89] == 0xf9u8 && code[0x8a] == 0x6eu8 && code[0x8b] == 0xc0u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x87int, s8.rip, true, 0u8, REG_RAX);
    let s9 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 8) as int], s8, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_vmovq_to_xmm_pair(s8, s9, 0u8, REG_RAX, 0xc200_0000_0000_0000u64);
    lemma_decode_vex2_bin_rr(code, 0x8cint, s9.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 13u8, 13u8, 0u8);
    let s10 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 9) as int], s9, 4usize, SimdAluOp::Vpunpcklqdq, false, 13u8, 13u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_vpunpcklqdq_xmm_pair(s9, s10, 13u8, 13u8, 0u8, 1u64, 0xc200_0000_0000_0000u64);
    assert(spec_xmm(s10, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    assert(spec_xmm(s10, 12u8) == spec_bswap128_mask());
    assert(spec_reg64(s10, REG_RCX) == h_ptr && spec_reg64(s10, REG_RDX) == state_ptr && spec_reg64(s10, REG_R8) == data_ptr && spec_reg64(s10, REG_R9) == len as u64 && spec_reg64(s10, REG_RSP) == frame);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s10, r) == spec_reg64(s0, r)) by {
        assert(s2.regs == s1.regs && s4.regs == s3.regs && s5.regs == s4.regs && s7.regs == s6.regs && s9.regs == s8.regs && s10.regs == s9.regs);
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s10, r) == spec_reg64(s0, r) by {
            assert(spec_reg64(s1, r) == spec_reg64(s0, r));
            assert(spec_reg64(s3, r) == spec_reg64(s2, r));
            assert(spec_reg64(s6, r) == spec_reg64(s5, r));
            assert(spec_reg64(s8, r) == spec_reg64(s7, r));
        };
    };
    // Load + bswap state -> xmm7, H -> xmm0, prep(H) -> xmm8
    assert(state_ptr.wrapping_add(0u64) == state_ptr && h_ptr.wrapping_add(0u64) == h_ptr);
    lemma_decode_vex2_vmovdqu_load_base(code, 0x90int, s10.rip, false, 7u8, REG_RDX, 0u8, 0u32);
    let s11 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 10) as int], s10, 4usize, false, 7u8, REG_RDX, 0i64, state_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    lemma_read_write_xmm_same_128(s10.ymm, 7u8, spec_mem_bytes(s0.mem, state_ptr, 16));
    assert forall|r: u8| 0 <= r < 16u8 && r != 7u8 implies spec_xmm(s11, r) == spec_xmm(s10, r) by {
        lemma_read_write_ymm_diff(s10.ymm, 7u8, r, spec_pad_zero_32(spec_mem_bytes(s0.mem, state_ptr, 16)));
    };
    lemma_decode_vex3_bin_rr(code, 0x94int, s11.rip, 0xc2u8, 0x41u8, 0x00u8, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    let s12 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 11) as int], s11, 5usize, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);
    assert(spec_ymm(s11, 7u8).subrange(0, 16) =~= spec_mem_bytes(s0.mem, state_ptr, 16));
    assert(spec_ymm(s11, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(s11, 7u8), spec_ymm(s11, 12u8));
    lemma_read_write_xmm_same_128(s11.ymm, 7u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s11, 7u8), spec_ymm(s11, 12u8))[i]));
    assert forall|r: u8| 0 <= r < 16u8 && r != 7u8 implies spec_xmm(s12, r) == spec_xmm(s11, r) by {
        lemma_read_write_ymm_diff(s11.ymm, 7u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s11, 7u8), spec_ymm(s11, 12u8)), false));
    };
    lemma_bswap128_eq_be_pair(spec_mem_bytes(s0.mem, state_ptr, 16));
    assert(spec_xmm(s12, 7u8) =~= spec_pair_to_xmm(y.0, y.1));
    lemma_decode_vex2_vmovdqu_load_base(code, 0x99int, s12.rip, false, 0u8, REG_RCX, 0u8, 0u32);
    let s13 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 12) as int], s12, 4usize, false, 0u8, REG_RCX, 0i64, h_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s12, s13, 12);
    lemma_read_write_xmm_same_128(s12.ymm, 0u8, spec_mem_bytes(s0.mem, h_ptr, 16));
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(s13, r) == spec_xmm(s12, r) by {
        lemma_read_write_ymm_diff(s12.ymm, 0u8, r, spec_pad_zero_32(spec_mem_bytes(s0.mem, h_ptr, 16)));
    };
    lemma_decode_vex3_bin_rr(code, 0x9dint, s13.rip, 0xc2u8, 0x79u8, 0x00u8, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    let s14 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 13) as int], s13, 5usize, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s13, s14, 13);
    assert(spec_ymm(s13, 0u8).subrange(0, 16) =~= spec_mem_bytes(s0.mem, h_ptr, 16));
    assert(spec_ymm(s13, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(s13, 0u8), spec_ymm(s13, 12u8));
    lemma_read_write_xmm_same_128(s13.ymm, 0u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s13, 0u8), spec_ymm(s13, 12u8))[i]));
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(s14, r) == spec_xmm(s13, r) by {
        lemma_read_write_ymm_diff(s13.ymm, 0u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s13, 0u8), spec_ymm(s13, 12u8)), false));
    };
    lemma_bswap128_eq_be_pair(spec_mem_bytes(s0.mem, h_ptr, 16));
    assert(spec_xmm(s14, 0u8) =~= spec_pair_to_xmm(h.0, h.1));
    let s22 = lemma_ghash_prep_seq(code, code_base, exts, idx + 14, s14, 0xa2int, 8u8, 0u8, h);
    lemma_exec_seq(code, code_base, exts, idx, s0, s14, s22, 14, 8);
    assert(s14.regs == s10.regs && s22.regs == s14.regs);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s22, r) == spec_reg64(s0, r));
    s22
}

/// Tail branch (`0x452..0x502`) + state bswap/store/xor (`0x502..0x50d`).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_body_tail_and_store(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx_t: nat,
    s0: SpecConcreteState,
    l1: SpecConcreteState,
    frame: u64,
    state_ptr: u64,
    data_ptr: u64,
    len: nat,
    done2: nat,
    rem: nat,
    h: (u64, u64),
    h1p: (u64, u64),
    y2: (u64, u64),
    data: Seq<u8>,
) -> (f3: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        1 <= len <= u64::MAX as nat,
        rem < 16,
        done2 + rem == len,
        h1p == spec_ghash_prep(h),
        exts.len() >= idx_t + (if rem == 0 { 2nat } else { 31nat + 5nat * rem }) + 3,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        l1.regs.len() == 128 && l1.ymm.len() == 512,
        l1.rip == code_base.wrapping_add(0x452u64),
        spec_perms_eq(s0, l1),
        spec_reg64(l1, REG_RSP) == frame,
        spec_reg64(l1, REG_RDX) == state_ptr,
        spec_reg64(l1, REG_R8) == data_ptr.wrapping_add(done2 as u64),
        spec_reg64(l1, REG_R9) == rem as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 ==> spec_reg64(l1, r) == spec_reg64(s0, r),
        spec_mem_range_readable(l1, frame, 192),
        spec_mem_range_writable_ns(l1, frame, 184),
        spec_mem_range_readable(l1, data_ptr, len),
        spec_mem_range_writable_ns(l1, state_ptr, 16),
        spec_ranges_disjoint(state_ptr, 16, data_ptr, len),
        spec_ranges_disjoint(state_ptr, 16, frame, 192),
        spec_ranges_disjoint(frame, 184, data_ptr, len),
        spec_mem_eq_outside2(s0.mem, l1.mem, state_ptr, 16, frame, 184),
        forall|k: int| 0 <= k < 160 ==> #[trigger] l1.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64],
        data == spec_mem_bytes(s0.mem, data_ptr, len),
        spec_xmm(l1, 7u8) == spec_pair_to_xmm(y2.0, y2.1),
        spec_xmm(l1, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1),
        spec_xmm(l1, 12u8) == spec_bswap128_mask(),
        spec_xmm(l1, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
        data_ptr as nat + len <= u64::MAX as nat + 1,
        frame as nat + 192 <= u64::MAX as nat + 1,
    ensures
        ({
            let tail: nat = if rem == 0 { 2nat } else { (31 + 5 * rem) as nat };
            let y_fin: (u64, u64) = if rem == 0 {
                y2
            } else {
                let pad = Seq::new(16, |k: int| if k < rem as int { data[done2 as int + k] } else { 0u8 });
                let xp = (spec_read_u64_be(pad, 8), spec_read_u64_be(pad, 0));
                let (y_nh, y_nl) = spec_ghash_mul(y2.1 ^ xp.1, y2.0 ^ xp.0, h.1, h.0);
                (y_nl, y_nh)
            };
            spec_exec_n_from(code, code_base, exts, idx_t, l1, (tail + 3) as nat) == Some(f3)
                && f3.regs.len() == 128 && f3.ymm.len() == 512
                && f3.rip == code_base.wrapping_add(0x50du64)
                && spec_perms_eq(s0, f3)
                && spec_reg64(f3, REG_RSP) == frame
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 && r != REG_R10 && r != REG_RSP ==>
                    spec_reg64(f3, r) == spec_reg64(s0, r))
                && spec_mem_eq_outside2(s0.mem, f3.mem, state_ptr, 16, frame, 184)
                && (forall|k: int| 0 <= k < 160 ==> #[trigger] f3.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64])
                && (spec_read_u64_be(spec_mem_bytes(f3.mem, state_ptr, 16), 0),
                    spec_read_u64_be(spec_mem_bytes(f3.mem, state_ptr, 16), 8)) == (y_fin.1, y_fin.0)
        }),
{
    lemma_ghash_vex_bits();
    let t1 = lemma_decode_step_test_r64_self(code, code_base, 0x452int, exts[idx_t as int], l1, REG_R9);
    lemma_exec_snoc(code, code_base, exts, idx_t, l1, l1, t1, 0);
    assert((0x80u8 | 4u8) == 0x84u8 && (4u8 & 0xfu8) == 4u8) by (bit_vector);
    assert(code[0x455] == 0x0fu8 && code[0x456] == 0x84u8 && code[0x457] == 0xa7u8 && code[0x458] == 0u8 && code[0x459] == 0u8 && code[0x45a] == 0u8);
    assert((0xa7u32 & 0xffu32) as u8 == 0xa7u8 && ((0xa7u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xa7u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xa7u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0xa7u32);
    assert(code_base.wrapping_add(0x455u64).wrapping_add(6u64).wrapping_add(0xa7u64) == code_base.wrapping_add(0x502u64)) by (bit_vector);
    assert(spec_eval_cond(t1.flags, 4u8) == (rem == 0)) by {
        let ru = rem as u64;
        assert((ru & ru) == ru) by (bit_vector);
    };
    let t2 = lemma_decode_step_jcc(code, code_base, 0x455int, exts[(idx_t + 1) as int], t1, 4u8, true, 0xa7u32, 0x502int, rem == 0);
    lemma_exec_snoc(code, code_base, exts, idx_t, l1, t1, t2, 1);
    let (pre_st, st_idx, y_fin): (SpecConcreteState, nat, (u64, u64)) = if rem == 0 {
        (t2, (idx_t + 2) as nat, y2)
    } else {
        let sc3 = lemma_ghash_tail_block(
            code, code_base, exts, (idx_t + 2) as nat, s0, t2, frame, state_ptr, data_ptr,
            len, done2, rem, h, h1p, y2, data,
        );
        lemma_exec_seq(code, code_base, exts, idx_t, l1, t2, sc3, 2, (29 + 5 * rem) as nat);
        let pad = Seq::new(16, |k: int| if k < rem as int { data[done2 as int + k] } else { 0u8 });
        let xp = (spec_read_u64_be(pad, 8), spec_read_u64_be(pad, 0));
        let (y_nh, y_nl) = spec_ghash_mul(y2.1 ^ xp.1, y2.0 ^ xp.0, h.1, h.0);
        (sc3, (idx_t + 31 + 5 * rem) as nat, (y_nl, y_nh))
    };
    // Store state (0x502..0x50d): bswap, store [rdx], xor eax, eax
    assert(spec_reg64(pre_st, REG_RDX) == state_ptr);
    lemma_decode_vex3_bin_rr(code, 0x502int, pre_st.rip, 0xc2u8, 0x41u8, 0x00u8, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    let f1 = lemma_step_simd_bin_rr(code, code_base, exts[st_idx as int], pre_st, 5usize, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, l1, pre_st, f1, (st_idx - idx_t) as nat);
    assert(spec_ymm(pre_st, 7u8).subrange(0, 16) =~= spec_pair_to_xmm(y_fin.0, y_fin.1) && spec_ymm(pre_st, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
    lemma_vpshufb_128_low(spec_ymm(pre_st, 7u8), spec_ymm(pre_st, 12u8));
    lemma_read_write_xmm_same_128(pre_st.ymm, 7u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(pre_st, 7u8), spec_ymm(pre_st, 12u8))[i]));
    lemma_bswap128_pair_read_be(y_fin.0, y_fin.1);
    lemma_mem_range_writable_subrange(f1, state_ptr, 16, state_ptr, 16);
    lemma_mem_range_no_sink_subrange(f1, state_ptr, 16, state_ptr, 16);
    assert(spec_reg64(f1, REG_RDX) == state_ptr && state_ptr.wrapping_add(0u64) == state_ptr);
    lemma_decode_vex2_vmovdqu_store_base(code, 0x507int, f1.rip, false, REG_RDX, 7u8, 0u8, 0u32);
    let f2 = lemma_step_vmovdqu_store(code, code_base, exts[(st_idx + 1) as int], f1, 4usize, false, REG_RDX, 0i64, 7u8, state_ptr);
    lemma_exec_snoc(code, code_base, exts, idx_t, l1, f1, f2, (st_idx + 1 - idx_t) as nat);
    lemma_decode_xor_rr32(code, 0x50bint, f2.rip, REG_RAX, REG_RAX);
    let f3 = lemma_step_alu_reg_dst(code, code_base, exts[(st_idx + 2) as int], f2, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(f2.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx_t, l1, f2, f3, (st_idx + 2 - idx_t) as nat);
    lemma_read_write_reg64_w32_same(f2.regs, REG_RAX, 0u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(f3, r) == spec_reg64(pre_st, r) by {
        lemma_read_write_reg64_diff(f2.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    assert(spec_mem_eq_outside2(s0.mem, f3.mem, state_ptr, 16, frame, 184)) by {
        assert forall|addr: u64|
            !((state_ptr as int) <= (addr as int) && (addr as int) < (state_ptr as int) + 16)
                && !((frame as int) <= (addr as int) && (addr as int) < (frame as int) + 184)
            implies f3.mem[addr] == s0.mem[addr] by {
            assert(f3.mem[addr] == pre_st.mem[addr]);
        };
    };
    assert forall|k: int| 0 <= k < 160 implies #[trigger] f3.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64] by {
        let addr = (frame + k) as u64;
        assert(f3.mem[addr] == pre_st.mem[addr]);
    };
    f3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_ghash_body(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    h_ptr: u64,
    state_ptr: u64,
    data_ptr: u64,
    len: nat,
    frame: u64,
    y_hi: u64,
    y_lo: u64,
    h_hi: u64,
    h_lo: u64,
    data: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_GHASH_UPDATE_PADDED_PCLMUL_BYTES@,
        code_base as nat + GHASH_LEN <= u64::MAX as nat + 1,
        1 <= len <= u64::MAX as nat,
        exts.len() >= idx + (spec_ghash_steps(len) - 32) as nat + 19,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x51u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == h_ptr,
        spec_reg64(s0, REG_RDX) == state_ptr,
        spec_reg64(s0, REG_R8) == data_ptr,
        spec_reg64(s0, REG_R9) == len as u64,
        spec_mem_range_readable(s0, frame, 192),
        spec_mem_range_writable_ns(s0, frame, 184),
        spec_mem_range_readable(s0, h_ptr, 16),
        spec_mem_range_readable(s0, state_ptr, 16),
        spec_mem_range_writable_ns(s0, state_ptr, 16),
        spec_mem_range_readable(s0, data_ptr, len),
        spec_ranges_disjoint(state_ptr, 16, h_ptr, 16),
        spec_ranges_disjoint(state_ptr, 16, data_ptr, len),
        spec_ranges_disjoint(state_ptr, 16, frame, 192),
        spec_ranges_disjoint(frame, 184, h_ptr, 16),
        spec_ranges_disjoint(frame, 184, data_ptr, len),
        spec_ranges_disjoint(frame, 184, (frame + 184) as u64, 8),
        data == spec_mem_bytes(s0.mem, data_ptr, len),
        (y_hi, y_lo) == (spec_read_u64_be(spec_mem_bytes(s0.mem, state_ptr, 16), 0), spec_read_u64_be(spec_mem_bytes(s0.mem, state_ptr, 16), 8)),
        (h_hi, h_lo) == (spec_read_u64_be(spec_mem_bytes(s0.mem, h_ptr, 16), 0), spec_read_u64_be(spec_mem_bytes(s0.mem, h_ptr, 16), 8)),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, (spec_ghash_steps(len) - 32) as nat) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x50du64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == frame,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 && r != REG_R10 && r != REG_RSP ==>
            spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside2(s0.mem, s.mem, state_ptr, 16, frame, 184),
        forall|k: int| 0 <= k < 160 ==> #[trigger] s.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64],
        (spec_read_u64_be(spec_mem_bytes(s.mem, state_ptr, 16), 0),
         spec_read_u64_be(spec_mem_bytes(s.mem, state_ptr, 16), 8))
            == spec_ghash_update_padded(y_hi, y_lo, h_hi, h_lo, data),
{
    lemma_ghash_vex_bits();
    let h = (h_lo, h_hi);
    let y = (y_lo, y_hi);
    let h1p = spec_ghash_prep(h);
    let s22 = lemma_ghash_body_setup(code, code_base, exts, idx, s0, h_ptr, state_ptr, data_ptr, len, frame, y, h);
    assert(s22.mem == s0.mem && spec_perms_eq(s0, s22));
    // cmp r9, 0x40; jb 0x3d2
    let c1 = lemma_decode_step_cmp_r64_imm(code, code_base, 0xccint, exts[(idx + 22) as int], s22, REG_R9, 0x40u32, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s22, c1, 22);
    assert((0x80u8 | 2u8) == 0x82u8 && (2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(code[0xd0] == 0x0fu8 && code[0xd1] == 0x82u8 && code[0xd2] == 0xfcu8 && code[0xd3] == 0x02u8 && code[0xd4] == 0u8 && code[0xd5] == 0u8);
    assert((0x2fcu32 & 0xffu32) as u8 == 0xfcu8 && ((0x2fcu32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2fcu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2fcu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x2fcu32);
    assert(code_base.wrapping_add(0xd0u64).wrapping_add(6u64).wrapping_add(0x2fcu64) == code_base.wrapping_add(0x3d2u64)) by (bit_vector);
    assert(spec_eval_cond(c1.flags, 2u8) == (len < 64));
    let c2 = lemma_decode_step_jcc(code, code_base, 0xd0int, exts[(idx + 23) as int], c1, 2u8, true, 0x2fcu32, 0x3d2int, len < 64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, c1, c2, 23);
    let (at_l1, idx_l1, done1, y1): (SpecConcreteState, nat, nat, (u64, u64)) = if len < 64 {
        (c2, idx + 24, 0, y)
    } else {
        let p9 = lemma_ghash_precompute_h4(code, code_base, exts, idx + 24, c2, h, h1p, y);
        lemma_exec_seq(code, code_base, exts, idx, s0, c2, p9, 24, 85);
        let (h2l, h2m, h2hi) = spec_kmul_parts(h, h1p);
        let h2 = spec_ghash_reduce_parts(h2l, h2m, h2hi);
        let h2p = spec_ghash_prep(h2);
        let (h3l, h3m, h3hi) = spec_kmul_parts(h2, h1p);
        let h3 = spec_ghash_reduce_parts(h3l, h3m, h3hi);
        let h3p = spec_ghash_prep(h3);
        let (h4l, h4m, h4hi) = spec_kmul_parts(h3, h1p);
        let h4 = spec_ghash_reduce_parts(h4l, h4m, h4hi);
        let h4p = spec_ghash_prep(h4);
        let l4 = lemma_ghash_loop4(code, code_base, exts, idx + 109, p9, data_ptr, 0, len, frame, h, h1p, h2p, h3p, h4p, y, data);
        lemma_exec_seq(code, code_base, exts, idx, s0, p9, l4, 109, (len / 64) * 70 + 2);
        let yl = spec_get_u64_le(spec_pad_zero_32(spec_xmm(l4, 7u8)), 0);
        let yh = spec_get_u64_le(spec_pad_zero_32(spec_xmm(l4, 7u8)), 8);
        lemma_xmm_eq_pair_from_u64_le(spec_xmm(l4, 7u8));
        (l4, idx + 109 + (len / 64) * 70 + 2, (len / 64) * 64, (yl, yh))
    };
    let r4 = len - done1;
    let q1 = r4 / 16;
    let rem = r4 % 16;
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 ==> spec_reg64(at_l1, r) == spec_reg64(s0, r));
    let l1 = lemma_ghash_loop1(code, code_base, exts, idx_l1, at_l1, data_ptr, done1, len, frame, h, h1p, y1, data);
    lemma_exec_seq(code, code_base, exts, idx, s0, at_l1, l1, (idx_l1 - idx) as nat, (q1 * 28 + 2) as nat);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R8 && r != REG_R9 ==> spec_reg64(l1, r) == spec_reg64(s0, r));
    let idx_t = idx_l1 + q1 * 28 + 2;
    let done2 = done1 + q1 * 16;
    assert(done2 <= len);
    assert(spec_reg64(l1, REG_R8) == data_ptr.wrapping_add(done2 as u64));
    let y2 = (
        spec_get_u64_le(spec_pad_zero_32(spec_xmm(l1, 7u8)), 0),
        spec_get_u64_le(spec_pad_zero_32(spec_xmm(l1, 7u8)), 8),
    );
    lemma_xmm_eq_pair_from_u64_le(spec_xmm(l1, 7u8));
    let tail_n: nat = if rem == 0 { 2nat } else { (31 + 5 * rem) as nat };
    let f3 = lemma_ghash_body_tail_and_store(
        code, code_base, exts, idx_t as nat, s0, l1, frame, state_ptr, data_ptr,
        len, done2 as nat, rem as nat, h, h1p, y2, data,
    );
    lemma_exec_seq(code, code_base, exts, idx, s0, l1, f3, (idx_t - idx) as nat, (tail_n + 3) as nat);
    let y_fin: (u64, u64) = if rem == 0 {
        y2
    } else {
        let pad = Seq::new(16, |k: int| if k < rem as int { data[done2 as int + k] } else { 0u8 });
        let xp = (spec_read_u64_be(pad, 8), spec_read_u64_be(pad, 0));
        let (y_nh, y_nl) = spec_ghash_mul(y2.1 ^ xp.1, y2.0 ^ xp.0, h.1, h.0);
        (y_nl, y_nh)
    };
    assert((idx_t + tail_n + 3 - idx) as nat == (spec_ghash_steps(len) - 32) as nat);
    assert(spec_ghash_update_padded(y_hi, y_lo, h_hi, h_lo, data) == (y_fin.1, y_fin.0)) by {
        assert(spec_ghash_update_from(y.1, y.0, h.1, h.0, data, 0) == spec_ghash_update_from(y2.1, y2.0, h.1, h.0, data, done2 as nat));
    };
    f3
}

} // verus!
