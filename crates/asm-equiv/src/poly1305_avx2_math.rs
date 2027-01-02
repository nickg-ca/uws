//! Mathematical and 4-lane AVX2 SIMD helper lemmas for `uws_poly1305_blocks_avx2`.

use vstd::arithmetic::div_mod::{
    lemma_add_mod_noop, lemma_mod_adds, lemma_mod_multiples_vanish, lemma_mul_mod_noop,
};
use vstd::arithmetic::mul::{
    lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_is_distributive_add,
};
use vstd::prelude::*;

verus! {

use crate::decode_lemmas::spec_modrm_byte;
use crate::exec_proof::*;
use crate::poly1305_math::{eval5_u, lemma_poly1305_p_rels};
use crate::simd_exec_aead::*;
use uws_tls::aead::chacha20_poly1305::{
    lemma_poly1305_block_step_mod, spec_poly1305_b1, spec_poly1305_b2, spec_poly1305_b3,
    spec_poly1305_b4, spec_poly1305_block_step, spec_poly1305_blocks, spec_poly1305_blocks_from,
    spec_poly1305_p, spec_poly1305_r4_sched_wf, spec_read_u64_le,
};
use uws_tls::aead::spec_read_u32_le;
use uws_x86_ct::isa::decoder::spec_decode_x86_64;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::semantics::spec_obs_base;
use uws_x86_ct::isa::simd::*;

pub type Limb5 = (u64, u64, u64, u64, u64);

pub open spec fn spec_seq_q64(v: Seq<u8>, lane: int) -> u64 {
    spec_pack_u64(
        v[lane * 8], v[lane * 8 + 1], v[lane * 8 + 2], v[lane * 8 + 3],
        v[lane * 8 + 4], v[lane * 8 + 5], v[lane * 8 + 6], v[lane * 8 + 7],
    )
}

pub open spec fn spec_ymm_q64(s: SpecConcreteState, r: u8, lane: int) -> u64 {
    spec_seq_q64(spec_ymm(s, r), lane)
}

pub open spec fn spec_ymm_4q(s: SpecConcreteState, r: u8, q0: u64, q1: u64, q2: u64, q3: u64) -> bool {
    spec_ymm_q64(s, r, 0) == q0 && spec_ymm_q64(s, r, 1) == q1
        && spec_ymm_q64(s, r, 2) == q2 && spec_ymm_q64(s, r, 3) == q3
}

pub open spec fn spec_eval_limb5(h: Limb5) -> int { eval5_u(h.0, h.1, h.2, h.3, h.4) }

pub open spec fn spec_limb5_lt(h: Limb5, bound: u64) -> bool {
    h.0 < bound && h.1 < bound && h.2 < bound && h.3 < bound && h.4 < bound
}

pub open spec fn spec_unpack_16_limbs(lo: u64, hi: u64) -> Limb5 {
    let m: u64 = 0x03ff_ffffu64;
    (lo & m, (lo >> 26u64) & m, ((lo >> 52u64) | (hi << 12u64)) & m, (hi >> 14u64) & m, (hi >> 40u64) | 0x0100_0000u64)
}

pub open spec fn spec_add_limb5(a: Limb5, b: Limb5) -> Limb5 {
    (a.0.wrapping_add(b.0), a.1.wrapping_add(b.1), a.2.wrapping_add(b.2), a.3.wrapping_add(b.3), a.4.wrapping_add(b.4))
}

pub open spec fn spec_mul5_lane(h: Limb5, r: Limb5) -> Limb5 {
    let s1 = (r.1 * 5u64) as u64; let s2 = (r.2 * 5u64) as u64;
    let s3 = (r.3 * 5u64) as u64; let s4 = (r.4 * 5u64) as u64;
    (
        ((((h.0.wrapping_mul(r.0)).wrapping_add(h.4.wrapping_mul(s1))).wrapping_add(h.3.wrapping_mul(s2)))
            .wrapping_add(h.2.wrapping_mul(s3))).wrapping_add(h.1.wrapping_mul(s4)),
        ((((h.1.wrapping_mul(r.0)).wrapping_add(h.0.wrapping_mul(r.1))).wrapping_add(h.4.wrapping_mul(s2)))
            .wrapping_add(h.3.wrapping_mul(s3))).wrapping_add(h.2.wrapping_mul(s4)),
        ((((h.2.wrapping_mul(r.0)).wrapping_add(h.1.wrapping_mul(r.1))).wrapping_add(h.0.wrapping_mul(r.2)))
            .wrapping_add(h.4.wrapping_mul(s3))).wrapping_add(h.3.wrapping_mul(s4)),
        ((((h.3.wrapping_mul(r.0)).wrapping_add(h.2.wrapping_mul(r.1))).wrapping_add(h.1.wrapping_mul(r.2)))
            .wrapping_add(h.0.wrapping_mul(r.3))).wrapping_add(h.4.wrapping_mul(s4)),
        ((((h.4.wrapping_mul(r.0)).wrapping_add(h.3.wrapping_mul(r.1))).wrapping_add(h.2.wrapping_mul(r.2)))
            .wrapping_add(h.1.wrapping_mul(r.3))).wrapping_add(h.0.wrapping_mul(r.4)),
    )
}

pub open spec fn spec_lazy_carry5(d: Limb5) -> Limb5 {
    let m: u64 = 0x03ff_ffffu64;
    let c0 = d.0 >> 26u64; let h0a = d.0 & m;
    let d1a = d.1.wrapping_add(c0); let c1 = d1a >> 26u64; let h1a = d1a & m;
    let d2a = d.2.wrapping_add(c1); let c2 = d2a >> 26u64; let h2 = d2a & m;
    let d3a = d.3.wrapping_add(c2); let c3 = d3a >> 26u64; let h3 = d3a & m;
    let d4a = d.4.wrapping_add(c3); let c4 = d4a >> 26u64; let h4 = d4a & m;
    let c4_5 = (c4 << 2u64).wrapping_add(c4);
    let h0b = h0a.wrapping_add(c4_5); let c0b = h0b >> 26u64; let h0 = h0b & m;
    let h1 = h1a.wrapping_add(c0b);
    (h0, h1, h2, h3, h4)
}

pub open spec fn spec_sched_lane_r(sched: Seq<u8>, lane: int) -> Limb5 {
    (
        spec_read_u64_le(sched, lane * 8), spec_read_u64_le(sched, 32 + lane * 8),
        spec_read_u64_le(sched, 64 + lane * 8), spec_read_u64_le(sched, 96 + lane * 8),
        spec_read_u64_le(sched, 128 + lane * 8),
    )
}

pub open spec fn spec_block_val_16(lo: u64, hi: u64) -> int {
    (lo as int) + (hi as int) * 0x1_0000_0000_0000_0000int + 0x0100_0000int * spec_poly1305_b4()
}

pub open spec fn spec_4lane_fold_val(h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5, r_val: int) -> int {
    let r2 = r_val * r_val;
    let r3 = r2 * r_val;
    let r4 = r2 * r2;
    spec_eval_limb5(h0) * r4 + spec_eval_limb5(h1) * r3 + spec_eval_limb5(h2) * r2 + spec_eval_limb5(h3) * r_val
}

// =========================================================================
// Section 1: 4-lane u64 YMM extraction & SIMD operation lemmas
// =========================================================================

pub proof fn lemma_put_u64_le_eq_seq_q64(q: u64, lane: int, v: Seq<u8>)
    requires
        v.len() == 32, 0 <= lane < 4,
        forall|k: int| 0 <= k < 8 ==> #[trigger] v[lane * 8 + k] == spec_u64_byte(q, k),
    ensures
        spec_seq_q64(v, lane) == q,
{
    let b0 = (q & 0xffu64) as u8; let b1 = ((q >> 8u64) & 0xffu64) as u8;
    let b2 = ((q >> 16u64) & 0xffu64) as u8; let b3 = ((q >> 24u64) & 0xffu64) as u8;
    let b4 = ((q >> 32u64) & 0xffu64) as u8; let b5 = ((q >> 40u64) & 0xffu64) as u8;
    let b6 = ((q >> 48u64) & 0xffu64) as u8; let b7 = ((q >> 56u64) & 0xffu64) as u8;
    assert(v[lane * 8] == b0 && v[lane * 8 + 1] == b1 && v[lane * 8 + 2] == b2 && v[lane * 8 + 3] == b3
        && v[lane * 8 + 4] == b4 && v[lane * 8 + 5] == b5 && v[lane * 8 + 6] == b6 && v[lane * 8 + 7] == b7) by {
        reveal(spec_extract_byte);
        assert(v[lane * 8 + 0] == spec_u64_byte(q, 0) && v[lane * 8 + 1] == spec_u64_byte(q, 1));
        assert(v[lane * 8 + 2] == spec_u64_byte(q, 2) && v[lane * 8 + 3] == spec_u64_byte(q, 3));
        assert(v[lane * 8 + 4] == spec_u64_byte(q, 4) && v[lane * 8 + 5] == spec_u64_byte(q, 5));
        assert(v[lane * 8 + 6] == spec_u64_byte(q, 6) && v[lane * 8 + 7] == spec_u64_byte(q, 7));
    };
    assert((((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
        | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64))) == q) by (bit_vector)
        requires
            b0 == (q & 0xffu64) as u8, b1 == ((q >> 8u64) & 0xffu64) as u8,
            b2 == ((q >> 16u64) & 0xffu64) as u8, b3 == ((q >> 24u64) & 0xffu64) as u8,
            b4 == ((q >> 32u64) & 0xffu64) as u8, b5 == ((q >> 40u64) & 0xffu64) as u8,
            b6 == ((q >> 48u64) & 0xffu64) as u8, b7 == ((q >> 56u64) & 0xffu64) as u8;
}

proof fn lemma_pack_u64_bitwise(a: Seq<u8>, b: Seq<u8>, lane: int, res: Seq<u8>, is_or: bool)
    requires
        a.len() == 32, b.len() == 32, res.len() == 32, 0 <= lane < 4,
        forall|k: int| 0 <= k < 8 ==> #[trigger] res[lane * 8 + k] == (if is_or {
            a[lane * 8 + k] | b[lane * 8 + k]
        } else {
            a[lane * 8 + k] & b[lane * 8 + k]
        }),
    ensures
        spec_seq_q64(res, lane) == (if is_or { spec_seq_q64(a, lane) | spec_seq_q64(b, lane) }
            else { spec_seq_q64(a, lane) & spec_seq_q64(b, lane) }),
{
    let o = lane * 8;
    let a0 = a[o]; let a1 = a[o + 1]; let a2 = a[o + 2]; let a3 = a[o + 3];
    let a4 = a[o + 4]; let a5 = a[o + 5]; let a6 = a[o + 6]; let a7 = a[o + 7];
    let b0 = b[o]; let b1 = b[o + 1]; let b2 = b[o + 2]; let b3 = b[o + 3];
    let b4 = b[o + 4]; let b5 = b[o + 5]; let b6 = b[o + 6]; let b7 = b[o + 7];
    let pa = spec_pack_u64(a0, a1, a2, a3, a4, a5, a6, a7);
    let pb = spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7);
    if is_or {
        assert(res[o + 0] == (a0 | b0) && res[o + 1] == (a1 | b1) && res[o + 2] == (a2 | b2) && res[o + 3] == (a3 | b3));
        assert(res[o + 4] == (a4 | b4) && res[o + 5] == (a5 | b5) && res[o + 6] == (a6 | b6) && res[o + 7] == (a7 | b7));
        let pr = spec_pack_u64(a0 | b0, a1 | b1, a2 | b2, a3 | b3, a4 | b4, a5 | b5, a6 | b6, a7 | b7);
        assert(pr == (pa | pb)) by (bit_vector)
            requires
                pa == ((a0 as u64) | ((a1 as u64) << 8u64) | ((a2 as u64) << 16u64) | ((a3 as u64) << 24u64)
                    | ((a4 as u64) << 32u64) | ((a5 as u64) << 40u64) | ((a6 as u64) << 48u64) | ((a7 as u64) << 56u64)),
                pb == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                    | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)),
                pr == (((a0 | b0) as u64) | (((a1 | b1) as u64) << 8u64) | (((a2 | b2) as u64) << 16u64) | (((a3 | b3) as u64) << 24u64)
                    | (((a4 | b4) as u64) << 32u64) | (((a5 | b5) as u64) << 40u64) | (((a6 | b6) as u64) << 48u64) | (((a7 | b7) as u64) << 56u64));
        assert(spec_seq_q64(res, lane) == pr);
    } else {
        assert(res[o + 0] == (a0 & b0) && res[o + 1] == (a1 & b1) && res[o + 2] == (a2 & b2) && res[o + 3] == (a3 & b3));
        assert(res[o + 4] == (a4 & b4) && res[o + 5] == (a5 & b5) && res[o + 6] == (a6 & b6) && res[o + 7] == (a7 & b7));
        let pr = spec_pack_u64(a0 & b0, a1 & b1, a2 & b2, a3 & b3, a4 & b4, a5 & b5, a6 & b6, a7 & b7);
        assert(pr == (pa & pb)) by (bit_vector)
            requires
                pa == ((a0 as u64) | ((a1 as u64) << 8u64) | ((a2 as u64) << 16u64) | ((a3 as u64) << 24u64)
                    | ((a4 as u64) << 32u64) | ((a5 as u64) << 40u64) | ((a6 as u64) << 48u64) | ((a7 as u64) << 56u64)),
                pb == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                    | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)),
                pr == (((a0 & b0) as u64) | (((a1 & b1) as u64) << 8u64) | (((a2 & b2) as u64) << 16u64) | (((a3 & b3) as u64) << 24u64)
                    | (((a4 & b4) as u64) << 32u64) | (((a5 & b5) as u64) << 40u64) | (((a6 & b6) as u64) << 48u64) | (((a7 & b7) as u64) << 56u64));
        assert(spec_seq_q64(res, lane) == pr);
    }
}

proof fn lemma_vpaddq_one_lane(a: Seq<u8>, b: Seq<u8>, is_256: bool, l: int)
    requires a.len() == 32, b.len() == 32, 0 <= l < (if is_256 { 4int } else { 2int }),
    ensures
        spec_seq_q64(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddq, a, b), is_256), l)
            == spec_seq_q64(a, l).wrapping_add(spec_seq_q64(b, l)),
{
    let raw = spec_eval_simd_bin(SimdAluOp::Vpaddq, a, b);
    let out = spec_zero_upper_32(raw, is_256);
    let q = spec_seq_q64(a, l).wrapping_add(spec_seq_q64(b, l));
    assert forall|k: int| 0 <= k < 8 implies #[trigger] out[l * 8 + k] == spec_u64_byte(q, k) by {
        assert((l * 8 + k) / 8 == l && (l * 8 + k) % 8 == k);
        assert(raw[l * 8 + k] == spec_u64_byte(q, k));
    };
    lemma_put_u64_le_eq_seq_q64(q, l, out);
}

pub proof fn lemma_vpaddq_q64_lanes(a: Seq<u8>, b: Seq<u8>, is_256: bool)
    requires a.len() == 32, b.len() == 32,
    ensures ({
        let out = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddq, a, b), is_256);
        out.len() == 32
            && spec_seq_q64(out, 0) == spec_seq_q64(a, 0).wrapping_add(spec_seq_q64(b, 0))
            && spec_seq_q64(out, 1) == spec_seq_q64(a, 1).wrapping_add(spec_seq_q64(b, 1))
            && (!is_256 ==> spec_seq_q64(out, 2) == 0u64 && spec_seq_q64(out, 3) == 0u64)
            && (is_256 ==> spec_seq_q64(out, 2) == spec_seq_q64(a, 2).wrapping_add(spec_seq_q64(b, 2))
                && spec_seq_q64(out, 3) == spec_seq_q64(a, 3).wrapping_add(spec_seq_q64(b, 3)))
    }),
{
    lemma_vpaddq_one_lane(a, b, is_256, 0);
    lemma_vpaddq_one_lane(a, b, is_256, 1);
    if is_256 {
        lemma_vpaddq_one_lane(a, b, is_256, 2);
        lemma_vpaddq_one_lane(a, b, is_256, 3);
    } else {
        assert(spec_pack_u64(0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == 0u64) by (bit_vector);
    }
}

pub proof fn lemma_vpmuludq_q64_lanes(a: Seq<u8>, b: Seq<u8>)
    requires a.len() == 32, b.len() == 32,
    ensures ({
        let out = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpmuludq, a, b), true);
        out.len() == 32
            && spec_seq_q64(out, 0) == (spec_seq_q64(a, 0) & 0xffff_ffffu64).wrapping_mul(spec_seq_q64(b, 0) & 0xffff_ffffu64)
            && spec_seq_q64(out, 1) == (spec_seq_q64(a, 1) & 0xffff_ffffu64).wrapping_mul(spec_seq_q64(b, 1) & 0xffff_ffffu64)
            && spec_seq_q64(out, 2) == (spec_seq_q64(a, 2) & 0xffff_ffffu64).wrapping_mul(spec_seq_q64(b, 2) & 0xffff_ffffu64)
            && spec_seq_q64(out, 3) == (spec_seq_q64(a, 3) & 0xffff_ffffu64).wrapping_mul(spec_seq_q64(b, 3) & 0xffff_ffffu64)
    }),
{
    let raw = spec_eval_simd_bin(SimdAluOp::Vpmuludq, a, b);
    let out = spec_zero_upper_32(raw, true);
    assert forall|l: int| 0 <= l < 4 implies
        #[trigger] spec_seq_q64(out, l) == (spec_seq_q64(a, l) & 0xffff_ffffu64).wrapping_mul(spec_seq_q64(b, l) & 0xffff_ffffu64)
    by {
        let o = l * 8;
        let qa = spec_seq_q64(a, l); let qb = spec_seq_q64(b, l);
        let d_a = spec_get_u32_le(a, o); let d_b = spec_get_u32_le(b, o);
        let a0 = a[o]; let a1 = a[o + 1]; let a2 = a[o + 2]; let a3 = a[o + 3];
        let a4 = a[o + 4]; let a5 = a[o + 5]; let a6 = a[o + 6]; let a7 = a[o + 7];
        let b0 = b[o]; let b1 = b[o + 1]; let b2 = b[o + 2]; let b3 = b[o + 3];
        let b4 = b[o + 4]; let b5 = b[o + 5]; let b6 = b[o + 6]; let b7 = b[o + 7];
        assert((d_a as u64) == (qa & 0xffff_ffffu64) && (d_b as u64) == (qb & 0xffff_ffffu64)) by (bit_vector)
            requires
                qa == ((a0 as u64) | ((a1 as u64) << 8u64) | ((a2 as u64) << 16u64) | ((a3 as u64) << 24u64)
                    | ((a4 as u64) << 32u64) | ((a5 as u64) << 40u64) | ((a6 as u64) << 48u64) | ((a7 as u64) << 56u64)),
                qb == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                    | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)),
                d_a == ((a0 as u32) | ((a1 as u32) << 8u32) | ((a2 as u32) << 16u32) | ((a3 as u32) << 24u32)),
                d_b == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32));
        let q = (d_a as u64).wrapping_mul(d_b as u64);
        assert forall|k: int| 0 <= k < 8 implies #[trigger] out[l * 8 + k] == spec_u64_byte(q, k) by {
            assert(raw[l * 8 + k] == spec_u64_byte(q, k));
        };
        lemma_put_u64_le_eq_seq_q64(q, l, out);
    };
}

pub proof fn lemma_vpand_vpor_q64_lanes(op: SimdAluOp, a: Seq<u8>, b: Seq<u8>)
    requires a.len() == 32, b.len() == 32, matches!(op, SimdAluOp::Vpand | SimdAluOp::Vpor),
    ensures ({
        let out = spec_zero_upper_32(spec_eval_simd_bin(op, a, b), true);
        let is_or = matches!(op, SimdAluOp::Vpor);
        out.len() == 32
            && spec_seq_q64(out, 0) == (if is_or { spec_seq_q64(a, 0) | spec_seq_q64(b, 0) } else { spec_seq_q64(a, 0) & spec_seq_q64(b, 0) })
            && spec_seq_q64(out, 1) == (if is_or { spec_seq_q64(a, 1) | spec_seq_q64(b, 1) } else { spec_seq_q64(a, 1) & spec_seq_q64(b, 1) })
            && spec_seq_q64(out, 2) == (if is_or { spec_seq_q64(a, 2) | spec_seq_q64(b, 2) } else { spec_seq_q64(a, 2) & spec_seq_q64(b, 2) })
            && spec_seq_q64(out, 3) == (if is_or { spec_seq_q64(a, 3) | spec_seq_q64(b, 3) } else { spec_seq_q64(a, 3) & spec_seq_q64(b, 3) })
    }),
{
    let out = spec_zero_upper_32(spec_eval_simd_bin(op, a, b), true);
    let is_or = matches!(op, SimdAluOp::Vpor);
    lemma_pack_u64_bitwise(a, b, 0, out, is_or);
    lemma_pack_u64_bitwise(a, b, 1, out, is_or);
    lemma_pack_u64_bitwise(a, b, 2, out, is_or);
    lemma_pack_u64_bitwise(a, b, 3, out, is_or);
}

pub proof fn lemma_vpunpck_q64_lanes(op: SimdAluOp, a: Seq<u8>, b: Seq<u8>)
    requires a.len() == 32, b.len() == 32, matches!(op, SimdAluOp::Vpunpcklqdq | SimdAluOp::Vpunpckhqdq),
    ensures ({
        let out = spec_zero_upper_32(spec_eval_simd_bin(op, a, b), true);
        out.len() == 32 && (match op {
            SimdAluOp::Vpunpcklqdq =>
                spec_seq_q64(out, 0) == spec_seq_q64(a, 0) && spec_seq_q64(out, 1) == spec_seq_q64(b, 0)
                && spec_seq_q64(out, 2) == spec_seq_q64(a, 2) && spec_seq_q64(out, 3) == spec_seq_q64(b, 2),
            _ =>
                spec_seq_q64(out, 0) == spec_seq_q64(a, 1) && spec_seq_q64(out, 1) == spec_seq_q64(b, 1)
                && spec_seq_q64(out, 2) == spec_seq_q64(a, 3) && spec_seq_q64(out, 3) == spec_seq_q64(b, 3),
        })
    }),
{}

pub proof fn lemma_simd_shift_q64_lanes(op: SimdShiftImmOp, a: Seq<u8>, imm: u8)
    requires
        a.len() == 32, imm < 64u8,
        matches!(op, SimdShiftImmOp::Vpsrlq | SimdShiftImmOp::Vpsllq),
    ensures
        ({
            let out = spec_zero_upper_32(spec_eval_simd_shift_imm(op, a, imm), true);
            out.len() == 32 && (match op {
                SimdShiftImmOp::Vpsrlq =>
                    spec_seq_q64(out, 0) == (spec_seq_q64(a, 0) >> (imm as u64))
                    && spec_seq_q64(out, 1) == (spec_seq_q64(a, 1) >> (imm as u64))
                    && spec_seq_q64(out, 2) == (spec_seq_q64(a, 2) >> (imm as u64))
                    && spec_seq_q64(out, 3) == (spec_seq_q64(a, 3) >> (imm as u64)),
                _ =>
                    spec_seq_q64(out, 0) == (spec_seq_q64(a, 0) << (imm as u64))
                    && spec_seq_q64(out, 1) == (spec_seq_q64(a, 1) << (imm as u64))
                    && spec_seq_q64(out, 2) == (spec_seq_q64(a, 2) << (imm as u64))
                    && spec_seq_q64(out, 3) == (spec_seq_q64(a, 3) << (imm as u64)),
            })
        }),
{
    let raw = spec_eval_simd_shift_imm(op, a, imm);
    let out = spec_zero_upper_32(raw, true);
    assert forall|l: int| 0 <= l < 4 implies
        #[trigger] spec_seq_q64(out, l) == (match op {
            SimdShiftImmOp::Vpsrlq => spec_seq_q64(a, l) >> (imm as u64),
            _ => spec_seq_q64(a, l) << (imm as u64),
        })
    by {
        let q = match op {
            SimdShiftImmOp::Vpsrlq => spec_seq_q64(a, l) >> (imm as u64),
            _ => spec_seq_q64(a, l) << (imm as u64),
        };
        assert forall|k: int| 0 <= k < 8 implies #[trigger] out[l * 8 + k] == spec_u64_byte(q, k) by {
            assert(raw[l * 8 + k] == spec_u64_byte(q, k));
        };
        lemma_put_u64_le_eq_seq_q64(q, l, out);
    };
}

pub proof fn lemma_vpermq_d8_lanes(a: Seq<u8>)
    requires a.len() == 32,
    ensures ({
        let out = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpermq, a, 0xd8u8), true);
        out.len() == 32 && spec_seq_q64(out, 0) == spec_seq_q64(a, 0) && spec_seq_q64(out, 1) == spec_seq_q64(a, 2)
            && spec_seq_q64(out, 2) == spec_seq_q64(a, 1) && spec_seq_q64(out, 3) == spec_seq_q64(a, 3)
    }),
{
    assert(((0xd8u8 >> 0u8) & 3u8) == 0u8 && ((0xd8u8 >> 2u8) & 3u8) == 2u8
        && ((0xd8u8 >> 4u8) & 3u8) == 1u8 && ((0xd8u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
}

pub proof fn lemma_vpshufd_4e_q64_lanes(a: Seq<u8>)
    requires a.len() == 32,
    ensures ({
        let out = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, 0x4eu8), false);
        out.len() == 32 && spec_seq_q64(out, 0) == spec_seq_q64(a, 1) && spec_seq_q64(out, 1) == spec_seq_q64(a, 0)
    }),
{
    assert(((0x4eu8 >> 0u8) & 3u8) == 2u8 && ((0x4eu8 >> 2u8) & 3u8) == 3u8
        && ((0x4eu8 >> 4u8) & 3u8) == 0u8 && ((0x4eu8 >> 6u8) & 3u8) == 1u8) by (bit_vector);
}

pub proof fn lemma_vextracti128_1_q64_lanes(a: Seq<u8>)
    requires a.len() == 32,
    ensures ({
        let out = spec_zero_upper_32(Seq::new(32, |i: int| if i < 16 { a[16 + i] } else { 0u8 }), false);
        out.len() == 32 && spec_seq_q64(out, 0) == spec_seq_q64(a, 2) && spec_seq_q64(out, 1) == spec_seq_q64(a, 3)
    }),
{}

pub proof fn lemma_broadcast_q64_lanes(v: Seq<u8>)
    requires v.len() >= 8,
    ensures ({
        let out = spec_eval_broadcast_concrete(SimdElemWidth::Q64, true, v);
        let q = spec_seq_q64(v, 0);
        out.len() == 32 && spec_seq_q64(out, 0) == q && spec_seq_q64(out, 1) == q
            && spec_seq_q64(out, 2) == q && spec_seq_q64(out, 3) == q
    }),
{}

pub proof fn lemma_vmov_zero_upper_q64_lanes(q: u64, is_q64: bool)
    requires is_q64 || q <= 0xffff_ffffu64,
    ensures ({
        let out = if is_q64 {
            Seq::new(32, |i: int| if i < 8 { spec_u64_byte(q, i) } else { 0u8 })
        } else {
            Seq::new(32, |i: int| if i < 4 { spec_u32_byte(q as u32, i) } else { 0u8 })
        };
        out.len() == 32 && spec_seq_q64(out, 0) == q
            && spec_seq_q64(out, 1) == 0u64 && spec_seq_q64(out, 2) == 0u64 && spec_seq_q64(out, 3) == 0u64
    }),
{
    let out = if is_q64 {
        Seq::new(32, |i: int| if i < 8 { spec_u64_byte(q, i) } else { 0u8 })
    } else {
        Seq::new(32, |i: int| if i < 4 { spec_u32_byte(q as u32, i) } else { 0u8 })
    };
    if is_q64 {
        lemma_put_u64_le_eq_seq_q64(q, 0, out);
    } else {
        let q32 = q as u32;
        let b0 = ((q32 >> 0u32) & 0xffu32) as u8; let b1 = ((q32 >> 8u32) & 0xffu32) as u8;
        let b2 = ((q32 >> 16u32) & 0xffu32) as u8; let b3 = ((q32 >> 24u32) & 0xffu32) as u8;
        assert(out[0] == b0 && out[1] == b1 && out[2] == b2 && out[3] == b3
            && out[4] == 0u8 && out[5] == 0u8 && out[6] == 0u8 && out[7] == 0u8);
        assert(((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
            | ((0u8 as u64) << 32u64) | ((0u8 as u64) << 40u64) | ((0u8 as u64) << 48u64) | ((0u8 as u64) << 56u64)) == q) by (bit_vector)
            requires q <= 0xffff_ffffu64, q32 == q as u32,
                b0 == ((q32 >> 0u32) & 0xffu32) as u8, b1 == ((q32 >> 8u32) & 0xffu32) as u8,
                b2 == ((q32 >> 16u32) & 0xffu32) as u8, b3 == ((q32 >> 24u32) & 0xffu32) as u8;
        assert(spec_seq_q64(out, 0) == q);
    }
    assert(spec_pack_u64(0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == 0u64) by (bit_vector);
}

// =========================================================================
// Section 2: Self-contained decode & step lemmas for 4 extra AVX2 encodings
// =========================================================================

pub proof fn lemma_decode_vex3_vpbroadcastq_reg(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8)
    requires
        0 <= off && off + 5 <= code.len(), code.len() <= usize::MAX as int, dst < 16u8, src < 16u8,
        code[off] == 0xc4u8,
        code[off + 1] == ((if dst < 8u8 { 0x80u8 } else { 0u8 }) | 0x40u8 | (if src < 8u8 { 0x20u8 } else { 0u8 }) | 0x02u8),
        code[off + 2] == 0x7du8, code[off + 3] == 0x59u8, code[off + 4] == spec_modrm_byte(3u8, dst, src),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((X86Inst::Simd(SimdInst::Vpbroadcast {
            is_256: true, elem: SimdElemWidth::Q64, dst, src_is_mem: false, src_reg: src,
            src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
        }), 5usize)),
{
    let b1 = code[off + 1]; let vr = dst >= 8u8; let vb = src >= 8u8;
    assert((b1 & 0x1fu8) == 2u8 && ((b1 & 0x80u8) == 0u8) == vr && ((b1 & 0x40u8) == 0u8) == false && ((b1 & 0x20u8) == 0u8) == vb) by (bit_vector)
        requires dst < 16u8, src < 16u8, vr == (dst >= 8u8), vb == (src >= 8u8),
            b1 == ((if dst < 8u8 { 0x80u8 } else { 0u8 }) | 0x40u8 | (if src < 8u8 { 0x20u8 } else { 0u8 }) | 0x02u8);
    assert(((0x7du8 & 0x80u8) != 0u8) == false && (((0x7du8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((0x7du8 & 0x04u8) != 0u8) == true && (0x7du8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex3_payload(code, off, rip, b1, 0x7du8, 2u8, vr, false, vb, false, 0u8, true, 1u8);
    lemma_modrm_reg_reg(code, off + 4, vr, false, vb, dst, src);
}

pub proof fn lemma_decode_vex3_vpbroadcastq_mem_base(
    code: Seq<u8>, off: int, rip: u64, dst: u8, base: u8, disp: i64, inst_len: usize,
)
    requires
        0 <= off && off + (inst_len as int) <= code.len(), code.len() <= usize::MAX as int,
        dst < 16u8, base < 8u8 && base != 4u8 && base != 5u8,
        code[off] == 0xc4u8, code[off + 1] == ((if dst < 8u8 { 0x80u8 } else { 0u8 }) | 0x62u8),
        code[off + 2] == 0x7du8, code[off + 3] == 0x59u8,
        (inst_len == 5usize && disp == 0i64 && code[off + 4] == spec_modrm_byte(0u8, dst, base))
        || (inst_len == 6usize && 0 <= disp && disp < 128 && code[off + 4] == spec_modrm_byte(1u8, dst, base) && code[off + 5] == (disp as u8))
        || (inst_len == 9usize && 0 <= disp && disp < 0x1_0000 && code[off + 4] == spec_modrm_byte(2u8, dst, base)
            && code[off + 5] == ((disp as u32) & 0xffu32) as u8 && code[off + 6] == (((disp as u32) >> 8u32) & 0xffu32) as u8
            && code[off + 7] == 0u8 && code[off + 8] == 0u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((X86Inst::Simd(SimdInst::Vpbroadcast {
            is_256: true, elem: SimdElemWidth::Q64, dst, src_is_mem: true, src_reg: 0u8,
            src_mem: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
        }), inst_len)),
{
    let b1 = code[off + 1]; let vr = dst >= 8u8;
    assert((b1 & 0x1fu8) == 2u8 && ((b1 & 0x80u8) == 0u8) == vr && ((b1 & 0x40u8) == 0u8) == false && ((b1 & 0x20u8) == 0u8) == false) by (bit_vector)
        requires dst < 16u8, vr == (dst >= 8u8), b1 == ((if dst < 8u8 { 0x80u8 } else { 0u8 }) | 0x62u8);
    assert(((0x7du8 & 0x80u8) != 0u8) == false && (((0x7du8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((0x7du8 & 0x04u8) != 0u8) == true && (0x7du8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex3_payload(code, off, rip, b1, 0x7du8, 2u8, vr, false, false, false, 0u8, true, 1u8);
    if inst_len == 5usize { lemma_modrm_base_disp0(code, off + 4, vr, false, false, dst, base); }
    else if inst_len == 6usize { lemma_modrm_base_disp8(code, off + 4, vr, false, false, dst, base, disp as i8); }
    else {
        let d32 = disp as u32;
        assert(((d32 >> 16u32) & 0xffu32) == 0u32 && ((d32 >> 24u32) & 0xffu32) == 0u32) by (bit_vector)
            requires d32 < 0x1_0000u32;
        lemma_sext_u32_small_eq(d32);
        lemma_modrm_base_disp32(code, off + 4, vr, false, false, dst, base, d32);
    }
}

pub proof fn lemma_step_vpbroadcastq_reg(
    code: Seq<u8>, code_base: u64, ext: ExtStepInput, s0: SpecConcreteState, dst: u8, src: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128, s0.ymm.len() == 512, dst < 16u8, src < 16u8,
        (s0.rip as int) >= (code_base as int), (s0.rip as int) < (code_base as int) + (code.len() as int),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip) == Some((X86Inst::Simd(SimdInst::Vpbroadcast {
            is_256: true, elem: SimdElemWidth::Q64, dst, src_is_mem: false, src_reg: src,
            src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
        }), 5usize)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs, s1.flags == s0.flags, s1.mem == s0.mem, s1.ymm.len() == 512,
        s1.ymm == spec_write_ymm_concrete(s0.ymm, dst, spec_eval_broadcast_concrete(SimdElemWidth::Q64, true, spec_read_ymm_concrete(s0.ymm, src))),
        s1.rip == s0.rip.wrapping_add(5u64), spec_perms_eq(s0, s1),
{
    let si = SimdInst::Vpbroadcast {
        is_256: true, elem: SimdElemWidth::Q64, dst, src_is_mem: false, src_reg: src,
        src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false },
    };
    let out = spec_eval_broadcast_concrete(SimdElemWidth::Q64, true, spec_read_ymm_concrete(s0.ymm, src));
    let ft = s0.rip.wrapping_add(5u64);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    assert(eval_simd_inst_spec(si, 5u64, s0) == Some((s1, obs))) by { reveal(eval_simd_inst_spec); };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, 5usize, s1, obs);
    s1
}

#[verifier::spinoff_prover]
pub proof fn lemma_step_vpbroadcastq_mem(
    code: Seq<u8>, code_base: u64, ext: ExtStepInput, s0: SpecConcreteState,
    inst_len: usize, dst: u8, base: u8, disp: i64, ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128, s0.ymm.len() == 512, dst < 16u8, base < 16u8,
        (s0.rip as int) >= (code_base as int), (s0.rip as int) < (code_base as int) + (code.len() as int),
        ea == spec_reg64(s0, base).wrapping_add(disp as u64),
        (ea as nat) + 8nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s0, ea, 8nat),
        spec_decode_x86_64(code, (s0.rip as int) - (code_base as int), s0.rip) == Some((X86Inst::Simd(SimdInst::Vpbroadcast {
            is_256: true, elem: SimdElemWidth::Q64, dst, src_is_mem: true, src_reg: 0u8,
            src_mem: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
        }), inst_len)),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs, s1.flags == s0.flags, s1.mem == s0.mem, s1.ymm.len() == 512,
        spec_ymm_4q(s1, dst, spec_read_u64_mem(s0.mem, ea), spec_read_u64_mem(s0.mem, ea),
            spec_read_u64_mem(s0.mem, ea), spec_read_u64_mem(s0.mem, ea)),
        forall|r: u8| r < 16u8 && r != dst ==> spec_ymm(s1, r) == spec_ymm(s0, r),
        s1.rip == s0.rip.wrapping_add(inst_len as u64), spec_perms_eq(s0, s1),
{
    let addr = MemAddr { base: Some(base), index: None, disp, rip_rel: false };
    let si = SimdInst::Vpbroadcast { is_256: true, elem: SimdElemWidth::Q64, dst, src_is_mem: true, src_reg: 0u8, src_mem: addr };
    let ft = s0.rip.wrapping_add(inst_len as u64);
    let v = spec_read_u64_mem(s0.mem, ea);
    let bs = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
    let out = spec_eval_broadcast_concrete(SimdElemWidth::Q64, true, bs);
    let s1 = SpecConcreteState { ymm: spec_write_ymm_concrete(s0.ymm, dst, out), rip: ft, ..s0 };
    let obs = SpecObs { mem_read: Some((ea, 8u8)), ..spec_obs_base(s0.rip, ft) };
    lemma_eval_addr_base_disp(s0, base, disp, ft);
    lemma_mem_bytes_readable_of_range(s0, ea, 8nat);
    assert(spec_read_mem_concrete(s0, ea, Width::W64) == Some(v)) by {
        reveal(spec_read_mem_concrete);
        assert(spec_mem_range_ok(s0.mem_readable, ea, Width::W64)) by {
            assert forall|k: int| 0 <= k < 8 implies #[trigger] s0.mem_readable[(ea + k) as u64] by {
                assert((ea + k) as u64 == ((ea as int) + k) as u64);
            };
        };
    };
    assert(eval_simd_inst_spec(si, inst_len as u64, s0) == Some((s1, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, inst_len, s1, obs);
    lemma_read_write_ymm_same(s0.ymm, dst, out);
    lemma_put_u64_le_eq_seq_q64(v, 0, bs);
    lemma_broadcast_q64_lanes(bs);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_ymm(s1, r) == spec_ymm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, dst, r, out);
    };
    s1
}

pub proof fn lemma_decode_vex3_vpermq_rr(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8, imm: u8)
    requires
        0 <= off && off + 6 <= code.len(), code.len() <= usize::MAX as int,
        8u8 <= dst && dst < 16u8, 8u8 <= src && src < 16u8,
        code[off] == 0xc4u8, code[off + 1] == 0x43u8, code[off + 2] == 0xfdu8, code[off + 3] == 0x00u8,
        code[off + 4] == spec_modrm_byte(3u8, dst, src), code[off + 5] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((X86Inst::Simd(SimdInst::SimdShuffleImm {
            op: SimdShuffleImmOp::Vpermq, is_256: true, dst, src_is_mem: false, src_reg: src,
            src_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false }, imm,
        }), 6usize)),
{
    assert((0x43u8 & 0x1fu8) == 3u8 && ((0x43u8 & 0x80u8) == 0u8) == true && ((0x43u8 & 0x40u8) == 0u8) == false && ((0x43u8 & 0x20u8) == 0u8) == true) by (bit_vector);
    assert(((0xfdu8 & 0x80u8) != 0u8) == true && (((0xfdu8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8 && ((0xfdu8 & 0x04u8) != 0u8) == true && (0xfdu8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex3_payload(code, off, rip, 0x43u8, 0xfdu8, 3u8, true, false, true, true, 0u8, true, 1u8);
    lemma_modrm_reg_reg(code, off + 4, true, false, true, dst, src);
}

pub proof fn lemma_decode_vex3_vextracti128_any_src(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8, imm: u8)
    requires
        0 <= off && off + 6 <= code.len(), code.len() <= usize::MAX as int, dst < 8u8, src < 16u8,
        code[off] == 0xc4u8, code[off + 1] == ((if src < 8u8 { 0x80u8 } else { 0u8 }) | 0x63u8),
        code[off + 2] == 0x7du8, code[off + 3] == 0x39u8,
        code[off + 4] == spec_modrm_byte(3u8, src, dst), code[off + 5] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((X86Inst::Simd(SimdInst::Vextracti128 {
            dst_is_mem: false, dst_reg: dst,
            dst_mem: MemAddr { base: None, index: None, disp: 0i64, rip_rel: false }, src, imm,
        }), 6usize)),
{
    let b1 = code[off + 1]; let vr = src >= 8u8;
    assert((b1 & 0x1fu8) == 3u8 && ((b1 & 0x80u8) == 0u8) == vr && ((b1 & 0x40u8) == 0u8) == false && ((b1 & 0x20u8) == 0u8) == false) by (bit_vector)
        requires src < 16u8, vr == (src >= 8u8), b1 == ((if src < 8u8 { 0x80u8 } else { 0u8 }) | 0x63u8);
    assert(((0x7du8 & 0x80u8) != 0u8) == false && (((0x7du8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8 && ((0x7du8 & 0x04u8) != 0u8) == true && (0x7du8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex3_payload(code, off, rip, b1, 0x7du8, 3u8, vr, false, false, false, 0u8, true, 1u8);
    lemma_modrm_reg_reg(code, off + 4, vr, false, false, src, dst);
}

pub proof fn lemma_decode_step_vmovq_from_xmm_reg(
    code: Seq<u8>, code_base: u64, ext: ExtStepInput, s0: SpecConcreteState, dst: u8, src: u8,
) -> (s1: SpecConcreteState)
    requires
        s0.regs.len() == 128, s0.ymm.len() == 512, dst < 16u8, src < 8u8,
        (s0.rip as int) >= (code_base as int), (s0.rip as int) - (code_base as int) + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        code[(s0.rip as int) - (code_base as int)] == 0xc4u8,
        code[(s0.rip as int) - (code_base as int) + 1] == (if dst < 8u8 { 0xe1u8 } else { 0xc1u8 }),
        code[(s0.rip as int) - (code_base as int) + 2] == 0xf9u8, code[(s0.rip as int) - (code_base as int) + 3] == 0x7eu8,
        code[(s0.rip as int) - (code_base as int) + 4] == spec_modrm_byte(3u8, src, dst),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128, spec_reg64(s1, dst) == spec_ymm_q64(s0, src, 0),
        forall|r: u8| r < 16u8 && r != dst ==> spec_reg64(s1, r) == spec_reg64(s0, r),
        s1.flags == s0.flags, s1.mem == s0.mem, s1.ymm == s0.ymm,
        s1.rip == s0.rip.wrapping_add(5u64), spec_perms_eq(s0, s1),
{
    let off = (s0.rip as int) - (code_base as int);
    let b1 = code[off + 1]; let vb = dst >= 8u8;
    assert((b1 & 0x1fu8) == 1u8 && ((b1 & 0x80u8) == 0u8) == false && ((b1 & 0x40u8) == 0u8) == false && ((b1 & 0x20u8) == 0u8) == vb) by (bit_vector)
        requires dst < 16u8, vb == (dst >= 8u8), b1 == (if dst < 8u8 { 0xe1u8 } else { 0xc1u8 });
    assert(((0xf9u8 & 0x80u8) != 0u8) == true && (((0xf9u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8 && ((0xf9u8 & 0x04u8) != 0u8) == false && (0xf9u8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex3_payload(code, off, s0.rip, b1, 0xf9u8, 1u8, false, false, vb, true, 0u8, false, 1u8);
    lemma_modrm_reg_reg(code, off + 4, false, false, vb, src, dst);
    let si = SimdInst::VmovqFromXmm { dst: RegOrMem::Reg(dst), src };
    let y = spec_read_ymm_concrete(s0.ymm, src);
    let v = spec_get_u64_le(y, 0);
    let ft = s0.rip.wrapping_add(5u64);
    let s1 = SpecConcreteState { regs: spec_write_reg_concrete(s0.regs, dst, Width::W64, true, v), rip: ft, ..s0 };
    let obs = spec_obs_base(s0.rip, ft);
    assert(eval_simd_inst_spec(si, 5u64, s0) == Some((s1, obs))) by { reveal(eval_simd_inst_spec); };
    lemma_step_bytes_simd(code, code_base, ext, s0, si, 5usize, s1, obs);
    lemma_write_reg_len(s0.regs, dst, Width::W64, true, v);
    lemma_read_write_reg64_same(s0.regs, dst, v);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(s0.regs, dst, r, Width::W64, true, v);
    };
    s1
}

// =========================================================================
// Section 3: Pure Poly1305 4-way algebraic math (zero large nonlinear_arith)
// =========================================================================

proof fn lemma_mul_add5_lhs(a0: int, a1: int, a2: int, a3: int, a4: int, b: int)
    ensures (a0 + a1 + a2 + a3 + a4) * b == a0 * b + a1 * b + a2 * b + a3 * b + a4 * b,
{
    lemma_mul_is_distributive_add(b, a0 + a1 + a2 + a3, a4);
    lemma_mul_is_distributive_add(b, a0 + a1 + a2, a3);
    lemma_mul_is_distributive_add(b, a0 + a1, a2);
    lemma_mul_is_distributive_add(b, a0, a1);
    lemma_mul_is_commutative(a0 + a1 + a2 + a3 + a4, b);
    lemma_mul_is_commutative(a0 + a1 + a2 + a3, b);
    lemma_mul_is_commutative(a0 + a1 + a2, b);
    lemma_mul_is_commutative(a0 + a1, b);
    lemma_mul_is_commutative(a0, b); lemma_mul_is_commutative(a1, b);
    lemma_mul_is_commutative(a2, b); lemma_mul_is_commutative(a3, b); lemma_mul_is_commutative(a4, b);
}

proof fn lemma_mul_add5_rhs(a: int, b0: int, b1: int, b2: int, b3: int, b4: int)
    ensures a * (b0 + b1 + b2 + b3 + b4) == a * b0 + a * b1 + a * b2 + a * b3 + a * b4,
{
    lemma_mul_is_distributive_add(a, b0 + b1 + b2 + b3, b4);
    lemma_mul_is_distributive_add(a, b0 + b1 + b2, b3);
    lemma_mul_is_distributive_add(a, b0 + b1, b2);
    lemma_mul_is_distributive_add(a, b0, b1);
}

proof fn lemma_mul_const_l(c: int, a: int, b: int)
    ensures (a * c) * b == (a * b) * c && a * (b * c) == (a * b) * c,
{
    lemma_mul_is_associative(a, c, b);
    lemma_mul_is_commutative(c, b);
    lemma_mul_is_associative(a, b, c);
}

proof fn lemma_mul_bound_u64(x: u64, y: u64)
    requires x < 0x0800_0000u64, y < 0x1400_0000u64,
    ensures (x as int) * (y as int) < 0x00a0_0000_0000_0000int && x.wrapping_mul(y) as int == (x as int) * (y as int),
{
    assert((x as int) * (y as int) < 0x00a0_0000_0000_0000int) by (nonlinear_arith)
        requires (x as int) < 0x0800_0000int, (y as int) < 0x1400_0000int;
}

pub proof fn lemma_unpack_block_16_eq(lo: u64, hi: u64)
    ensures ({
        let m = spec_unpack_16_limbs(lo, hi);
        spec_limb5_lt(m, 0x0400_0000u64) && spec_eval_limb5(m) == spec_block_val_16(lo, hi)
    }),
{
    lemma_poly1305_p_rels();
    let m0 = lo & 0x03ff_ffffu64; let m1 = (lo >> 26u64) & 0x03ff_ffffu64;
    let m2 = ((lo >> 52u64) | (hi << 12u64)) & 0x03ff_ffffu64;
    let m3 = (hi >> 14u64) & 0x03ff_ffffu64; let m4 = (hi >> 40u64) | 0x0100_0000u64;
    let lo_h = lo >> 52u64; let hi_l = hi & 0x3fffu64; let hi_h = hi >> 40u64;
    assert(
        m0 < 0x0400_0000u64 && m1 < 0x0400_0000u64 && m2 < 0x0400_0000u64 && m3 < 0x0400_0000u64 && m4 < 0x0400_0000u64
        && m2 == lo_h + (hi_l << 12u64) && m4 == hi_h + 0x0100_0000u64
        && (lo as int) == (m0 as int) + (m1 as int) * 0x0400_0000int + (lo_h as int) * 0x0010_0000_0000_0000int
        && (hi as int) == (hi_l as int) + (m3 as int) * 0x4000int + (hi_h as int) * 0x0100_0000_0000int
        && ((hi_l << 12u64) as int) == (hi_l as int) * 4096int
    ) by (bit_vector)
        requires
            m0 == (lo & 0x03ff_ffffu64), m1 == ((lo >> 26u64) & 0x03ff_ffffu64),
            m2 == (((lo >> 52u64) | (hi << 12u64)) & 0x03ff_ffffu64),
            m3 == ((hi >> 14u64) & 0x03ff_ffffu64), m4 == ((hi >> 40u64) | 0x0100_0000u64),
            lo_h == (lo >> 52u64), hi_l == (hi & 0x3fffu64), hi_h == (hi >> 40u64);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mul5_lane_correct(h: Limb5, r: Limb5)
    requires spec_limb5_lt(h, 0x0800_0000u64), spec_limb5_lt(r, 0x0400_0000u64),
    ensures ({
        let d = spec_mul5_lane(h, r);
        let p = spec_poly1305_p() as int;
        spec_limb5_lt(d, 0x0380_0000_0000_0000u64) && spec_eval_limb5(d) % p == (spec_eval_limb5(h) * spec_eval_limb5(r)) % p
    }),
{
    lemma_poly1305_p_rels();
    let (h0, h1, h2, h3, h4) = h;
    let (r0, r1, r2, r3, r4) = r;
    let s1 = (r1 * 5u64) as u64; let s2 = (r2 * 5u64) as u64;
    let s3 = (r3 * 5u64) as u64; let s4 = (r4 * 5u64) as u64;
    lemma_mul_bound_u64(h0, r0); lemma_mul_bound_u64(h4, s1); lemma_mul_bound_u64(h3, s2); lemma_mul_bound_u64(h2, s3); lemma_mul_bound_u64(h1, s4);
    lemma_mul_bound_u64(h1, r0); lemma_mul_bound_u64(h0, r1); lemma_mul_bound_u64(h4, s2); lemma_mul_bound_u64(h3, s3); lemma_mul_bound_u64(h2, s4);
    lemma_mul_bound_u64(h2, r0); lemma_mul_bound_u64(h1, r1); lemma_mul_bound_u64(h0, r2); lemma_mul_bound_u64(h4, s3); lemma_mul_bound_u64(h3, s4);
    lemma_mul_bound_u64(h3, r0); lemma_mul_bound_u64(h2, r1); lemma_mul_bound_u64(h1, r2); lemma_mul_bound_u64(h0, r3); lemma_mul_bound_u64(h4, s4);
    lemma_mul_bound_u64(h4, r0); lemma_mul_bound_u64(h3, r1); lemma_mul_bound_u64(h2, r2); lemma_mul_bound_u64(h1, r3); lemma_mul_bound_u64(h0, r4);
    let d = spec_mul5_lane(h, r);
    let a0 = h0 as int; let a1 = h1 as int; let a2 = h2 as int; let a3 = h3 as int; let a4 = h4 as int;
    let q0 = r0 as int; let q1 = r1 as int; let q2 = r2 as int; let q3 = r3 as int; let q4 = r4 as int;
    let b1 = spec_poly1305_b1(); let b2 = spec_poly1305_b2(); let b3 = spec_poly1305_b3(); let b4 = spec_poly1305_b4();
    let p = spec_poly1305_p() as int;
    let rv = spec_eval_limb5(r);
    lemma_mul_add5_lhs(a0, a1 * b1, a2 * b2, a3 * b3, a4 * b4, rv);
    lemma_mul_const_l(b1, a1, rv); lemma_mul_const_l(b2, a2, rv); lemma_mul_const_l(b3, a3, rv); lemma_mul_const_l(b4, a4, rv);
    lemma_mul_add5_rhs(a0, q0, q1 * b1, q2 * b2, q3 * b3, q4 * b4);
    lemma_mul_add5_rhs(a1, q0, q1 * b1, q2 * b2, q3 * b3, q4 * b4);
    lemma_mul_add5_rhs(a2, q0, q1 * b1, q2 * b2, q3 * b3, q4 * b4);
    lemma_mul_add5_rhs(a3, q0, q1 * b1, q2 * b2, q3 * b3, q4 * b4);
    lemma_mul_add5_rhs(a4, q0, q1 * b1, q2 * b2, q3 * b3, q4 * b4);
    lemma_mul_const_l(b1, a0, q1); lemma_mul_const_l(b2, a0, q2); lemma_mul_const_l(b3, a0, q3); lemma_mul_const_l(b4, a0, q4);
    lemma_mul_const_l(b1, a1, q1); lemma_mul_const_l(b2, a1, q2); lemma_mul_const_l(b3, a1, q3); lemma_mul_const_l(b4, a1, q4);
    lemma_mul_const_l(b1, a2, q1); lemma_mul_const_l(b2, a2, q2); lemma_mul_const_l(b3, a2, q3); lemma_mul_const_l(b4, a2, q4);
    lemma_mul_const_l(b1, a3, q1); lemma_mul_const_l(b2, a3, q2); lemma_mul_const_l(b3, a3, q3); lemma_mul_const_l(b4, a3, q4);
    lemma_mul_const_l(b1, a4, q1); lemma_mul_const_l(b2, a4, q2); lemma_mul_const_l(b3, a4, q3); lemma_mul_const_l(b4, a4, q4);
    lemma_mul_const_l(5, a1, q4); lemma_mul_const_l(5, a2, q3); lemma_mul_const_l(5, a3, q2); lemma_mul_const_l(5, a4, q1);
    lemma_mul_const_l(5, a2, q4); lemma_mul_const_l(5, a3, q3); lemma_mul_const_l(5, a4, q2);
    lemma_mul_const_l(5, a3, q4); lemma_mul_const_l(5, a4, q3); lemma_mul_const_l(5, a4, q4);
    let hi = (a1 * q4 + a2 * q3 + a3 * q2 + a4 * q1) + (a2 * q4 + a3 * q3 + a4 * q2) * b1
        + (a3 * q4 + a4 * q3) * b2 + (a4 * q4) * b3;
    assert(0x0100_0000_0000_0000_0000_0000_0000int * 0x0400_0000int == (spec_poly1305_p() as int) + 5int) by (compute_only);
    assert(b4 * b1 == p + 5int);
    assert(spec_eval_limb5(h) * rv == spec_eval_limb5(d) + hi * p);
    lemma_mod_multiples_vanish(hi, spec_eval_limb5(d), p);
    lemma_mul_is_commutative(hi, p);
}

#[verifier::spinoff_prover]
pub proof fn lemma_lazy_carry5_correct(d: Limb5)
    requires spec_limb5_lt(d, 0x0400_0000_0000_0000u64),
    ensures ({
        let h = spec_lazy_carry5(d);
        let p = spec_poly1305_p() as int;
        h.0 < 0x0400_0000u64 && h.1 < 0x0800_0000u64 && h.2 < 0x0400_0000u64
            && h.3 < 0x0400_0000u64 && h.4 < 0x0400_0000u64
            && spec_eval_limb5(h) % p == spec_eval_limb5(d) % p
    }),
{
    lemma_poly1305_p_rels();
    let (d0, d1, d2, d3, d4) = d;
    let m: u64 = 0x03ff_ffffu64;
    let c0 = d0 >> 26u64; let h0a = d0 & m;
    let d1a = d1.wrapping_add(c0); let c1 = d1a >> 26u64; let h1a = d1a & m;
    let d2a = d2.wrapping_add(c1); let c2 = d2a >> 26u64; let h2 = d2a & m;
    let d3a = d3.wrapping_add(c2); let c3 = d3a >> 26u64; let h3 = d3a & m;
    let d4a = d4.wrapping_add(c3); let c4 = d4a >> 26u64; let h4 = d4a & m;
    let c4_5 = (c4 << 2u64).wrapping_add(c4);
    let h0b = h0a.wrapping_add(c4_5); let c0b = h0b >> 26u64; let h0 = h0b & m;
    let h1 = h1a.wrapping_add(c0b);
    assert(
        d0 as int == (h0a as int) + (c0 as int) * 0x0400_0000int && h0a < 0x0400_0000u64 && c0 < 0x0000_0001_0000_0000u64
        && d1a as int == (d1 as int) + (c0 as int)
        && d1a as int == (h1a as int) + (c1 as int) * 0x0400_0000int && h1a < 0x0400_0000u64 && c1 < 0x0000_0002_0000_0000u64
        && d2a as int == (d2 as int) + (c1 as int)
        && d2a as int == (h2 as int) + (c2 as int) * 0x0400_0000int && h2 < 0x0400_0000u64 && c2 < 0x0000_0002_0000_0000u64
        && d3a as int == (d3 as int) + (c2 as int)
        && d3a as int == (h3 as int) + (c3 as int) * 0x0400_0000int && h3 < 0x0400_0000u64 && c3 < 0x0000_0002_0000_0000u64
        && d4a as int == (d4 as int) + (c3 as int)
        && d4a as int == (h4 as int) + (c4 as int) * 0x0400_0000int && h4 < 0x0400_0000u64 && c4 < 0x0000_0002_0000_0000u64
        && c4_5 as int == (c4 as int) * 5int && h0b as int == (h0a as int) + (c4_5 as int)
        && h0b as int == (h0 as int) + (c0b as int) * 0x0400_0000int && h0 < 0x0400_0000u64 && c0b < 0x0400_0000u64
        && h1 as int == (h1a as int) + (c0b as int) && h1 < 0x0800_0000u64
    ) by (bit_vector)
        requires
            d0 < 0x0400_0000_0000_0000u64, d1 < 0x0400_0000_0000_0000u64, d2 < 0x0400_0000_0000_0000u64,
            d3 < 0x0400_0000_0000_0000u64, d4 < 0x0400_0000_0000_0000u64, m == 0x03ff_ffffu64,
            c0 == (d0 >> 26u64), h0a == (d0 & m), d1a == d1.wrapping_add(c0), c1 == (d1a >> 26u64), h1a == (d1a & m),
            d2a == d2.wrapping_add(c1), c2 == (d2a >> 26u64), h2 == (d2a & m),
            d3a == d3.wrapping_add(c2), c3 == (d3a >> 26u64), h3 == (d3a & m),
            d4a == d4.wrapping_add(c3), c4 == (d4a >> 26u64), h4 == (d4a & m),
            c4_5 == (c4 << 2u64).wrapping_add(c4), h0b == h0a.wrapping_add(c4_5),
            c0b == (h0b >> 26u64), h0 == (h0b & m), h1 == h1a.wrapping_add(c0b);
    let p = spec_poly1305_p() as int;
    assert(spec_eval_limb5(d) == spec_eval_limb5((h0, h1, h2, h3, h4)) + (c4 as int) * p);
    lemma_mod_multiples_vanish(c4 as int, spec_eval_limb5((h0, h1, h2, h3, h4)), p);
    lemma_mul_is_commutative(c4 as int, p);
}

proof fn lemma_block16_u32_eq_u64(data: Seq<u8>, dsub: Seq<u8>, o: int)
    requires
        0 <= o && o + 16 <= dsub.len() && dsub.len() <= data.len(),
        forall|i: int| 0 <= i < dsub.len() ==> dsub[i] == data[i],
    ensures
        (spec_read_u32_le(dsub, o) as int)
            + (spec_read_u32_le(dsub, o + 4) as int) * 0x1_0000_0000int
            + (spec_read_u32_le(dsub, o + 8) as int) * 0x1_0000_0000_0000_0000int
            + (spec_read_u32_le(dsub, o + 12) as int) * 0x1_0000_0000_0000_0000_0000_0000int
            + 0x0100_0000int * spec_poly1305_b4()
            == spec_block_val_16(spec_read_u64_le(data, o), spec_read_u64_le(data, o + 8)),
{
    assert({
        let t0 = spec_read_u32_le(dsub, o) as u64; let t1 = spec_read_u32_le(dsub, o + 4) as u64;
        let t2 = spec_read_u32_le(dsub, o + 8) as u64; let t3 = spec_read_u32_le(dsub, o + 12) as u64;
        let lo = spec_read_u64_le(data, o); let hi = spec_read_u64_le(data, o + 8);
        (lo as int) == (t0 as int) + (t1 as int) * 0x1_0000_0000int
            && (hi as int) == (t2 as int) + (t3 as int) * 0x1_0000_0000int
    }) by {
        reveal(spec_read_u64_le);
        let t0 = spec_read_u32_le(dsub, o) as u64; let t1 = spec_read_u32_le(dsub, o + 4) as u64;
        let t2 = spec_read_u32_le(dsub, o + 8) as u64; let t3 = spec_read_u32_le(dsub, o + 12) as u64;
        let lo = spec_read_u64_le(data, o); let hi = spec_read_u64_le(data, o + 8);
        let d0 = data[o]; let d1 = data[o + 1]; let d2 = data[o + 2]; let d3 = data[o + 3];
        let d4 = data[o + 4]; let d5 = data[o + 5]; let d6 = data[o + 6]; let d7 = data[o + 7];
        let d8 = data[o + 8]; let d9 = data[o + 9]; let d10 = data[o + 10]; let d11 = data[o + 11];
        let d12 = data[o + 12]; let d13 = data[o + 13]; let d14 = data[o + 14]; let d15 = data[o + 15];
        assert((lo as int) == (t0 as int) + (t1 as int) * 0x1_0000_0000int
            && (hi as int) == (t2 as int) + (t3 as int) * 0x1_0000_0000int) by (bit_vector)
            requires
                lo == ((d0 as u64) | ((d1 as u64) << 8u64) | ((d2 as u64) << 16u64) | ((d3 as u64) << 24u64)
                    | ((d4 as u64) << 32u64) | ((d5 as u64) << 40u64) | ((d6 as u64) << 48u64) | ((d7 as u64) << 56u64)),
                hi == ((d8 as u64) | ((d9 as u64) << 8u64) | ((d10 as u64) << 16u64) | ((d11 as u64) << 24u64)
                    | ((d12 as u64) << 32u64) | ((d13 as u64) << 40u64) | ((d14 as u64) << 48u64) | ((d15 as u64) << 56u64)),
                t0 == (((d0 as u32) | ((d1 as u32) << 8u32) | ((d2 as u32) << 16u32) | ((d3 as u32) << 24u32)) as u64),
                t1 == (((d4 as u32) | ((d5 as u32) << 8u32) | ((d6 as u32) << 16u32) | ((d7 as u32) << 24u32)) as u64),
                t2 == (((d8 as u32) | ((d9 as u32) << 8u32) | ((d10 as u32) << 16u32) | ((d11 as u32) << 24u32)) as u64),
                t3 == (((d12 as u32) | ((d13 as u32) << 8u32) | ((d14 as u32) << 16u32) | ((d15 as u32) << 24u32)) as u64);
    };
}

proof fn lemma_horner_4_blocks(e0: int, b0: int, b1: int, b2: int, b3: int, rv: int)
    ensures ({
        let c1 = (e0 + b0) * rv; let c2 = (c1 + b1) * rv; let c3 = (c2 + b2) * rv; let c4 = (c3 + b3) * rv;
        let r2 = rv * rv; let r3 = r2 * rv; let r4 = r2 * r2;
        c4 == (e0 + b0) * r4 + b1 * r3 + b2 * r2 + b3 * rv
    }),
{
    let c1 = (e0 + b0) * rv; let c2 = (c1 + b1) * rv; let c3 = (c2 + b2) * rv;
    let r2 = rv * rv; let r3 = r2 * rv;
    lemma_mul_is_distributive_add(rv, c1, b1); lemma_mul_is_commutative(c1 + b1, rv); lemma_mul_is_commutative(c1, rv); lemma_mul_is_commutative(b1, rv);
    lemma_mul_is_associative(e0 + b0, rv, rv);
    lemma_mul_is_distributive_add(rv, c2, b2); lemma_mul_is_commutative(c2 + b2, rv); lemma_mul_is_commutative(c2, rv); lemma_mul_is_commutative(b2, rv);
    lemma_mul_is_distributive_add(rv, (e0 + b0) * r2, b1 * rv); lemma_mul_is_commutative((e0 + b0) * r2 + b1 * rv, rv);
    lemma_mul_is_commutative((e0 + b0) * r2, rv); lemma_mul_is_commutative(b1 * rv, rv);
    lemma_mul_is_associative(e0 + b0, r2, rv); lemma_mul_is_associative(b1, rv, rv);
    lemma_mul_is_distributive_add(rv, c3, b3); lemma_mul_is_commutative(c3 + b3, rv); lemma_mul_is_commutative(c3, rv); lemma_mul_is_commutative(b3, rv);
    lemma_mul_is_distributive_add(rv, (e0 + b0) * r3 + b1 * r2, b2 * rv);
    lemma_mul_is_distributive_add(rv, (e0 + b0) * r3, b1 * r2);
    lemma_mul_is_commutative((e0 + b0) * r3 + b1 * r2 + b2 * rv, rv);
    lemma_mul_is_commutative((e0 + b0) * r3 + b1 * r2, rv);
    lemma_mul_is_commutative((e0 + b0) * r3, rv); lemma_mul_is_commutative(b1 * r2, rv); lemma_mul_is_commutative(b2 * rv, rv);
    lemma_mul_is_associative(e0 + b0, r3, rv); lemma_mul_is_associative(b1, r2, rv); lemma_mul_is_associative(b2, rv, rv);
    lemma_mul_is_associative(r2, rv, rv);
}

proof fn lemma_step_one_block_mod(h: Limb5, r: Limb5, data: Seq<u8>, dsub: Seq<u8>, o: int) -> (nh: Limb5)
    requires
        spec_limb5_lt(h, 0x0800_0000u64), spec_limb5_lt(r, 0x0400_0000u64),
        0 <= o && o + 16 <= dsub.len() && dsub.len() <= data.len(),
        forall|i: int| 0 <= i < dsub.len() ==> dsub[i] == data[i],
    ensures
        nh == spec_poly1305_block_step(
            h.0, h.1, h.2, h.3, h.4, r.0, r.1, r.2, r.3, r.4,
            spec_read_u32_le(dsub, o) as u64, spec_read_u32_le(dsub, o + 4) as u64,
            spec_read_u32_le(dsub, o + 8) as u64, spec_read_u32_le(dsub, o + 12) as u64, 0x0100_0000u64,
        ),
        spec_limb5_lt(nh, 0x0800_0000u64),
        spec_eval_limb5(nh) % (spec_poly1305_p() as int)
            == ((spec_eval_limb5(h) + spec_block_val_16(spec_read_u64_le(data, o), spec_read_u64_le(data, o + 8)))
                * spec_eval_limb5(r)) % (spec_poly1305_p() as int),
{
    lemma_block16_u32_eq_u64(data, dsub, o);
    let t0 = spec_read_u32_le(dsub, o) as u64; let t1 = spec_read_u32_le(dsub, o + 4) as u64;
    let t2 = spec_read_u32_le(dsub, o + 8) as u64; let t3 = spec_read_u32_le(dsub, o + 12) as u64;
    lemma_poly1305_block_step_mod(h.0, h.1, h.2, h.3, h.4, r.0, r.1, r.2, r.3, r.4, t0, t1, t2, t3, 0x0100_0000u64);
    spec_poly1305_block_step(h.0, h.1, h.2, h.3, h.4, r.0, r.1, r.2, r.3, r.4, t0, t1, t2, t3, 0x0100_0000u64)
}

#[verifier::spinoff_prover]
pub proof fn lemma_blocks_from_step_4(h_in: Limb5, r: Limb5, data: Seq<u8>, pos: nat)
    requires spec_limb5_lt(h_in, 0x0800_0000u64), spec_limb5_lt(r, 0x0400_0000u64), pos + 64 <= data.len(),
    ensures ({
        let p = spec_poly1305_p() as int;
        let rv = spec_eval_limb5(r);
        let b0 = spec_block_val_16(spec_read_u64_le(data, pos as int), spec_read_u64_le(data, (pos + 8) as int));
        let b1 = spec_block_val_16(spec_read_u64_le(data, (pos + 16) as int), spec_read_u64_le(data, (pos + 24) as int));
        let b2 = spec_block_val_16(spec_read_u64_le(data, (pos + 32) as int), spec_read_u64_le(data, (pos + 40) as int));
        let b3 = spec_block_val_16(spec_read_u64_le(data, (pos + 48) as int), spec_read_u64_le(data, (pos + 56) as int));
        let h1 = spec_poly1305_blocks_from(h_in, r.0, r.1, r.2, r.3, r.4, data.subrange(0, (pos + 64) as int), 0x0100_0000u64, pos);
        let r2 = rv * rv; let r3 = r2 * rv; let r4 = r2 * r2;
        spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_eval_limb5(h1) % p == ((spec_eval_limb5(h_in) + b0) * r4 + b1 * r3 + b2 * r2 + b3 * rv) % p
    }),
{
    lemma_poly1305_p_rels();
    let p = spec_poly1305_p() as int;
    let dsub = data.subrange(0, (pos + 64) as int);
    let rv = spec_eval_limb5(r);
    let s1 = lemma_step_one_block_mod(h_in, r, data, dsub, pos as int);
    let s2 = lemma_step_one_block_mod(s1, r, data, dsub, (pos + 16) as int);
    let s3 = lemma_step_one_block_mod(s2, r, data, dsub, (pos + 32) as int);
    let s4 = lemma_step_one_block_mod(s3, r, data, dsub, (pos + 48) as int);
    assert(spec_poly1305_blocks_from(h_in, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos) == s4) by {
        assert(spec_poly1305_blocks_from(h_in, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos)
            == spec_poly1305_blocks_from(s1, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 16));
        assert(spec_poly1305_blocks_from(s1, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 16)
            == spec_poly1305_blocks_from(s2, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 32));
        assert(spec_poly1305_blocks_from(s2, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 32)
            == spec_poly1305_blocks_from(s3, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 48));
        assert(spec_poly1305_blocks_from(s3, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 48)
            == spec_poly1305_blocks_from(s4, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 64));
        assert(spec_poly1305_blocks_from(s4, r.0, r.1, r.2, r.3, r.4, dsub, 0x0100_0000u64, pos + 64) == s4);
    };
    let b0 = spec_block_val_16(spec_read_u64_le(data, pos as int), spec_read_u64_le(data, (pos + 8) as int));
    let b1 = spec_block_val_16(spec_read_u64_le(data, (pos + 16) as int), spec_read_u64_le(data, (pos + 24) as int));
    let b2 = spec_block_val_16(spec_read_u64_le(data, (pos + 32) as int), spec_read_u64_le(data, (pos + 40) as int));
    let b3 = spec_block_val_16(spec_read_u64_le(data, (pos + 48) as int), spec_read_u64_le(data, (pos + 56) as int));
    let e0 = spec_eval_limb5(h_in); let e1 = spec_eval_limb5(s1);
    let e2 = spec_eval_limb5(s2); let e3 = spec_eval_limb5(s3); let e4 = spec_eval_limb5(s4);
    let c1 = (e0 + b0) * rv; let c2 = (c1 + b1) * rv; let c3 = (c2 + b2) * rv; let c4 = (c3 + b3) * rv;
    lemma_add_mod_noop(e1, b1, p); lemma_add_mod_noop(c1, b1, p); lemma_mul_mod_noop(e1 + b1, rv, p); lemma_mul_mod_noop(c1 + b1, rv, p);
    lemma_add_mod_noop(e2, b2, p); lemma_add_mod_noop(c2, b2, p); lemma_mul_mod_noop(e2 + b2, rv, p); lemma_mul_mod_noop(c2 + b2, rv, p);
    lemma_add_mod_noop(e3, b3, p); lemma_add_mod_noop(c3, b3, p); lemma_mul_mod_noop(e3 + b3, rv, p); lemma_mul_mod_noop(c3 + b3, rv, p);
    lemma_horner_4_blocks(e0, b0, b1, b2, b3, rv);
}

proof fn lemma_horner_4way_alg(
    x0: int, x1: int, x2: int, x3: int,
    y0: int, y1: int, y2: int, y3: int,
    r: int, r2: int, r3: int, r4: int,
)
    requires r2 == r * r, r3 == r2 * r, r4 == r2 * r2,
    ensures
        (x0 * r4 + y0) * r4 + (x1 * r4 + y1) * r3 + (x2 * r4 + y2) * r2 + (x3 * r4 + y3) * r
            == (x0 * r4 + x1 * r3 + x2 * r2 + x3 * r) * r4 + (y0 * r4 + y1 * r3 + y2 * r2 + y3 * r),
{
    lemma_mul_is_distributive_add(r4, x0 * r4, y0); lemma_mul_is_commutative(x0 * r4 + y0, r4); lemma_mul_is_commutative(x0 * r4, r4); lemma_mul_is_commutative(y0, r4);
    lemma_mul_is_distributive_add(r3, x1 * r4, y1); lemma_mul_is_commutative(x1 * r4 + y1, r3); lemma_mul_is_commutative(x1 * r4, r3); lemma_mul_is_commutative(y1, r3);
    lemma_mul_is_distributive_add(r2, x2 * r4, y2); lemma_mul_is_commutative(x2 * r4 + y2, r2); lemma_mul_is_commutative(x2 * r4, r2); lemma_mul_is_commutative(y2, r2);
    lemma_mul_is_distributive_add(r, x3 * r4, y3); lemma_mul_is_commutative(x3 * r4 + y3, r); lemma_mul_is_commutative(x3 * r4, r); lemma_mul_is_commutative(y3, r);
    lemma_mul_const_l(r4, x1, r3); lemma_mul_const_l(r4, x2, r2); lemma_mul_const_l(r4, x3, r);
    lemma_mul_is_distributive_add(r4, x0 * r4 + x1 * r3 + x2 * r2, x3 * r);
    lemma_mul_is_distributive_add(r4, x0 * r4 + x1 * r3, x2 * r2);
    lemma_mul_is_distributive_add(r4, x0 * r4, x1 * r3);
    lemma_mul_is_commutative(x0 * r4 + x1 * r3 + x2 * r2 + x3 * r, r4);
    lemma_mul_is_commutative(x0 * r4 + x1 * r3 + x2 * r2, r4);
    lemma_mul_is_commutative(x0 * r4 + x1 * r3, r4);
    lemma_mul_is_commutative(x1 * r3, r4); lemma_mul_is_commutative(x2 * r2, r4); lemma_mul_is_commutative(x3 * r, r4);
}

proof fn lemma_lane_mul_add_carry_mod(h: Limb5, m: Limb5, r4_l: Limb5, r4: int)
    requires
        spec_limb5_lt(h, 0x0800_0000u64), spec_limb5_lt(m, 0x0400_0000u64), spec_limb5_lt(r4_l, 0x0400_0000u64),
        spec_eval_limb5(r4_l) % (spec_poly1305_p() as int) == r4 % (spec_poly1305_p() as int),
    ensures ({
        let n = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h, r4_l), m));
        let p = spec_poly1305_p() as int;
        spec_limb5_lt(n, 0x0800_0000u64)
            && spec_eval_limb5(n) % p == (spec_eval_limb5(h) * r4 + spec_eval_limb5(m)) % p
    }),
{
    lemma_poly1305_p_rels();
    let p = spec_poly1305_p() as int;
    let d = spec_mul5_lane(h, r4_l);
    lemma_mul5_lane_correct(h, r4_l);
    let a = spec_add_limb5(d, m);
    lemma_lazy_carry5_correct(a);
    let x = spec_eval_limb5(h); let y = spec_eval_limb5(m);
    lemma_mul_mod_noop(x, spec_eval_limb5(r4_l), p); lemma_mul_mod_noop(x, r4, p);
    lemma_add_mod_noop(spec_eval_limb5(d), y, p); lemma_add_mod_noop(x * r4, y, p);
}

#[verifier::spinoff_prover]
pub proof fn lemma_4way_step_congruence(
    h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
    m0: Limb5, m1: Limb5, m2: Limb5, m3: Limb5,
    r4_l: Limb5, r_val: int, acc_prev: int,
)
    requires
        spec_limb5_lt(h0, 0x0800_0000u64), spec_limb5_lt(h1, 0x0800_0000u64),
        spec_limb5_lt(h2, 0x0800_0000u64), spec_limb5_lt(h3, 0x0800_0000u64),
        spec_limb5_lt(m0, 0x0400_0000u64), spec_limb5_lt(m1, 0x0400_0000u64),
        spec_limb5_lt(m2, 0x0400_0000u64), spec_limb5_lt(m3, 0x0400_0000u64),
        spec_limb5_lt(r4_l, 0x0400_0000u64),
        spec_eval_limb5(r4_l) % (spec_poly1305_p() as int) == ((r_val * r_val) * (r_val * r_val)) % (spec_poly1305_p() as int),
        spec_4lane_fold_val(h0, h1, h2, h3, r_val) % (spec_poly1305_p() as int) == acc_prev % (spec_poly1305_p() as int),
    ensures ({
        let n0 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h0, r4_l), m0));
        let n1 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h1, r4_l), m1));
        let n2 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h2, r4_l), m2));
        let n3 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h3, r4_l), m3));
        let p = spec_poly1305_p() as int;
        let r2 = r_val * r_val; let r3 = r2 * r_val; let r4 = r2 * r2;
        spec_limb5_lt(n0, 0x0800_0000u64) && spec_limb5_lt(n1, 0x0800_0000u64)
            && spec_limb5_lt(n2, 0x0800_0000u64) && spec_limb5_lt(n3, 0x0800_0000u64)
            && spec_4lane_fold_val(n0, n1, n2, n3, r_val) % p
                == ((acc_prev + spec_eval_limb5(m0)) * r4 + spec_eval_limb5(m1) * r3
                    + spec_eval_limb5(m2) * r2 + spec_eval_limb5(m3) * r_val) % p
    }),
{
    lemma_poly1305_p_rels();
    let p = spec_poly1305_p() as int;
    let r2 = r_val * r_val; let r3 = r2 * r_val; let r4 = r2 * r2;
    lemma_lane_mul_add_carry_mod(h0, m0, r4_l, r4);
    lemma_lane_mul_add_carry_mod(h1, m1, r4_l, r4);
    lemma_lane_mul_add_carry_mod(h2, m2, r4_l, r4);
    lemma_lane_mul_add_carry_mod(h3, m3, r4_l, r4);
    let n0 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h0, r4_l), m0));
    let n1 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h1, r4_l), m1));
    let n2 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h2, r4_l), m2));
    let n3 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h3, r4_l), m3));
    let x0 = spec_eval_limb5(h0); let x1 = spec_eval_limb5(h1);
    let x2 = spec_eval_limb5(h2); let x3 = spec_eval_limb5(h3);
    let y0 = spec_eval_limb5(m0); let y1 = spec_eval_limb5(m1);
    let y2 = spec_eval_limb5(m2); let y3 = spec_eval_limb5(m3);
    let t0 = x0 * r4 + y0; let t1 = x1 * r4 + y1; let t2 = x2 * r4 + y2; let t3 = x3 * r4 + y3;
    lemma_mul_mod_noop(spec_eval_limb5(n0), r4, p); lemma_mul_mod_noop(t0, r4, p);
    lemma_mul_mod_noop(spec_eval_limb5(n1), r3, p); lemma_mul_mod_noop(t1, r3, p);
    lemma_mul_mod_noop(spec_eval_limb5(n2), r2, p); lemma_mul_mod_noop(t2, r2, p);
    lemma_mul_mod_noop(spec_eval_limb5(n3), r_val, p); lemma_mul_mod_noop(t3, r_val, p);
    lemma_mod_adds(spec_eval_limb5(n0) * r4, spec_eval_limb5(n1) * r3, p); lemma_mod_adds(t0 * r4, t1 * r3, p);
    lemma_mod_adds(spec_eval_limb5(n2) * r2, spec_eval_limb5(n3) * r_val, p); lemma_mod_adds(t2 * r2, t3 * r_val, p);
    lemma_mod_adds(spec_eval_limb5(n0) * r4 + spec_eval_limb5(n1) * r3, spec_eval_limb5(n2) * r2 + spec_eval_limb5(n3) * r_val, p);
    lemma_mod_adds(t0 * r4 + t1 * r3, t2 * r2 + t3 * r_val, p);
    lemma_horner_4way_alg(x0, x1, x2, x3, y0, y1, y2, y3, r_val, r2, r3, r4);
    let fold_old = spec_4lane_fold_val(h0, h1, h2, h3, r_val);
    let m_tail = y0 * r4 + y1 * r3 + y2 * r2 + y3 * r_val;
    lemma_mul_mod_noop(fold_old, r4, p); lemma_mul_mod_noop(acc_prev, r4, p);
    lemma_add_mod_noop(fold_old * r4, m_tail, p); lemma_add_mod_noop(acc_prev * r4, m_tail, p);
    lemma_mul_is_distributive_add(r4, acc_prev, y0);
    lemma_mul_is_commutative(acc_prev + y0, r4); lemma_mul_is_commutative(acc_prev, r4); lemma_mul_is_commutative(y0, r4);
}

#[verifier::spinoff_prover]
pub proof fn lemma_4way_final_fold_congruence(
    h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
    r4_l: Limb5, r3_l: Limb5, r2_l: Limb5, r1_l: Limb5,
)
    requires
        spec_limb5_lt(h0, 0x0800_0000u64), spec_limb5_lt(h1, 0x0800_0000u64),
        spec_limb5_lt(h2, 0x0800_0000u64), spec_limb5_lt(h3, 0x0800_0000u64),
        spec_limb5_lt(r4_l, 0x0400_0000u64), spec_limb5_lt(r3_l, 0x0400_0000u64),
        spec_limb5_lt(r2_l, 0x0400_0000u64), spec_limb5_lt(r1_l, 0x0400_0000u64),
        ({
            let rv = spec_eval_limb5(r1_l);
            let p = spec_poly1305_p() as int;
            spec_eval_limb5(r2_l) % p == (rv * rv) % p
                && spec_eval_limb5(r3_l) % p == (rv * rv * rv) % p
                && spec_eval_limb5(r4_l) % p == ((rv * rv) * (rv * rv)) % p
        }),
    ensures ({
        let d0 = spec_mul5_lane(h0, r4_l); let d1 = spec_mul5_lane(h1, r3_l);
        let d2 = spec_mul5_lane(h2, r2_l); let d3 = spec_mul5_lane(h3, r1_l);
        let s: Limb5 = (
            (d0.0.wrapping_add(d2.0)).wrapping_add(d1.0.wrapping_add(d3.0)),
            (d0.1.wrapping_add(d2.1)).wrapping_add(d1.1.wrapping_add(d3.1)),
            (d0.2.wrapping_add(d2.2)).wrapping_add(d1.2.wrapping_add(d3.2)),
            (d0.3.wrapping_add(d2.3)).wrapping_add(d1.3.wrapping_add(d3.3)),
            (d0.4.wrapping_add(d2.4)).wrapping_add(d1.4.wrapping_add(d3.4)),
        );
        let p = spec_poly1305_p() as int;
        spec_limb5_lt(s, 0x1000_0000_0000_0000u64)
            && spec_eval_limb5(s) % p == spec_4lane_fold_val(h0, h1, h2, h3, spec_eval_limb5(r1_l)) % p
    }),
{
    lemma_poly1305_p_rels();
    let p = spec_poly1305_p() as int;
    let d0 = spec_mul5_lane(h0, r4_l); let d1 = spec_mul5_lane(h1, r3_l);
    let d2 = spec_mul5_lane(h2, r2_l); let d3 = spec_mul5_lane(h3, r1_l);
    lemma_mul5_lane_correct(h0, r4_l); lemma_mul5_lane_correct(h1, r3_l);
    lemma_mul5_lane_correct(h2, r2_l); lemma_mul5_lane_correct(h3, r1_l);
    let rv = spec_eval_limb5(r1_l); let r2 = rv * rv; let r3 = r2 * rv; let r4 = r2 * r2;
    lemma_mul_mod_noop(spec_eval_limb5(h0), spec_eval_limb5(r4_l), p); lemma_mul_mod_noop(spec_eval_limb5(h0), r4, p);
    lemma_mul_mod_noop(spec_eval_limb5(h1), spec_eval_limb5(r3_l), p); lemma_mul_mod_noop(spec_eval_limb5(h1), r3, p);
    lemma_mul_mod_noop(spec_eval_limb5(h2), spec_eval_limb5(r2_l), p); lemma_mul_mod_noop(spec_eval_limb5(h2), r2, p);
    lemma_mod_adds(spec_eval_limb5(d0), spec_eval_limb5(d1), p); lemma_mod_adds(spec_eval_limb5(h0) * r4, spec_eval_limb5(h1) * r3, p);
    lemma_mod_adds(spec_eval_limb5(d2), spec_eval_limb5(d3), p); lemma_mod_adds(spec_eval_limb5(h2) * r2, spec_eval_limb5(h3) * rv, p);
    lemma_mod_adds(spec_eval_limb5(d0) + spec_eval_limb5(d1), spec_eval_limb5(d2) + spec_eval_limb5(d3), p);
    lemma_mod_adds(spec_eval_limb5(h0) * r4 + spec_eval_limb5(h1) * r3, spec_eval_limb5(h2) * r2 + spec_eval_limb5(h3) * rv, p);
}

pub proof fn lemma_sched_wf_lanes(sched: Seq<u8>)
    requires spec_poly1305_r4_sched_wf(sched),
    ensures ({
        let r4_l = spec_sched_lane_r(sched, 0); let r3_l = spec_sched_lane_r(sched, 1);
        let r2_l = spec_sched_lane_r(sched, 2); let r1_l = spec_sched_lane_r(sched, 3);
        let rv = spec_eval_limb5(r1_l); let p = spec_poly1305_p() as int;
        spec_limb5_lt(r4_l, 0x0400_0000u64) && spec_limb5_lt(r3_l, 0x0400_0000u64)
            && spec_limb5_lt(r2_l, 0x0400_0000u64) && spec_limb5_lt(r1_l, 0x0400_0000u64)
            && spec_eval_limb5(r2_l) % p == (rv * rv) % p
            && spec_eval_limb5(r3_l) % p == (rv * rv * rv) % p
            && spec_eval_limb5(r4_l) % p == ((rv * rv) * (rv * rv)) % p
    }),
{
    let r1_l = spec_sched_lane_r(sched, 3);
    let rv = spec_eval_limb5(r1_l);
    lemma_mul_is_associative(rv * rv, rv, rv);
    assert(spec_read_u64_le(sched, 0int * 32 + 0int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 1int * 32 + 0int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 2int * 32 + 0int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 3int * 32 + 0int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 4int * 32 + 0int * 8) < 0x0400_0000u64);
    assert(spec_read_u64_le(sched, 0int * 32 + 1int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 1int * 32 + 1int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 2int * 32 + 1int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 3int * 32 + 1int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 4int * 32 + 1int * 8) < 0x0400_0000u64);
    assert(spec_read_u64_le(sched, 0int * 32 + 2int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 1int * 32 + 2int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 2int * 32 + 2int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 3int * 32 + 2int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 4int * 32 + 2int * 8) < 0x0400_0000u64);
    assert(spec_read_u64_le(sched, 0int * 32 + 3int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 1int * 32 + 3int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 2int * 32 + 3int * 8) < 0x0400_0000u64 && spec_read_u64_le(sched, 3int * 32 + 3int * 8) < 0x0400_0000u64
        && spec_read_u64_le(sched, 4int * 32 + 3int * 8) < 0x0400_0000u64);
}

pub proof fn lemma_blocks_from_prefix_concat(h_in: Limb5, r: Limb5, data: Seq<u8>, pos: nat, bulk: nat)
    requires pos <= bulk <= data.len(), pos % 16 == 0, bulk % 16 == 0,
    ensures
        spec_poly1305_blocks_from(
            spec_poly1305_blocks_from(h_in, r.0, r.1, r.2, r.3, r.4, data.subrange(0, pos as int), 0x0100_0000u64, 0),
            r.0, r.1, r.2, r.3, r.4, data.subrange(0, bulk as int), 0x0100_0000u64, pos,
        ) == spec_poly1305_blocks_from(h_in, r.0, r.1, r.2, r.3, r.4, data.subrange(0, bulk as int), 0x0100_0000u64, 0),
{
    lemma_blocks_from_prefix_concat_at(h_in, r, data, 0, pos, bulk);
}

proof fn lemma_blocks_from_prefix_concat_at(h_cur: Limb5, r: Limb5, data: Seq<u8>, cur: nat, pos: nat, bulk: nat)
    requires cur <= pos <= bulk <= data.len(), cur % 16 == 0, pos % 16 == 0, bulk % 16 == 0,
    ensures
        spec_poly1305_blocks_from(
            spec_poly1305_blocks_from(h_cur, r.0, r.1, r.2, r.3, r.4, data.subrange(0, pos as int), 0x0100_0000u64, cur),
            r.0, r.1, r.2, r.3, r.4, data.subrange(0, bulk as int), 0x0100_0000u64, pos,
        ) == spec_poly1305_blocks_from(h_cur, r.0, r.1, r.2, r.3, r.4, data.subrange(0, bulk as int), 0x0100_0000u64, cur),
    decreases pos - cur,
{
    if cur < pos {
        let dp = data.subrange(0, pos as int); let db = data.subrange(0, bulk as int); let p = cur as int;
        assert(spec_read_u32_le(dp, p) == spec_read_u32_le(db, p) && spec_read_u32_le(dp, p + 4) == spec_read_u32_le(db, p + 4)
            && spec_read_u32_le(dp, p + 8) == spec_read_u32_le(db, p + 8) && spec_read_u32_le(dp, p + 12) == spec_read_u32_le(db, p + 12));
        let nh = spec_poly1305_block_step(
            h_cur.0, h_cur.1, h_cur.2, h_cur.3, h_cur.4, r.0, r.1, r.2, r.3, r.4,
            spec_read_u32_le(db, p) as u64, spec_read_u32_le(db, p + 4) as u64,
            spec_read_u32_le(db, p + 8) as u64, spec_read_u32_le(db, p + 12) as u64, 0x0100_0000u64,
        );
        lemma_blocks_from_prefix_concat_at(nh, r, data, cur + 16, pos, bulk);
    }
}

pub proof fn lemma_poly1305_blocks_eq_from(h_in: Limb5, r: Limb5, data: Seq<u8>)
    requires spec_limb5_lt(h_in, 0x0800_0000u64), spec_limb5_lt(r, 0x0400_0000u64),
    ensures ({
        let h_seq = seq![h_in.0, h_in.1, h_in.2, h_in.3, h_in.4];
        let r_seq = seq![r.0, r.1, r.2, r.3, r.4];
        let fin = spec_poly1305_blocks_from(h_in, r.0, r.1, r.2, r.3, r.4, data, 0x0100_0000u64, 0);
        spec_poly1305_blocks(h_seq, r_seq, data, 0x0100_0000u64) == seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }),
{
    assert({
        let h_seq = seq![h_in.0, h_in.1, h_in.2, h_in.3, h_in.4];
        let r_seq = seq![r.0, r.1, r.2, r.3, r.4];
        let fin = spec_poly1305_blocks_from(h_in, r.0, r.1, r.2, r.3, r.4, data, 0x0100_0000u64, 0);
        spec_poly1305_blocks(h_seq, r_seq, data, 0x0100_0000u64) == seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }) by {
        reveal(spec_poly1305_blocks);
    };
}

} // verus!
