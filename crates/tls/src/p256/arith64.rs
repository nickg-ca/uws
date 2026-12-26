//! P-256 4x64-bit limb (`U256x64`) constant-time arithmetic and CIOS Montgomery core.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::math::*;

use crate::aead::ct_barrier_u64;
use crate::math::split_u64_lo_hi;

use super::arith32::*;

verus! {

// ---------------------------------------------------------------------------
// 4x64-Bit Limb (`U256x64`) Constant-Time Arithmetic & CIOS Montgomery Core
// ---------------------------------------------------------------------------

/// 256-bit unsigned integer in little-endian 64-bit limbs (`limb[0]` = LSB, `limb[3]` = MSB).
pub type U256x64 = [u64; 4];

pub open spec fn spec_p256_p64_limbs() -> U256x64 {
    [
        0xffff_ffff_ffff_ffffu64,
        0x0000_0000_ffff_ffffu64,
        0x0000_0000_0000_0000u64,
        0xffff_ffff_0000_0001u64,
    ]
}

pub open spec fn spec_p256_n64_limbs() -> U256x64 {
    [
        0xf3b9_cac2_fc63_2551u64,
        0xbce6_faad_a717_9e84u64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_0000_0000u64,
    ]
}

pub open spec fn spec_p256_r_mod_p64_limbs() -> U256x64 {
    [
        0x0000_0000_0000_0001u64,
        0xffff_ffff_0000_0000u64,
        0xffff_ffff_ffff_ffffu64,
        0x0000_0000_ffff_fffeu64,
    ]
}

pub open spec fn spec_p256_r2_mod_p64_limbs() -> U256x64 {
    [
        0x0000_0000_0000_0003u64,
        0xffff_fffb_ffff_ffffu64,
        0xffff_ffff_ffff_fffeu64,
        0x0000_0004_ffff_fffdu64,
    ]
}

pub open spec fn spec_p256_r_mod_n64_limbs() -> U256x64 {
    [
        0x0c46_353d_039c_daafu64,
        0x4319_0552_58e8_617bu64,
        0x0000_0000_0000_0000u64,
        0x0000_0000_ffff_ffffu64,
    ]
}

pub open spec fn spec_p256_r2_mod_n64_limbs() -> U256x64 {
    [
        0x8324_4c95_be79_eea2u64,
        0x4699_799c_49bd_6fa6u64,
        0x2845_b239_2b6b_ec59u64,
        0x66e1_2d94_f3d9_5620u64,
    ]
}

#[inline(always)]
pub fn p256_p64() -> (out: U256x64)
    ensures
        out == spec_p256_p64_limbs(),
{
    [
        0xffff_ffff_ffff_ffffu64,
        0x0000_0000_ffff_ffffu64,
        0x0000_0000_0000_0000u64,
        0xffff_ffff_0000_0001u64,
    ]
}

#[inline(always)]
pub fn p256_n64() -> (out: U256x64)
    ensures
        out == spec_p256_n64_limbs(),
{
    [
        0xf3b9_cac2_fc63_2551u64,
        0xbce6_faad_a717_9e84u64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_0000_0000u64,
    ]
}

#[inline(always)]
pub fn p256_r_mod_p64() -> (out: U256x64)
    ensures
        out == spec_p256_r_mod_p64_limbs(),
{
    [
        0x0000_0000_0000_0001u64,
        0xffff_ffff_0000_0000u64,
        0xffff_ffff_ffff_ffffu64,
        0x0000_0000_ffff_fffeu64,
    ]
}

#[inline(always)]
pub fn p256_r2_mod_p64() -> (out: U256x64)
    ensures
        out == spec_p256_r2_mod_p64_limbs(),
{
    [
        0x0000_0000_0000_0003u64,
        0xffff_fffb_ffff_ffffu64,
        0xffff_ffff_ffff_fffeu64,
        0x0000_0004_ffff_fffdu64,
    ]
}

#[inline(always)]
pub fn p256_r_mod_n64() -> (out: U256x64)
    ensures
        out == spec_p256_r_mod_n64_limbs(),
{
    [
        0x0c46_353d_039c_daafu64,
        0x4319_0552_58e8_617bu64,
        0x0000_0000_0000_0000u64,
        0x0000_0000_ffff_ffffu64,
    ]
}

#[inline(always)]
pub fn p256_r2_mod_n64() -> (out: U256x64)
    ensures
        out == spec_p256_r2_mod_n64_limbs(),
{
    [
        0x8324_4c95_be79_eea2u64,
        0x4699_799c_49bd_6fa6u64,
        0x2845_b239_2b6b_ec59u64,
        0x66e1_2d94_f3d9_5620u64,
    ]
}

/// Mathematical natural-number value of a little-endian 4x64-bit `U256x64`.
pub open spec fn spec_u64x4_val(a: &U256x64) -> nat {
    (a@[0] as nat)
        + (a@[1] as nat) * 0x1_0000_0000_0000_0000
        + (a@[2] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
        + (a@[3] as nat)
            * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
}

pub proof fn lemma_u64x4_val_bound(a: &U256x64)
    ensures
        spec_u64x4_val(a) < pow_256(),
{
    assert(
        pow_256()
            == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
    ) by (compute_only);
    let a0 = a@[0] as nat;
    let a1 = a@[1] as nat;
    let a2 = a@[2] as nat;
    let a3 = a@[3] as nat;
    assert(a0 <= 0xffff_ffff_ffff_ffff);
    assert(a1 <= 0xffff_ffff_ffff_ffff);
    assert(a2 <= 0xffff_ffff_ffff_ffff);
    assert(a3 <= 0xffff_ffff_ffff_ffff);
}

pub proof fn lemma_u64x4_zero_iff(a: &U256x64)
    ensures
        (spec_u64x4_val(a) == 0)
            <==> (a@[0] == 0u64 && a@[1] == 0u64 && a@[2] == 0u64 && a@[3] == 0u64),
{
}

pub proof fn lemma_u64x4_injective(a: &U256x64, b: &U256x64)
    ensures
        (spec_u64x4_val(a) == spec_u64x4_val(b)) <==> (a@ == b@),
{
    if spec_u64x4_val(a) == spec_u64x4_val(b) {
        let a0 = a@[0] as nat;
        let a1 = a@[1] as nat;
        let a2 = a@[2] as nat;
        let a3 = a@[3] as nat;
        let b0 = b@[0] as nat;
        let b1 = b@[1] as nat;
        let b2 = b@[2] as nat;
        let b3 = b@[3] as nat;
        let va = spec_u64x4_val(a);
        let vb = spec_u64x4_val(b);
        assert(a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3) by (nonlinear_arith)
            requires
                va == vb,
                va == a0
                    + a1 * 0x1_0000_0000_0000_0000nat
                    + a2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
                    + a3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
                vb == b0
                    + b1 * 0x1_0000_0000_0000_0000nat
                    + b2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
                    + b3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
                a0 <= 0xffff_ffff_ffff_ffffnat,
                a1 <= 0xffff_ffff_ffff_ffffnat,
                a2 <= 0xffff_ffff_ffff_ffffnat,
                b0 <= 0xffff_ffff_ffff_ffffnat,
                b1 <= 0xffff_ffff_ffff_ffffnat,
                b2 <= 0xffff_ffff_ffff_ffffnat,
        ;
        assert(a@ =~= b@);
    }
}

pub proof fn lemma_p256_constants64_facts()
    ensures
        spec_u64x4_val(&spec_p256_p64_limbs()) == spec_p256_p(),
        spec_u64x4_val(&spec_p256_n64_limbs()) == spec_p256_n(),
        spec_p256_p() > 3,
        spec_p256_n() > 3,
        spec_p256_p() < pow_256(),
        spec_p256_n() < pow_256(),
        pow_256() < 2 * spec_p256_p(),
        pow_256() < 2 * spec_p256_n(),
        add(mul(0xffff_ffff_ffff_ffffu64, 1u64), 1u64) == 0u64,
        add(mul(0xf3b9_cac2_fc63_2551u64, 0xccd1_c8aa_ee00_bc4fu64), 1u64) == 0u64,
        spec_u64x4_val(&spec_p256_r_mod_p64_limbs()) < spec_p256_p(),
        spec_u64x4_val(&spec_p256_r_mod_p64_limbs()) == pow_256() % spec_p256_p(),
        spec_u64x4_val(&spec_p256_r2_mod_p64_limbs()) < spec_p256_p(),
        spec_u64x4_val(&spec_p256_r2_mod_p64_limbs()) == (pow_256() * pow_256()) % spec_p256_p(),
        spec_u64x4_val(&spec_p256_r_mod_n64_limbs()) < spec_p256_n(),
        spec_u64x4_val(&spec_p256_r_mod_n64_limbs()) == pow_256() % spec_p256_n(),
        spec_u64x4_val(&spec_p256_r2_mod_n64_limbs()) < spec_p256_n(),
        spec_u64x4_val(&spec_p256_r2_mod_n64_limbs()) == (pow_256() * pow_256()) % spec_p256_n(),
{
    assert(spec_u64x4_val(&spec_p256_p64_limbs()) == spec_p256_p()) by (compute_only);
    assert(spec_u64x4_val(&spec_p256_n64_limbs()) == spec_p256_n()) by (compute_only);
    assert(spec_p256_p() > 3 && spec_p256_n() > 3) by (compute_only);
    assert(spec_p256_p() < pow_256() && spec_p256_n() < pow_256()) by (compute_only);
    assert(pow_256() < 2 * spec_p256_p() && pow_256() < 2 * spec_p256_n()) by (compute_only);
    assert(add(mul(0xffff_ffff_ffff_ffffu64, 1u64), 1u64) == 0u64) by (bit_vector);
    assert(add(mul(0xf3b9_cac2_fc63_2551u64, 0xccd1_c8aa_ee00_bc4fu64), 1u64) == 0u64)
        by (bit_vector);
    assert(spec_u64x4_val(&spec_p256_r_mod_p64_limbs()) < spec_p256_p()) by (compute_only);
    assert(spec_u64x4_val(&spec_p256_r_mod_p64_limbs()) == pow_256() % spec_p256_p())
        by (compute_only);
    assert(spec_u64x4_val(&spec_p256_r2_mod_p64_limbs()) < spec_p256_p()) by (compute_only);
    assert(
        spec_u64x4_val(&spec_p256_r2_mod_p64_limbs()) == (pow_256() * pow_256()) % spec_p256_p()
    ) by (compute_only);
    assert(spec_u64x4_val(&spec_p256_r_mod_n64_limbs()) < spec_p256_n()) by (compute_only);
    assert(spec_u64x4_val(&spec_p256_r_mod_n64_limbs()) == pow_256() % spec_p256_n())
        by (compute_only);
    assert(spec_u64x4_val(&spec_p256_r2_mod_n64_limbs()) < spec_p256_n()) by (compute_only);
    assert(
        spec_u64x4_val(&spec_p256_r2_mod_n64_limbs()) == (pow_256() * pow_256()) % spec_p256_n()
    ) by (compute_only);
}

#[inline(always)]
fn pack_u32_pair(lo: u32, hi: u32) -> (w: u64)
    ensures
        (w as nat) == (lo as nat) + (hi as nat) * 0x1_0000_0000,
{
    let w: u64 = (lo as u64) | ((hi as u64) << 32);
    assert(w == add(lo as u64, mul(hi as u64, 0x1_0000_0000u64))) by (bit_vector)
        requires
            w == ((lo as u64) | ((hi as u64) << 32u64)),
    ;
    w
}

/// Lossless conversion from 8x32-bit `U256` to 4x64-bit `U256x64`.
#[inline(always)]
pub fn u256_to_u64x4(a: &U256) -> (w: U256x64)
    ensures
        spec_u64x4_val(&w) == spec_u256_val(a),
{
    let w: U256x64 = [
        pack_u32_pair(a[0], a[1]),
        pack_u32_pair(a[2], a[3]),
        pack_u32_pair(a[4], a[5]),
        pack_u32_pair(a[6], a[7]),
    ];
    proof {
        lemma_u256_expand_8(a@);
    }
    w
}

/// Lossless conversion from 4x64-bit `U256x64` to 8x32-bit `U256`.
#[inline(always)]
pub fn u64x4_to_u256(a: &U256x64) -> (out: U256)
    ensures
        spec_u256_val(&out) == spec_u64x4_val(a),
{
    let (l0, h0) = split_u64_lo_hi(a[0]);
    let (l1, h1) = split_u64_lo_hi(a[1]);
    let (l2, h2) = split_u64_lo_hi(a[2]);
    let (l3, h3) = split_u64_lo_hi(a[3]);
    let out: U256 = [
        l0, h0 as u32,
        l1, h1 as u32,
        l2, h2 as u32,
        l3, h3 as u32,
    ];
    proof {
        lemma_u256_expand_8(out@);
    }
    out
}

#[inline(always)]
pub fn u64x4_zero() -> (z: U256x64)
    ensures
        spec_u64x4_val(&z) == 0,
{
    [0u64; 4]
}

#[inline(always)]
pub fn u64x4_one() -> (one: U256x64)
    ensures
        spec_u64x4_val(&one) == 1,
{
    [1u64, 0u64, 0u64, 0u64]
}

/// Branchless constant-time 64-bit word selector (`choice == 0` -> `a`, `choice == 1` -> `b`).
#[inline(always)]
pub fn ct_select_u64(a: u64, b: u64, choice: u64) -> (out: u64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out == a,
        choice == 1 ==> out == b,
{
    // CT: prevent branch on secret mask/selection.
    let mask: u64 = ct_barrier_u64(0xffff_ffff_ffff_ffffu64 * choice);
    let out: u64 = a ^ (mask & (a ^ b));
    assert((choice == 0u64 ==> out == a) && (choice == 1u64 ==> out == b)) by (bit_vector)
        requires
            mask == mul(0xffff_ffff_ffff_ffffu64, choice),
            out == (a ^ (mask & (a ^ b))),
    ;
    out
}

/// Fold a 64-bit word in constant time to `1u64` if `x != 0` and `0u64` if `x == 0`.
#[inline(always)]
pub fn ct_nonzero_u64(x: u64) -> (nz: u64)
    ensures
        nz <= 1,
        (x == 0u64) <==> (nz == 0u64),
{
    let half: u64 = (x >> 1) | (x & 1);
    assert(half <= 0x7fff_ffff_ffff_ffffu64) by (bit_vector)
        requires
            half == ((x >> 1u64) | (x & 1u64)),
    ;
    let sum: u64 = half + 0x7fff_ffff_ffff_ffffu64;
    // CT: prevent secret-dependent branch or compiler folding.
    let nz: u64 = ct_barrier_u64(sum >> 63);
    assert(nz <= 1u64 && ((x == 0u64) <==> (nz == 0u64))) by (bit_vector)
        requires
            half == ((x >> 1u64) | (x & 1u64)),
            sum == add(half, 0x7fff_ffff_ffff_ffffu64),
            nz == (sum >> 63u64),
    ;
    nz
}

#[inline(always)]
pub fn u64x4_cmov_inline(a: &U256x64, b: &U256x64, choice: u64) -> (out: U256x64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out@ == a@ && spec_u64x4_val(&out) == spec_u64x4_val(a),
        choice == 1 ==> out@ == b@ && spec_u64x4_val(&out) == spec_u64x4_val(b),
{
    let out: U256x64 = [
        ct_select_u64(a[0], b[0], choice),
        ct_select_u64(a[1], b[1], choice),
        ct_select_u64(a[2], b[2], choice),
        ct_select_u64(a[3], b[3], choice),
    ];
    assert(choice == 0 ==> out@ =~= a@);
    assert(choice == 1 ==> out@ =~= b@);
    out
}

/// Constant-time zero check returning `1u64` if `a == 0` and `0u64` otherwise.
#[inline(never)]
pub fn u64x4_is_zero_ct(a: &U256x64) -> (z: u64)
    ensures
        z <= 1,
        (z == 1u64) <==> (spec_u64x4_val(a) == 0),
        (z == 1u64) <==> (a@[0] == 0u64 && a@[1] == 0u64 && a@[2] == 0u64 && a@[3] == 0u64),
{
    let a0 = a[0];
    let a1 = a[1];
    let a2 = a[2];
    let a3 = a[3];
    // CT: prevent secret-dependent branch or compiler folding.
    let o01 = ct_barrier_u64(a0 | a1);
    // CT: prevent secret-dependent branch or compiler folding.
    let o23 = ct_barrier_u64(a2 | a3);
    // CT: prevent short-circuit branch in constant-time comparison.
    let acc = ct_barrier_u64(o01 | o23);
    assert(((acc == 0u64) <==> (a0 == 0u64 && a1 == 0u64 && a2 == 0u64 && a3 == 0u64)))
        by (bit_vector)
        requires
            o01 == (a0 | a1),
            o23 == (a2 | a3),
            acc == (o01 | o23),
    ;
    let nz = ct_nonzero_u64(acc);
    proof {
        lemma_u64x4_zero_iff(a);
    }
    1u64 - nz
}

/// Constant-time equality check returning `1u64` if `a == b` and `0u64` otherwise.
#[inline(never)]
pub fn u64x4_eq_ct(a: &U256x64, b: &U256x64) -> (eq: u64)
    ensures
        eq <= 1,
        (eq == 1u64) <==> (a@ == b@),
        (eq == 1u64) <==> (spec_u64x4_val(a) == spec_u64x4_val(b)),
{
    let a0 = a[0];
    let a1 = a[1];
    let a2 = a[2];
    let a3 = a[3];
    let b0 = b[0];
    let b1 = b[1];
    let b2 = b[2];
    let b3 = b[3];
    let d0 = a0 ^ b0;
    let d1 = a1 ^ b1;
    let d2 = a2 ^ b2;
    let d3 = a3 ^ b3;
    // CT: prevent secret-dependent branch or compiler folding.
    let o01 = ct_barrier_u64(d0 | d1);
    // CT: prevent secret-dependent branch or compiler folding.
    let o23 = ct_barrier_u64(d2 | d3);
    // CT: prevent short-circuit branch in constant-time comparison.
    let diff = ct_barrier_u64(o01 | o23);
    assert(((diff == 0u64) <==> (a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3)))
        by (bit_vector)
        requires
            d0 == (a0 ^ b0),
            d1 == (a1 ^ b1),
            d2 == (a2 ^ b2),
            d3 == (a3 ^ b3),
            o01 == (d0 | d1),
            o23 == (d2 | d3),
            diff == (o01 | o23),
    ;
    let nz = ct_nonzero_u64(diff);
    proof {
        lemma_u64x4_injective(a, b);
        if diff == 0u64 {
            assert(a@ =~= b@);
        }
    }
    1u64 - nz
}

#[inline(always)]
pub fn mul_u64_to_u128(x: u64, y: u64) -> (out: u128)
    ensures
        (out as nat) == (x as nat) * (y as nat),
        out <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001u128,
{
    let xu: u128 = x as u128;
    let yu: u128 = y as u128;
    assert((xu as nat) * (yu as nat) <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001nat)
        by (nonlinear_arith)
        requires
            xu <= 0xffff_ffff_ffff_ffffu128,
            yu <= 0xffff_ffff_ffff_ffffu128,
    ;
    xu * yu
}

#[inline(always)]
pub fn split_u128_lo_hi(x: u128) -> (res: (u64, u64))
    ensures
        (res.0 as nat) + (res.1 as nat) * 0x1_0000_0000_0000_0000 == (x as nat),
        x <= 0x1_ffff_ffff_ffff_ffffu128 ==> res.1 <= 1u64,
        x <= 0x2_0000_0000_0000_0000u128 ==> res.1 <= 2u64,
{
    let lo128: u128 = x & 0xffff_ffff_ffff_ffffu128;
    let hi128: u128 = x >> 64;
    assert(
        lo128 <= 0xffff_ffff_ffff_ffffu128
        && hi128 <= 0xffff_ffff_ffff_ffffu128
        && add(lo128, mul(hi128, 0x1_0000_0000_0000_0000u128)) == x
        && (x <= 0x1_ffff_ffff_ffff_ffffu128 ==> hi128 <= 1u128)
        && (x <= 0x2_0000_0000_0000_0000u128 ==> hi128 <= 2u128)
    ) by (bit_vector)
        requires
            lo128 == (x & 0xffff_ffff_ffff_ffffu128),
            hi128 == (x >> 64u128),
    ;
    (lo128 as u64, hi128 as u64)
}

#[inline(always)]
fn add_u64_carry(a: u64, b: u64, cin: u64) -> (res: (u64, u64))
    requires
        cin <= 1,
    ensures
        res.1 <= 1,
        (res.0 as nat) + (res.1 as nat) * 0x1_0000_0000_0000_0000
            == (a as nat) + (b as nat) + (cin as nat),
{
    let s: u128 = (a as u128) + (b as u128) + (cin as u128);
    split_u128_lo_hi(s)
}

#[inline(always)]
fn sub_u64_borrow(a: u64, b: u64, bin: u64) -> (res: (u64, u64))
    requires
        bin <= 1,
    ensures
        res.1 <= 1,
        (res.0 as int) - (res.1 as int) * 0x1_0000_0000_0000_0000
            == (a as int) - (b as int) - (bin as int),
{
    let lhs: u128 = (a as u128) + 0x1_0000_0000_0000_0000u128;
    let rhs: u128 = (b as u128) + (bin as u128);
    let d: u128 = lhs - rhs;
    let (lo, hi) = split_u128_lo_hi(d);
    (lo, 1u64 - hi)
}

#[inline(always)]
pub fn u64x4_add_raw(a: &U256x64, b: &U256x64) -> (res: (U256x64, u64))
    ensures
        res.1 <= 1,
        spec_u64x4_val(&res.0) < pow_256(),
        spec_u64x4_val(&res.0) + (res.1 as nat) * pow_256()
            == spec_u64x4_val(a) + spec_u64x4_val(b),
{
    let (o0, c0) = add_u64_carry(a[0], b[0], 0);
    let (o1, c1) = add_u64_carry(a[1], b[1], c0);
    let (o2, c2) = add_u64_carry(a[2], b[2], c1);
    let (o3, c3) = add_u64_carry(a[3], b[3], c2);
    let out: U256x64 = [o0, o1, o2, o3];
    proof {
        lemma_u64x4_val_bound(&out);
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
    }
    (out, c3)
}

#[inline(always)]
pub fn u64x4_sub_raw(a: &U256x64, b: &U256x64) -> (res: (U256x64, u64))
    ensures
        res.1 <= 1,
        spec_u64x4_val(&res.0) < pow_256(),
        (spec_u64x4_val(&res.0) as int) - (res.1 as int) * (pow_256() as int)
            == (spec_u64x4_val(a) as int) - (spec_u64x4_val(b) as int),
        (res.1 == 0) <==> (spec_u64x4_val(a) >= spec_u64x4_val(b)),
        (res.1 == 1) <==> (spec_u64x4_val(a) < spec_u64x4_val(b)),
{
    let (o0, b0) = sub_u64_borrow(a[0], b[0], 0);
    let (o1, b1) = sub_u64_borrow(a[1], b[1], b0);
    let (o2, b2) = sub_u64_borrow(a[2], b[2], b1);
    let (o3, b3) = sub_u64_borrow(a[3], b[3], b2);
    let out: U256x64 = [o0, o1, o2, o3];
    proof {
        lemma_u64x4_val_bound(&out);
        lemma_u64x4_val_bound(a);
        lemma_u64x4_val_bound(b);
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
    }
    (out, b3)
}

#[inline(always)]
pub fn u64x4_reduce_once(a: &U256x64, m: &U256x64) -> (out: U256x64)
    ensures
        spec_u64x4_val(a) < spec_u64x4_val(m) ==> spec_u64x4_val(&out) == spec_u64x4_val(a),
        spec_u64x4_val(a) >= spec_u64x4_val(m)
            ==> spec_u64x4_val(&out) == (spec_u64x4_val(a) - spec_u64x4_val(m)) as nat,
        (spec_u64x4_val(m) > 0 && spec_u64x4_val(a) < 2 * spec_u64x4_val(m))
            ==> (spec_u64x4_val(&out) < spec_u64x4_val(m)
                && spec_u64x4_val(&out) == spec_u64x4_val(a) % spec_u64x4_val(m)),
{
    let (diff, borrow) = u64x4_sub_raw(a, m);
    let no_borrow: u64 = 1u64 - borrow;
    let out = u64x4_cmov_inline(a, &diff, no_borrow);
    proof {
        lemma_u64x4_val_bound(a);
        lemma_u64x4_val_bound(m);
        let av = spec_u64x4_val(a) as int;
        let mv = spec_u64x4_val(m) as int;
        if av < mv {
            assert(borrow == 1);
            if mv > 0 {
                lemma_mod_small_int(av, mv);
            }
        } else {
            assert(borrow == 0);
            if mv > 0 && av < 2 * mv {
                lemma_mod_small_int(av - mv, mv);
                lemma_mod_congruent_eq(av - mv, av, 1, mv);
            }
        }
    }
    out
}

#[inline(always)]
pub fn u64x4_add_mod(a: &U256x64, b: &U256x64, m: &U256x64) -> (out: U256x64)
    ensures
        (spec_u64x4_val(m) > 0
            && spec_u64x4_val(a) < spec_u64x4_val(m)
            && spec_u64x4_val(b) < spec_u64x4_val(m))
            ==> (spec_u64x4_val(&out) < spec_u64x4_val(m)
                && spec_u64x4_val(&out)
                    == (spec_u64x4_val(a) + spec_u64x4_val(b)) % spec_u64x4_val(m)),
{
    let (sum, carry) = u64x4_add_raw(a, b);
    let (diff, borrow) = u64x4_sub_raw(&sum, m);
    let nb: u64 = 1u64 - borrow;
    let use_diff: u64 = carry | nb;
    assert(use_diff <= 1u64 && ((use_diff == 1u64) <==> (carry == 1u64 || nb == 1u64)))
        by (bit_vector)
        requires
            carry <= 1u64,
            nb <= 1u64,
            use_diff == (carry | nb),
    ;
    let out = u64x4_cmov_inline(&sum, &diff, use_diff);
    proof {
        lemma_u64x4_val_bound(m);
        lemma_u64x4_val_bound(&sum);
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
        let av = spec_u64x4_val(a) as int;
        let bv = spec_u64x4_val(b) as int;
        let mv = spec_u64x4_val(m) as int;
        let sv = spec_u64x4_val(&sum) as int;
        let dv = spec_u64x4_val(&diff) as int;
        let p = pow_256() as int;
        if mv > 0 && av < mv && bv < mv {
            if av + bv < mv {
                assert(carry == 0);
                assert(sv == av + bv);
                assert(borrow == 1);
                assert(use_diff == 0);
                lemma_mod_small_int(av + bv, mv);
            } else {
                if carry == 0 {
                    assert(sv == av + bv);
                    assert(borrow == 0);
                    assert(dv == av + bv - mv);
                    assert(use_diff == 1);
                } else {
                    assert(carry == 1);
                    assert(sv == av + bv - p);
                    assert(sv < mv);
                    assert(borrow == 1);
                    assert(dv == av + bv - mv);
                    assert(use_diff == 1);
                }
                lemma_mod_small_int(av + bv - mv, mv);
                lemma_mod_congruent_eq(av + bv - mv, av + bv, 1, mv);
            }
        }
    }
    out
}

#[inline(always)]
pub fn u64x4_sub_mod(a: &U256x64, b: &U256x64, m: &U256x64) -> (out: U256x64)
    ensures
        (spec_u64x4_val(m) > 0
            && spec_u64x4_val(a) < spec_u64x4_val(m)
            && spec_u64x4_val(b) < spec_u64x4_val(m))
            ==> (spec_u64x4_val(&out) < spec_u64x4_val(m)
                && (spec_u64x4_val(&out) + spec_u64x4_val(b)) % spec_u64x4_val(m)
                    == spec_u64x4_val(a)
                && (spec_u64x4_val(&out) as int)
                    == ((spec_u64x4_val(a) as int) - (spec_u64x4_val(b) as int))
                        % (spec_u64x4_val(m) as int)),
{
    let (diff, borrow) = u64x4_sub_raw(a, b);
    let (sum, _carry2) = u64x4_add_raw(&diff, m);
    let out = u64x4_cmov_inline(&diff, &sum, borrow);
    proof {
        lemma_u64x4_val_bound(m);
        let av = spec_u64x4_val(a) as int;
        let bv = spec_u64x4_val(b) as int;
        let mv = spec_u64x4_val(m) as int;
        let dv = spec_u64x4_val(&diff) as int;
        let sv = spec_u64x4_val(&sum) as int;
        let p = pow_256() as int;
        if mv > 0 && av < mv && bv < mv {
            lemma_mod_small_int(av, mv);
            if av >= bv {
                assert(borrow == 0);
                assert(dv == av - bv);
                lemma_mod_small_int(av - bv, mv);
            } else {
                assert(borrow == 1);
                assert(dv == av - bv + p);
                assert(_carry2 == 1);
                assert(sv == av - bv + mv);
                lemma_mod_small_int(av - bv + mv, mv);
                lemma_mod_congruent_eq(av, av + mv, 1, mv);
                lemma_mod_congruent_eq(av - bv, av - bv + mv, 1, mv);
            }
        }
    }
    out
}

pub open spec fn spec_u64x5_val(t0: u64, t1: u64, t2: u64, t3: u64, t_hi: u64) -> nat {
    (t0 as nat)
        + (t1 as nat) * 0x1_0000_0000_0000_0000
        + (t2 as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
        + (t3 as nat)
            * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
        + (t_hi as nat) * pow_256()
}

pub open spec fn spec_u64x5_u128_val(t0: u64, t1: u64, t2: u64, t3: u64, t_hi: u128) -> nat {
    (t0 as nat)
        + (t1 as nat) * 0x1_0000_0000_0000_0000
        + (t2 as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
        + (t3 as nat)
            * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
        + (t_hi as nat) * pow_256()
}

#[inline(always)]
fn cios_mul_add_row64(
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    t_hi: u64,
    ai: u64,
    b: &U256x64,
) -> (res: (u64, u64, u64, u64, u128))
    requires
        t_hi <= 2,
    ensures
        res.4 <= 0x1_0000_0000_0000_0001u128,
        spec_u64x5_u128_val(res.0, res.1, res.2, res.3, res.4)
            == spec_u64x5_val(t0, t1, t2, t3, t_hi) + (ai as nat) * spec_u64x4_val(b),
{
    let b0 = b[0];
    let b1 = b[1];
    let b2 = b[2];
    let b3 = b[3];
    let (s0, c1_0) = split_u128_lo_hi((t0 as u128) + mul_u64_to_u128(ai, b0));
    let (s1, c1_1) = split_u128_lo_hi((t1 as u128) + mul_u64_to_u128(ai, b1) + (c1_0 as u128));
    let (s2, c1_2) = split_u128_lo_hi((t2 as u128) + mul_u64_to_u128(ai, b2) + (c1_1 as u128));
    let (s3, c1_3) = split_u128_lo_hi((t3 as u128) + mul_u64_to_u128(ai, b3) + (c1_2 as u128));
    let s_hi: u128 = (t_hi as u128) + (c1_3 as u128);
    proof {
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
        let ai_n = ai as nat;
        let b0_n = b0 as nat;
        let b1_n = b1 as nat;
        let b2_n = b2 as nat;
        let b3_n = b3 as nat;
        let bv = spec_u64x4_val(b);
        let ab0 = ai_n * b0_n;
        let ab1 = ai_n * b1_n;
        let ab2 = ai_n * b2_n;
        let ab3 = ai_n * b3_n;
        assert(
            ai_n * bv
                == ab0
                    + ab1 * 0x1_0000_0000_0000_0000
                    + ab2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                    + ab3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
        ) by (nonlinear_arith)
            requires
                bv == b0_n
                    + b1_n * 0x1_0000_0000_0000_0000
                    + b2_n * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                    + b3_n * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
                ab0 == ai_n * b0_n,
                ab1 == ai_n * b1_n,
                ab2 == ai_n * b2_n,
                ab3 == ai_n * b3_n,
        ;
    }
    (s0, s1, s2, s3, s_hi)
}

/// Single unrolled 64-bit CIOS step over NIST P-256 `F_p`, exploiting `-p_0^-1 mod 2^64 = 1`,
/// `p_0 + p_1 * 2^64 = 2^96 - 1`, and `p_2 = 0` (only 5 `mulq`s per step!).
#[inline(always)]
fn fp_cios_step64(
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    t_hi: u64,
    ai: u64,
    b: &U256x64,
) -> (res: (u64, u64, u64, u64, u64, Ghost<nat>))
    requires
        t_hi <= 2,
    ensures
        res.4 <= 2,
        res.5@ < 0x1_0000_0000_0000_0000,
        0x1_0000_0000_0000_0000 * spec_u64x5_val(res.0, res.1, res.2, res.3, res.4)
            == spec_u64x5_val(t0, t1, t2, t3, t_hi)
                + (ai as nat) * spec_u64x4_val(b)
                + res.5@ * spec_p256_p(),
{
    let (s0, s1, s2, s3, s_hi) = cios_mul_add_row64(t0, t1, t2, t3, t_hi, ai, b);

    // Since -p_0^-1 mod 2^64 == 1, q = s0 and s0 + q * (p_0 + p_1 * 2^64) == (q << 32) * 2^64.
    let q: u64 = s0;
    let q_shl32: u128 = (q as u128) << 32;
    assert(
        q_shl32 <= 0xffff_ffff_ffff_ffff_0000_0000u128
        && q_shl32 == mul(q as u128, 0x1_0000_0000u128)
    ) by (bit_vector)
        requires
            q_shl32 == ((q as u128) << 32u128),
    ;
    let (nt0, c2_1) = split_u128_lo_hi((s1 as u128) + q_shl32);
    let (nt1, c2_2) = split_u128_lo_hi((s2 as u128) + (c2_1 as u128));
    let p3_prod: u128 = mul_u64_to_u128(q, 0xffff_ffff_0000_0001u64);
    let (nt2, c2_3) = split_u128_lo_hi((s3 as u128) + p3_prod + (c2_2 as u128));
    let top: u128 = s_hi + (c2_3 as u128);
    let (nt3, nt_hi) = split_u128_lo_hi(top);

    proof {
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
        assert(0xffff_ffff_0000_0001u64 as nat == 0xffff_ffff_0000_0001nat);
        assert(
            spec_p256_p()
                == 0xffff_ffff_ffff_ffffnat
                    + 0x0000_0000_ffff_ffffnat * 0x1_0000_0000_0000_0000
                    + 0xffff_ffff_0000_0001nat
                        * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
        ) by (compute_only);
        let q_n = q as nat;
        let qs_n = q_shl32 as nat;
        let p3_n = p3_prod as nat;
        let p = spec_p256_p();
        assert(qs_n == q_n * 0x1_0000_0000);
        assert(p3_n == q_n * 0xffff_ffff_0000_0001nat);
        assert(
            q_n * p + q_n
                == qs_n * 0x1_0000_0000_0000_0000
                    + p3_n
                        * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
        ) by (nonlinear_arith)
            requires
                p == 0xffff_ffff_ffff_ffffnat
                    + 0x0000_0000_ffff_ffffnat * 0x1_0000_0000_0000_0000
                    + 0xffff_ffff_0000_0001nat
                        * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
                qs_n == q_n * 0x1_0000_0000,
                p3_n == q_n * 0xffff_ffff_0000_0001nat,
        ;
    }
    (nt0, nt1, nt2, nt3, nt_hi, Ghost(q as nat))
}

/// Single unrolled 64-bit CIOS step over NIST P-256 scalar field `F_n`
/// (`n_0 = 0xf3b9cac2_fc632551`, `n0_inv = 0xccd1c8aa_ee00bc4f`).
#[verifier::rlimit(20)]
#[inline(always)]
fn fn_cios_step64(
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    t_hi: u64,
    ai: u64,
    b: &U256x64,
) -> (res: (u64, u64, u64, u64, u64, Ghost<nat>))
    requires
        t_hi <= 2,
    ensures
        res.4 <= 2,
        res.5@ < 0x1_0000_0000_0000_0000,
        0x1_0000_0000_0000_0000 * spec_u64x5_val(res.0, res.1, res.2, res.3, res.4)
            == spec_u64x5_val(t0, t1, t2, t3, t_hi)
                + (ai as nat) * spec_u64x4_val(b)
                + res.5@ * spec_p256_n(),
{
    let (s0, s1, s2, s3, s_hi) = cios_mul_add_row64(t0, t1, t2, t3, t_hi, ai, b);

    let q_raw: u128 = mul_u64_to_u128(s0, 0xccd1_c8aa_ee00_bc4fu64);
    let (q, _q_hi) = split_u128_lo_hi(q_raw);
    let ghost q_hi: u64 = _q_hi;

    let prod_n0: u128 = mul_u64_to_u128(q, 0xf3b9_cac2_fc63_2551u64);
    let acc0: u128 = (s0 as u128) + prod_n0;
    let (_rem0, c2_0) = split_u128_lo_hi(acc0);
    let ghost rem0: u64 = _rem0;

    let prod_n1: u128 = mul_u64_to_u128(q, 0xbce6_faad_a717_9e84u64);
    let (nt0, c2_1) = split_u128_lo_hi((s1 as u128) + prod_n1 + (c2_0 as u128));
    let prod_n2: u128 = mul_u64_to_u128(q, 0xffff_ffff_ffff_ffffu64);
    let (nt1, c2_2) = split_u128_lo_hi((s2 as u128) + prod_n2 + (c2_1 as u128));
    let prod_n3: u128 = mul_u64_to_u128(q, 0xffff_ffff_0000_0000u64);
    let (nt2, c2_3) = split_u128_lo_hi((s3 as u128) + prod_n3 + (c2_2 as u128));
    let top: u128 = s_hi + (c2_3 as u128);
    let (nt3, nt_hi) = split_u128_lo_hi(top);

    proof {
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
        assert(
            spec_p256_n()
                == 0xf3b9_cac2_fc63_2551nat
                    + 0xbce6_faad_a717_9e84nat * 0x1_0000_0000_0000_0000
                    + 0xffff_ffff_ffff_ffffnat * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                    + 0xffff_ffff_0000_0000nat
                        * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
        ) by (compute_only);
        assert(0xccd1_c8aa_ee00_bc4fu64 as nat == 0xccd1_c8aa_ee00_bc4fnat);
        assert(0xf3b9_cac2_fc63_2551u64 as nat == 0xf3b9_cac2_fc63_2551nat);
        assert(0xbce6_faad_a717_9e84u64 as nat == 0xbce6_faad_a717_9e84nat);
        assert(0xffff_ffff_ffff_ffffu64 as nat == 0xffff_ffff_ffff_ffffnat);
        assert(0xffff_ffff_0000_0000u64 as nat == 0xffff_ffff_0000_0000nat);

        let s0_i = s0 as int;
        let q_i = q as int;
        let qh_i = q_hi as int;
        let rem0_i = rem0 as int;
        let c20_i = c2_0 as int;
        let pn0_i = prod_n0 as int;
        assert(s0_i * 0xccd1_c8aa_ee00_bc4fint == q_i + qh_i * 0x1_0000_0000_0000_0000int)
            by (nonlinear_arith)
            requires
                (q_raw as int) == s0_i * 0xccd1_c8aa_ee00_bc4fint,
                q_i + qh_i * 0x1_0000_0000_0000_0000int == (q_raw as int),
        ;
        assert(pn0_i == q_i * 0xf3b9_cac2_fc63_2551int) by (nonlinear_arith)
            requires
                (prod_n0 as nat) == (q as nat) * 0xf3b9_cac2_fc63_2551nat,
                pn0_i == (prod_n0 as int),
                q_i == (q as int),
        ;
        assert(
            0xf3b9_cac2_fc63_2551int * 0xccd1_c8aa_ee00_bc4fint + 1
                == 0xc2ff_c74d_ccaf_7720int * 0x1_0000_0000_0000_0000int
        ) by (compute_only);
        assert(rem0_i + c20_i * 0x1_0000_0000_0000_0000int == s0_i + pn0_i);
        let d_i = s0_i * 0xc2ff_c74d_ccaf_7720int - qh_i * 0xf3b9_cac2_fc63_2551int - c20_i;
        assert(rem0_i == d_i * 0x1_0000_0000_0000_0000int) by (nonlinear_arith)
            requires
                0xf3b9_cac2_fc63_2551int * 0xccd1_c8aa_ee00_bc4fint + 1
                    == 0xc2ff_c74d_ccaf_7720int * 0x1_0000_0000_0000_0000int,
                s0_i * 0xccd1_c8aa_ee00_bc4fint == q_i + qh_i * 0x1_0000_0000_0000_0000int,
                rem0_i + c20_i * 0x1_0000_0000_0000_0000int == s0_i + q_i * 0xf3b9_cac2_fc63_2551int,
                d_i == s0_i * 0xc2ff_c74d_ccaf_7720int - qh_i * 0xf3b9_cac2_fc63_2551int - c20_i,
        ;
        assert(rem0_i == 0) by (nonlinear_arith)
            requires
                0 <= rem0_i < 0x1_0000_0000_0000_0000int,
                rem0_i == d_i * 0x1_0000_0000_0000_0000int,
        ;

        let q_n = q as nat;
        let pn0 = prod_n0 as nat;
        let pn1 = prod_n1 as nat;
        let pn2 = prod_n2 as nat;
        let pn3 = prod_n3 as nat;
        let nv = spec_p256_n();
        assert(
            q_n * nv
                == pn0
                    + pn1 * 0x1_0000_0000_0000_0000
                    + pn2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                    + pn3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
        ) by (nonlinear_arith)
            requires
                nv == 0xf3b9_cac2_fc63_2551nat
                    + 0xbce6_faad_a717_9e84nat * 0x1_0000_0000_0000_0000
                    + 0xffff_ffff_ffff_ffffnat * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                    + 0xffff_ffff_0000_0000nat
                        * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
                pn0 == q_n * 0xf3b9_cac2_fc63_2551nat,
                pn1 == q_n * 0xbce6_faad_a717_9e84nat,
                pn2 == q_n * 0xffff_ffff_ffff_ffffnat,
                pn3 == q_n * 0xffff_ffff_0000_0000nat,
        ;
    }
    (nt0, nt1, nt2, nt3, nt_hi, Ghost(q as nat))
}

/// Unrolled 4x64-bit CIOS Montgomery multiplication `(a * b * 2^-256) mod p` over NIST P-256 `F_p`.
#[verifier::rlimit(30)]
#[inline(never)]
/// @ct_contract(id = P256FpMontMul64, pub_alt(a, b), pub_alt_m2_pub, alias(a, b), secret(a, b), exit_pub(sret), nonvol = m3_param)
pub fn p256_fp_mont_mul64(a: &U256x64, b: &U256x64) -> (out: U256x64)
    ensures
        spec_u64x4_val(b) < spec_p256_p() ==> (
            spec_u64x4_val(&out) < spec_p256_p()
            && (spec_u64x4_val(&out) * pow_256()) % spec_p256_p()
                == (spec_u64x4_val(a) * spec_u64x4_val(b)) % spec_p256_p()
        ),
{
    let (t0, t1, t2, t3, t_hi, _q0) = fp_cios_step64(0, 0, 0, 0, 0, a[0], b);
    let (t0, t1, t2, t3, t_hi, _q1) = fp_cios_step64(t0, t1, t2, t3, t_hi, a[1], b);
    let (t0, t1, t2, t3, t_hi, _q2) = fp_cios_step64(t0, t1, t2, t3, t_hi, a[2], b);
    let (t0, t1, t2, t3, t_hi, _q3) = fp_cios_step64(t0, t1, t2, t3, t_hi, a[3], b);

    let t: U256x64 = [t0, t1, t2, t3];
    let p64 = p256_p64();
    let (diff, borrow) = u64x4_sub_raw(&t, &p64);
    let th_nz: u64 = ct_nonzero_u64(t_hi);
    let nb: u64 = 1u64 - borrow;
    let use_diff: u64 = th_nz | nb;
    assert(use_diff <= 1u64 && ((use_diff == 1u64) <==> (th_nz == 1u64 || nb == 1u64)))
        by (bit_vector)
        requires
            th_nz <= 1u64,
            nb <= 1u64,
            use_diff == (th_nz | nb),
    ;
    let out = u64x4_cmov_inline(&t, &diff, use_diff);

    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&t);
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
        let p = spec_p256_p();
        let bv = spec_u64x4_val(b);
        if bv < p {
            let r = pow_256();
            let a0 = a@[0] as nat;
            let a1 = a@[1] as nat;
            let a2 = a@[2] as nat;
            let a3 = a@[3] as nat;
            let av = spec_u64x4_val(a);
            let tv_only = spec_u64x4_val(&t);
            let tv4 = spec_u64x5_val(t0, t1, t2, t3, t_hi);
            assert(tv4 == tv_only + (t_hi as nat) * r);

            let ab0 = a0 * bv;
            let ab1 = a1 * bv;
            let ab2 = a2 * bv;
            let ab3 = a3 * bv;
            assert(
                av * bv
                    == ab0
                        + ab1 * 0x1_0000_0000_0000_0000
                        + ab2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                        + ab3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
            ) by (nonlinear_arith)
                requires
                    av == a0
                        + a1 * 0x1_0000_0000_0000_0000
                        + a2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                        + a3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
                    ab0 == a0 * bv,
                    ab1 == a1 * bv,
                    ab2 == a2 * bv,
                    ab3 == a3 * bv,
            ;
            assert(ab0 <= 0xffff_ffff_ffff_ffff * p) by (nonlinear_arith)
                requires
                    bv < p,
                    a0 <= 0xffff_ffff_ffff_ffff,
                    ab0 == a0 * bv,
            ;
            assert(ab1 <= 0xffff_ffff_ffff_ffff * p) by (nonlinear_arith)
                requires
                    bv < p,
                    a1 <= 0xffff_ffff_ffff_ffff,
                    ab1 == a1 * bv,
            ;
            assert(ab2 <= 0xffff_ffff_ffff_ffff * p) by (nonlinear_arith)
                requires
                    bv < p,
                    a2 <= 0xffff_ffff_ffff_ffff,
                    ab2 == a2 * bv,
            ;
            assert(ab3 <= 0xffff_ffff_ffff_ffff * p) by (nonlinear_arith)
                requires
                    bv < p,
                    a3 <= 0xffff_ffff_ffff_ffff,
                    ab3 == a3 * bv,
            ;

            let k_acc: nat = _q0@
                + _q1@ * 0x1_0000_0000_0000_0000
                + _q2@ * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                + _q3@ * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000;
            assert(spec_u64x5_val(0, 0, 0, 0, 0) == 0);
            assert(tv4 * r == av * bv + k_acc * p);
            assert(tv4 < 2 * p);
            assert(t_hi <= 1);

            let p_i = p as int;
            let r_i = r as int;
            let tv4_i = tv4 as int;
            let dv = spec_u64x4_val(&diff);
            let c_sub: int = if tv4 < p {
                assert(t_hi == 0);
                assert(th_nz == 0);
                assert(borrow == 1);
                assert(use_diff == 0);
                assert(spec_u64x4_val(&out) == tv4);
                0
            } else {
                if t_hi == 0 {
                    assert(borrow == 0);
                    assert(use_diff == 1);
                    assert((dv as int) == tv4_i - p_i);
                } else {
                    assert(t_hi == 1);
                    assert(th_nz == 1);
                    assert(use_diff == 1);
                    assert(tv_only < p);
                    assert(borrow == 1);
                    assert((dv as int) == tv4_i - p_i);
                }
                assert(spec_u64x4_val(&out) == (tv4 - p) as nat);
                assert(spec_u64x4_val(&out) < p);
                1
            };
            let out_i = spec_u64x4_val(&out) as int;
            let av_i = av as int;
            let bv_i = bv as int;
            let k_i = k_acc as int;
            let kw = k_i - c_sub * r_i;
            assert(out_i * r_i - av_i * bv_i == kw * p_i);
            lemma_mod_congruent_eq(av_i * bv_i, out_i * r_i, kw, p_i);
        }
    }
    out
}

/// Unrolled 4x64-bit CIOS Montgomery multiplication `(a * b * 2^-256) mod n` over NIST P-256 `F_n`.
#[verifier::rlimit(30)]
#[inline(never)]
pub fn p256_fn_mont_mul64(a: &U256x64, b: &U256x64) -> (out: U256x64)
    ensures
        spec_u64x4_val(b) < spec_p256_n() ==> (
            spec_u64x4_val(&out) < spec_p256_n()
            && (spec_u64x4_val(&out) * pow_256()) % spec_p256_n()
                == (spec_u64x4_val(a) * spec_u64x4_val(b)) % spec_p256_n()
        ),
{
    let (t0, t1, t2, t3, t_hi, _q0) = fn_cios_step64(0, 0, 0, 0, 0, a[0], b);
    let (t0, t1, t2, t3, t_hi, _q1) = fn_cios_step64(t0, t1, t2, t3, t_hi, a[1], b);
    let (t0, t1, t2, t3, t_hi, _q2) = fn_cios_step64(t0, t1, t2, t3, t_hi, a[2], b);
    let (t0, t1, t2, t3, t_hi, _q3) = fn_cios_step64(t0, t1, t2, t3, t_hi, a[3], b);

    let t: U256x64 = [t0, t1, t2, t3];
    let n64 = p256_n64();
    let (diff, borrow) = u64x4_sub_raw(&t, &n64);
    let th_nz: u64 = ct_nonzero_u64(t_hi);
    let nb: u64 = 1u64 - borrow;
    let use_diff: u64 = th_nz | nb;
    assert(use_diff <= 1u64 && ((use_diff == 1u64) <==> (th_nz == 1u64 || nb == 1u64)))
        by (bit_vector)
        requires
            th_nz <= 1u64,
            nb <= 1u64,
            use_diff == (th_nz | nb),
    ;
    let out = u64x4_cmov_inline(&t, &diff, use_diff);

    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&t);
        assert(
            pow_256()
                == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        ) by (compute_only);
        let n = spec_p256_n();
        let bv = spec_u64x4_val(b);
        if bv < n {
            let r = pow_256();
            let a0 = a@[0] as nat;
            let a1 = a@[1] as nat;
            let a2 = a@[2] as nat;
            let a3 = a@[3] as nat;
            let av = spec_u64x4_val(a);
            let tv_only = spec_u64x4_val(&t);
            let tv4 = spec_u64x5_val(t0, t1, t2, t3, t_hi);
            assert(tv4 == tv_only + (t_hi as nat) * r);

            let ab0 = a0 * bv;
            let ab1 = a1 * bv;
            let ab2 = a2 * bv;
            let ab3 = a3 * bv;
            assert(
                av * bv
                    == ab0
                        + ab1 * 0x1_0000_0000_0000_0000
                        + ab2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                        + ab3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
            ) by (nonlinear_arith)
                requires
                    av == a0
                        + a1 * 0x1_0000_0000_0000_0000
                        + a2 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                        + a3 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
                    ab0 == a0 * bv,
                    ab1 == a1 * bv,
                    ab2 == a2 * bv,
                    ab3 == a3 * bv,
            ;
            assert(ab0 <= 0xffff_ffff_ffff_ffff * n) by (nonlinear_arith)
                requires
                    bv < n,
                    a0 <= 0xffff_ffff_ffff_ffff,
                    ab0 == a0 * bv,
            ;
            assert(ab1 <= 0xffff_ffff_ffff_ffff * n) by (nonlinear_arith)
                requires
                    bv < n,
                    a1 <= 0xffff_ffff_ffff_ffff,
                    ab1 == a1 * bv,
            ;
            assert(ab2 <= 0xffff_ffff_ffff_ffff * n) by (nonlinear_arith)
                requires
                    bv < n,
                    a2 <= 0xffff_ffff_ffff_ffff,
                    ab2 == a2 * bv,
            ;
            assert(ab3 <= 0xffff_ffff_ffff_ffff * n) by (nonlinear_arith)
                requires
                    bv < n,
                    a3 <= 0xffff_ffff_ffff_ffff,
                    ab3 == a3 * bv,
            ;

            let k_acc: nat = _q0@
                + _q1@ * 0x1_0000_0000_0000_0000
                + _q2@ * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                + _q3@ * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000;
            assert(spec_u64x5_val(0, 0, 0, 0, 0) == 0);
            assert(tv4 * r == av * bv + k_acc * n);
            assert(tv4 < 2 * n);
            assert(t_hi <= 1);

            let n_i = n as int;
            let r_i = r as int;
            let tv4_i = tv4 as int;
            let dv = spec_u64x4_val(&diff);
            let c_sub: int = if tv4 < n {
                assert(t_hi == 0);
                assert(th_nz == 0);
                assert(borrow == 1);
                assert(use_diff == 0);
                assert(spec_u64x4_val(&out) == tv4);
                0
            } else {
                if t_hi == 0 {
                    assert(borrow == 0);
                    assert(use_diff == 1);
                    assert((dv as int) == tv4_i - n_i);
                } else {
                    assert(t_hi == 1);
                    assert(th_nz == 1);
                    assert(use_diff == 1);
                    assert(tv_only < n);
                    assert(borrow == 1);
                    assert((dv as int) == tv4_i - n_i);
                }
                assert(spec_u64x4_val(&out) == (tv4 - n) as nat);
                assert(spec_u64x4_val(&out) < n);
                1
            };
            let out_i = spec_u64x4_val(&out) as int;
            let av_i = av as int;
            let bv_i = bv as int;
            let k_i = k_acc as int;
            let kw = k_i - c_sub * r_i;
            assert(out_i * r_i - av_i * bv_i == kw * n_i);
            lemma_mod_congruent_eq(av_i * bv_i, out_i * r_i, kw, n_i);
        }
    }
    out
}

/// Montgomery multiplication `(a * b * 2^-256) mod p` over NIST P-256 `F_p` (routed via 4x64-bit CIOS).
#[inline(never)]
pub fn p256_fp_mont_mul(a: &U256, b: &U256) -> (out: U256)
    ensures
        spec_u256_val(b) < spec_p256_p() ==> (
            spec_u256_val(&out) < spec_p256_p()
            && (spec_u256_val(&out) * pow_256()) % spec_p256_p()
                == (spec_u256_val(a) * spec_u256_val(b)) % spec_p256_p()
        ),
{
    let a64 = u256_to_u64x4(a);
    let b64 = u256_to_u64x4(b);
    let out64 = p256_fp_mont_mul64(&a64, &b64);
    u64x4_to_u256(&out64)
}

/// Montgomery multiplication `(a * b * 2^-256) mod n` over NIST P-256 `F_n` (routed via 4x64-bit CIOS).
#[inline(never)]
pub fn p256_fn_mont_mul(a: &U256, b: &U256) -> (out: U256)
    ensures
        spec_u256_val(b) < spec_p256_n() ==> (
            spec_u256_val(&out) < spec_p256_n()
            && (spec_u256_val(&out) * pow_256()) % spec_p256_n()
                == (spec_u256_val(a) * spec_u256_val(b)) % spec_p256_n()
        ),
{
    let a64 = u256_to_u64x4(a);
    let b64 = u256_to_u64x4(b);
    let out64 = p256_fn_mont_mul64(&a64, &b64);
    u64x4_to_u256(&out64)
}

/// Inverse `R^-1 mod p` of `R = 2^256` modulo `p` (`pow_256() * spec_fp_rinv() == k * p + 1`).
pub open spec fn spec_fp_rinv() -> nat {
    115792089183396302114378112356516095823261736990586219612555396166510339686400nat
}

/// Inverse `R^-1 mod n` of `R = 2^256` modulo `n` (`pow_256() * spec_fn_rinv() == k * n + 1`).
pub open spec fn spec_fn_rinv() -> nat {
    43790243014242295660885426880012836369732278457577312309071968676491870960761nat
}

/// Decode a Montgomery-domain `F_p` value `am` to its canonical residue `(am * R^-1) mod p`.
pub open spec fn spec_fp_from_mont(am: nat) -> nat {
    (am * spec_fp_rinv()) % spec_p256_p()
}

pub proof fn lemma_p256_fp_rinv() -> (wk: (nat, nat))
    ensures
        wk.0 == spec_fp_rinv(),
        pow_256() * wk.0 == wk.1 * spec_p256_p() + 1,
{
    assert(pow_256() == 115792089237316195423570985008687907853269984665640564039457584007913129639936nat)
        by (compute_only);
    let rinv: nat = 115792089183396302114378112356516095823261736990586219612555396166510339686400nat;
    let k: nat = 115792089210356248768974548684794254293921932838497980611635986753331132366849nat;
    let r = pow_256();
    let p = spec_p256_p();
    assert(r * rinv == k * p + 1) by (nonlinear_arith)
        requires
            r == 115792089237316195423570985008687907853269984665640564039457584007913129639936nat,
            rinv == 115792089183396302114378112356516095823261736990586219612555396166510339686400nat,
            k == 115792089210356248768974548684794254293921932838497980611635986753331132366849nat,
            p == 115792089210356248762697446949407573530086143415290314195533631308867097853951nat,
    ;
    (rinv, k)
}

pub proof fn lemma_p256_fn_rinv() -> (wk: (nat, nat))
    ensures
        wk.0 == spec_fn_rinv(),
        pow_256() * wk.0 == wk.1 * spec_p256_n() + 1,
{
    assert(pow_256() == 115792089237316195423570985008687907853269984665640564039457584007913129639936nat)
        by (compute_only);
    let rinv: nat = 43790243014242295660885426880012836369732278457577312309071968676491870960761nat;
    let k: nat = 43790243024438006127650828685417305984841428635278707415088219106730833919055nat;
    let r = pow_256();
    let n = spec_p256_n();
    assert(r * rinv == k * n + 1) by (nonlinear_arith)
        requires
            r == 115792089237316195423570985008687907853269984665640564039457584007913129639936nat,
            rinv == 43790243014242295660885426880012836369732278457577312309071968676491870960761nat,
            k == 43790243024438006127650828685417305984841428635278707415088219106730833919055nat,
            n == 115792089210356248762697446949407573529996955224135760342422259061068512044369nat,
    ;
    (rinv, k)
}

#[inline(always)]
pub fn p256_fp_to_mont64(a: &U256x64) -> (out: U256x64)
    ensures
        spec_u64x4_val(&out) < spec_p256_p(),
        spec_u64x4_val(&out) == (spec_u64x4_val(a) * pow_256()) % spec_p256_p(),
{
    let p64 = p256_p64();
    let r2 = p256_r2_mod_p64();
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(a);
    }
    let a_red = u64x4_reduce_once(a, &p64);
    let out = p256_fp_mont_mul64(&a_red, &r2);
    proof {
        let (rinv, k) = lemma_p256_fp_rinv();
        lemma_mont_to_eval(
            spec_u64x4_val(a),
            spec_u64x4_val(&a_red),
            spec_u64x4_val(&r2),
            spec_u64x4_val(&out),
            pow_256(),
            rinv,
            k,
            spec_p256_p(),
        );
    }
    out
}

#[inline(always)]
pub fn p256_fp_from_mont64(am: &U256x64) -> (out: U256x64)
    ensures
        spec_u64x4_val(&out) < spec_p256_p(),
        (spec_u64x4_val(&out) * pow_256()) % spec_p256_p() == spec_u64x4_val(am) % spec_p256_p(),
{
    let one = u64x4_one();
    proof {
        lemma_p256_constants64_facts();
    }
    let out = p256_fp_mont_mul64(am, &one);
    proof {
        assert(spec_u64x4_val(am) * 1 == spec_u64x4_val(am));
    }
    out
}

#[inline(always)]
pub fn p256_fn_to_mont64(a: &U256x64) -> (out: U256x64)
    ensures
        spec_u64x4_val(&out) < spec_p256_n(),
        spec_u64x4_val(&out) == (spec_u64x4_val(a) * pow_256()) % spec_p256_n(),
{
    let n64 = p256_n64();
    let r2 = p256_r2_mod_n64();
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(a);
    }
    let a_red = u64x4_reduce_once(a, &n64);
    let out = p256_fn_mont_mul64(&a_red, &r2);
    proof {
        let (rinv, k) = lemma_p256_fn_rinv();
        lemma_mont_to_eval(
            spec_u64x4_val(a),
            spec_u64x4_val(&a_red),
            spec_u64x4_val(&r2),
            spec_u64x4_val(&out),
            pow_256(),
            rinv,
            k,
            spec_p256_n(),
        );
    }
    out
}

#[inline(always)]
pub fn p256_fn_from_mont64(am: &U256x64) -> (out: U256x64)
    ensures
        spec_u64x4_val(&out) < spec_p256_n(),
        (spec_u64x4_val(&out) * pow_256()) % spec_p256_n() == spec_u64x4_val(am) % spec_p256_n(),
{
    let one = u64x4_one();
    proof {
        lemma_p256_constants64_facts();
    }
    let out = p256_fn_mont_mul64(am, &one);
    proof {
        assert(spec_u64x4_val(am) * 1 == spec_u64x4_val(am));
    }
    out
}

/// Convert `a` (`< 2p`) into Montgomery form `(a * 2^256) mod p` (routed via 4x64-bit CIOS).
#[inline]
pub fn p256_fp_to_mont(a: &U256) -> (out: U256)
    ensures
        spec_u256_val(&out) < spec_p256_p(),
        spec_u256_val(a) < 2 * spec_p256_p()
            ==> spec_u256_val(&out) == (spec_u256_val(a) * pow_256()) % spec_p256_p(),
{
    let a64 = u256_to_u64x4(a);
    let out64 = p256_fp_to_mont64(&a64);
    u64x4_to_u256(&out64)
}

/// Convert Montgomery element `am = (x * 2^256) mod p` back to standard residue `x mod p`.
#[inline]
pub fn p256_fp_from_mont(am: &U256) -> (out: U256)
    ensures
        spec_u256_val(&out) < spec_p256_p(),
        (spec_u256_val(&out) * pow_256()) % spec_p256_p() == spec_u256_val(am) % spec_p256_p(),
{
    let am64 = u256_to_u64x4(am);
    let out64 = p256_fp_from_mont64(&am64);
    u64x4_to_u256(&out64)
}

/// Fast constant-time field multiplication `(a * b) mod p` using 4x64-bit CIOS Montgomery reduction.
#[inline(never)]
pub fn p256_fp_mul_mod(a: &U256, b: &U256) -> (out: U256)
    ensures
        spec_u256_val(&out) < spec_p256_p(),
        (spec_u256_val(a) < 2 * spec_p256_p() && spec_u256_val(b) < 2 * spec_p256_p())
            ==> spec_u256_val(&out) == (spec_u256_val(a) * spec_u256_val(b)) % spec_p256_p(),
{
    let p64 = p256_p64();
    let a64 = u256_to_u64x4(a);
    let b64 = u256_to_u64x4(b);
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&b64);
    }
    let am = p256_fp_to_mont64(&a64);
    let b_red = u64x4_reduce_once(&b64, &p64);
    let out64 = p256_fp_mont_mul64(&am, &b_red);
    let out = u64x4_to_u256(&out64);
    proof {
        if spec_u256_val(a) < 2 * spec_p256_p() && spec_u256_val(b) < 2 * spec_p256_p() {
            let (rinv, k) = lemma_p256_fp_rinv();
            lemma_mont_mixed_eval(
                spec_u256_val(a),
                spec_u256_val(b),
                spec_u64x4_val(&am),
                spec_u64x4_val(&b_red),
                spec_u256_val(&out),
                pow_256(),
                rinv,
                k,
                spec_p256_p(),
            );
        }
    }
    out
}

/// Convert scalar `a` (`< 2n`) into Montgomery form `(a * 2^256) mod n` (routed via 4x64-bit CIOS).
#[inline]
pub fn p256_fn_to_mont(a: &U256) -> (out: U256)
    ensures
        spec_u256_val(&out) < spec_p256_n(),
        spec_u256_val(a) < 2 * spec_p256_n()
            ==> spec_u256_val(&out) == (spec_u256_val(a) * pow_256()) % spec_p256_n(),
{
    let a64 = u256_to_u64x4(a);
    let out64 = p256_fn_to_mont64(&a64);
    u64x4_to_u256(&out64)
}

/// Convert Montgomery scalar `am = (x * 2^256) mod n` back to standard residue `x mod n`.
#[inline]
pub fn p256_fn_from_mont(am: &U256) -> (out: U256)
    ensures
        spec_u256_val(&out) < spec_p256_n(),
        (spec_u256_val(&out) * pow_256()) % spec_p256_n() == spec_u256_val(am) % spec_p256_n(),
{
    let am64 = u256_to_u64x4(am);
    let out64 = p256_fn_from_mont64(&am64);
    u64x4_to_u256(&out64)
}

/// Fast constant-time scalar multiplication `(a * b) mod n` using 4x64-bit CIOS Montgomery reduction.
#[inline(never)]
pub fn p256_fn_mul_mod(a: &U256, b: &U256) -> (out: U256)
    ensures
        spec_u256_val(&out) < spec_p256_n(),
        (spec_u256_val(a) < 2 * spec_p256_n() && spec_u256_val(b) < 2 * spec_p256_n())
            ==> spec_u256_val(&out) == (spec_u256_val(a) * spec_u256_val(b)) % spec_p256_n(),
{
    let n64 = p256_n64();
    let a64 = u256_to_u64x4(a);
    let b64 = u256_to_u64x4(b);
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&b64);
    }
    let am = p256_fn_to_mont64(&a64);
    let b_red = u64x4_reduce_once(&b64, &n64);
    let out64 = p256_fn_mont_mul64(&am, &b_red);
    let out = u64x4_to_u256(&out64);
    proof {
        if spec_u256_val(a) < 2 * spec_p256_n() && spec_u256_val(b) < 2 * spec_p256_n() {
            let (rinv, k) = lemma_p256_fn_rinv();
            lemma_mont_mixed_eval(
                spec_u256_val(a),
                spec_u256_val(b),
                spec_u64x4_val(&am),
                spec_u64x4_val(&b_red),
                spec_u256_val(&out),
                pow_256(),
                rinv,
                k,
                spec_p256_n(),
            );
        }
    }
    out
}


} // verus!
