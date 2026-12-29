//! Constant-time 6x64-bit Montgomery arithmetic over NIST P-384 `F_p` and `F_n`.

use vstd::prelude::*;

use super::verify_arith::U384;
use crate::aead::{ct_barrier_u64, read_u64_be, write_u64_be};
use crate::primitives::ct_barrier_u32;

verus! {

#[cfg(verus_only)]
use crate::p384::{
    lemma_p384_n_is_prime, lemma_p384_p_is_prime, spec_be48_val, spec_p384_fp_inv, spec_p384_n,
    spec_p384_p, spec_p384_pow_mod, spec_p384_rinv_mod_p, spec_p384_unmont,
};

/// 384-bit unsigned integer as 6 little-endian `u64` limbs (`a[0]` = LSB, `a[5]` = MSB).
pub type U384x64 = [u64; 6];

pub open spec fn pow_64() -> nat {
    0x1_0000_0000_0000_0000nat
}

pub open spec fn pow_128() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn pow_192() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn pow_256() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn pow_320() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn pow_384() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn spec_u384x64_val(a: &U384x64) -> nat {
    (a@[0] as nat)
        + (a@[1] as nat) * pow_64()
        + (a@[2] as nat) * pow_128()
        + (a@[3] as nat) * pow_192()
        + (a@[4] as nat) * pow_256()
        + (a@[5] as nat) * pow_320()
}

pub open spec fn spec_p384_fp_from_mont(xm: nat) -> nat {
    spec_p384_unmont(xm)
}

pub open spec fn spec_p384_fp_to_mont(x: nat) -> nat {
    (x * pow_384()) % spec_p384_p()
}

pub open spec fn spec_p384_fn_from_mont(xm: nat) -> nat {
    (xm * spec_p384_rinv_mod_n()) % spec_p384_n()
}

pub open spec fn spec_p384_rinv_mod_n() -> nat {
    0x355c_a87d_e39d_bb1f_a150_206c_e4f1_94ac_78d4_ba58_66d6_1787_e29f_9fb7_0a9d_a219_d26d_4aeb_a664_edb0_610a_e855_f2c0_d911nat
}

pub open spec fn spec_u384x64_bit(a: Seq<u64>, bit_pos: nat) -> nat {
    let limb = a[(bit_pos / 64) as int];
    let shift = (bit_pos % 64) as u64;
    ((limb >> shift) & 1u64) as nat
}

pub open spec fn spec_u384x64_msb_prefix(a: Seq<u64>, count: nat) -> nat
    decreases count,
{
    if count == 0 {
        0
    } else {
        spec_u384x64_msb_prefix(a, (count - 1) as nat) * 2
            + spec_u384x64_bit(a, (384 - count) as nat)
    }
}

pub proof fn lemma_u384x64_val_bound(a: &U384x64)
    ensures
        spec_u384x64_val(a) < pow_384(),
{
    assert(a@[0] <= 0xffff_ffff_ffff_ffffu64);
    assert(a@[1] <= 0xffff_ffff_ffff_ffffu64);
    assert(a@[2] <= 0xffff_ffff_ffff_ffffu64);
    assert(a@[3] <= 0xffff_ffff_ffff_ffffu64);
    assert(a@[4] <= 0xffff_ffff_ffff_ffffu64);
    assert(a@[5] <= 0xffff_ffff_ffff_ffffu64);
}

// ---------------------------------------------------------------------------
// Zeroization helpers (`#[inline(never)]` + barrier readback, zero external_body)
// ---------------------------------------------------------------------------

/// Constant-time zeroization of a 12-limb (`48`-byte) `U384`.
#[inline(never)]
pub fn zeroize_u32x12(buf: &mut U384)
    ensures
        forall|k: int| 0 <= k < 12 ==> final(buf)@[k] == 0u32,
{
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|k: int| 0 <= k < i ==> buf@[k] == 0u32,
        decreases 12 - i,
    {
        buf[i] = ct_barrier_u32(0u32);
        i += 1;
    }
    let mut sink: u32 = 0;
    let mut j: usize = 0;
    while j < 12
        invariant
            0 <= j <= 12,
            forall|k: int| 0 <= k < 12 ==> buf@[k] == 0u32,
        decreases 12 - j,
    {
        sink = sink | buf[j];
        j += 1;
    }
    let _ = ct_barrier_u32(sink);
}

/// Constant-time zeroization of a 6-limb (`48`-byte) `U384x64`.
#[inline(never)]
pub fn zeroize_u384x64(buf: &mut U384x64)
    ensures
        forall|k: int| 0 <= k < 6 ==> final(buf)@[k] == 0u64,
        spec_u384x64_val(final(buf)) == 0,
{
    let mut i: usize = 0;
    while i < 6
        invariant
            0 <= i <= 6,
            forall|k: int| 0 <= k < i ==> buf@[k] == 0u64,
        decreases 6 - i,
    {
        buf[i] = ct_barrier_u64(0u64);
        i += 1;
    }
    let mut sink: u64 = 0;
    let mut j: usize = 0;
    while j < 6
        invariant
            0 <= j <= 6,
            forall|k: int| 0 <= k < 6 ==> buf@[k] == 0u64,
        decreases 6 - j,
    {
        sink = sink | buf[j];
        j += 1;
    }
    let _ = ct_barrier_u64(sink);
}

// ---------------------------------------------------------------------------
// Constants & Facts
// ---------------------------------------------------------------------------

#[inline(always)]
pub fn p384_zero64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == 0,
{
    [0u64; 6]
}

#[inline(always)]
pub fn p384_one64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == 1,
{
    [1u64, 0, 0, 0, 0, 0]
}

#[inline(always)]
pub fn p384_p64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == spec_p384_p(),
        out@[0] == 0x0000_0000_ffff_ffffu64,
{
    let out = [
        0x0000_0000_ffff_ffffu64,
        0xffff_ffff_0000_0000u64,
        0xffff_ffff_ffff_fffeu64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_ffff_ffffu64,
    ];
    proof {
        assert(
            0x0000_0000_ffff_ffffnat
                + 0xffff_ffff_0000_0000nat * pow_64()
                + 0xffff_ffff_ffff_fffe_nat * pow_128()
                + 0xffff_ffff_ffff_ffffnat * pow_192()
                + 0xffff_ffff_ffff_ffffnat * pow_256()
                + 0xffff_ffff_ffff_ffffnat * pow_320()
                == spec_p384_p()
        ) by (compute_only);
    }
    out
}

#[inline(always)]
pub fn p384_n64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == spec_p384_n(),
        out@[0] == 0xecec_196a_ccc5_2973u64,
{
    let out = [
        0xecec_196a_ccc5_2973u64,
        0x581a_0db2_48b0_a77au64,
        0xc763_4d81_f437_2ddfu64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_ffff_ffffu64,
    ];
    proof {
        assert(
            0xecec_196a_ccc5_2973nat
                + 0x581a_0db2_48b0_a77anat * pow_64()
                + 0xc763_4d81_f437_2ddfnat * pow_128()
                + 0xffff_ffff_ffff_ffffnat * pow_192()
                + 0xffff_ffff_ffff_ffffnat * pow_256()
                + 0xffff_ffff_ffff_ffffnat * pow_320()
                == spec_p384_n()
        ) by (compute_only);
    }
    out
}

#[inline(always)]
pub fn p384_n_minus_2_64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == (spec_p384_n() - 2) as nat,
{
    let out = [
        0xecec_196a_ccc5_2971u64,
        0x581a_0db2_48b0_a77au64,
        0xc763_4d81_f437_2ddfu64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_ffff_ffffu64,
        0xffff_ffff_ffff_ffffu64,
    ];
    proof {
        assert(
            0xecec_196a_ccc5_2971nat
                + 0x581a_0db2_48b0_a77anat * pow_64()
                + 0xc763_4d81_f437_2ddfnat * pow_128()
                + 0xffff_ffff_ffff_ffffnat * pow_192()
                + 0xffff_ffff_ffff_ffffnat * pow_256()
                + 0xffff_ffff_ffff_ffffnat * pow_320()
                == (spec_p384_n() - 2) as nat
        ) by (compute_only);
    }
    out
}

#[inline(always)]
pub fn p384_r_mod_p64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == pow_384() % spec_p384_p(),
{
    let out = [
        0xffff_ffff_0000_0001u64,
        0x0000_0000_ffff_ffffu64,
        0x0000_0000_0000_0001u64,
        0x0000_0000_0000_0000u64,
        0x0000_0000_0000_0000u64,
        0x0000_0000_0000_0000u64,
    ];
    proof {
        assert(
            0xffff_ffff_0000_0001nat
                + 0x0000_0000_ffff_ffffnat * pow_64()
                + 0x0000_0000_0000_0001nat * pow_128()
                == pow_384() % spec_p384_p()
        ) by (compute_only);
    }
    out
}

#[inline(always)]
pub fn p384_r2_mod_p64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == (pow_384() * pow_384()) % spec_p384_p(),
{
    let out = [
        0xffff_fffe_0000_0001u64,
        0x0000_0002_0000_0000u64,
        0xffff_fffe_0000_0000u64,
        0x0000_0002_0000_0000u64,
        0x0000_0000_0000_0001u64,
        0x0000_0000_0000_0000u64,
    ];
    proof {
        assert(
            0xffff_fffe_0000_0001nat
                + 0x0000_0002_0000_0000nat * pow_64()
                + 0xffff_fffe_0000_0000nat * pow_128()
                + 0x0000_0002_0000_0000nat * pow_192()
                + 0x0000_0000_0000_0001nat * pow_256()
                == (pow_384() * pow_384()) % spec_p384_p()
        ) by (compute_only);
    }
    out
}

#[inline(always)]
pub fn p384_r_mod_n64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == pow_384() % spec_p384_n(),
{
    let out = [
        0x1313_e695_333a_d68du64,
        0xa7e5_f24d_b74f_5885u64,
        0x389c_b27e_0bc8_d220u64,
        0x0000_0000_0000_0000u64,
        0x0000_0000_0000_0000u64,
        0x0000_0000_0000_0000u64,
    ];
    proof {
        assert(
            0x1313_e695_333a_d68dnat
                + 0xa7e5_f24d_b74f_5885nat * pow_64()
                + 0x389c_b27e_0bc8_d220nat * pow_128()
                == pow_384() % spec_p384_n()
        ) by (compute_only);
    }
    out
}

#[inline(always)]
pub fn p384_r2_mod_n64() -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == (pow_384() * pow_384()) % spec_p384_n(),
{
    let out = [
        0x2d31_9b24_19b4_09a9u64,
        0xff3d_81e5_df1a_a419u64,
        0xbc3e_483a_fcb8_2947u64,
        0xd40d_4917_4aab_1cc5u64,
        0x3fb0_5b7a_2826_6895u64,
        0x0c84_ee01_2b39_bf21u64,
    ];
    proof {
        assert(
            0x2d31_9b24_19b4_09a9nat
                + 0xff3d_81e5_df1a_a419nat * pow_64()
                + 0xbc3e_483a_fcb8_2947nat * pow_128()
                + 0xd40d_4917_4aab_1cc5nat * pow_192()
                + 0x3fb0_5b7a_2826_6895nat * pow_256()
                + 0x0c84_ee01_2b39_bf21nat * pow_320()
                == (pow_384() * pow_384()) % spec_p384_n()
        ) by (compute_only);
    }
    out
}

pub proof fn lemma_p384_constants64_facts()
    ensures
        spec_p384_p() > 3,
        spec_p384_n() > 3,
        spec_p384_p() < pow_384(),
        spec_p384_n() < pow_384(),
        super::verify_arith::pow_384() == pow_384(),
        (pow_384() * spec_p384_rinv_mod_p()) % spec_p384_p() == 1,
        (pow_384() * spec_p384_rinv_mod_n()) % spec_p384_n() == 1,
{
    assert(spec_p384_p() > 3 && spec_p384_n() > 3 && spec_p384_p() < pow_384()
        && spec_p384_n() < pow_384()) by (compute_only);
    assert(super::verify_arith::pow_384() == pow_384()) by (compute_only);
    assert((pow_384() * spec_p384_rinv_mod_p()) % spec_p384_p() == 1) by (compute_only);
    assert((pow_384() * spec_p384_rinv_mod_n()) % spec_p384_n() == 1) by (compute_only);
}

// ---------------------------------------------------------------------------
// Big-Endian 48-byte Conversions
// ---------------------------------------------------------------------------

proof fn lemma_read_u64_be_val(b: &[u8; 48], off: int)
    requires
        0 <= off <= 40,
    ensures
        ({
            let w = ((b@[off] as u64) << 56u64) | ((b@[off + 1] as u64) << 48u64) | ((b@[off + 2] as u64)
                << 40u64) | ((b@[off + 3] as u64) << 32u64) | ((b@[off + 4] as u64) << 24u64) | ((
            b@[off + 5] as u64) << 16u64) | ((b@[off + 6] as u64) << 8u64) | (b@[off + 7] as u64);
            (w as nat) == (((b@[off] as nat) * 0x100_0000_0000_0000nat + (b@[off + 1] as nat)
                * 0x1_0000_0000_0000nat + (b@[off + 2] as nat) * 0x100_0000_0000nat + (b@[off + 3] as nat)
                * 0x1_0000_0000nat + (b@[off + 4] as nat) * 0x100_0000nat + (b@[off + 5] as nat)
                * 0x1_0000nat + (b@[off + 6] as nat) * 0x100nat + (b@[off + 7] as nat)))
        }),
{
    let x0 = b@[off];
    let x1 = b@[off + 1];
    let x2 = b@[off + 2];
    let x3 = b@[off + 3];
    let x4 = b@[off + 4];
    let x5 = b@[off + 5];
    let x6 = b@[off + 6];
    let x7 = b@[off + 7];
    assert((((x0 as u64) << 56u64) | ((x1 as u64) << 48u64) | ((x2 as u64) << 40u64) | ((x3 as u64)
        << 32u64) | ((x4 as u64) << 24u64) | ((x5 as u64) << 16u64) | ((x6 as u64) << 8u64) | (x7 as u64))
        == add(
            add(
                mul(x0 as u64, 0x100_0000_0000_0000u64),
                mul(x1 as u64, 0x1_0000_0000_0000u64),
            ),
            add(
                add(
                    mul(x2 as u64, 0x100_0000_0000u64),
                    mul(x3 as u64, 0x1_0000_0000u64),
                ),
                add(
                    add(mul(x4 as u64, 0x100_0000u64), mul(x5 as u64, 0x1_0000u64)),
                    add(mul(x6 as u64, 0x100u64), x7 as u64),
                ),
            ),
        )) by (bit_vector);
}

proof fn lemma_u64_be_bytes_eq(w: u64, b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8)
    requires
        b0 == ((w >> 56u64) & 0xffu64) as u8,
        b1 == ((w >> 48u64) & 0xffu64) as u8,
        b2 == ((w >> 40u64) & 0xffu64) as u8,
        b3 == ((w >> 32u64) & 0xffu64) as u8,
        b4 == ((w >> 24u64) & 0xffu64) as u8,
        b5 == ((w >> 16u64) & 0xffu64) as u8,
        b6 == ((w >> 8u64) & 0xffu64) as u8,
        b7 == (w & 0xffu64) as u8,
    ensures
        (w as nat) == (b0 as nat) * 0x100_0000_0000_0000nat + (b1 as nat) * 0x1_0000_0000_0000nat
            + (b2 as nat) * 0x100_0000_0000nat + (b3 as nat) * 0x1_0000_0000nat
            + (b4 as nat) * 0x100_0000nat + (b5 as nat) * 0x1_0000nat + (b6 as nat) * 0x100nat
            + (b7 as nat),
{
    assert(
        ((w >> 56u64) & 0xffu64) <= 0xffu64
            && ((w >> 48u64) & 0xffu64) <= 0xffu64
            && ((w >> 40u64) & 0xffu64) <= 0xffu64
            && ((w >> 32u64) & 0xffu64) <= 0xffu64
            && ((w >> 24u64) & 0xffu64) <= 0xffu64
            && ((w >> 16u64) & 0xffu64) <= 0xffu64
            && ((w >> 8u64) & 0xffu64) <= 0xffu64
            && (w & 0xffu64) <= 0xffu64
    ) by (bit_vector);
    assert((w as u128) == add(
        add(
            mul(((w >> 56u64) & 0xffu64) as u128, 0x100_0000_0000_0000u128),
            mul(((w >> 48u64) & 0xffu64) as u128, 0x1_0000_0000_0000u128),
        ),
        add(
            add(
                mul(((w >> 40u64) & 0xffu64) as u128, 0x100_0000_0000u128),
                mul(((w >> 32u64) & 0xffu64) as u128, 0x1_0000_0000u128),
            ),
            add(
                add(
                    mul(((w >> 24u64) & 0xffu64) as u128, 0x100_0000u128),
                    mul(((w >> 16u64) & 0xffu64) as u128, 0x1_0000u128),
                ),
                add(mul(((w >> 8u64) & 0xffu64) as u128, 0x100u128), (w & 0xffu64) as u128),
            ),
        ),
    )) by (bit_vector);
}

proof fn lemma_be_bytes_prefix_8(b: Seq<u8>, k: nat)
    requires
        b.len() >= k + 8,
    ensures
        crate::math::spec_be_bytes_prefix(b, k + 8)
            == crate::math::spec_be_bytes_prefix(b, k) * pow_64()
                + (b[k as int] as nat) * 0x100_0000_0000_0000nat
                + (b[k as int + 1] as nat) * 0x1_0000_0000_0000nat
                + (b[k as int + 2] as nat) * 0x100_0000_0000nat
                + (b[k as int + 3] as nat) * 0x1_0000_0000nat
                + (b[k as int + 4] as nat) * 0x100_0000nat
                + (b[k as int + 5] as nat) * 0x1_0000nat
                + (b[k as int + 6] as nat) * 0x100nat
                + (b[k as int + 7] as nat),
{
    reveal_with_fuel(crate::math::spec_be_bytes_prefix, 9);
}

proof fn lemma_be48_val_64x6(
    b: &[u8; 48],
    l0: nat,
    l1: nat,
    l2: nat,
    l3: nat,
    l4: nat,
    l5: nat,
)
    requires
        l5 == (b@[0] as nat) * 0x100_0000_0000_0000nat + (b@[1] as nat) * 0x1_0000_0000_0000nat
            + (b@[2] as nat) * 0x100_0000_0000nat + (b@[3] as nat) * 0x1_0000_0000nat
            + (b@[4] as nat) * 0x100_0000nat + (b@[5] as nat) * 0x1_0000nat
            + (b@[6] as nat) * 0x100nat + (b@[7] as nat),
        l4 == (b@[8] as nat) * 0x100_0000_0000_0000nat + (b@[9] as nat) * 0x1_0000_0000_0000nat
            + (b@[10] as nat) * 0x100_0000_0000nat + (b@[11] as nat) * 0x1_0000_0000nat
            + (b@[12] as nat) * 0x100_0000nat + (b@[13] as nat) * 0x1_0000nat
            + (b@[14] as nat) * 0x100nat + (b@[15] as nat),
        l3 == (b@[16] as nat) * 0x100_0000_0000_0000nat + (b@[17] as nat) * 0x1_0000_0000_0000nat
            + (b@[18] as nat) * 0x100_0000_0000nat + (b@[19] as nat) * 0x1_0000_0000nat
            + (b@[20] as nat) * 0x100_0000nat + (b@[21] as nat) * 0x1_0000nat
            + (b@[22] as nat) * 0x100nat + (b@[23] as nat),
        l2 == (b@[24] as nat) * 0x100_0000_0000_0000nat + (b@[25] as nat) * 0x1_0000_0000_0000nat
            + (b@[26] as nat) * 0x100_0000_0000nat + (b@[27] as nat) * 0x1_0000_0000nat
            + (b@[28] as nat) * 0x100_0000nat + (b@[29] as nat) * 0x1_0000nat
            + (b@[30] as nat) * 0x100nat + (b@[31] as nat),
        l1 == (b@[32] as nat) * 0x100_0000_0000_0000nat + (b@[33] as nat) * 0x1_0000_0000_0000nat
            + (b@[34] as nat) * 0x100_0000_0000nat + (b@[35] as nat) * 0x1_0000_0000nat
            + (b@[36] as nat) * 0x100_0000nat + (b@[37] as nat) * 0x1_0000nat
            + (b@[38] as nat) * 0x100nat + (b@[39] as nat),
        l0 == (b@[40] as nat) * 0x100_0000_0000_0000nat + (b@[41] as nat) * 0x1_0000_0000_0000nat
            + (b@[42] as nat) * 0x100_0000_0000nat + (b@[43] as nat) * 0x1_0000_0000nat
            + (b@[44] as nat) * 0x100_0000nat + (b@[45] as nat) * 0x1_0000nat
            + (b@[46] as nat) * 0x100nat + (b@[47] as nat),
    ensures
        spec_be48_val(b) == l0 + l1 * pow_64() + l2 * pow_128()
            + l3 * pow_192() + l4 * pow_256() + l5 * pow_320(),
{
    reveal_with_fuel(crate::math::spec_be_bytes_prefix, 9);
    lemma_be_bytes_prefix_8(b@, 0);
    lemma_be_bytes_prefix_8(b@, 8);
    lemma_be_bytes_prefix_8(b@, 16);
    lemma_be_bytes_prefix_8(b@, 24);
    lemma_be_bytes_prefix_8(b@, 32);
    lemma_be_bytes_prefix_8(b@, 40);
    assert(
        spec_be48_val(b) == l0 + l1 * pow_64() + l2 * pow_128()
            + l3 * pow_192() + l4 * pow_256() + l5 * pow_320()
    ) by (nonlinear_arith)
        requires
            crate::math::spec_be_bytes_prefix(b@, 0) == 0,
            crate::math::spec_be_bytes_prefix(b@, 8) == l5,
            crate::math::spec_be_bytes_prefix(b@, 16)
                == crate::math::spec_be_bytes_prefix(b@, 8) * pow_64() + l4,
            crate::math::spec_be_bytes_prefix(b@, 24)
                == crate::math::spec_be_bytes_prefix(b@, 16) * pow_64() + l3,
            crate::math::spec_be_bytes_prefix(b@, 32)
                == crate::math::spec_be_bytes_prefix(b@, 24) * pow_64() + l2,
            crate::math::spec_be_bytes_prefix(b@, 40)
                == crate::math::spec_be_bytes_prefix(b@, 32) * pow_64() + l1,
            crate::math::spec_be_bytes_prefix(b@, 48)
                == crate::math::spec_be_bytes_prefix(b@, 40) * pow_64() + l0,
            spec_be48_val(b) == crate::math::spec_be_bytes_prefix(b@, 48),
            pow_128() == pow_64() * pow_64(),
            pow_192() == pow_128() * pow_64(),
            pow_256() == pow_192() * pow_64(),
            pow_320() == pow_256() * pow_64(),
    ;
}

#[inline(never)]
pub fn u384x64_from_be_bytes(b: &[u8; 48]) -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) == spec_be48_val(b),
{
    let l5 = read_u64_be(b, 0);
    let l4 = read_u64_be(b, 8);
    let l3 = read_u64_be(b, 16);
    let l2 = read_u64_be(b, 24);
    let l1 = read_u64_be(b, 32);
    let l0 = read_u64_be(b, 40);
    let out = [l0, l1, l2, l3, l4, l5];
    proof {
        lemma_read_u64_be_val(b, 0);
        lemma_read_u64_be_val(b, 8);
        lemma_read_u64_be_val(b, 16);
        lemma_read_u64_be_val(b, 24);
        lemma_read_u64_be_val(b, 32);
        lemma_read_u64_be_val(b, 40);
        lemma_be48_val_64x6(b, l0 as nat, l1 as nat, l2 as nat, l3 as nat, l4 as nat, l5 as nat);
    }
    out
}

#[inline(never)]
pub fn u384x64_to_be_bytes(a: &U384x64) -> (out: [u8; 48])
    ensures
        spec_be48_val(&out) == spec_u384x64_val(a),
{
    let mut out = [0u8; 48];
    write_u64_be(&mut out, 0, a[5]);
    write_u64_be(&mut out, 8, a[4]);
    write_u64_be(&mut out, 16, a[3]);
    write_u64_be(&mut out, 24, a[2]);
    write_u64_be(&mut out, 32, a[1]);
    write_u64_be(&mut out, 40, a[0]);
    proof {
        lemma_u64_be_bytes_eq(a[5], out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]);
        lemma_u64_be_bytes_eq(a[4], out[8], out[9], out[10], out[11], out[12], out[13], out[14], out[15]);
        lemma_u64_be_bytes_eq(a[3], out[16], out[17], out[18], out[19], out[20], out[21], out[22], out[23]);
        lemma_u64_be_bytes_eq(a[2], out[24], out[25], out[26], out[27], out[28], out[29], out[30], out[31]);
        lemma_u64_be_bytes_eq(a[1], out[32], out[33], out[34], out[35], out[36], out[37], out[38], out[39]);
        lemma_u64_be_bytes_eq(a[0], out[40], out[41], out[42], out[43], out[44], out[45], out[46], out[47]);
        lemma_be48_val_64x6(&out, a[0] as nat, a[1] as nat, a[2] as nat, a[3] as nat, a[4] as nat, a[5] as nat);
    }
    out
}

// ---------------------------------------------------------------------------
// Constant-Time Predicates, cmov, Add/Sub, Reduce
// ---------------------------------------------------------------------------

#[inline(always)]
pub fn ct_nonzero_u64(v: u64) -> (r: u64)
    ensures
        r <= 1,
        (r == 1) <==> (v != 0),
        (r == 0) <==> (v == 0),
{
    let neg = 0u64.wrapping_sub(v);
    let orv = ct_barrier_u64(v | neg);
    let nz: u64 = orv >> 63;
    proof {
        assert((orv >= v && orv >= neg)) by (bit_vector)
            requires orv == (v | neg);
        assert((orv >> 63u64) <= 1u64) by (bit_vector);
        assert(((orv >> 63u64) == 1u64) <==> (orv >= 0x8000_0000_0000_0000u64)) by (bit_vector);
        if v == 0u64 {
            assert(neg == 0u64);
            assert((0u64 | 0u64) == 0u64) by (bit_vector);
        } else {
            assert((v as nat) + (neg as nat) == 0x1_0000_0000_0000_0000nat);
            assert(orv >= 0x8000_0000_0000_0000u64);
        }
    }
    nz
}

proof fn lemma_u384x64_val_inj(a: &U384x64, b: &U384x64)
    requires
        spec_u384x64_val(a) == spec_u384x64_val(b),
    ensures
        a@ == b@,
{
    let a0 = a@[0] as nat;
    let a1 = a@[1] as nat;
    let a2 = a@[2] as nat;
    let a3 = a@[3] as nat;
    let a4 = a@[4] as nat;
    let a5 = a@[5] as nat;
    let b0 = b@[0] as nat;
    let b1 = b@[1] as nat;
    let b2 = b@[2] as nat;
    let b3 = b@[3] as nat;
    let b4 = b@[4] as nat;
    let b5 = b@[5] as nat;
    let p = pow_64();
    assert(a0 < p && a1 < p && a2 < p && a3 < p && a4 < p && a5 < p);
    assert(b0 < p && b1 < p && b2 < p && b3 < p && b4 < p && b5 < p);
    assert(a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5) by (nonlinear_arith)
        requires
            a0 < p && a1 < p && a2 < p && a3 < p && a4 < p && a5 < p,
            b0 < p && b1 < p && b2 < p && b3 < p && b4 < p && b5 < p,
            p > 0,
            pow_128() == p * p,
            pow_192() == pow_128() * p,
            pow_256() == pow_192() * p,
            pow_320() == pow_256() * p,
            a0 + a1 * p + a2 * pow_128() + a3 * pow_192() + a4 * pow_256() + a5 * pow_320()
                == b0 + b1 * p + b2 * pow_128() + b3 * pow_192() + b4 * pow_256() + b5 * pow_320(),
    ;
    assert(a@ =~= b@);
}

#[inline(never)]
pub fn u384x64_is_zero_ct(a: &U384x64) -> (r: u64)
    ensures
        r <= 1,
        (r == 1) <==> (spec_u384x64_val(a) == 0),
        (r == 0) <==> (spec_u384x64_val(a) != 0),
{
    let or_all = a[0] | a[1] | a[2] | a[3] | a[4] | a[5];
    let nz = ct_nonzero_u64(or_all);
    let r = 1u64 - nz;
    proof {
        let a0 = a@[0];
        let a1 = a@[1];
        let a2 = a@[2];
        let a3 = a@[3];
        let a4 = a@[4];
        let a5 = a@[5];
        assert((or_all == 0u64) <==> (a0 == 0u64 && a1 == 0u64 && a2 == 0u64
            && a3 == 0u64 && a4 == 0u64 && a5 == 0u64)) by (bit_vector)
            requires
                or_all == (a0 | a1 | a2 | a3 | a4 | a5),
        ;
        assert(pow_64() > 0 && pow_128() > 0 && pow_192() > 0 && pow_256() > 0 && pow_320() > 0);
    }
    r
}

#[inline(never)]
pub fn u384x64_eq_ct(a: &U384x64, b: &U384x64) -> (r: u64)
    ensures
        r <= 1,
        (r == 1) <==> (spec_u384x64_val(a) == spec_u384x64_val(b)),
{
    let d = (a[0] ^ b[0]) | (a[1] ^ b[1]) | (a[2] ^ b[2]) | (a[3] ^ b[3]) | (a[4] ^ b[4]) | (a[5] ^ b[5]);
    let nz = ct_nonzero_u64(d);
    let r = 1u64 - nz;
    proof {
        let a0 = a@[0];
        let a1 = a@[1];
        let a2 = a@[2];
        let a3 = a@[3];
        let a4 = a@[4];
        let a5 = a@[5];
        let b0 = b@[0];
        let b1 = b@[1];
        let b2 = b@[2];
        let b3 = b@[3];
        let b4 = b@[4];
        let b5 = b@[5];
        assert((d == 0u64) <==> (a0 == b0 && a1 == b1 && a2 == b2
            && a3 == b3 && a4 == b4 && a5 == b5)) by (bit_vector)
            requires
                d == ((a0 ^ b0) | (a1 ^ b1) | (a2 ^ b2) | (a3 ^ b3)
                    | (a4 ^ b4) | (a5 ^ b5)),
        ;
        if spec_u384x64_val(a) == spec_u384x64_val(b) {
            lemma_u384x64_val_inj(a, b);
        }
    }
    r
}

#[inline(always)]
pub fn u384x64_cmov_inline(a: &U384x64, b: &U384x64, choice: u64) -> (out: U384x64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out@ == a@,
        choice == 1 ==> out@ == b@,
        choice == 0 ==> spec_u384x64_val(&out) == spec_u384x64_val(a),
        choice == 1 ==> spec_u384x64_val(&out) == spec_u384x64_val(b),
{
    let m0 = 0u64.wrapping_sub(choice);
    let mask = ct_barrier_u64(m0);
    let out = [
        a[0] ^ (mask & (a[0] ^ b[0])),
        a[1] ^ (mask & (a[1] ^ b[1])),
        a[2] ^ (mask & (a[2] ^ b[2])),
        a[3] ^ (mask & (a[3] ^ b[3])),
        a[4] ^ (mask & (a[4] ^ b[4])),
        a[5] ^ (mask & (a[5] ^ b[5])),
    ];
    proof {
        assert(forall|x: u64, y: u64|
            #![auto]
            (choice == 0u64 ==> (x ^ (mask & (x ^ y))) == x)
                && (choice == 1u64 ==> (x ^ (mask & (x ^ y))) == y)) by (bit_vector)
            requires
                choice <= 1u64,
                choice == 0u64 ==> mask == 0u64,
                choice == 1u64 ==> mask == 0xffff_ffff_ffff_ffffu64,
        ;
        if choice == 0 {
            assert(out@ =~= a@);
        } else {
            assert(out@ =~= b@);
        }
    }
    out
}

#[inline(never)]
pub fn u384x64_cmov(a: &U384x64, b: &U384x64, choice: u64) -> (out: U384x64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out@ == a@,
        choice == 1 ==> out@ == b@,
        choice == 0 ==> spec_u384x64_val(&out) == spec_u384x64_val(a),
        choice == 1 ==> spec_u384x64_val(&out) == spec_u384x64_val(b),
{
    u384x64_cmov_inline(a, b, choice)
}

#[inline(always)]
fn split_u128_lo_hi(x: u128) -> (res: (u64, u64))
    ensures
        (x as nat) == (res.0 as nat) + (res.1 as nat) * pow_64(),
{
    let lo = (x & 0xffff_ffff_ffff_ffffu128) as u64;
    let hi = (x >> 64) as u64;
    proof {
        assert((x as nat) == (lo as nat) + (hi as nat) * 0x1_0000_0000_0000_0000nat) by (bit_vector)
            requires
                lo == (x & 0xffff_ffff_ffff_ffffu128) as u64,
                hi == (x >> 64u128) as u64,
        ;
    }
    (lo, hi)
}

#[inline(always)]
fn mul_u64_to_u128(a: u64, b: u64) -> (res: u128)
    ensures
        (res as nat) == (a as nat) * (b as nat),
        res <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001u128,
{
    proof {
        assert((a as nat) * (b as nat) <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001nat)
            by (nonlinear_arith)
            requires
                a <= 0xffff_ffff_ffff_ffffu64,
                b <= 0xffff_ffff_ffff_ffffu64,
        ;
    }
    (a as u128) * (b as u128)
}

proof fn lemma_add_limb_step(
    acc_s: nat,
    acc_ab: nat,
    s: nat,
    a: nat,
    b: nat,
    c_in: nat,
    c_out: nat,
    pk: nat,
    p: nat,
    pk1: nat,
)
    requires
        acc_s + c_in * pk == acc_ab,
        s + c_out * p == a + b + c_in,
        pk1 == pk * p,
    ensures
        (acc_s + s * pk) + c_out * pk1 == acc_ab + (a + b) * pk,
{
    assert((acc_s + s * pk) + c_out * (pk * p) == (acc_s + c_in * pk) + ((a + b) * pk))
        by (nonlinear_arith)
        requires
            s + c_out * p == a + b + c_in,
    ;
}

proof fn lemma_sub_limb_step(
    acc_d: nat,
    acc_b: nat,
    acc_a: nat,
    d: nat,
    a: nat,
    b: nat,
    b_in: nat,
    b_out: nat,
    pk: nat,
    p: nat,
    pk1: nat,
)
    requires
        acc_d + acc_b == acc_a + b_in * pk,
        d + b + b_in == a + b_out * p,
        pk1 == pk * p,
    ensures
        (acc_d + d * pk) + (acc_b + b * pk) == (acc_a + a * pk) + b_out * pk1,
{
    assert((acc_d + d * pk) + (acc_b + b * pk) == (acc_a + a * pk) + b_out * (pk * p))
        by (nonlinear_arith)
        requires
            acc_d + acc_b == acc_a + b_in * pk,
            d + b + b_in == a + b_out * p,
    ;
}

proof fn lemma_pow_chain()
    ensures
        pow_128() == pow_64() * pow_64(),
        pow_192() == pow_128() * pow_64(),
        pow_256() == pow_192() * pow_64(),
        pow_320() == pow_256() * pow_64(),
        pow_384() == pow_320() * pow_64(),
{
    assert(
        pow_128() == pow_64() * pow_64()
            && pow_192() == pow_128() * pow_64()
            && pow_256() == pow_192() * pow_64()
            && pow_320() == pow_256() * pow_64()
            && pow_384() == pow_320() * pow_64()
    ) by (compute_only);
}

#[inline(always)]
pub fn u384x64_add_raw(a: &U384x64, b: &U384x64) -> (res: (U384x64, u64))
    ensures
        res.1 <= 1,
        spec_u384x64_val(&res.0) + (res.1 as nat) * pow_384()
            == spec_u384x64_val(a) + spec_u384x64_val(b),
{
    let (s0, c0) = split_u128_lo_hi((a[0] as u128) + (b[0] as u128));
    let (s1, c1) = split_u128_lo_hi((a[1] as u128) + (b[1] as u128) + (c0 as u128));
    let (s2, c2) = split_u128_lo_hi((a[2] as u128) + (b[2] as u128) + (c1 as u128));
    let (s3, c3) = split_u128_lo_hi((a[3] as u128) + (b[3] as u128) + (c2 as u128));
    let (s4, c4) = split_u128_lo_hi((a[4] as u128) + (b[4] as u128) + (c3 as u128));
    let (s5, c5) = split_u128_lo_hi((a[5] as u128) + (b[5] as u128) + (c4 as u128));
    let sum = [s0, s1, s2, s3, s4, s5];
    proof {
        assert(c0 <= 1) by (nonlinear_arith)
            requires (s0 as nat) + (c0 as nat) * pow_64() == (a@[0] as nat) + (b@[0] as nat),
                a@[0] < pow_64(), b@[0] < pow_64(), pow_64() == 0x1_0000_0000_0000_0000nat;
        assert(c1 <= 1) by (nonlinear_arith)
            requires (s1 as nat) + (c1 as nat) * pow_64() == (a@[1] as nat) + (b@[1] as nat) + (c0 as nat),
                a@[1] < pow_64(), b@[1] < pow_64(), c0 <= 1, pow_64() == 0x1_0000_0000_0000_0000nat;
        assert(c2 <= 1) by (nonlinear_arith)
            requires (s2 as nat) + (c2 as nat) * pow_64() == (a@[2] as nat) + (b@[2] as nat) + (c1 as nat),
                a@[2] < pow_64(), b@[2] < pow_64(), c1 <= 1, pow_64() == 0x1_0000_0000_0000_0000nat;
        assert(c3 <= 1) by (nonlinear_arith)
            requires (s3 as nat) + (c3 as nat) * pow_64() == (a@[3] as nat) + (b@[3] as nat) + (c2 as nat),
                a@[3] < pow_64(), b@[3] < pow_64(), c2 <= 1, pow_64() == 0x1_0000_0000_0000_0000nat;
        assert(c4 <= 1) by (nonlinear_arith)
            requires (s4 as nat) + (c4 as nat) * pow_64() == (a@[4] as nat) + (b@[4] as nat) + (c3 as nat),
                a@[4] < pow_64(), b@[4] < pow_64(), c3 <= 1, pow_64() == 0x1_0000_0000_0000_0000nat;
        assert(c5 <= 1) by (nonlinear_arith)
            requires (s5 as nat) + (c5 as nat) * pow_64() == (a@[5] as nat) + (b@[5] as nat) + (c4 as nat),
                a@[5] < pow_64(), b@[5] < pow_64(), c4 <= 1, pow_64() == 0x1_0000_0000_0000_0000nat;
        let p = pow_64();
        let p2 = pow_128();
        let p3 = pow_192();
        let p4 = pow_256();
        let p5 = pow_320();
        let p6 = pow_384();
        lemma_pow_chain();
        lemma_add_limb_step(s0 as nat, (a@[0] as nat) + (b@[0] as nat), s1 as nat, a@[1] as nat, b@[1] as nat, c0 as nat, c1 as nat, p, p, p2);
        lemma_add_limb_step((s0 as nat) + (s1 as nat) * p, (a@[0] as nat) + (b@[0] as nat) + ((a@[1] as nat) + (b@[1] as nat)) * p, s2 as nat, a@[2] as nat, b@[2] as nat, c1 as nat, c2 as nat, p2, p, p3);
        lemma_add_limb_step((s0 as nat) + (s1 as nat) * p + (s2 as nat) * p2, (a@[0] as nat) + (b@[0] as nat) + ((a@[1] as nat) + (b@[1] as nat)) * p + ((a@[2] as nat) + (b@[2] as nat)) * p2, s3 as nat, a@[3] as nat, b@[3] as nat, c2 as nat, c3 as nat, p3, p, p4);
        lemma_add_limb_step((s0 as nat) + (s1 as nat) * p + (s2 as nat) * p2 + (s3 as nat) * p3, (a@[0] as nat) + (b@[0] as nat) + ((a@[1] as nat) + (b@[1] as nat)) * p + ((a@[2] as nat) + (b@[2] as nat)) * p2 + ((a@[3] as nat) + (b@[3] as nat)) * p3, s4 as nat, a@[4] as nat, b@[4] as nat, c3 as nat, c4 as nat, p4, p, p5);
        lemma_add_limb_step((s0 as nat) + (s1 as nat) * p + (s2 as nat) * p2 + (s3 as nat) * p3 + (s4 as nat) * p4, (a@[0] as nat) + (b@[0] as nat) + ((a@[1] as nat) + (b@[1] as nat)) * p + ((a@[2] as nat) + (b@[2] as nat)) * p2 + ((a@[3] as nat) + (b@[3] as nat)) * p3 + ((a@[4] as nat) + (b@[4] as nat)) * p4, s5 as nat, a@[5] as nat, b@[5] as nat, c4 as nat, c5 as nat, p5, p, p6);
        assert(((a@[0] as nat) + (b@[0] as nat)) + ((a@[1] as nat) + (b@[1] as nat)) * p + ((a@[2] as nat) + (b@[2] as nat)) * p2 + ((a@[3] as nat) + (b@[3] as nat)) * p3 + ((a@[4] as nat) + (b@[4] as nat)) * p4 + ((a@[5] as nat) + (b@[5] as nat)) * p5 == spec_u384x64_val(a) + spec_u384x64_val(b)) by (nonlinear_arith)
            requires spec_u384x64_val(a) == (a@[0] as nat) + (a@[1] as nat) * p + (a@[2] as nat) * p2 + (a@[3] as nat) * p3 + (a@[4] as nat) * p4 + (a@[5] as nat) * p5,
                spec_u384x64_val(b) == (b@[0] as nat) + (b@[1] as nat) * p + (b@[2] as nat) * p2 + (b@[3] as nat) * p3 + (b@[4] as nat) * p4 + (b@[5] as nat) * p5;
    }
    (sum, c5)
}

#[inline(always)]
fn sub_u64_borrow(a: u64, b: u64, bin: u64) -> (res: (u64, u64))
    requires
        bin <= 1,
    ensures
        res.1 <= 1,
        (res.0 as nat) + (b as nat) + (bin as nat) == (a as nat) + (res.1 as nat) * pow_64(),
{
    let lhs: u128 = 0x1_0000_0000_0000_0000u128 + (a as u128);
    let rhs: u128 = (b as u128) + (bin as u128);
    let d: u128 = lhs - rhs;
    let (lo, top) = split_u128_lo_hi(d);
    let bout: u64 = 1u64 - top;
    proof {
        assert(top <= 1);
    }
    (lo, bout)
}

#[inline(always)]
pub fn u384x64_sub_raw(a: &U384x64, b: &U384x64) -> (res: (U384x64, u64))
    ensures
        res.1 <= 1,
        spec_u384x64_val(&res.0) + spec_u384x64_val(b)
            == spec_u384x64_val(a) + (res.1 as nat) * pow_384(),
{
    let (d0, b0) = sub_u64_borrow(a[0], b[0], 0);
    let (d1, b1) = sub_u64_borrow(a[1], b[1], b0);
    let (d2, b2) = sub_u64_borrow(a[2], b[2], b1);
    let (d3, b3) = sub_u64_borrow(a[3], b[3], b2);
    let (d4, b4) = sub_u64_borrow(a[4], b[4], b3);
    let (d5, b5) = sub_u64_borrow(a[5], b[5], b4);
    let diff = [d0, d1, d2, d3, d4, d5];
    proof {
        let p = pow_64();
        let p2 = pow_128();
        let p3 = pow_192();
        let p4 = pow_256();
        let p5 = pow_320();
        let p6 = pow_384();
        lemma_pow_chain();
        lemma_sub_limb_step(d0 as nat, b@[0] as nat, a@[0] as nat, d1 as nat, a@[1] as nat, b@[1] as nat, b0 as nat, b1 as nat, p, p, p2);
        lemma_sub_limb_step((d0 as nat) + (d1 as nat) * p, (b@[0] as nat) + (b@[1] as nat) * p, (a@[0] as nat) + (a@[1] as nat) * p, d2 as nat, a@[2] as nat, b@[2] as nat, b1 as nat, b2 as nat, p2, p, p3);
        lemma_sub_limb_step((d0 as nat) + (d1 as nat) * p + (d2 as nat) * p2, (b@[0] as nat) + (b@[1] as nat) * p + (b@[2] as nat) * p2, (a@[0] as nat) + (a@[1] as nat) * p + (a@[2] as nat) * p2, d3 as nat, a@[3] as nat, b@[3] as nat, b2 as nat, b3 as nat, p3, p, p4);
        lemma_sub_limb_step((d0 as nat) + (d1 as nat) * p + (d2 as nat) * p2 + (d3 as nat) * p3, (b@[0] as nat) + (b@[1] as nat) * p + (b@[2] as nat) * p2 + (b@[3] as nat) * p3, (a@[0] as nat) + (a@[1] as nat) * p + (a@[2] as nat) * p2 + (a@[3] as nat) * p3, d4 as nat, a@[4] as nat, b@[4] as nat, b3 as nat, b4 as nat, p4, p, p5);
        lemma_sub_limb_step((d0 as nat) + (d1 as nat) * p + (d2 as nat) * p2 + (d3 as nat) * p3 + (d4 as nat) * p4, (b@[0] as nat) + (b@[1] as nat) * p + (b@[2] as nat) * p2 + (b@[3] as nat) * p3 + (b@[4] as nat) * p4, (a@[0] as nat) + (a@[1] as nat) * p + (a@[2] as nat) * p2 + (a@[3] as nat) * p3 + (a@[4] as nat) * p4, d5 as nat, a@[5] as nat, b@[5] as nat, b4 as nat, b5 as nat, p5, p, p6);
    }
    (diff, b5)
}

#[inline(never)]
pub fn u384x64_reduce_once(a: &U384x64, m: &U384x64) -> (out: U384x64)
    requires
        spec_u384x64_val(m) > 0,
    ensures
        spec_u384x64_val(a) < 2 * spec_u384x64_val(m) ==> (
            spec_u384x64_val(&out) == spec_u384x64_val(a) % spec_u384x64_val(m)
            && spec_u384x64_val(&out) < spec_u384x64_val(m)
        ),
{
    let (diff, borrow) = u384x64_sub_raw(a, m);
    let out = u384x64_cmov_inline(a, &diff, 1u64 - borrow);
    proof {
        lemma_u384x64_val_bound(a);
        lemma_u384x64_val_bound(&diff);
        let av = spec_u384x64_val(a);
        let mv = spec_u384x64_val(m);
        if av < 2 * mv {
            if borrow == 0 {
                assert(av >= mv);
                assert(spec_u384x64_val(&diff) == (av - mv) as nat);
                assert(spec_u384x64_val(&diff) < mv);
                assert(av % mv == (av - mv) as nat) by (nonlinear_arith)
                    requires mv <= av < 2 * mv;
            } else {
                assert(av < mv) by {
                    if av >= mv {
                        assert(spec_u384x64_val(&diff) == av + pow_384() - mv);
                        assert(spec_u384x64_val(&diff) >= pow_384());
                    }
                };
                assert(av % mv == av) by (nonlinear_arith)
                    requires av < mv;
            }
        }
    }
    out
}

#[inline(never)]
pub fn u384x64_add_mod(a: &U384x64, b: &U384x64, m: &U384x64) -> (out: U384x64)
    requires
        spec_u384x64_val(m) > 0,
    ensures
        (spec_u384x64_val(a) < spec_u384x64_val(m) && spec_u384x64_val(b) < spec_u384x64_val(m)) ==> (
            spec_u384x64_val(&out) == (spec_u384x64_val(a) + spec_u384x64_val(b)) % spec_u384x64_val(m)
            && spec_u384x64_val(&out) < spec_u384x64_val(m)
        ),
{
    let (sum, carry) = u384x64_add_raw(a, b);
    let (diff, borrow) = u384x64_sub_raw(&sum, m);
    let use_diff: u64 = carry | (1u64 - borrow);
    assert(use_diff <= 1u64 && ((use_diff == 1u64) <==> (carry == 1u64 || borrow == 0u64)))
        by (bit_vector)
        requires
            carry <= 1u64,
            borrow <= 1u64,
            use_diff == (carry | sub(1u64, borrow)),
    ;
    let out = u384x64_cmov_inline(&sum, &diff, use_diff);
    proof {
        lemma_u384x64_val_bound(a);
        lemma_u384x64_val_bound(b);
        lemma_u384x64_val_bound(&sum);
        lemma_u384x64_val_bound(&diff);
        let av = spec_u384x64_val(a);
        let bv = spec_u384x64_val(b);
        let mv = spec_u384x64_val(m);
        if av < mv && bv < mv {
            let s = av + bv;
            if s >= mv {
                assert(use_diff == 1u64) by {
                    if carry == 0 && borrow == 1 {
                        assert(spec_u384x64_val(&diff) == s + pow_384() - mv);
                        assert(spec_u384x64_val(&diff) >= pow_384());
                    }
                };
                assert(spec_u384x64_val(&diff) + mv + (carry as nat) * pow_384()
                    == s + (borrow as nat) * pow_384());
                assert(carry == borrow) by {
                    if carry == 0 && borrow == 1 {
                        assert(spec_u384x64_val(&diff) + mv == s + pow_384());
                        assert(spec_u384x64_val(&diff) >= pow_384());
                    } else if carry == 1 && borrow == 0 {
                        assert(spec_u384x64_val(&diff) + mv + pow_384() == s);
                        assert(mv < pow_384()) by { lemma_u384x64_val_bound(m); };
                    }
                };
                assert(spec_u384x64_val(&diff) == (s - mv) as nat);
                assert(s % mv == (s - mv) as nat) by (nonlinear_arith)
                    requires mv <= s < 2 * mv;
            } else {
                assert(carry == 0 && borrow == 1);
                assert(s % mv == s) by (nonlinear_arith)
                    requires s < mv;
            }
        }
    }
    out
}

#[inline(never)]
pub fn u384x64_sub_mod(a: &U384x64, b: &U384x64, m: &U384x64) -> (out: U384x64)
    requires
        spec_u384x64_val(m) > 0,
    ensures
        (spec_u384x64_val(a) < spec_u384x64_val(m) && spec_u384x64_val(b) < spec_u384x64_val(m)) ==> (
            spec_u384x64_val(&out) == (((spec_u384x64_val(a) + spec_u384x64_val(m)) - spec_u384x64_val(b)) as nat) % spec_u384x64_val(m)
            && spec_u384x64_val(&out) < spec_u384x64_val(m)
        ),
{
    let (diff, borrow) = u384x64_sub_raw(a, b);
    let (added, _) = u384x64_add_raw(&diff, m);
    let out = u384x64_cmov_inline(&diff, &added, borrow);
    proof {
        lemma_u384x64_val_bound(a);
        lemma_u384x64_val_bound(b);
        lemma_u384x64_val_bound(&diff);
        lemma_u384x64_val_bound(m);
        let av = spec_u384x64_val(a);
        let bv = spec_u384x64_val(b);
        let mv = spec_u384x64_val(m);
        if av < mv && bv < mv {
            if av >= bv {
                assert(borrow == 0);
                assert(spec_u384x64_val(&diff) == (av - bv) as nat);
                assert(((av + mv - bv) as nat) % mv == (av - bv) as nat) by (nonlinear_arith)
                    requires bv <= av < mv;
            } else {
                assert(borrow == 1);
                assert(spec_u384x64_val(&diff) + bv == av + pow_384());
                assert(spec_u384x64_val(&diff) + mv >= pow_384());
                assert(spec_u384x64_val(&added) == (av + mv - bv) as nat);
                assert(((av + mv - bv) as nat) % mv == (av + mv - bv) as nat) by (nonlinear_arith)
                    requires av < bv < mv;
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 6x64-bit CIOS Montgomery Multiplication (`F_p` and `F_n`)
// ---------------------------------------------------------------------------

pub open spec fn spec_u384x7_val(t0: u64, t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t_hi: u128) -> nat {
    (t0 as nat)
        + (t1 as nat) * pow_64()
        + (t2 as nat) * pow_128()
        + (t3 as nat) * pow_192()
        + (t4 as nat) * pow_256()
        + (t5 as nat) * pow_320()
        + (t_hi as nat) * pow_384()
}

proof fn lemma_mont_q_elim(s0: nat, m0: nat, m0_inv: nat, q: nat, c: nat, rem: nat)
    requires
        rem < 0x1_0000_0000_0000_0000nat,
        rem + c * 0x1_0000_0000_0000_0000nat == s0 + q * m0,
        q == (s0 * m0_inv) % 0x1_0000_0000_0000_0000nat,
        (m0 * m0_inv + 1) % 0x1_0000_0000_0000_0000nat == 0,
    ensures
        rem == 0,
{
    let b: int = 0x1_0000_0000_0000_0000int;
    assert((s0 as int + (q as int) * (m0 as int)) % b == 0) by {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            c as int,
            rem as int,
            b,
        );
        // First relate ((s0 * m0_inv) % B) * m0 mod B == (s0 * m0_inv * m0) mod B:
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
            (s0 * m0_inv) as int,
            m0 as int,
            b,
        );
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            s0 as int,
            (q * m0) as int,
            b,
        );
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            s0 as int,
            (s0 * m0_inv * m0) as int,
            b,
        );
        assert((s0 * m0_inv * m0) == s0 * (m0 * m0_inv)) by (nonlinear_arith);
        assert((s0 + s0 * (m0 * m0_inv)) == s0 * (m0 * m0_inv + 1)) by (nonlinear_arith);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(
            s0 as int,
            (m0 * m0_inv + 1) as int,
            b,
        );
        vstd::arithmetic::div_mod::lemma_small_mod(0, b as nat);
    };
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(c as int, rem as int, b);
    vstd::arithmetic::div_mod::lemma_small_mod(rem, b as nat);
}

proof fn lemma_cios_pass_step(
    acc_out: nat,
    acc_in: nat,
    out_k: nat,
    in_k: nat,
    x: nat,
    y_k: nat,
    c_in: nat,
    c_out: nat,
    pk: nat,
    p: nat,
    pk1: nat,
)
    requires
        acc_out + c_in * pk == acc_in,
        out_k + c_out * p == in_k + x * y_k + c_in,
        pk1 == pk * p,
    ensures
        (acc_out + out_k * pk) + c_out * pk1 == acc_in + (in_k + x * y_k) * pk,
{
    assert((acc_out + out_k * pk) + c_out * (pk * p) == (acc_out + c_in * pk) + ((in_k + x * y_k) * pk))
        by (nonlinear_arith)
        requires
            out_k + c_out * p == in_k + x * y_k + c_in,
    ;
}

proof fn lemma_mont_acc_step(
    v_prev: nat,
    v_next: nat,
    av_prev: nat,
    q_prev: nat,
    ai: nat,
    bv: nat,
    mv: nat,
    q_i: nat,
    pk: nat,
    p: nat,
    pk1: nat,
)
    requires
        v_prev * pk == av_prev * bv + q_prev * mv,
        v_next * p == v_prev + ai * bv + q_i * mv,
        pk1 == pk * p,
    ensures
        v_next * pk1 == (av_prev + ai * pk) * bv + (q_prev + q_i * pk) * mv,
{
    assert(v_next * (pk * p) == (v_prev * pk) + (ai * pk) * bv + (q_i * pk) * mv)
        by (nonlinear_arith)
        requires
            v_next * p == v_prev + ai * bv + q_i * mv,
    ;
    assert((av_prev * bv + q_prev * mv) + (ai * pk) * bv + (q_i * pk) * mv
        == (av_prev + ai * pk) * bv + (q_prev + q_i * pk) * mv)
        by (nonlinear_arith);
}

proof fn lemma_cios_pass2_assemble(
    lhs_p2: nat,
    rhs_p2: nat,
    sv0: nat,
    s1: nat,
    s2: nat,
    s3: nat,
    s4: nat,
    s5: nat,
    s_hi: nat,
    m0: nat,
    m1: nat,
    m2: nat,
    m3: nat,
    m4: nat,
    m5: nat,
    nt0: nat,
    nt1: nat,
    nt2: nat,
    nt3: nat,
    nt4: nat,
    nt5: nat,
    nt_hi: nat,
    c2_5: nat,
    q: nat,
    p: nat,
    p2: nat,
    p3: nat,
    p4: nat,
    p5: nat,
    p6: nat,
)
    requires
        lhs_p2 == rhs_p2,
        lhs_p2 == nt0 * p + nt1 * p2 + nt2 * p3 + nt3 * p4 + nt4 * p5 + c2_5 * p6,
        rhs_p2 == sv0 + q * m0 + (s1 + q * m1) * p + (s2 + q * m2) * p2
            + (s3 + q * m3) * p3 + (s4 + q * m4) * p4 + (s5 + q * m5) * p5,
        nt5 + nt_hi * p == s_hi + c2_5,
        p2 == p * p,
        p3 == p2 * p,
        p4 == p3 * p,
        p5 == p4 * p,
        p6 == p5 * p,
    ensures
        (nt0 + nt1 * p + nt2 * p2 + nt3 * p3 + nt4 * p4 + nt5 * p5 + nt_hi * p6) * p
            == (sv0 + s1 * p + s2 * p2 + s3 * p3 + s4 * p4 + s5 * p5 + s_hi * p6)
                + q * (m0 + m1 * p + m2 * p2 + m3 * p3 + m4 * p4 + m5 * p5),
{
    let ntv = nt0 + nt1 * p + nt2 * p2 + nt3 * p3 + nt4 * p4 + nt5 * p5 + nt_hi * p6;
    assert(ntv * p == nt0 * p + (nt1 * p) * p + (nt2 * p2) * p + (nt3 * p3) * p
        + (nt4 * p4) * p + (nt5 * p5) * p + (nt_hi * p6) * p) by (nonlinear_arith)
        requires
            ntv == nt0 + nt1 * p + nt2 * p2 + nt3 * p3 + nt4 * p4 + nt5 * p5 + nt_hi * p6,
    ;
    assert((nt1 * p) * p == nt1 * p2) by (nonlinear_arith) requires p2 == p * p;
    assert((nt2 * p2) * p == nt2 * p3) by (nonlinear_arith) requires p3 == p2 * p;
    assert((nt3 * p3) * p == nt3 * p4) by (nonlinear_arith) requires p4 == p3 * p;
    assert((nt4 * p4) * p == nt4 * p5) by (nonlinear_arith) requires p5 == p4 * p;
    assert((nt5 * p5) * p == nt5 * p6) by (nonlinear_arith) requires p6 == p5 * p;
    assert((nt_hi * p6) * p == (nt_hi * p) * p6) by (nonlinear_arith);
    assert(nt5 * p6 + (nt_hi * p) * p6 == (nt5 + nt_hi * p) * p6) by (nonlinear_arith);
    assert(ntv * p + c2_5 * p6 == lhs_p2 + (s_hi + c2_5) * p6) by (nonlinear_arith)
        requires
            ntv * p == (nt0 * p + nt1 * p2 + nt2 * p3 + nt3 * p4 + nt4 * p5) + (nt5 + nt_hi * p) * p6,
            lhs_p2 == (nt0 * p + nt1 * p2 + nt2 * p3 + nt3 * p4 + nt4 * p5) + c2_5 * p6,
            nt5 + nt_hi * p == s_hi + c2_5,
    ;
    assert((s1 + q * m1) * p == s1 * p + q * (m1 * p)) by (nonlinear_arith);
    assert((s2 + q * m2) * p2 == s2 * p2 + q * (m2 * p2)) by (nonlinear_arith);
    assert((s3 + q * m3) * p3 == s3 * p3 + q * (m3 * p3)) by (nonlinear_arith);
    assert((s4 + q * m4) * p4 == s4 * p4 + q * (m4 * p4)) by (nonlinear_arith);
    assert((s5 + q * m5) * p5 == s5 * p5 + q * (m5 * p5)) by (nonlinear_arith);
    assert(q * m0 + q * (m1 * p) + q * (m2 * p2) + q * (m3 * p3) + q * (m4 * p4) + q * (m5 * p5)
        == q * (m0 + m1 * p + m2 * p2 + m3 * p3 + m4 * p4 + m5 * p5)) by (nonlinear_arith);
    assert((s_hi + c2_5) * p6 == s_hi * p6 + c2_5 * p6) by (nonlinear_arith);
}

#[verifier::rlimit(30)]
#[inline(always)]
fn cios_step64(
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    t4: u64,
    t5: u64,
    t_hi: u128,
    ai: u64,
    b: &U384x64,
    m: &U384x64,
    m0_inv: u64,
) -> (res: (u64, u64, u64, u64, u64, u64, u128, Ghost<nat>))
    requires
        t_hi <= 1,
        ((m@[0] as nat) * (m0_inv as nat) + 1) % pow_64() == 0,
    ensures
        res.6 <= 1,
        spec_u384x7_val(res.0, res.1, res.2, res.3, res.4, res.5, res.6) * pow_64()
            == spec_u384x7_val(t0, t1, t2, t3, t4, t5, t_hi) + (ai as nat) * spec_u384x64_val(b)
                + res.7@ * spec_u384x64_val(m),
        res.7@ < pow_64(),
{
    let (s0, c1_0) = split_u128_lo_hi((t0 as u128) + mul_u64_to_u128(ai, b[0]));
    let (s1, c1_1) = split_u128_lo_hi((t1 as u128) + mul_u64_to_u128(ai, b[1]) + (c1_0 as u128));
    let (s2, c1_2) = split_u128_lo_hi((t2 as u128) + mul_u64_to_u128(ai, b[2]) + (c1_1 as u128));
    let (s3, c1_3) = split_u128_lo_hi((t3 as u128) + mul_u64_to_u128(ai, b[3]) + (c1_2 as u128));
    let (s4, c1_4) = split_u128_lo_hi((t4 as u128) + mul_u64_to_u128(ai, b[4]) + (c1_3 as u128));
    let (s5, c1_5) = split_u128_lo_hi((t5 as u128) + mul_u64_to_u128(ai, b[5]) + (c1_4 as u128));
    let s_hi: u128 = t_hi + (c1_5 as u128);

    let q: u64 = s0.wrapping_mul(m0_inv);
    let (_rem0, c2_0) = split_u128_lo_hi((s0 as u128) + mul_u64_to_u128(q, m[0]));
    let (nt0, c2_1) = split_u128_lo_hi((s1 as u128) + mul_u64_to_u128(q, m[1]) + (c2_0 as u128));
    let (nt1, c2_2) = split_u128_lo_hi((s2 as u128) + mul_u64_to_u128(q, m[2]) + (c2_1 as u128));
    let (nt2, c2_3) = split_u128_lo_hi((s3 as u128) + mul_u64_to_u128(q, m[3]) + (c2_2 as u128));
    let (nt3, c2_4) = split_u128_lo_hi((s4 as u128) + mul_u64_to_u128(q, m[4]) + (c2_3 as u128));
    let (nt4, c2_5) = split_u128_lo_hi((s5 as u128) + mul_u64_to_u128(q, m[5]) + (c2_4 as u128));
    let top: u128 = s_hi + (c2_5 as u128);
    let (nt5, nt_hi64) = split_u128_lo_hi(top);
    let nt_hi: u128 = nt_hi64 as u128;

    proof {
        assert(s_hi <= 0x1_0000_0000_0000_0000u128);
        assert(top <= 0x1_ffff_ffff_ffff_ffffu128);
        assert(nt_hi64 <= 1);
        lemma_mont_q_elim(
            s0 as nat,
            m@[0] as nat,
            m0_inv as nat,
            q as nat,
            c2_0 as nat,
            _rem0 as nat,
        );
        let b0 = b@[0] as nat;
        let b1 = b@[1] as nat;
        let b2 = b@[2] as nat;
        let b3 = b@[3] as nat;
        let b4 = b@[4] as nat;
        let b5 = b@[5] as nat;
        let m0 = m@[0] as nat;
        let m1 = m@[1] as nat;
        let m2 = m@[2] as nat;
        let m3 = m@[3] as nat;
        let m4 = m@[4] as nat;
        let m5 = m@[5] as nat;
        let p = pow_64();
        let p2 = pow_128();
        let p3 = pow_192();
        let p4 = pow_256();
        let p5 = pow_320();
        let p6 = pow_384();
        lemma_pow_chain();
        let sv0 = s0 as nat;
        let tv0 = t0 as nat;
        lemma_cios_pass_step(sv0, tv0 + (ai as nat) * b0, s1 as nat, t1 as nat, ai as nat, b1, c1_0 as nat, c1_1 as nat, p, p, p2);
        lemma_cios_pass_step(sv0 + (s1 as nat) * p, tv0 + (ai as nat) * b0 + ((t1 as nat) + (ai as nat) * b1) * p, s2 as nat, t2 as nat, ai as nat, b2, c1_1 as nat, c1_2 as nat, p2, p, p3);
        lemma_cios_pass_step(sv0 + (s1 as nat) * p + (s2 as nat) * p2, tv0 + (ai as nat) * b0 + ((t1 as nat) + (ai as nat) * b1) * p + ((t2 as nat) + (ai as nat) * b2) * p2, s3 as nat, t3 as nat, ai as nat, b3, c1_2 as nat, c1_3 as nat, p3, p, p4);
        lemma_cios_pass_step(sv0 + (s1 as nat) * p + (s2 as nat) * p2 + (s3 as nat) * p3, tv0 + (ai as nat) * b0 + ((t1 as nat) + (ai as nat) * b1) * p + ((t2 as nat) + (ai as nat) * b2) * p2 + ((t3 as nat) + (ai as nat) * b3) * p3, s4 as nat, t4 as nat, ai as nat, b4, c1_3 as nat, c1_4 as nat, p4, p, p5);
        lemma_cios_pass_step(sv0 + (s1 as nat) * p + (s2 as nat) * p2 + (s3 as nat) * p3 + (s4 as nat) * p4, tv0 + (ai as nat) * b0 + ((t1 as nat) + (ai as nat) * b1) * p + ((t2 as nat) + (ai as nat) * b2) * p2 + ((t3 as nat) + (ai as nat) * b3) * p3 + ((t4 as nat) + (ai as nat) * b4) * p4, s5 as nat, t5 as nat, ai as nat, b5, c1_4 as nat, c1_5 as nat, p5, p, p6);
        let pass1_s = sv0 + (s1 as nat) * p + (s2 as nat) * p2 + (s3 as nat) * p3 + (s4 as nat) * p4 + (s5 as nat) * p5 + (s_hi as nat) * p6;
        let tv_full = spec_u384x7_val(t0, t1, t2, t3, t4, t5, t_hi);
        let bv_full = spec_u384x64_val(b);
        assert(((t1 as nat) + (ai as nat) * b1) * p == (t1 as nat) * p + (ai as nat) * (b1 * p)) by (nonlinear_arith);
        assert(((t2 as nat) + (ai as nat) * b2) * p2 == (t2 as nat) * p2 + (ai as nat) * (b2 * p2)) by (nonlinear_arith);
        assert(((t3 as nat) + (ai as nat) * b3) * p3 == (t3 as nat) * p3 + (ai as nat) * (b3 * p3)) by (nonlinear_arith);
        assert(((t4 as nat) + (ai as nat) * b4) * p4 == (t4 as nat) * p4 + (ai as nat) * (b4 * p4)) by (nonlinear_arith);
        assert(((t5 as nat) + (ai as nat) * b5) * p5 == (t5 as nat) * p5 + (ai as nat) * (b5 * p5)) by (nonlinear_arith);
        assert((ai as nat) * b0 + (ai as nat) * (b1 * p) + (ai as nat) * (b2 * p2) + (ai as nat) * (b3 * p3) + (ai as nat) * (b4 * p4) + (ai as nat) * (b5 * p5)
            == (ai as nat) * bv_full) by (nonlinear_arith)
            requires bv_full == b0 + b1 * p + b2 * p2 + b3 * p3 + b4 * p4 + b5 * p5;
        assert(((t_hi as nat) + (c1_5 as nat)) * p6 == (t_hi as nat) * p6 + (c1_5 as nat) * p6) by (nonlinear_arith);
        assert(pass1_s == tv_full + (ai as nat) * bv_full);
        lemma_cios_pass_step(0, sv0 + (q as nat) * m0, nt0 as nat, s1 as nat, q as nat, m1, c2_0 as nat, c2_1 as nat, p, p, p2);
        lemma_cios_pass_step((nt0 as nat) * p, sv0 + (q as nat) * m0 + ((s1 as nat) + (q as nat) * m1) * p, nt1 as nat, s2 as nat, q as nat, m2, c2_1 as nat, c2_2 as nat, p2, p, p3);
        lemma_cios_pass_step((nt0 as nat) * p + (nt1 as nat) * p2, sv0 + (q as nat) * m0 + ((s1 as nat) + (q as nat) * m1) * p + ((s2 as nat) + (q as nat) * m2) * p2, nt2 as nat, s3 as nat, q as nat, m3, c2_2 as nat, c2_3 as nat, p3, p, p4);
        lemma_cios_pass_step((nt0 as nat) * p + (nt1 as nat) * p2 + (nt2 as nat) * p3, sv0 + (q as nat) * m0 + ((s1 as nat) + (q as nat) * m1) * p + ((s2 as nat) + (q as nat) * m2) * p2 + ((s3 as nat) + (q as nat) * m3) * p3, nt3 as nat, s4 as nat, q as nat, m4, c2_3 as nat, c2_4 as nat, p4, p, p5);
        lemma_cios_pass_step((nt0 as nat) * p + (nt1 as nat) * p2 + (nt2 as nat) * p3 + (nt3 as nat) * p4, sv0 + (q as nat) * m0 + ((s1 as nat) + (q as nat) * m1) * p + ((s2 as nat) + (q as nat) * m2) * p2 + ((s3 as nat) + (q as nat) * m3) * p3 + ((s4 as nat) + (q as nat) * m4) * p4, nt4 as nat, s5 as nat, q as nat, m5, c2_4 as nat, c2_5 as nat, p5, p, p6);
        let lhs_p2 = (nt0 as nat) * p + (nt1 as nat) * p2 + (nt2 as nat) * p3 + (nt3 as nat) * p4 + (nt4 as nat) * p5 + (c2_5 as nat) * p6;
        let rhs_p2 = sv0 + (q as nat) * m0 + ((s1 as nat) + (q as nat) * m1) * p + ((s2 as nat) + (q as nat) * m2) * p2 + ((s3 as nat) + (q as nat) * m3) * p3 + ((s4 as nat) + (q as nat) * m4) * p4 + ((s5 as nat) + (q as nat) * m5) * p5;
        lemma_cios_pass2_assemble(
            lhs_p2, rhs_p2,
            sv0, s1 as nat, s2 as nat, s3 as nat, s4 as nat, s5 as nat, s_hi as nat,
            m0, m1, m2, m3, m4, m5,
            nt0 as nat, nt1 as nat, nt2 as nat, nt3 as nat, nt4 as nat, nt5 as nat, nt_hi as nat,
            c2_5 as nat, q as nat,
            p, p2, p3, p4, p5, p6,
        );
    }
    (nt0, nt1, nt2, nt3, nt4, nt5, nt_hi, Ghost(q as nat))
}

proof fn lemma_mont_mul_inner_post(
    av: nat,
    bv: nat,
    mv: nat,
    tv: nat,
    diff_v: nat,
    out_v: nat,
    t_hi: nat,
    borrow: u64,
    use_diff: u64,
    q0: nat,
    q1: nat,
    q2: nat,
    q3: nat,
    q4: nat,
    q5: nat,
    v1: nat,
    v2: nat,
    v3: nat,
    v4: nat,
    v5: nat,
    p: nat,
    p2: nat,
    p3: nat,
    p4: nat,
    p5: nat,
    p6: nat,
    a0: nat,
    a1: nat,
    a2: nat,
    a3: nat,
    a4: nat,
    a5: nat,
    t_val: nat,
)
    requires
        p > 0,
        p2 == p * p && p3 == p2 * p && p4 == p3 * p && p5 == p4 * p && p6 == p5 * p,
        mv > 0 && mv < p6,
        bv < mv,
        av < p6,
        t_val < p6,
        diff_v < p6,
        tv == t_val + t_hi * p6,
        diff_v + mv == t_val + (borrow as nat) * p6,
        borrow <= 1,
        use_diff <= 1,
        (use_diff == 1u64) <==> (t_hi != 0 || borrow == 0u64),
        use_diff == 0u64 ==> out_v == t_val,
        use_diff == 1u64 ==> out_v == diff_v,
        q0 < p && q1 < p && q2 < p && q3 < p && q4 < p && q5 < p,
        av == a0 + a1 * p + a2 * p2 + a3 * p3 + a4 * p4 + a5 * p5,
        v1 * p == a0 * bv + q0 * mv,
        v2 * p == v1 + a1 * bv + q1 * mv,
        v3 * p == v2 + a2 * bv + q2 * mv,
        v4 * p == v3 + a3 * bv + q3 * mv,
        v5 * p == v4 + a4 * bv + q4 * mv,
        tv * p == v5 + a5 * bv + q5 * mv,
    ensures
        out_v < mv,
        (out_v * p6) % mv == (av * bv) % mv,
{
    let q_full: nat = q0 + q1 * p + q2 * p2 + q3 * p3 + q4 * p4 + q5 * p5;
    lemma_mont_acc_step(v1, v2, a0, q0, a1, bv, mv, q1, p, p, p2);
    lemma_mont_acc_step(v2, v3, a0 + a1 * p, q0 + q1 * p, a2, bv, mv, q2, p2, p, p3);
    lemma_mont_acc_step(v3, v4, a0 + a1 * p + a2 * p2, q0 + q1 * p + q2 * p2, a3, bv, mv, q3, p3, p, p4);
    lemma_mont_acc_step(v4, v5, a0 + a1 * p + a2 * p2 + a3 * p3, q0 + q1 * p + q2 * p2 + q3 * p3, a4, bv, mv, q4, p4, p, p5);
    lemma_mont_acc_step(v5, tv, a0 + a1 * p + a2 * p2 + a3 * p3 + a4 * p4, q0 + q1 * p + q2 * p2 + q3 * p3 + q4 * p4, a5, bv, mv, q5, p5, p, p6);
    assert(q0 < p && (q0 + q1 * p) < p2) by (nonlinear_arith)
        requires q0 < p, q1 < p, p2 == p * p, p > 0;
    assert((q0 + q1 * p + q2 * p2) < p3) by (nonlinear_arith)
        requires (q0 + q1 * p) < p2, q2 < p, p3 == p2 * p, p > 0;
    assert((q0 + q1 * p + q2 * p2 + q3 * p3) < p4) by (nonlinear_arith)
        requires (q0 + q1 * p + q2 * p2) < p3, q3 < p, p4 == p3 * p, p > 0;
    assert((q0 + q1 * p + q2 * p2 + q3 * p3 + q4 * p4) < p5) by (nonlinear_arith)
        requires (q0 + q1 * p + q2 * p2 + q3 * p3) < p4, q4 < p, p5 == p4 * p, p > 0;
    assert(q_full < p6) by (nonlinear_arith)
        requires (q0 + q1 * p + q2 * p2 + q3 * p3 + q4 * p4) < p5, q5 < p,
            q_full == q0 + q1 * p + q2 * p2 + q3 * p3 + q4 * p4 + q5 * p5,
            p6 == p5 * p, p > 0;
    assert(tv < 2 * mv) by (nonlinear_arith)
        requires
            tv * p6 == av * bv + q_full * mv,
            av < p6,
            bv < mv,
            q_full < p6,
            mv > 0;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        q_full as int,
        (av * bv) as int,
        mv as int,
    );
    if tv >= mv {
        assert(use_diff == 1u64) by {
            if t_hi == 0 && borrow == 1 {
                assert(diff_v == t_val + p6 - mv);
                assert(diff_v >= p6);
            }
        };
        assert(diff_v == (tv - mv) as nat) by (nonlinear_arith)
            requires
                tv == t_val + t_hi * p6,
                diff_v + mv == t_val + (borrow as nat) * p6,
                t_hi == 0 || t_hi >= 1,
                mv <= tv < 2 * mv,
                mv < p6,
                diff_v < p6,
                borrow <= 1,
        ;
        assert(((tv - mv) as nat) * p6 + (mv * p6) == tv * p6) by (nonlinear_arith)
            requires tv >= mv;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            p6 as int,
            (((tv - mv) as nat) * p6) as int,
            mv as int,
        );
    } else {
        if t_hi >= 1 {
            assert(tv >= p6) by (nonlinear_arith)
                requires t_hi >= 1, tv == t_val + t_hi * p6;
        }
        assert(t_hi == 0);
        assert(borrow == 1);
        assert(use_diff == 0u64);
    }
}

#[verifier::rlimit(20)]
#[inline(always)]
#[allow(unused_variables)]
pub(crate) fn u384x64_mont_mul_scalar(a: &U384x64, b: &U384x64, m: &U384x64, m0_inv: u64) -> (out: U384x64)
    requires
        spec_u384x64_val(m) > 0,
        ((m@[0] as nat) * (m0_inv as nat) + 1) % pow_64() == 0,
    ensures
        spec_u384x64_val(b) < spec_u384x64_val(m) ==> (
            spec_u384x64_val(&out) < spec_u384x64_val(m)
            && (spec_u384x64_val(&out) * pow_384()) % spec_u384x64_val(m)
                == (spec_u384x64_val(a) * spec_u384x64_val(b)) % spec_u384x64_val(m)
        ),
{
    let (t0_1, t1_1, t2_1, t3_1, t4_1, t5_1, thi_1, q0) = cios_step64(0, 0, 0, 0, 0, 0, 0, a[0], b, m, m0_inv);
    let (t0_2, t1_2, t2_2, t3_2, t4_2, t5_2, thi_2, q1) = cios_step64(t0_1, t1_1, t2_1, t3_1, t4_1, t5_1, thi_1, a[1], b, m, m0_inv);
    let (t0_3, t1_3, t2_3, t3_3, t4_3, t5_3, thi_3, q2) = cios_step64(t0_2, t1_2, t2_2, t3_2, t4_2, t5_2, thi_2, a[2], b, m, m0_inv);
    let (t0_4, t1_4, t2_4, t3_4, t4_4, t5_4, thi_4, q3) = cios_step64(t0_3, t1_3, t2_3, t3_3, t4_3, t5_3, thi_3, a[3], b, m, m0_inv);
    let (t0_5, t1_5, t2_5, t3_5, t4_5, t5_5, thi_5, q4) = cios_step64(t0_4, t1_4, t2_4, t3_4, t4_4, t5_4, thi_4, a[4], b, m, m0_inv);
    let (t0, t1, t2, t3, t4, t5, t_hi, q5) = cios_step64(t0_5, t1_5, t2_5, t3_5, t4_5, t5_5, thi_5, a[5], b, m, m0_inv);

    let t: U384x64 = [t0, t1, t2, t3, t4, t5];
    let (diff, borrow) = u384x64_sub_raw(&t, m);
    let th_nz = ct_nonzero_u64(t_hi as u64);
    let nb = 1u64 - borrow;
    let use_diff = th_nz | nb;
    assert(use_diff <= 1u64 && ((use_diff == 1u64) <==> (th_nz == 1u64 || nb == 1u64)))
        by (bit_vector)
        requires
            th_nz <= 1u64,
            nb <= 1u64,
            use_diff == (th_nz | nb),
    ;
    let out = u384x64_cmov_inline(&t, &diff, use_diff);

    proof {
        lemma_u384x64_val_bound(a);
        lemma_u384x64_val_bound(&t);
        lemma_u384x64_val_bound(&diff);
        lemma_u384x64_val_bound(m);
        let mv = spec_u384x64_val(m);
        let bv = spec_u384x64_val(b);
        if bv < mv {
            let v1 = spec_u384x7_val(t0_1, t1_1, t2_1, t3_1, t4_1, t5_1, thi_1);
            let v2 = spec_u384x7_val(t0_2, t1_2, t2_2, t3_2, t4_2, t5_2, thi_2);
            let v3 = spec_u384x7_val(t0_3, t1_3, t2_3, t3_3, t4_3, t5_3, thi_3);
            let v4 = spec_u384x7_val(t0_4, t1_4, t2_4, t3_4, t4_4, t5_4, thi_4);
            let v5 = spec_u384x7_val(t0_5, t1_5, t2_5, t3_5, t4_5, t5_5, thi_5);
            let tv = spec_u384x7_val(t0, t1, t2, t3, t4, t5, t_hi);
            lemma_pow_chain();
            lemma_mont_mul_inner_post(
                spec_u384x64_val(a), bv, mv, tv, spec_u384x64_val(&diff), spec_u384x64_val(&out),
                t_hi as nat, borrow, use_diff,
                q0@, q1@, q2@, q3@, q4@, q5@,
                v1, v2, v3, v4, v5,
                pow_64(), pow_128(), pow_192(), pow_256(), pow_320(), pow_384(),
                a@[0] as nat, a@[1] as nat, a@[2] as nat, a@[3] as nat, a@[4] as nat, a@[5] as nat,
                spec_u384x64_val(&t),
            );
        }
    }
    out
}

#[inline(always)]
fn u384x64_mont_mul_inner(a: &U384x64, b: &U384x64, m: &U384x64, m0_inv: u64) -> (out: U384x64)
    requires
        spec_u384x64_val(m) > 0,
        ((m@[0] as nat) * (m0_inv as nat) + 1) % pow_64() == 0,
    ensures
        spec_u384x64_val(b) < spec_u384x64_val(m) ==> (
            spec_u384x64_val(&out) < spec_u384x64_val(m)
            && (spec_u384x64_val(&out) * pow_384()) % spec_u384x64_val(m)
                == (spec_u384x64_val(a) * spec_u384x64_val(b)) % spec_u384x64_val(m)
        ),
{
    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_BMI2_ADX) != 0 {
        crate::simd_hs::u384_mont_mul_bmi2_adx(a, b, m, m0_inv)
    } else {
        u384x64_mont_mul_scalar(a, b, m, m0_inv)
    }
}

proof fn lemma_mont_from_mul(out_v: nat, a_v: nat, b_v: nat, m: nat, r: nat, rinv: nat)
    requires
        m > 3,
        (r * rinv) % m == 1,
        (out_v * r) % m == (a_v * b_v) % m,
    ensures
        (out_v * rinv) % m == (((a_v * rinv) % m) * ((b_v * rinv) % m)) % m,
{
    let m_i = m as int;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        (out_v * rinv) as int,
        (r * rinv) as int,
        m_i,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(
        (out_v * rinv) as int,
        (r * rinv) as int,
        m_i,
    );
    assert((out_v * rinv) * (r * rinv) == (out_v * r) * (rinv * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        (out_v * r) as int,
        (rinv * rinv) as int,
        m_i,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        (a_v * b_v) as int,
        (rinv * rinv) as int,
        m_i,
    );
    assert((a_v * b_v) * (rinv * rinv) == (a_v * rinv) * (b_v * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(
        (a_v * rinv) as int,
        (b_v * rinv) as int,
        m_i,
    );
}

#[inline(never)]
pub fn p384_fp_mont_mul64(a: &U384x64, b: &U384x64) -> (out: U384x64)
    ensures
        spec_u384x64_val(b) < spec_p384_p() ==> (
            spec_u384x64_val(&out) < spec_p384_p()
            && (spec_u384x64_val(&out) * pow_384()) % spec_p384_p()
                == (spec_u384x64_val(a) * spec_u384x64_val(b)) % spec_p384_p()
            && spec_p384_fp_from_mont(spec_u384x64_val(&out))
                == (spec_p384_fp_from_mont(spec_u384x64_val(a))
                    * spec_p384_fp_from_mont(spec_u384x64_val(b))) % spec_p384_p()
        ),
{
    let p64 = p384_p64();
    proof {
        reveal(spec_p384_pow_mod);
        lemma_p384_constants64_facts();
        assert((0x0000_0000_ffff_ffffnat * 0x0000_0001_0000_0001nat + 1) % pow_64() == 0)
            by (compute_only);
    }
    let out = u384x64_mont_mul_inner(a, b, &p64, 0x0000_0001_0000_0001u64);
    proof {
        let p = spec_p384_p();
        let rinv = spec_p384_rinv_mod_p();
        if spec_u384x64_val(b) < p {
            reveal(spec_p384_unmont);
            lemma_mont_from_mul(
                spec_u384x64_val(&out),
                spec_u384x64_val(a),
                spec_u384x64_val(b),
                p,
                pow_384(),
                rinv,
            );
        }
    }
    out
}

#[inline(never)]
pub fn p384_fn_mont_mul64(a: &U384x64, b: &U384x64) -> (out: U384x64)
    ensures
        spec_u384x64_val(b) < spec_p384_n() ==> (
            spec_u384x64_val(&out) < spec_p384_n()
            && (spec_u384x64_val(&out) * pow_384()) % spec_p384_n()
                == (spec_u384x64_val(a) * spec_u384x64_val(b)) % spec_p384_n()
            && spec_p384_fn_from_mont(spec_u384x64_val(&out))
                == (spec_p384_fn_from_mont(spec_u384x64_val(a))
                    * spec_p384_fn_from_mont(spec_u384x64_val(b))) % spec_p384_n()
        ),
{
    let n64 = p384_n64();
    proof {
        reveal(spec_p384_pow_mod);
        lemma_p384_constants64_facts();
        assert((0xecec_196a_ccc5_2973nat * 0x6ed4_6089_e88f_dc45nat + 1) % pow_64() == 0)
            by (compute_only);
    }
    let out = u384x64_mont_mul_inner(a, b, &n64, 0x6ed4_6089_e88f_dc45u64);
    proof {
        let n = spec_p384_n();
        let rinv = spec_p384_rinv_mod_n();
        if spec_u384x64_val(b) < n {
            lemma_mont_from_mul(
                spec_u384x64_val(&out),
                spec_u384x64_val(a),
                spec_u384x64_val(b),
                n,
                pow_384(),
                rinv,
            );
        }
    }
    out
}

proof fn lemma_mont_unmont_mul(
    out_v: nat,
    ab_v: nat,
    a_v: nat,
    b_v: nat,
    m: nat,
    r: nat,
    rinv: nat,
)
    requires
        m > 3,
        out_v < m,
        (r * rinv) % m == 1,
        (ab_v * r) % m == (a_v * b_v) % m,
        (out_v * r) % m == (ab_v * ((r * r) % m)) % m,
    ensures
        out_v == (a_v * b_v) % m,
{
    let m_i = m as int;
    // (out_v * r) % m == (ab_v * (r * r)) % m
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(ab_v as int, (r * r) as int, m_i);
    // Multiply both sides by rinv:
    // ((out_v * r) * rinv) % m == out_v % m == out_v
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((out_v * r) as int, rinv as int, m_i);
    assert((out_v * r) * rinv == out_v * (r * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(out_v as int, (r * rinv) as int, m_i);
    vstd::arithmetic::div_mod::lemma_small_mod(out_v, m);
    // ((ab_v * (r * r)) * rinv) % m == ((ab_v * r) * (r * rinv)) % m == (ab_v * r) % m == (a_v * b_v) % m
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((ab_v * (r * r)) as int, rinv as int, m_i);
    assert((ab_v * (r * r)) * rinv == (ab_v * r) * (r * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right((ab_v * r) as int, (r * rinv) as int, m_i);
    vstd::arithmetic::div_mod::lemma_mod_twice((a_v * b_v) as int, m_i);
}

#[inline(never)]
pub fn p384_fp_mul_mod(a: &U384x64, b: &U384x64) -> (out: U384x64)
    ensures
        spec_u384x64_val(b) < spec_p384_p() ==> (
            spec_u384x64_val(&out) < spec_p384_p()
            && spec_u384x64_val(&out) == (spec_u384x64_val(a) * spec_u384x64_val(b)) % spec_p384_p()
        ),
{
    let r2 = p384_r2_mod_p64();
    let ab_over_r = p384_fp_mont_mul64(a, b);
    let out = p384_fp_mont_mul64(&ab_over_r, &r2);
    proof {
        reveal(spec_p384_pow_mod);
        lemma_p384_constants64_facts();
        let p = spec_p384_p();
        if spec_u384x64_val(b) < p {
            lemma_mont_unmont_mul(
                spec_u384x64_val(&out),
                spec_u384x64_val(&ab_over_r),
                spec_u384x64_val(a),
                spec_u384x64_val(b),
                p,
                pow_384(),
                spec_p384_rinv_mod_p(),
            );
        }
    }
    out
}

#[inline(never)]
pub fn p384_fn_mul_mod(a: &U384x64, b: &U384x64) -> (out: U384x64)
    ensures
        spec_u384x64_val(b) < spec_p384_n() ==> (
            spec_u384x64_val(&out) < spec_p384_n()
            && spec_u384x64_val(&out) == (spec_u384x64_val(a) * spec_u384x64_val(b)) % spec_p384_n()
        ),
{
    let r2 = p384_r2_mod_n64();
    let ab_over_r = p384_fn_mont_mul64(a, b);
    let out = p384_fn_mont_mul64(&ab_over_r, &r2);
    proof {
        reveal(spec_p384_pow_mod);
        lemma_p384_constants64_facts();
        let n = spec_p384_n();
        if spec_u384x64_val(b) < n {
            lemma_mont_unmont_mul(
                spec_u384x64_val(&out),
                spec_u384x64_val(&ab_over_r),
                spec_u384x64_val(a),
                spec_u384x64_val(b),
                n,
                pow_384(),
                spec_p384_rinv_mod_n(),
            );
        }
    }
    out
}

// ---------------------------------------------------------------------------
// F_p Addition-Chain Inversion & F_n Square-and-Multiply Inversion
// ---------------------------------------------------------------------------

pub open spec fn spec_nat_pow(base: nat, exp: nat) -> nat
    decreases exp,
{
    if exp == 0 {
        1
    } else {
        base * spec_nat_pow(base, (exp - 1) as nat)
    }
}

proof fn lemma_nat_pow_add(base: nat, e1: nat, e2: nat)
    ensures
        spec_nat_pow(base, e1 + e2) == spec_nat_pow(base, e1) * spec_nat_pow(base, e2),
    decreases e1,
{
    if e1 == 0 {
        assert(spec_nat_pow(base, 0) == 1nat);
    } else {
        lemma_nat_pow_add(base, (e1 - 1) as nat, e2);
        assert(((e1 - 1) as nat) + e2 == (e1 + e2 - 1) as nat);
        assert(spec_nat_pow(base, e1) == base * spec_nat_pow(base, (e1 - 1) as nat));
        assert(spec_nat_pow(base, e1 + e2) == base * spec_nat_pow(base, ((e1 - 1) as nat) + e2));
        assert(base * (spec_nat_pow(base, (e1 - 1) as nat) * spec_nat_pow(base, e2))
            == (base * spec_nat_pow(base, (e1 - 1) as nat)) * spec_nat_pow(base, e2))
            by (nonlinear_arith);
    }
}

proof fn lemma_nat_pow_mul(base: nat, a: nat, b: nat)
    ensures
        spec_nat_pow(spec_nat_pow(base, a), b) == spec_nat_pow(base, a * b),
    decreases b,
{
    if b == 0 {
        assert(a * 0 == 0);
        assert(spec_nat_pow(spec_nat_pow(base, a), 0) == 1nat);
        assert(spec_nat_pow(base, 0) == 1nat);
    } else {
        lemma_nat_pow_mul(base, a, (b - 1) as nat);
        assert(a * b == a + a * ((b - 1) as nat)) by (nonlinear_arith)
            requires b > 0;
        lemma_nat_pow_add(base, a, (a * ((b - 1) as nat)) as nat);
        assert(spec_nat_pow(spec_nat_pow(base, a), b)
            == spec_nat_pow(base, a) * spec_nat_pow(spec_nat_pow(base, a), (b - 1) as nat));
    }
}

proof fn lemma_nat_pow_mod_base(x: nat, k: nat, m: nat)
    requires
        m > 1,
    ensures
        spec_nat_pow(x % m, k) % m == spec_nat_pow(x, k) % m,
    decreases k,
{
    if k > 0 {
        lemma_nat_pow_mod_base(x, (k - 1) as nat, m);
        let sub_m = spec_nat_pow(x % m, (k - 1) as nat);
        let sub = spec_nat_pow(x, (k - 1) as nat);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(x as int, sub as int, m as int);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right((x % m) as int, sub_m as int, m as int);
    }
}

proof fn lemma_nat_pow_mod_eq(base: nat, exp: nat, m: nat)
    requires
        m > 1,
    ensures
        spec_p384_pow_mod(base, exp, m) == spec_nat_pow(base % m, exp) % m,
    decreases exp,
{
    reveal(spec_p384_pow_mod);
    if exp == 0 {
        assert(spec_nat_pow(base % m, 0) == 1nat);
    } else {
        let h = exp / 2;
        lemma_nat_pow_mod_eq(base, h, m);
        let half = spec_p384_pow_mod(base, h, m);
        let sub = spec_nat_pow(base % m, h);
        lemma_nat_pow_add(base % m, h, h);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(sub as int, sub as int, m as int);
        let sq = (half * half) % m;
        assert(sq == spec_nat_pow(base % m, h + h) % m);
        if exp % 2 == 1 {
            assert(exp == h + h + 1);
            assert(spec_nat_pow(base % m, exp) == (base % m) * spec_nat_pow(base % m, h + h));
            vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(
                (base % m) as int,
                spec_nat_pow(base % m, h + h) as int,
                m as int,
            );
            assert(sq * (base % m) == (base % m) * sq) by (nonlinear_arith);
            assert(spec_p384_pow_mod(base, exp, m) == (sq * (base % m)) % m);
        } else {
            assert(exp == h + h);
        }
    }
}

#[inline(never)]
fn fp_mont_sqr_n64(a_mont: &U384x64, n_sqr: usize) -> (res: U384x64)
    requires
        spec_u384x64_val(a_mont) < spec_p384_p(),
    ensures
        spec_u384x64_val(&res) < spec_p384_p(),
        spec_p384_fp_from_mont(spec_u384x64_val(&res))
            == spec_nat_pow(spec_p384_fp_from_mont(spec_u384x64_val(a_mont)), spec_nat_pow(2, n_sqr as nat))
                % spec_p384_p(),
{
    let mut acc = *a_mont;
    let mut i: usize = 0;
    proof {
        reveal(spec_p384_unmont);
        lemma_p384_constants64_facts();
        let p = spec_p384_p();
        let x = spec_p384_fp_from_mont(spec_u384x64_val(a_mont));
        vstd::arithmetic::div_mod::lemma_mod_bound(
            (spec_u384x64_val(a_mont) * spec_p384_rinv_mod_p()) as int,
            p as int,
        );
        vstd::arithmetic::div_mod::lemma_small_mod(x, p);
        assert(spec_nat_pow(x, 0) == 1nat);
        assert(spec_nat_pow(x, 1) == x * spec_nat_pow(x, 0));
        assert(spec_nat_pow(2, 0) == 1nat);
        assert(spec_nat_pow(x, 0) == 1nat);
        assert(spec_nat_pow(x, 1) == x * spec_nat_pow(x, 0));
    }
    while i < n_sqr
        invariant
            0 <= i <= n_sqr,
            spec_u384x64_val(&acc) < spec_p384_p(),
            spec_p384_fp_from_mont(spec_u384x64_val(&acc))
                == spec_nat_pow(spec_p384_fp_from_mont(spec_u384x64_val(a_mont)), spec_nat_pow(2, i as nat))
                    % spec_p384_p(),
        decreases n_sqr - i,
    {
        let ghost prev = spec_p384_fp_from_mont(spec_u384x64_val(&acc));
        acc = p384_fp_mont_mul64(&acc, &acc);
        proof {
            let p = spec_p384_p();
            let x = spec_p384_fp_from_mont(spec_u384x64_val(a_mont));
            let k = spec_nat_pow(2, i as nat);
            assert(spec_nat_pow(2, (i + 1) as nat) == 2 * k);
            lemma_nat_pow_add(x, k, k);
            vstd::arithmetic::div_mod::lemma_mul_mod_noop(
                spec_nat_pow(x, k) as int,
                spec_nat_pow(x, k) as int,
                p as int,
            );
        }
        i += 1;
    }
    acc
}

proof fn lemma_fp_chain_step(x: nat, a: nat, b: nat, e1: nat, e2: nat, s: nat)
    requires
        spec_p384_p() > 3,
        a == spec_nat_pow(x, e1) % spec_p384_p(),
        b == spec_nat_pow(x, e2) % spec_p384_p(),
        s < spec_p384_p(),
        s == (a * b) % spec_p384_p(),
    ensures
        s == spec_nat_pow(x, e1 + e2) % spec_p384_p(),
{
    let p = spec_p384_p();
    lemma_nat_pow_add(x, e1, e2);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(
        spec_nat_pow(x, e1) as int,
        spec_nat_pow(x, e2) as int,
        p as int,
    );
}

/// Constant-time addition-chain Fermat inversion `(base^(p - 2) * R) mod p` over `F_p`
/// (`383` squarings + `14` multiplications).
#[verifier::rlimit(40)]
#[inline(never)]
pub fn p384_fp_inv_mont64(base_mont: &U384x64) -> (res_mont: U384x64)
    ensures
        spec_u384x64_val(&res_mont) < spec_p384_p(),
        spec_p384_fp_from_mont(spec_u384x64_val(&res_mont))
            == spec_p384_fp_inv(spec_p384_fp_from_mont(spec_u384x64_val(base_mont))),
{
    let p64 = p384_p64();
    proof {
        reveal(spec_p384_pow_mod);
        lemma_p384_constants64_facts();
        lemma_u384x64_val_bound(base_mont);
    }
    let x1 = u384x64_reduce_once(base_mont, &p64);
    let s_x2 = fp_mont_sqr_n64(&x1, 1);
    let x2 = p384_fp_mont_mul64(&s_x2, &x1);
    let s_x3 = fp_mont_sqr_n64(&x2, 1);
    let x3 = p384_fp_mont_mul64(&s_x3, &x1);
    let s_x6 = fp_mont_sqr_n64(&x3, 3);
    let x6 = p384_fp_mont_mul64(&s_x6, &x3);
    let s_x12 = fp_mont_sqr_n64(&x6, 6);
    let x12 = p384_fp_mont_mul64(&s_x12, &x6);
    let s_x15 = fp_mont_sqr_n64(&x12, 3);
    let x15 = p384_fp_mont_mul64(&s_x15, &x3);
    let s_x30 = fp_mont_sqr_n64(&x15, 15);
    let x30 = p384_fp_mont_mul64(&s_x30, &x15);
    let s_x32 = fp_mont_sqr_n64(&x30, 2);
    let x32 = p384_fp_mont_mul64(&s_x32, &x2);
    let s_x60 = fp_mont_sqr_n64(&x30, 30);
    let x60 = p384_fp_mont_mul64(&s_x60, &x30);
    let s_x120 = fp_mont_sqr_n64(&x60, 60);
    let x120 = p384_fp_mont_mul64(&s_x120, &x60);
    let s_x240 = fp_mont_sqr_n64(&x120, 120);
    let x240 = p384_fp_mont_mul64(&s_x240, &x120);
    let s_x255 = fp_mont_sqr_n64(&x240, 15);
    let x255 = p384_fp_mont_mul64(&s_x255, &x15);
    let s_a2 = fp_mont_sqr_n64(&x255, 33);
    let a2 = p384_fp_mont_mul64(&s_a2, &x32);
    let s_a4 = fp_mont_sqr_n64(&a2, 94);
    let a4 = p384_fp_mont_mul64(&s_a4, &x30);
    let s_res = fp_mont_sqr_n64(&a4, 2);
    let res_mont = p384_fp_mont_mul64(&s_res, &x1);

    proof {
        reveal(spec_p384_unmont);
        let p = spec_p384_p();
        let x = spec_p384_fp_from_mont(spec_u384x64_val(base_mont));
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
            spec_u384x64_val(base_mont) as int,
            spec_p384_rinv_mod_p() as int,
            p as int,
        );
        vstd::arithmetic::div_mod::lemma_mod_bound(
            (spec_u384x64_val(base_mont) * spec_p384_rinv_mod_p()) as int,
            p as int,
        );
        vstd::arithmetic::div_mod::lemma_small_mod(x, p);
        assert(spec_nat_pow(x, 0) == 1nat);
        assert(spec_nat_pow(x, 1) == x * spec_nat_pow(x, 0));

        assert(spec_nat_pow(2, 1) == 2 && spec_nat_pow(2, 2) == 4 && spec_nat_pow(2, 3) == 8
            && spec_nat_pow(2, 6) == 64 && spec_nat_pow(2, 15) == 32768
            && spec_nat_pow(2, 30) == 0x4000_0000nat && spec_nat_pow(2, 33) == 0x2_0000_0000nat
            && spec_nat_pow(2, 60) == 0x1000_0000_0000_0000nat
            && spec_nat_pow(2, 94) == 0x4000_0000_0000_0000_0000_0000nat
            && spec_nat_pow(2, 120) == 0x100_0000_0000_0000_0000_0000_0000_0000nat)
            by (compute_only);

        let e_x2: nat = 3;
        let e_x3: nat = 7;
        let e_x6: nat = 63;
        let e_x12: nat = 4095;
        let e_x15: nat = 32767;
        let e_x30: nat = 0x3fff_ffffnat;
        let e_x32: nat = 0xffff_ffffnat;
        let e_x60: nat = e_x30 * 0x4000_0000nat + e_x30;
        let e_x120: nat = e_x60 * 0x1000_0000_0000_0000nat + e_x60;
        let e_x240: nat = e_x120 * 0x100_0000_0000_0000_0000_0000_0000_0000nat + e_x120;
        let e_x255: nat = e_x240 * 32768 + e_x15;
        let e_a2: nat = e_x255 * 0x2_0000_0000nat + e_x32;
        let e_a4: nat = e_a2 * 0x4000_0000_0000_0000_0000_0000nat + e_x30;
        let e_res: nat = e_a4 * 4 + 1;
        assert(
            ((((0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffnat * 0x2_0000_0000nat + 0xffff_ffffnat) * 0x4000_0000_0000_0000_0000_0000nat) + 0x3fff_ffffnat) * 4 + 1)
            == (spec_p384_p() - 2) as nat
        ) by (compute_only);
        assert(e_x255 == 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffnat)
            by (nonlinear_arith)
            requires
                e_x30 == 0x3fff_ffffnat,
                e_x15 == 32767,
                e_x60 == e_x30 * 0x4000_0000nat + e_x30,
                e_x120 == e_x60 * 0x1000_0000_0000_0000nat + e_x60,
                e_x240 == e_x120 * 0x100_0000_0000_0000_0000_0000_0000_0000nat + e_x120,
                e_x255 == e_x240 * 32768 + e_x15,
        ;

        lemma_nat_pow_mul(x, 1, 2);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x2)), x, 2, 1, spec_p384_fp_from_mont(spec_u384x64_val(&x2)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x2), 2, p);
        lemma_nat_pow_mul(x, e_x2, 2);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x3)), x, e_x2 * 2, 1, spec_p384_fp_from_mont(spec_u384x64_val(&x3)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x3), 8, p);
        lemma_nat_pow_mul(x, e_x3, 8);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x6)), spec_p384_fp_from_mont(spec_u384x64_val(&x3)), e_x3 * 8, e_x3, spec_p384_fp_from_mont(spec_u384x64_val(&x6)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x6), 64, p);
        lemma_nat_pow_mul(x, e_x6, 64);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x12)), spec_p384_fp_from_mont(spec_u384x64_val(&x6)), e_x6 * 64, e_x6, spec_p384_fp_from_mont(spec_u384x64_val(&x12)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x12), 8, p);
        lemma_nat_pow_mul(x, e_x12, 8);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x15)), spec_p384_fp_from_mont(spec_u384x64_val(&x3)), e_x12 * 8, e_x3, spec_p384_fp_from_mont(spec_u384x64_val(&x15)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x15), 32768, p);
        lemma_nat_pow_mul(x, e_x15, 32768);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x30)), spec_p384_fp_from_mont(spec_u384x64_val(&x15)), e_x15 * 32768, e_x15, spec_p384_fp_from_mont(spec_u384x64_val(&x30)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x30), 4, p);
        lemma_nat_pow_mul(x, e_x30, 4);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x32)), spec_p384_fp_from_mont(spec_u384x64_val(&x2)), e_x30 * 4, e_x2, spec_p384_fp_from_mont(spec_u384x64_val(&x32)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x30), 0x4000_0000nat, p);
        lemma_nat_pow_mul(x, e_x30, 0x4000_0000nat);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x60)), spec_p384_fp_from_mont(spec_u384x64_val(&x30)), e_x30 * 0x4000_0000nat, e_x30, spec_p384_fp_from_mont(spec_u384x64_val(&x60)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x60), 0x1000_0000_0000_0000nat, p);
        lemma_nat_pow_mul(x, e_x60, 0x1000_0000_0000_0000nat);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x120)), spec_p384_fp_from_mont(spec_u384x64_val(&x60)), e_x60 * 0x1000_0000_0000_0000nat, e_x60, spec_p384_fp_from_mont(spec_u384x64_val(&x120)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x120), 0x100_0000_0000_0000_0000_0000_0000_0000nat, p);
        lemma_nat_pow_mul(x, e_x120, 0x100_0000_0000_0000_0000_0000_0000_0000nat);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x240)), spec_p384_fp_from_mont(spec_u384x64_val(&x120)), e_x120 * 0x100_0000_0000_0000_0000_0000_0000_0000nat, e_x120, spec_p384_fp_from_mont(spec_u384x64_val(&x240)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x240), 32768, p);
        lemma_nat_pow_mul(x, e_x240, 32768);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_x255)), spec_p384_fp_from_mont(spec_u384x64_val(&x15)), e_x240 * 32768, e_x15, spec_p384_fp_from_mont(spec_u384x64_val(&x255)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_x255), 0x2_0000_0000nat, p);
        lemma_nat_pow_mul(x, e_x255, 0x2_0000_0000nat);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_a2)), spec_p384_fp_from_mont(spec_u384x64_val(&x32)), e_x255 * 0x2_0000_0000nat, e_x32, spec_p384_fp_from_mont(spec_u384x64_val(&a2)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_a2), 0x4000_0000_0000_0000_0000_0000nat, p);
        lemma_nat_pow_mul(x, e_a2, 0x4000_0000_0000_0000_0000_0000nat);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_a4)), spec_p384_fp_from_mont(spec_u384x64_val(&x30)), e_a2 * 0x4000_0000_0000_0000_0000_0000nat, e_x30, spec_p384_fp_from_mont(spec_u384x64_val(&a4)));
        lemma_nat_pow_mod_base(spec_nat_pow(x, e_a4), 4, p);
        lemma_nat_pow_mul(x, e_a4, 4);
        lemma_fp_chain_step(x, spec_p384_fp_from_mont(spec_u384x64_val(&s_res)), x, e_a4 * 4, 1, spec_p384_fp_from_mont(spec_u384x64_val(&res_mont)));
        lemma_nat_pow_mod_eq(x, e_res, p);
    }
    res_mont
}

pub open spec fn spec_u64_msb_prefix(w: u64, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        spec_u64_msb_prefix(w, (k - 1) as nat) * 2
            + (((w >> ((64 - k) as u64)) & 1u64) as nat)
    }
}

proof fn lemma_u64_msb_prefix_eq(w: u64, k: nat)
    requires
        1 <= k <= 64,
    ensures
        spec_u64_msb_prefix(w, k) == (w >> ((64 - k) as u64)) as nat,
    decreases k,
{
    if k == 1 {
        assert(((w >> 63u64) & 1u64) == (w >> 63u64)) by (bit_vector);
        assert(spec_u64_msb_prefix(w, 0) == 0);
        assert(spec_u64_msb_prefix(w, 1) == (w >> 63u64) as nat);
    } else {
        lemma_u64_msb_prefix_eq(w, (k - 1) as nat);
        let s: u64 = (64 - k) as u64;
        let s1: u64 = (65 - k) as u64;
        assert(s1 == (s + 1) as u64);
        assert(s < 63u64);
        assert(
            (w >> s1) <= 0x7fff_ffff_ffff_ffffu64
                && ((w >> s) & 1u64) <= 1u64
                && ((w >> s1) * 2u64) <= 0xffff_ffff_ffff_fffeu64
                && ((w >> s1) * 2u64 + ((w >> s) & 1u64)) == (w >> s)
        ) by (bit_vector)
            requires
                s < 63u64,
                s1 == (s + 1) as u64,
        ;
        assert(((w >> s1) * 2u64) as nat == ((w >> s1) as nat) * 2) by (nonlinear_arith)
            requires (w >> s1) <= 0x7fff_ffff_ffff_ffffu64;
        assert(((w >> s1) * 2u64 + ((w >> s) & 1u64)) as nat
            == ((w >> s1) as nat) * 2 + (((w >> s) & 1u64) as nat));
        assert(spec_u64_msb_prefix(w, k)
            == spec_u64_msb_prefix(w, (k - 1) as nat) * 2 + (((w >> s) & 1u64) as nat));
    }
}

proof fn lemma_u384x64_msb_prefix_limb(
    a: Seq<u64>,
    base_count: nat,
    limb_idx: nat,
    k: nat,
)
    requires
        a.len() == 6,
        limb_idx < 6,
        base_count == ((5 - limb_idx) as nat) * 64,
        k <= 64,
    ensures
        spec_u384x64_msb_prefix(a, base_count + k)
            == spec_u384x64_msb_prefix(a, base_count) * spec_nat_pow(2, k)
                + spec_u64_msb_prefix(a[limb_idx as int], k),
    decreases k,
{
    if k == 0 {
        assert(spec_nat_pow(2, 0) == 1nat);
        assert(spec_u64_msb_prefix(a[limb_idx as int], 0) == 0nat);
        assert(spec_u384x64_msb_prefix(a, base_count + k)
            == spec_u384x64_msb_prefix(a, base_count) * spec_nat_pow(2, k)
                + spec_u64_msb_prefix(a[limb_idx as int], k));
    } else {
        lemma_u384x64_msb_prefix_limb(a, base_count, limb_idx, (k - 1) as nat);
        let bit_pos: nat = (384 - (base_count + k)) as nat;
        let rem: nat = (64 - k) as nat;
        assert(bit_pos == limb_idx * 64 + rem);
        assert(bit_pos / 64 == limb_idx && bit_pos % 64 == rem) by (nonlinear_arith)
            requires
                bit_pos == limb_idx * 64 + rem,
                rem < 64,
        ;
        assert(spec_u384x64_bit(a, bit_pos) == (((a[limb_idx as int] >> (rem as u64)) & 1u64) as nat));
        assert((base_count + k - 1) as nat == base_count + ((k - 1) as nat));
        let p_prev = spec_u384x64_msb_prefix(a, base_count);
        let pow_prev = spec_nat_pow(2, (k - 1) as nat);
        let u_prev = spec_u64_msb_prefix(a[limb_idx as int], (k - 1) as nat);
        assert(spec_nat_pow(2, k) == 2 * pow_prev);
        assert((p_prev * pow_prev + u_prev) * 2 == p_prev * (2 * pow_prev) + u_prev * 2)
            by (nonlinear_arith);
        assert(spec_u384x64_msb_prefix(a, base_count + k)
            == spec_u384x64_msb_prefix(a, base_count + ((k - 1) as nat)) * 2
                + spec_u384x64_bit(a, bit_pos));
        assert(spec_u64_msb_prefix(a[limb_idx as int], k)
            == u_prev * 2 + (((a[limb_idx as int] >> (rem as u64)) & 1u64) as nat));
        assert(spec_u384x64_msb_prefix(a, base_count + k)
            == p_prev * spec_nat_pow(2, k) + spec_u64_msb_prefix(a[limb_idx as int], k));
    }
}

pub proof fn lemma_u384x64_msb_prefix_full(a: &U384x64)
    ensures
        spec_u384x64_msb_prefix(a@, 384) == spec_u384x64_val(a),
{
    assert(spec_nat_pow(2, 64) == pow_64()) by (compute_only);
    lemma_u64_msb_prefix_eq(a@[5], 64);
    lemma_u64_msb_prefix_eq(a@[4], 64);
    lemma_u64_msb_prefix_eq(a@[3], 64);
    lemma_u64_msb_prefix_eq(a@[2], 64);
    lemma_u64_msb_prefix_eq(a@[1], 64);
    lemma_u64_msb_prefix_eq(a@[0], 64);

    lemma_u384x64_msb_prefix_limb(a@, 0, 5, 64);
    lemma_u384x64_msb_prefix_limb(a@, 64, 4, 64);
    lemma_u384x64_msb_prefix_limb(a@, 128, 3, 64);
    lemma_u384x64_msb_prefix_limb(a@, 192, 2, 64);
    lemma_u384x64_msb_prefix_limb(a@, 256, 1, 64);
    lemma_u384x64_msb_prefix_limb(a@, 320, 0, 64);

    let p5 = spec_u384x64_msb_prefix(a@, 64);
    let p4 = spec_u384x64_msb_prefix(a@, 128);
    let p3 = spec_u384x64_msb_prefix(a@, 192);
    let p2 = spec_u384x64_msb_prefix(a@, 256);
    let p1 = spec_u384x64_msb_prefix(a@, 320);
    let p0 = spec_u384x64_msb_prefix(a@, 384);
    let v5 = a@[5] as nat;
    let v4 = a@[4] as nat;
    let v3 = a@[3] as nat;
    let v2 = a@[2] as nat;
    let v1 = a@[1] as nat;
    let v0 = a@[0] as nat;
    let p = pow_64();
    let p_2 = pow_128();
    let p_3 = pow_192();
    let p_4 = pow_256();
    let p_5 = pow_320();
    lemma_pow_chain();
    assert(forall|w: u64| (w >> 0u64) == w) by (bit_vector);
    assert(p5 == v5);
    assert(p4 == p5 * p + v4);
    assert(p3 == p4 * p + v3);
    assert(p2 == p3 * p + v2);
    assert(p1 == p2 * p + v1);
    assert(p0 == p1 * p + v0);
    assert(p4 == v4 + v5 * p);
    assert((v5 * p) * p == v5 * p_2) by (nonlinear_arith) requires p_2 == p * p;
    assert(p3 == v3 + v4 * p + v5 * p_2) by (nonlinear_arith)
        requires p4 == v4 + v5 * p, p3 == p4 * p + v3, (v5 * p) * p == v5 * p_2;
    assert((v4 * p) * p == v4 * p_2) by (nonlinear_arith) requires p_2 == p * p;
    assert((v5 * p_2) * p == v5 * p_3) by (nonlinear_arith) requires p_3 == p_2 * p;
    assert(p2 == v2 + v3 * p + v4 * p_2 + v5 * p_3) by (nonlinear_arith)
        requires p3 == v3 + v4 * p + v5 * p_2, p2 == p3 * p + v2, (v4 * p) * p == v4 * p_2, (v5 * p_2) * p == v5 * p_3;
    assert((v3 * p) * p == v3 * p_2) by (nonlinear_arith) requires p_2 == p * p;
    assert((v4 * p_2) * p == v4 * p_3) by (nonlinear_arith) requires p_3 == p_2 * p;
    assert((v5 * p_3) * p == v5 * p_4) by (nonlinear_arith) requires p_4 == p_3 * p;
    assert(p1 == v1 + v2 * p + v3 * p_2 + v4 * p_3 + v5 * p_4) by (nonlinear_arith)
        requires p2 == v2 + v3 * p + v4 * p_2 + v5 * p_3, p1 == p2 * p + v1, (v3 * p) * p == v3 * p_2, (v4 * p_2) * p == v4 * p_3, (v5 * p_3) * p == v5 * p_4;
    assert((v2 * p) * p == v2 * p_2) by (nonlinear_arith) requires p_2 == p * p;
    assert((v3 * p_2) * p == v3 * p_3) by (nonlinear_arith) requires p_3 == p_2 * p;
    assert((v4 * p_3) * p == v4 * p_4) by (nonlinear_arith) requires p_4 == p_3 * p;
    assert((v5 * p_4) * p == v5 * p_5) by (nonlinear_arith) requires p_5 == p_4 * p;
    assert(p0 == v0 + v1 * p + v2 * p_2 + v3 * p_3 + v4 * p_4 + v5 * p_5) by (nonlinear_arith)
        requires p1 == v1 + v2 * p + v3 * p_2 + v4 * p_3 + v5 * p_4, p0 == p1 * p + v0, (v2 * p) * p == v2 * p_2, (v3 * p_2) * p == v3 * p_3, (v4 * p_3) * p == v4 * p_4, (v5 * p_4) * p == v5 * p_5;
}

proof fn lemma_to_mont_fn_init(bv: nat, n: nat, r: nat, rinv: nat, base_m_from: nat, r_n_from: nat)
    requires
        n > 3,
        (r * rinv) % n == 1,
        r_n_from == ((r % n) * rinv) % n,
        base_m_from == ((((bv % n) * rinv) % n) * ((((r * r) % n) * rinv) % n)) % n,
    ensures
        r_n_from == 1,
        base_m_from == bv % n,
{
    let n_i = n as int;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(r as int, rinv as int, n_i);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((r * r) as int, rinv as int, n_i);
    assert((r * r) * rinv == r * (r * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(r as int, (r * rinv) as int, n_i);
    assert(((((r * r) % n) * rinv) % n) == r % n);
    let bvm = bv % n;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop((bvm * rinv) as int, r as int, n_i);
    assert((bvm * rinv) * r == bvm * (r * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(bvm as int, (r * rinv) as int, n_i);
    vstd::arithmetic::div_mod::lemma_mod_twice(bv as int, n_i);
}

proof fn lemma_mont_mul_one_unmont(out_v: nat, acc_v: nat, n: nat, r: nat, rinv: nat)
    requires
        n > 3,
        out_v < n,
        (r * rinv) % n == 1,
        (out_v * r) % n == (acc_v * 1) % n,
    ensures
        out_v == (acc_v * rinv) % n,
{
    let n_i = n as int;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((out_v * r) as int, rinv as int, n_i);
    assert((out_v * r) * rinv == out_v * (r * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(out_v as int, (r * rinv) as int, n_i);
    vstd::arithmetic::div_mod::lemma_small_mod(out_v, n);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(acc_v as int, rinv as int, n_i);
}

proof fn lemma_pow_mod_zero(base: nat, m: nat)
    requires
        m > 1,
    ensures
        spec_p384_pow_mod(base, 0, m) == 1,
{
    reveal(spec_p384_pow_mod);
    vstd::arithmetic::div_mod::lemma_small_mod(1, m);
}

proof fn lemma_pow_mod_step(base: nat, e_prev: nat, bit: nat, m: nat)
    requires
        m > 1,
        bit <= 1,
    ensures
        ({
            let half = spec_p384_pow_mod(base, e_prev, m);
            let sq = (half * half) % m;
            spec_p384_pow_mod(base, 2 * e_prev + bit, m)
                == if bit == 1 { (sq * (base % m)) % m } else { sq }
        }),
{
    reveal(spec_p384_pow_mod);
    let e_next = 2 * e_prev + bit;
    if e_next == 0 {
        assert(e_prev == 0 && bit == 0);
        vstd::arithmetic::div_mod::lemma_small_mod(1, m);
        assert(spec_p384_pow_mod(base, 0, m) == 1);
        assert((1nat * 1nat) % m == 1);
    } else {
        assert(e_next / 2 == e_prev && e_next % 2 == bit);
    }
}

/// Scalar modular exponentiation `base^exp mod n` (constant-time for secret `base`, public `exp`).
#[inline(never)]
pub fn p384_fn_pow_mod(base: &U384x64, exp: &U384x64) -> (out: U384x64)
    ensures
        spec_u384x64_val(&out) < spec_p384_n(),
        spec_u384x64_val(&out) == spec_p384_pow_mod(
            spec_u384x64_val(base),
            spec_u384x64_val(exp),
            spec_p384_n(),
        ),
{
    let n64 = p384_n64();
    let r_n = p384_r_mod_n64();
    let r2_n = p384_r2_mod_n64();
    let base_red = u384x64_reduce_once(base, &n64);
    let mut base_m = p384_fn_mont_mul64(&base_red, &r2_n);
    let mut acc = r_n;
    let mut one = p384_one64();
    proof {
        lemma_p384_constants64_facts();
        lemma_u384x64_val_bound(base);
        lemma_to_mont_fn_init(
            spec_u384x64_val(base),
            spec_p384_n(),
            pow_384(),
            spec_p384_rinv_mod_n(),
            spec_p384_fn_from_mont(spec_u384x64_val(&base_m)),
            spec_p384_fn_from_mont(spec_u384x64_val(&acc)),
        );
        let bv = spec_u384x64_val(base);
        let n = spec_p384_n();
        assert(spec_u384x64_msb_prefix(exp@, 0) == 0);
        lemma_pow_mod_zero(bv, n);
    }
    let mut step: usize = 0;
    while step < 384
        invariant
            0 <= step <= 384,
            spec_u384x64_val(&acc) < spec_p384_n(),
            spec_u384x64_val(&base_m) < spec_p384_n(),
            spec_p384_fn_from_mont(spec_u384x64_val(&acc))
                == spec_p384_pow_mod(
                    spec_u384x64_val(base),
                    spec_u384x64_msb_prefix(exp@, step as nat),
                    spec_p384_n(),
                ),
            spec_p384_fn_from_mont(spec_u384x64_val(&base_m))
                == spec_u384x64_val(base) % spec_p384_n(),
        decreases 384 - step,
    {
        let ghost acc_prev = spec_p384_fn_from_mont(spec_u384x64_val(&acc));
        let sq = p384_fn_mont_mul64(&acc, &acc);
        let bit_pos = 383 - step;
        let limb = exp[bit_pos / 64];
        let shift = (bit_pos % 64) as u64;
        let bit = (limb >> shift) & 1u64;
        if bit == 1 {
            acc = p384_fn_mont_mul64(&sq, &base_m);
        } else {
            acc = sq;
        }
        proof {
            lemma_p384_constants64_facts();
            let n = spec_p384_n();
            let e_prev = spec_u384x64_msb_prefix(exp@, step as nat);
            let bv = spec_u384x64_val(base);
            let e_next = spec_u384x64_msb_prefix(exp@, (step + 1) as nat);
            if bit != 1 {
                assert(bit == 0u64) by (bit_vector)
                    requires
                        bit == ((limb >> shift) & 1u64),
                        bit != 1u64,
                ;
            }
            assert(e_next == 2 * e_prev + (bit as nat));
            lemma_pow_mod_step(bv, e_prev, bit as nat, n);
        }
        step += 1;
    }
    let out = p384_fn_mont_mul64(&acc, &one);
    proof {
        reveal(spec_p384_pow_mod);
        lemma_p384_constants64_facts();
        lemma_u384x64_msb_prefix_full(exp);
        lemma_mont_mul_one_unmont(
            spec_u384x64_val(&out),
            spec_u384x64_val(&acc),
            spec_p384_n(),
            pow_384(),
            spec_p384_rinv_mod_n(),
        );
    }
    zeroize_u384x64(&mut base_m);
    zeroize_u384x64(&mut acc);
    zeroize_u384x64(&mut one);
    out
}

} // verus!
