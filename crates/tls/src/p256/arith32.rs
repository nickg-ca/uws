//! P-256 8-limb (`U256`) arithmetic and CIOS Montgomery core.

use vstd::prelude::*;

use crate::math::{mul_u32_to_u64, split_u64_lo_hi};
use crate::sha256::{read_u32_be, write_u32_be};

verus! {

#[cfg(verus_only)]
use crate::math::{
    lemma_be_bytes_frame, lemma_be_bytes_word_step, lemma_cancel_r_mod, lemma_mod_congruent_eq, lemma_mod_small_int, lemma_mont_mixed_eval, lemma_mont_to_eval, lemma_pow32_pos,
    lemma_u256_prefix_bound, lemma_u256_prefix_frame, lemma_u256_prefix_injective,
    lemma_u256_prefix_step, lemma_u256_prefix_zero_iff, spec_be_bytes_prefix,
    spec_pow32, spec_pow_mod, spec_u256_prefix,
};

/// 256-bit unsigned integer in little-endian 32-bit limbs (`limb[0]` = LSB, `limb[7]` = MSB).
pub type U256 = [u32; 8];

pub open spec fn spec_p256_p_limbs() -> U256 {
    [
        0xffff_ffffu32,
        0xffff_ffffu32,
        0xffff_ffffu32,
        0x0000_0000u32,
        0x0000_0000u32,
        0x0000_0000u32,
        0x0000_0001u32,
        0xffff_ffffu32,
    ]
}

pub open spec fn spec_p256_p_minus_2_limbs() -> U256 {
    [
        0xffff_fffdu32,
        0xffff_ffffu32,
        0xffff_ffffu32,
        0x0000_0000u32,
        0x0000_0000u32,
        0x0000_0000u32,
        0x0000_0001u32,
        0xffff_ffffu32,
    ]
}

pub open spec fn spec_p256_n_limbs() -> U256 {
    [
        0xfc63_2551u32,
        0xf3b9_cac2u32,
        0xa717_9e84u32,
        0xbce6_faadu32,
        0xffff_ffffu32,
        0xffff_ffffu32,
        0x0000_0000u32,
        0xffff_ffffu32,
    ]
}

pub open spec fn spec_p256_n_minus_2_limbs() -> U256 {
    [
        0xfc63_254fu32,
        0xf3b9_cac2u32,
        0xa717_9e84u32,
        0xbce6_faadu32,
        0xffff_ffffu32,
        0xffff_ffffu32,
        0x0000_0000u32,
        0xffff_ffffu32,
    ]
}

pub open spec fn spec_p256_b_limbs() -> U256 {
    [
        0x27d2_604bu32,
        0x3bce_3c3eu32,
        0xcc53_b0f6u32,
        0x651d_06b0u32,
        0x7698_86bcu32,
        0xb3eb_bd55u32,
        0xaa3a_93e7u32,
        0x5ac6_35d8u32,
    ]
}

pub open spec fn spec_p256_r_mod_p_limbs() -> U256 {
    [
        0x0000_0001u32,
        0x0000_0000u32,
        0x0000_0000u32,
        0xffff_ffffu32,
        0xffff_ffffu32,
        0xffff_ffffu32,
        0xffff_fffeu32,
        0x0000_0000u32,
    ]
}

pub open spec fn spec_p256_r2_mod_p_limbs() -> U256 {
    [
        0x0000_0003u32,
        0x0000_0000u32,
        0xffff_ffffu32,
        0xffff_fffbu32,
        0xffff_fffeu32,
        0xffff_ffffu32,
        0xffff_fffdu32,
        0x0000_0004u32,
    ]
}

pub open spec fn spec_p256_r_mod_n_limbs() -> U256 {
    [
        0x039c_daafu32,
        0x0c46_353du32,
        0x58e8_617bu32,
        0x4319_0552u32,
        0x0000_0000u32,
        0x0000_0000u32,
        0xffff_ffffu32,
        0x0000_0000u32,
    ]
}

pub open spec fn spec_p256_r2_mod_n_limbs() -> U256 {
    [
        0xbe79_eea2u32,
        0x8324_4c95u32,
        0x49bd_6fa6u32,
        0x4699_799cu32,
        0x2b6b_ec59u32,
        0x2845_b239u32,
        0xf3d9_5620u32,
        0x66e1_2d94u32,
    ]
}

pub open spec fn spec_p256_gx_limbs() -> U256 {
    [
        0xd898_c296u32,
        0xf4a1_3945u32,
        0x2deb_33a0u32,
        0x7703_7d81u32,
        0x63a4_40f2u32,
        0xf8bc_e6e5u32,
        0xe12c_4247u32,
        0x6b17_d1f2u32,
    ]
}

pub open spec fn spec_p256_gy_limbs() -> U256 {
    [
        0x37bf_51f5u32,
        0xcbb6_4068u32,
        0x6b31_5eceu32,
        0x2bce_3357u32,
        0x7c0f_9e16u32,
        0x8ee7_eb4au32,
        0xfe1a_7f9bu32,
        0x4fe3_42e2u32,
    ]
}

/// NIST P-256 field prime `p = 2^256 - 2^224 + 2^192 + 2^96 - 1`.
pub fn p256_p() -> (out: U256)
    ensures
        out == spec_p256_p_limbs(),
{
    [
        0xffff_ffff,
        0xffff_ffff,
        0xffff_ffff,
        0x0000_0000,
        0x0000_0000,
        0x0000_0000,
        0x0000_0001,
        0xffff_ffff,
    ]
}

/// `p - 2` for Fermat inversion in F_p.
pub fn p256_p_minus_2() -> (out: U256)
    ensures
        out == spec_p256_p_minus_2_limbs(),
{
    [
        0xffff_fffd,
        0xffff_ffff,
        0xffff_ffff,
        0x0000_0000,
        0x0000_0000,
        0x0000_0000,
        0x0000_0001,
        0xffff_ffff,
    ]
}

/// NIST P-256 group order `n`.
pub fn p256_n() -> (out: U256)
    ensures
        out == spec_p256_n_limbs(),
{
    [
        0xfc63_2551,
        0xf3b9_cac2,
        0xa717_9e84,
        0xbce6_faad,
        0xffff_ffff,
        0xffff_ffff,
        0x0000_0000,
        0xffff_ffff,
    ]
}

/// `n - 2` for Fermat inversion in F_n.
pub fn p256_n_minus_2() -> (out: U256)
    ensures
        out == spec_p256_n_minus_2_limbs(),
{
    [
        0xfc63_254f,
        0xf3b9_cac2,
        0xa717_9e84,
        0xbce6_faad,
        0xffff_ffff,
        0xffff_ffff,
        0x0000_0000,
        0xffff_ffff,
    ]
}

/// NIST P-256 Weierstrass curve parameter `b`.
pub fn p256_b() -> (out: U256)
    ensures
        out == spec_p256_b_limbs(),
{
    [
        0x27d2_604b,
        0x3bce_3c3e,
        0xcc53_b0f6,
        0x651d_06b0,
        0x7698_86bc,
        0xb3eb_bd55,
        0xaa3a_93e7,
        0x5ac6_35d8,
    ]
}

/// `R mod p = 2^256 mod p` for Montgomery arithmetic over `F_p`.
pub fn p256_r_mod_p() -> (out: U256)
    ensures
        out == spec_p256_r_mod_p_limbs(),
{
    [
        0x0000_0001,
        0x0000_0000,
        0x0000_0000,
        0xffff_ffff,
        0xffff_ffff,
        0xffff_ffff,
        0xffff_fffe,
        0x0000_0000,
    ]
}

/// `R^2 mod p = 2^512 mod p` for converting standard elements into Montgomery form over `F_p`.
pub fn p256_r2_mod_p() -> (out: U256)
    ensures
        out == spec_p256_r2_mod_p_limbs(),
{
    [
        0x0000_0003,
        0x0000_0000,
        0xffff_ffff,
        0xffff_fffb,
        0xffff_fffe,
        0xffff_ffff,
        0xffff_fffd,
        0x0000_0004,
    ]
}

/// `R mod n = 2^256 mod n` for Montgomery arithmetic over `F_n`.
pub fn p256_r_mod_n() -> (out: U256)
    ensures
        out == spec_p256_r_mod_n_limbs(),
{
    [
        0x039c_daaf,
        0x0c46_353d,
        0x58e8_617b,
        0x4319_0552,
        0x0000_0000,
        0x0000_0000,
        0xffff_ffff,
        0x0000_0000,
    ]
}

/// `R^2 mod n = 2^512 mod n` for converting standard scalars into Montgomery form over `F_n`.
pub fn p256_r2_mod_n() -> (out: U256)
    ensures
        out == spec_p256_r2_mod_n_limbs(),
{
    [
        0xbe79_eea2,
        0x8324_4c95,
        0x49bd_6fa6,
        0x4699_799c,
        0x2b6b_ec59,
        0x2845_b239,
        0xf3d9_5620,
        0x66e1_2d94,
    ]
}

/// NIST P-256 base point `G_x`.
pub fn p256_gx() -> (out: U256)
    ensures
        out == spec_p256_gx_limbs(),
{
    [
        0xd898_c296,
        0xf4a1_3945,
        0x2deb_33a0,
        0x7703_7d81,
        0x63a4_40f2,
        0xf8bc_e6e5,
        0xe12c_4247,
        0x6b17_d1f2,
    ]
}

/// NIST P-256 base point `G_y`.
pub fn p256_gy() -> (out: U256)
    ensures
        out == spec_p256_gy_limbs(),
{
    [
        0x37bf_51f5,
        0xcbb6_4068,
        0x6b31_5ece,
        0x2bce_3357,
        0x7c0f_9e16,
        0x8ee7_eb4a,
        0xfe1a_7f9b,
        0x4fe3_42e2,
    ]
}

/// Exact NIST P-256 field prime `p = 2^256 - 2^224 + 2^192 + 2^96 - 1`.
pub open spec fn spec_p256_p() -> nat {
    115792089210356248762697446949407573530086143415290314195533631308867097853951nat
}

/// Exact NIST P-256 scalar group order `n`.
pub open spec fn spec_p256_n() -> nat {
    115792089210356248762697446949407573529996955224135760342422259061068512044369nat
}

/// Exact NIST P-256 curve parameter `b`.
pub open spec fn spec_p256_b() -> nat {
    41058363725152142129326129780047268409114441015993725554835256314039467401291nat
}

/// Mathematical affine point membership on NIST P-256: `x < p`, `y < p`, and
/// `y^2 == x^3 - 3x + b (mod p)`.
pub open spec fn spec_on_p256_affine(x: nat, y: nat) -> bool {
    let p = spec_p256_p();
    x < p && y < p
        && ((y * y) % p) == ((x * x * x + ((p - 3) as nat) * x + spec_p256_b()) % p)
}

pub open spec fn pow_256() -> nat {
    spec_pow32(8)
}

/// Mathematical natural-number value of a little-endian 8x32-bit `U256`.
pub open spec fn spec_u256_val(a: &U256) -> nat {
    spec_u256_prefix(a@, 8)
}

/// Mathematical natural-number value of a 32-byte big-endian unsigned integer.
pub open spec fn spec_be32_val(b: &[u8; 32]) -> nat {
    spec_be_bytes_prefix(b@, 32)
}

pub proof fn lemma_u256_val_bound(a: &U256)
    ensures
        spec_u256_val(a) < pow_256(),
{
    lemma_u256_prefix_bound(a@, 8);
}

pub(crate) proof fn lemma_u256_expand_8(a: Seq<u32>)
    requires
        a.len() == 8,
    ensures
        spec_u256_prefix(a, 8)
            == (a[0] as nat)
                + (a[1] as nat) * 0x1_0000_0000
                + (a[2] as nat) * 0x1_0000_0000_0000_0000
                + (a[3] as nat) * 0x1_0000_0000_0000_0000_0000_0000
                + (a[4] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[5] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[6] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[7] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
{
    assert(spec_pow32(0) == 1);
    assert(spec_pow32(1) == 0x1_0000_0000);
    assert(spec_pow32(2) == 0x1_0000_0000_0000_0000);
    assert(spec_pow32(3) == 0x1_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(4) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(5) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(6) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(7) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_u256_prefix(a, 0) == 0);
    let s1 = spec_u256_prefix(a, 1);
    let s2 = spec_u256_prefix(a, 2);
    let s3 = spec_u256_prefix(a, 3);
    let s4 = spec_u256_prefix(a, 4);
    let s5 = spec_u256_prefix(a, 5);
    let s6 = spec_u256_prefix(a, 6);
    let s7 = spec_u256_prefix(a, 7);
    let s8 = spec_u256_prefix(a, 8);
    assert(s1 == (a[0] as nat));
    assert(s2 == s1 + (a[1] as nat) * spec_pow32(1));
    assert(s3 == s2 + (a[2] as nat) * spec_pow32(2));
    assert(s4 == s3 + (a[3] as nat) * spec_pow32(3));
    assert(s5 == s4 + (a[4] as nat) * spec_pow32(4));
    assert(s6 == s5 + (a[5] as nat) * spec_pow32(5));
    assert(s7 == s6 + (a[6] as nat) * spec_pow32(6));
    assert(s8 == s7 + (a[7] as nat) * spec_pow32(7));
}

pub use crate::primitives::observe_zeroized_u32_8 as observe_zeroized_u256;

/// DCE-resistant constant-time zeroization of a 256-bit scalar/field element.
#[inline]
pub fn zeroize_u256(buf: &mut U256)
    ensures
        spec_u256_val(final(buf)) == 0,
        forall|k: int| 0 <= k < 8 ==> final(buf)@[k] == 0u32,
{
    observe_zeroized_u256(buf);
    proof {
        lemma_u256_prefix_zero_iff(buf@, 8);
    }
}

pub fn u256_zero() -> (z: U256)
    ensures
        spec_u256_val(&z) == 0,
{
    let z = [0u32; 8];
    proof {
        lemma_u256_prefix_zero_iff(z@, 8);
    }
    z
}

pub fn u256_one() -> (one: U256)
    ensures
        spec_u256_val(&one) == 1,
{
    let one: U256 = [1, 0, 0, 0, 0, 0, 0, 0];
    proof {
        lemma_u256_expand_8(one@);
    }
    one
}

pub fn u256_is_zero(a: &U256) -> (z: bool)
    ensures
        z <==> (spec_u256_val(a) == 0),
        z <==> (forall|k: int| 0 <= k < 8 ==> a@[k] == 0u32),
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            (acc == 0u32) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == 0u32),
        decreases 8 - i,
    {
        let prev = acc;
        let ai = a[i];
        assert(((prev | ai) == 0u32) <==> (prev == 0u32 && ai == 0u32)) by (bit_vector);
        acc = prev | ai;
        i += 1;
    }
    proof {
        lemma_u256_prefix_zero_iff(a@, 8);
    }
    acc == 0
}

pub fn u256_eq(a: &U256, b: &U256) -> (eq: bool)
    ensures
        eq <==> (a@ == b@),
        eq <==> (spec_u256_val(a) == spec_u256_val(b)),
{
    let mut diff: u32 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            (diff == 0u32) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k]),
        decreases 8 - i,
    {
        let prev = diff;
        let ai = a[i];
        let bi = b[i];
        assert(((prev | (ai ^ bi)) == 0u32) <==> (prev == 0u32 && ai == bi)) by (bit_vector);
        diff = prev | (ai ^ bi);
        i += 1;
    }
    proof {
        lemma_u256_prefix_injective(a@, b@, 8);
        if diff == 0u32 {
            assert(a@ =~= b@);
        }
    }
    diff == 0
}

pub fn u256_from_be_bytes(b: &[u8; 32]) -> (out: U256)
    ensures
        spec_u256_val(&out) == spec_be32_val(b),
{
    let mut out = [0u32; 8];
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            forall|j: int|
                8 - i <= j < 8
                    ==> (#[trigger] out@[j] as nat)
                        == (b@[(7 - j) * 4] as nat) * 0x100_0000
                            + (b@[(7 - j) * 4 + 1] as nat) * 0x1_0000
                            + (b@[(7 - j) * 4 + 2] as nat) * 0x100
                            + (b@[(7 - j) * 4 + 3] as nat),
        decreases 8 - i,
    {
        out[7 - i] = read_u32_be(b, i * 4);
        i += 1;
    }
    proof {
        lemma_u256_expand_8(out@);
        assert(spec_be_bytes_prefix(b@, 0) == 0);
        lemma_be_bytes_word_step(b@, 0);
        lemma_be_bytes_word_step(b@, 4);
        lemma_be_bytes_word_step(b@, 8);
        lemma_be_bytes_word_step(b@, 12);
        lemma_be_bytes_word_step(b@, 16);
        lemma_be_bytes_word_step(b@, 20);
        lemma_be_bytes_word_step(b@, 24);
        lemma_be_bytes_word_step(b@, 28);
        assert((out@[7] as nat) == (b@[0] as nat) * 0x100_0000 + (b@[1] as nat) * 0x1_0000 + (b@[2] as nat) * 0x100 + (b@[3] as nat));
        assert((out@[6] as nat) == (b@[4] as nat) * 0x100_0000 + (b@[5] as nat) * 0x1_0000 + (b@[6] as nat) * 0x100 + (b@[7] as nat));
        assert((out@[5] as nat) == (b@[8] as nat) * 0x100_0000 + (b@[9] as nat) * 0x1_0000 + (b@[10] as nat) * 0x100 + (b@[11] as nat));
        assert((out@[4] as nat) == (b@[12] as nat) * 0x100_0000 + (b@[13] as nat) * 0x1_0000 + (b@[14] as nat) * 0x100 + (b@[15] as nat));
        assert((out@[3] as nat) == (b@[16] as nat) * 0x100_0000 + (b@[17] as nat) * 0x1_0000 + (b@[18] as nat) * 0x100 + (b@[19] as nat));
        assert((out@[2] as nat) == (b@[20] as nat) * 0x100_0000 + (b@[21] as nat) * 0x1_0000 + (b@[22] as nat) * 0x100 + (b@[23] as nat));
        assert((out@[1] as nat) == (b@[24] as nat) * 0x100_0000 + (b@[25] as nat) * 0x1_0000 + (b@[26] as nat) * 0x100 + (b@[27] as nat));
        assert((out@[0] as nat) == (b@[28] as nat) * 0x100_0000 + (b@[29] as nat) * 0x1_0000 + (b@[30] as nat) * 0x100 + (b@[31] as nat));
    }
    out
}

pub fn u256_to_be_bytes(a: &U256) -> (out: [u8; 32])
    ensures
        spec_be32_val(&out) == spec_u256_val(a),
{
    let mut out = [0u8; 32];
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            forall|j: int|
                8 - i <= j < 8
                    ==> (out@[(7 - j) * 4] as nat) * 0x100_0000
                        + (out@[(7 - j) * 4 + 1] as nat) * 0x1_0000
                        + (out@[(7 - j) * 4 + 2] as nat) * 0x100
                        + (out@[(7 - j) * 4 + 3] as nat)
                        == (#[trigger] a@[j] as nat),
        decreases 8 - i,
    {
        write_u32_be(&mut out, i * 4, a[7 - i]);
        i += 1;
    }
    proof {
        lemma_u256_expand_8(a@);
        assert(spec_be_bytes_prefix(out@, 0) == 0);
        lemma_be_bytes_word_step(out@, 0);
        lemma_be_bytes_word_step(out@, 4);
        lemma_be_bytes_word_step(out@, 8);
        lemma_be_bytes_word_step(out@, 12);
        lemma_be_bytes_word_step(out@, 16);
        lemma_be_bytes_word_step(out@, 20);
        lemma_be_bytes_word_step(out@, 24);
        lemma_be_bytes_word_step(out@, 28);
        assert((out@[0] as nat) * 0x100_0000 + (out@[1] as nat) * 0x1_0000 + (out@[2] as nat) * 0x100 + (out@[3] as nat) == (a@[7] as nat));
        assert((out@[4] as nat) * 0x100_0000 + (out@[5] as nat) * 0x1_0000 + (out@[6] as nat) * 0x100 + (out@[7] as nat) == (a@[6] as nat));
        assert((out@[8] as nat) * 0x100_0000 + (out@[9] as nat) * 0x1_0000 + (out@[10] as nat) * 0x100 + (out@[11] as nat) == (a@[5] as nat));
        assert((out@[12] as nat) * 0x100_0000 + (out@[13] as nat) * 0x1_0000 + (out@[14] as nat) * 0x100 + (out@[15] as nat) == (a@[4] as nat));
        assert((out@[16] as nat) * 0x100_0000 + (out@[17] as nat) * 0x1_0000 + (out@[18] as nat) * 0x100 + (out@[19] as nat) == (a@[3] as nat));
        assert((out@[20] as nat) * 0x100_0000 + (out@[21] as nat) * 0x1_0000 + (out@[22] as nat) * 0x100 + (out@[23] as nat) == (a@[2] as nat));
        assert((out@[24] as nat) * 0x100_0000 + (out@[25] as nat) * 0x1_0000 + (out@[26] as nat) * 0x100 + (out@[27] as nat) == (a@[1] as nat));
        assert((out@[28] as nat) * 0x100_0000 + (out@[29] as nat) * 0x1_0000 + (out@[30] as nat) * 0x100 + (out@[31] as nat) == (a@[0] as nat));
    }
    out
}

/// Opaque 32-bit compiler value barrier preventing LLVM from rewriting bitwise
/// value selection (`ct_select_u32`) into conditional branches or pointer `cmov`s.
pub use crate::primitives::ct_barrier_u32;

/// Branchless constant-time 32-bit word selector: returns `a` when `choice == 0` and `b` when `choice == 1`.
#[inline]
pub fn ct_select_u32(a: u32, b: u32, choice: u32) -> (out: u32)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out == a,
        choice == 1 ==> out == b,
{
    // CT: prevent branch on secret mask/selection.
    let mask: u32 = ct_barrier_u32(0xffff_ffffu32 * choice);
    let out: u32 = a ^ (mask & (a ^ b));
    assert((choice == 0u32 ==> out == a) && (choice == 1u32 ==> out == b)) by (bit_vector)
        requires
            mask == mul(0xffff_ffffu32, choice),
            out == (a ^ (mask & (a ^ b))),
    ;
    out
}

/// Fold a 32-bit word in constant time to `1u32` if `x != 0` and `0u32` if `x == 0`.
#[inline]
pub fn ct_nonzero_u32(x: u32) -> (nz: u32)
    ensures
        nz <= 1,
        x == 0 <==> nz == 0,
{
    let x1 = x | (x >> 16);
    let x2 = x1 | (x1 >> 8);
    let x3 = x2 | (x2 >> 4);
    let x4 = x3 | (x3 >> 2);
    let x5 = x4 | (x4 >> 1);
    let nz: u32 = x5 & 1;
    assert(nz <= 1u32 && ((x == 0u32) <==> (nz == 0u32))) by (bit_vector)
        requires
            x1 == (x | (x >> 16u32)),
            x2 == (x1 | (x1 >> 8u32)),
            x3 == (x2 | (x2 >> 4u32)),
            x4 == (x3 | (x3 >> 2u32)),
            x5 == (x4 | (x4 >> 1u32)),
            nz == (x5 & 1u32),
    ;
    nz
}

/// Branchless constant-time 256-bit selector (`choice == 0` -> `*a`, `choice == 1` -> `*b`).
#[inline(never)]
pub fn u256_cmov(a: &U256, b: &U256, choice: u32) -> (out: U256)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out@ == a@ && spec_u256_val(&out) == spec_u256_val(a),
        choice == 1 ==> out@ == b@ && spec_u256_val(&out) == spec_u256_val(b),
{
    let mut out = [0u32; 8];
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            choice <= 1,
            forall|j: int| 0 <= j < i ==> (choice == 0 ==> #[trigger] out@[j] == a@[j]) && (choice == 1 ==> out@[j] == b@[j]),
        decreases 8 - i,
    {
        out[i] = ct_select_u32(a[i], b[i], choice);
        i += 1;
    }
    assert(choice == 0 ==> out@ =~= a@);
    assert(choice == 1 ==> out@ =~= b@);
    out
}

/// Constant-time zero check returning `1u32` if `a == 0` and `0u32` otherwise.
#[inline(never)]
pub fn u256_is_zero_ct(a: &U256) -> (z: u32)
    ensures
        z <= 1,
        (z == 1u32) <==> (spec_u256_val(a) == 0),
        (z == 1u32) <==> (forall|k: int| 0 <= k < 8 ==> a@[k] == 0u32),
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            (acc == 0u32) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == 0u32),
        decreases 8 - i,
    {
        let prev = acc;
        let ai = a[i];
        assert(((prev | ai) == 0u32) <==> (prev == 0u32 && ai == 0u32)) by (bit_vector);
        // CT: prevent short-circuit branch in constant-time comparison.
        acc = ct_barrier_u32(prev | ai);
        i += 1;
    }
    let nz = ct_nonzero_u32(acc);
    proof {
        lemma_u256_prefix_zero_iff(a@, 8);
    }
    1u32 - nz
}

/// Constant-time equality check returning `1u32` if `a == b` and `0u32` otherwise.
#[inline(never)]
pub fn u256_eq_ct(a: &U256, b: &U256) -> (eq: u32)
    ensures
        eq <= 1,
        (eq == 1u32) <==> (a@ == b@),
        (eq == 1u32) <==> (spec_u256_val(a) == spec_u256_val(b)),
{
    let mut diff: u32 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            (diff == 0u32) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k]),
        decreases 8 - i,
    {
        let prev = diff;
        let ai = a[i];
        let bi = b[i];
        assert(((prev | (ai ^ bi)) == 0u32) <==> (prev == 0u32 && ai == bi)) by (bit_vector);
        // CT: prevent short-circuit branch in constant-time comparison.
        diff = ct_barrier_u32(prev | (ai ^ bi));
        i += 1;
    }
    let nz = ct_nonzero_u32(diff);
    proof {
        lemma_u256_prefix_injective(a@, b@, 8);
        if diff == 0u32 {
            assert(a@ =~= b@);
        }
    }
    1u32 - nz
}

pub fn u256_add_raw(a: &U256, b: &U256) -> (res: (U256, u64))
    ensures
        res.1 <= 1,
        spec_u256_val(&res.0) < pow_256(),
        spec_u256_val(&res.0) + (res.1 as nat) * pow_256()
            == spec_u256_val(a) + spec_u256_val(b),
{
    let mut out = [0u32; 8];
    let mut carry: u64 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            carry <= 1,
            spec_u256_prefix(out@, i as nat) + (carry as nat) * spec_pow32(i as nat)
                == spec_u256_prefix(a@, i as nat) + spec_u256_prefix(b@, i as nat),
        decreases 8 - i,
    {
        let ghost prev_out = out@;
        let prev_carry = carry;
        let ai = a[i];
        let bi = b[i];
        let s: u64 = (ai as u64) + (bi as u64) + prev_carry;
        let oi: u32 = (s & 0xffff_ffffu64) as u32;
        out[i] = oi;
        carry = (s >> 32) & 1;
        assert(
            carry <= 1u64
            && add(oi as u64, mul(carry, 0x1_0000_0000u64)) == s
        ) by (bit_vector)
            requires
                s <= 0x1_ffff_ffffu64,
                oi == ((s & 0xffff_ffffu64) as u32),
                carry == ((s >> 32u64) & 1u64),
        ;
        proof {
            lemma_u256_prefix_frame(prev_out, out@, i as nat);
            let p = spec_pow32(i as nat);
            let p_next = spec_pow32((i + 1) as nat);
            assert(p_next == 0x1_0000_0000 * p);
            let oi_n = oi as nat;
            let cn = carry as nat;
            let ai_n = ai as nat;
            let bi_n = bi as nat;
            let pc_n = prev_carry as nat;
            assert(oi_n * p + cn * p_next == ai_n * p + bi_n * p + pc_n * p) by (nonlinear_arith)
                requires
                    oi_n + cn * 0x1_0000_0000 == ai_n + bi_n + pc_n,
                    p_next == 0x1_0000_0000 * p,
            ;
        }
        i += 1;
    }
    proof {
        lemma_u256_val_bound(&out);
    }
    (out, carry)
}

pub fn u256_sub_raw(a: &U256, b: &U256) -> (res: (U256, u64))
    ensures
        res.1 <= 1,
        spec_u256_val(&res.0) < pow_256(),
        (spec_u256_val(&res.0) as int) - (res.1 as int) * (pow_256() as int)
            == (spec_u256_val(a) as int) - (spec_u256_val(b) as int),
        (res.1 == 0) <==> (spec_u256_val(a) >= spec_u256_val(b)),
        (res.1 == 1) <==> (spec_u256_val(a) < spec_u256_val(b)),
{
    let mut out = [0u32; 8];
    let mut borrow: u64 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            borrow <= 1,
            (spec_u256_prefix(out@, i as nat) as int) - (borrow as int) * (spec_pow32(i as nat) as int)
                == (spec_u256_prefix(a@, i as nat) as int) - (spec_u256_prefix(b@, i as nat) as int),
        decreases 8 - i,
    {
        let ghost prev_out = out@;
        let prev_borrow = borrow;
        let ai = a[i];
        let bi = b[i];
        let lhs: u64 = (ai as u64) + 0x1_0000_0000u64;
        let rhs: u64 = (bi as u64) + prev_borrow;
        let d: u64 = lhs - rhs;
        let oi: u32 = (d & 0xffff_ffffu64) as u32;
        out[i] = oi;
        let hi: u64 = (d >> 32) & 1;
        assert(
            hi <= 1u64
            && add(oi as u64, mul(hi, 0x1_0000_0000u64)) == d
        ) by (bit_vector)
            requires
                d <= 0x1_ffff_ffffu64,
                oi == ((d & 0xffff_ffffu64) as u32),
                hi == ((d >> 32u64) & 1u64),
        ;
        borrow = 1u64 - hi;
        proof {
            lemma_u256_prefix_frame(prev_out, out@, i as nat);
            let p = spec_pow32(i as nat) as int;
            let p_next = spec_pow32((i + 1) as nat) as int;
            assert(p_next == 0x1_0000_0000 * p);
            let oi_i = oi as int;
            let bn = borrow as int;
            let ai_i = ai as int;
            let bi_i = bi as int;
            let pb_i = prev_borrow as int;
            assert(oi_i - bn * 0x1_0000_0000 == ai_i - bi_i - pb_i);
            assert(oi_i * p - bn * p_next == ai_i * p - bi_i * p - pb_i * p) by (nonlinear_arith)
                requires
                    oi_i - bn * 0x1_0000_0000 == ai_i - bi_i - pb_i,
                    p_next == 0x1_0000_0000 * p,
            ;
        }
        i += 1;
    }
    proof {
        lemma_u256_val_bound(&out);
        lemma_u256_val_bound(a);
        lemma_u256_val_bound(b);
        let p = pow_256() as int;
        if borrow == 0 {
            assert((0 as int) * p == 0);
        } else {
            assert(borrow == 1);
            assert((1 as int) * p == p);
        }
    }
    (out, borrow)
}

#[inline(never)]
pub fn u256_reduce_once(a: &U256, m: &U256) -> (out: U256)
    ensures
        spec_u256_val(a) < spec_u256_val(m) ==> spec_u256_val(&out) == spec_u256_val(a),
        spec_u256_val(a) >= spec_u256_val(m)
            ==> spec_u256_val(&out) == (spec_u256_val(a) - spec_u256_val(m)) as nat,
        (spec_u256_val(m) > 0 && spec_u256_val(a) < 2 * spec_u256_val(m))
            ==> (spec_u256_val(&out) < spec_u256_val(m)
                && spec_u256_val(&out) == spec_u256_val(a) % spec_u256_val(m)),
{
    let (diff, borrow) = u256_sub_raw(a, m);
    let no_borrow: u32 = 1u32 - (borrow as u32);
    let out = u256_cmov(a, &diff, no_borrow);
    proof {
        lemma_u256_val_bound(a);
        lemma_u256_val_bound(m);
        let av = spec_u256_val(a) as int;
        let mv = spec_u256_val(m) as int;
        let dv = spec_u256_val(&diff) as int;
        let p = pow_256() as int;
        if av < mv {
            assert(borrow == 1);
            if mv > 0 {
                lemma_mod_small_int(av, mv);
            }
        } else {
            assert(borrow == 0);
            assert(dv == av - mv);
            if mv > 0 && av < 2 * mv {
                lemma_mod_small_int(av - mv, mv);
                lemma_mod_congruent_eq(av - mv, av, 1, mv);
            }
        }
    }
    out
}

#[inline(never)]
pub fn u256_add_mod(a: &U256, b: &U256, m: &U256) -> (out: U256)
    ensures
        (spec_u256_val(m) > 0
            && spec_u256_val(a) < spec_u256_val(m)
            && spec_u256_val(b) < spec_u256_val(m))
            ==> (spec_u256_val(&out) < spec_u256_val(m)
                && spec_u256_val(&out)
                    == (spec_u256_val(a) + spec_u256_val(b)) % spec_u256_val(m)),
{
    let (sum, carry) = u256_add_raw(a, b);
    let (diff, borrow) = u256_sub_raw(&sum, m);
    let c32: u32 = carry as u32;
    let nb32: u32 = 1u32 - (borrow as u32);
    let use_diff: u32 = c32 | nb32;
    assert(
        use_diff <= 1u32
        && ((use_diff == 1u32) <==> (c32 == 1u32 || nb32 == 1u32))
    ) by (bit_vector)
        requires
            c32 <= 1u32,
            nb32 <= 1u32,
            use_diff == (c32 | nb32),
    ;
    let out = u256_cmov(&sum, &diff, use_diff);
    proof {
        lemma_u256_val_bound(m);
        let av = spec_u256_val(a) as int;
        let bv = spec_u256_val(b) as int;
        let mv = spec_u256_val(m) as int;
        let sv = spec_u256_val(&sum) as int;
        let dv = spec_u256_val(&diff) as int;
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
                    assert((1 as nat) * pow_256() == pow_256());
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

#[inline(never)]
pub fn u256_sub_mod(a: &U256, b: &U256, m: &U256) -> (out: U256)
    ensures
        (spec_u256_val(m) > 0
            && spec_u256_val(a) < spec_u256_val(m)
            && spec_u256_val(b) < spec_u256_val(m))
            ==> (spec_u256_val(&out) < spec_u256_val(m)
                && (spec_u256_val(&out) + spec_u256_val(b)) % spec_u256_val(m)
                    == spec_u256_val(a)
                && (spec_u256_val(&out) as int)
                    == ((spec_u256_val(a) as int) - (spec_u256_val(b) as int))
                        % (spec_u256_val(m) as int)),
{
    let (diff, borrow) = u256_sub_raw(a, b);
    let (sum, _carry2) = u256_add_raw(&diff, m);
    let out = u256_cmov(&diff, &sum, borrow as u32);
    proof {
        lemma_u256_val_bound(m);
        let av = spec_u256_val(a) as int;
        let bv = spec_u256_val(b) as int;
        let mv = spec_u256_val(m) as int;
        let dv = spec_u256_val(&diff) as int;
        let sv = spec_u256_val(&sum) as int;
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

pub open spec fn spec_u256_bit(x: Seq<u32>, bit_pos: nat) -> nat {
    (((x[(bit_pos / 32) as int] >> ((bit_pos % 32) as u32)) & 1u32) as nat)
}

pub open spec fn spec_u256_top_bits(x: Seq<u32>, count: nat) -> nat
    decreases count,
{
    if count == 0 || count > 256 {
        0
    } else {
        let bit_pos: nat = (256 - count) as nat;
        2 * spec_u256_top_bits(x, (count - 1) as nat) + spec_u256_bit(x, bit_pos)
    }
}

pub open spec fn spec_u256_high_words(x: Seq<u32>, w_idx: nat) -> nat
    decreases 8 - w_idx,
{
    if w_idx >= 8 {
        0
    } else {
        spec_u256_high_words(x, w_idx + 1) * 0x1_0000_0000 + (x[w_idx as int] as nat)
    }
}

pub open spec fn spec_pow2_small(j: nat) -> nat
    decreases j,
{
    if j == 0 {
        1
    } else {
        2 * spec_pow2_small((j - 1) as nat)
    }
}

pub open spec fn spec_w_prefix(w: u32, j: nat) -> nat {
    if j == 0 {
        0
    } else {
        (w >> ((32 - j) as u32)) as nat
    }
}

proof fn lemma_top_bits_word_partial(x: Seq<u32>, w_idx: nat, j: nat)
    requires
        x.len() == 8,
        w_idx < 8,
        j <= 32,
    ensures
        spec_u256_top_bits(x, ((7 - w_idx) * 32 + j) as nat)
            == spec_u256_top_bits(x, ((7 - w_idx) * 32) as nat) * spec_pow2_small(j)
                + spec_w_prefix(x[w_idx as int], j),
    decreases j,
{
    let base: nat = ((7 - w_idx) * 32) as nat;
    let h: nat = spec_u256_top_bits(x, base);
    let w: u32 = x[w_idx as int];
    if j == 0 {
        assert(spec_pow2_small(0) == 1);
        assert(h * 1 == h);
        assert((((7 - w_idx) * 32 + j) as nat) == base);
    } else {
        let jm1: nat = (j - 1) as nat;
        lemma_top_bits_word_partial(x, w_idx, jm1);
        let cnt: nat = base + j;
        assert(cnt == (((7 - w_idx) * 32 + j) as nat));
        assert(0 < cnt && cnt <= 256);
        assert(((cnt - 1) as nat) == (((7 - w_idx) * 32 + jm1) as nat));
        let bit_pos: nat = (256 - cnt) as nat;
        assert(bit_pos == w_idx * 32 + (32 - j));
        assert(bit_pos / 32 == w_idx);
        assert(bit_pos % 32 == 32 - j);
        let sh_cur: u32 = (32 - j) as u32;
        let bit_u32: u32 = (w >> sh_cur) & 1u32;
        assert(spec_u256_bit(x, bit_pos) == (bit_u32 as nat));
        assert(
            spec_u256_top_bits(x, cnt)
                == 2 * spec_u256_top_bits(x, ((7 - w_idx) * 32 + jm1) as nat) + (bit_u32 as nat)
        );
        if jm1 == 0 {
            assert(sh_cur == 31u32);
            assert(((w >> 31u32) & 1u32) == (w >> 31u32)) by (bit_vector);
        } else {
            let sh_prev: u32 = (32 - jm1) as u32;
            assert(sh_prev == add(sh_cur, 1u32));
            assert(sh_cur < 31u32);
            let prev_u32: u32 = w >> sh_prev;
            let cur_u32: u32 = w >> sh_cur;
            assert((cur_u32 as u64) == add(mul(prev_u32 as u64, 2u64), bit_u32 as u64))
                by (bit_vector)
                requires
                    sh_cur < 31u32,
                    sh_prev == add(sh_cur, 1u32),
                    prev_u32 == (w >> sh_prev),
                    cur_u32 == (w >> sh_cur),
                    bit_u32 == ((w >> sh_cur) & 1u32),
            ;
        }
        let p_jm1 = spec_pow2_small(jm1);
        let p_j = spec_pow2_small(j);
        assert(p_j == 2 * p_jm1);
        let wp_jm1 = spec_w_prefix(w, jm1);
        let wp_j = spec_w_prefix(w, j);
        assert(wp_j == 2 * wp_jm1 + (bit_u32 as nat));
        assert(2 * (h * p_jm1 + wp_jm1) + (bit_u32 as nat) == h * p_j + wp_j)
            by (nonlinear_arith)
            requires
                p_j == 2 * p_jm1,
                wp_j == 2 * wp_jm1 + (bit_u32 as nat),
        ;
    }
}

proof fn lemma_top_bits_high_words(x: Seq<u32>, w_idx: nat)
    requires
        x.len() == 8,
        w_idx <= 8,
    ensures
        spec_u256_top_bits(x, ((8 - w_idx) * 32) as nat) == spec_u256_high_words(x, w_idx),
    decreases 8 - w_idx,
{
    if w_idx < 8 {
        lemma_top_bits_high_words(x, w_idx + 1);
        lemma_top_bits_word_partial(x, w_idx, 32);
        assert(spec_pow2_small(32) == 0x1_0000_0000) by (compute_only);
        let w = x[w_idx as int];
        assert((w >> 0u32) == w) by (bit_vector);
        assert((7 - w_idx) * 32 + 32 == (8 - w_idx) * 32);
        assert(8 - (w_idx + 1) == 7 - w_idx);
    }
}

pub proof fn lemma_top_bits_256_eq_val(b: &U256)
    ensures
        spec_u256_top_bits(b@, 256) == spec_u256_val(b),
{
    lemma_top_bits_high_words(b@, 0);
    lemma_u256_expand_8(b@);
    let h8 = spec_u256_high_words(b@, 8);
    let h7 = spec_u256_high_words(b@, 7);
    let h6 = spec_u256_high_words(b@, 6);
    let h5 = spec_u256_high_words(b@, 5);
    let h4 = spec_u256_high_words(b@, 4);
    let h3 = spec_u256_high_words(b@, 3);
    let h2 = spec_u256_high_words(b@, 2);
    let h1 = spec_u256_high_words(b@, 1);
    let h0 = spec_u256_high_words(b@, 0);
    assert(h8 == 0);
    assert(h7 == (b@[7] as nat));
    assert(h6 == h7 * 0x1_0000_0000 + (b@[6] as nat));
    assert(h5 == h6 * 0x1_0000_0000 + (b@[5] as nat));
    assert(h4 == h5 * 0x1_0000_0000 + (b@[4] as nat));
    assert(h3 == h4 * 0x1_0000_0000 + (b@[3] as nat));
    assert(h2 == h3 * 0x1_0000_0000 + (b@[2] as nat));
    assert(h1 == h2 * 0x1_0000_0000 + (b@[1] as nat));
    assert(h0 == h1 * 0x1_0000_0000 + (b@[0] as nat));
}

/// Constant-time modular multiplication `(a * b) mod m` via 256-step branchless shift-and-cmov.
#[inline(never)]
pub fn u256_mul_mod(a: &U256, b: &U256, m: &U256) -> (res: U256)
    ensures
        (spec_u256_val(m) > 0 && spec_u256_val(a) < 2 * spec_u256_val(m))
            ==> (spec_u256_val(&res) < spec_u256_val(m)
                && spec_u256_val(&res)
                    == (spec_u256_val(a) * spec_u256_val(b)) % spec_u256_val(m)),
{
    let a_red = u256_reduce_once(a, m);
    let mut res = u256_zero();
    proof {
        if spec_u256_val(m) > 0 && spec_u256_val(a) < 2 * spec_u256_val(m) {
            let av = spec_u256_val(a) as int;
            assert(av * 0 == 0) by (nonlinear_arith);
            lemma_mod_small_int(0, spec_u256_val(m) as int);
        }
    }
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            (spec_u256_val(m) > 0 && spec_u256_val(a) < 2 * spec_u256_val(m)) ==> (
                spec_u256_val(&a_red) < spec_u256_val(m)
                && spec_u256_val(&a_red) == spec_u256_val(a) % spec_u256_val(m)
                && spec_u256_val(&res) < spec_u256_val(m)
                && spec_u256_val(&res)
                    == (spec_u256_val(a) * spec_u256_top_bits(b@, i as nat)) % spec_u256_val(m)
            ),
        decreases 256 - i,
    {
        let bit_pos = 255 - i;
        let word_idx = bit_pos / 32;
        let bit_shift = (bit_pos % 32) as u32;
        let w = b[word_idx];
        let bit: u32 = (w >> bit_shift) & 1;
        assert(bit <= 1u32) by (bit_vector)
            requires
                bit == ((w >> bit_shift) & 1u32),
        ;
        let ghost prev_res = spec_u256_val(&res);
        let dbl = u256_add_mod(&res, &res, m);
        let dbl_plus_a = u256_add_mod(&dbl, &a_red, m);
        res = u256_cmov(&dbl, &dbl_plus_a, bit);
        proof {
            if spec_u256_val(m) > 0 && spec_u256_val(a) < 2 * spec_u256_val(m) {
                let mv = spec_u256_val(m) as int;
                let av = spec_u256_val(a) as int;
                let ar = spec_u256_val(&a_red) as int;
                let rv = prev_res as int;
                let dv = spec_u256_val(&dbl) as int;
                let top_i = spec_u256_top_bits(b@, i as nat) as int;
                let b_i = bit as int;
                assert((b_i as nat) == spec_u256_bit(b@, bit_pos as nat));
                let top_next = spec_u256_top_bits(b@, (i + 1) as nat) as int;
                assert(top_next == 2 * top_i + b_i);

                let q0 = av / mv;
                assert(av == q0 * mv + ar) by (nonlinear_arith)
                    requires
                        mv > 0,
                        q0 == av / mv,
                        ar == av % mv,
                ;
                let prod_i = av * top_i;
                let q1 = prod_i / mv;
                assert(prod_i == q1 * mv + rv) by (nonlinear_arith)
                    requires
                        mv > 0,
                        q1 == prod_i / mv,
                        rv == prod_i % mv,
                ;
                let q2 = (2 * rv) / mv;
                assert(2 * rv == q2 * mv + dv) by (nonlinear_arith)
                    requires
                        mv > 0,
                        q2 == (2 * rv) / mv,
                        dv == (2 * rv) % mv,
                ;

                if bit == 0 {
                    assert(top_next == 2 * top_i);
                    let k = 2 * q1 + q2;
                    assert(av * top_next - dv == k * mv) by (nonlinear_arith)
                        requires
                            top_next == 2 * top_i,
                            prod_i == av * top_i,
                            prod_i == q1 * mv + rv,
                            2 * rv == q2 * mv + dv,
                            k == 2 * q1 + q2,
                    ;
                    lemma_mod_congruent_eq(dv, av * top_next, k, mv);
                    lemma_mod_small_int(dv, mv);
                } else {
                    assert(bit == 1);
                    let k = 2 * q1 + q2 + q0;
                    assert(av * top_next - (dv + ar) == k * mv) by (nonlinear_arith)
                        requires
                            top_next == 2 * top_i + 1,
                            prod_i == av * top_i,
                            prod_i == q1 * mv + rv,
                            2 * rv == q2 * mv + dv,
                            av == q0 * mv + ar,
                            k == 2 * q1 + q2 + q0,
                    ;
                    lemma_mod_congruent_eq(dv + ar, av * top_next, k, mv);
                }
            }
        }
        i += 1;
    }
    proof {
        lemma_top_bits_256_eq_val(b);
    }
    res
}

/// Modular exponentiation `base^exp mod m` for public exponent `exp` (`p - 2` or `n - 2`).
/// Because `exp` is a public constant and `u256_mul_mod` is constant-time on `base`,
/// the instruction trace is independent of secret `base`.
#[inline(never)]
pub fn u256_pow_mod(base: &U256, exp: &U256, m: &U256) -> (res: U256)
    ensures
        (spec_u256_val(m) > 1 && spec_u256_val(base) < 2 * spec_u256_val(m))
            ==> (spec_u256_val(&res) < spec_u256_val(m)
                && spec_u256_val(&res)
                    == spec_pow_mod(
                        spec_u256_val(base),
                        spec_u256_val(exp),
                        spec_u256_val(m),
                    )),
{
    let mut res = u256_one();
    proof {
        if spec_u256_val(m) > 1 {
            lemma_mod_small_int(1, spec_u256_val(m) as int);
        }
    }
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            (spec_u256_val(m) > 1 && spec_u256_val(base) < 2 * spec_u256_val(m)) ==> (
                spec_u256_val(&res) < spec_u256_val(m)
                && spec_u256_val(&res)
                    == spec_pow_mod(
                        spec_u256_val(base),
                        spec_u256_top_bits(exp@, i as nat),
                        spec_u256_val(m),
                    )
            ),
        decreases 256 - i,
    {
        let bit_pos = 255 - i;
        let word_idx = bit_pos / 32;
        let bit_shift = (bit_pos % 32) as u32;
        let ew: u32 = exp[word_idx];
        let bit_u32: u32 = (ew >> bit_shift) & 1;
        assert(bit_u32 <= 1u32) by (bit_vector)
            requires
                bit_u32 == ((ew >> bit_shift) & 1u32),
        ;
        let ghost prev_res = spec_u256_val(&res);
        res = u256_mul_mod(&res, &res, m);
        let ghost sq_val = spec_u256_val(&res);
        if bit_u32 != 0 {
            res = u256_mul_mod(&res, base, m);
        }
        proof {
            if spec_u256_val(m) > 1 && spec_u256_val(base) < 2 * spec_u256_val(m) {
                let mv = spec_u256_val(m);
                let bv = spec_u256_val(base);
                let cnt: nat = (i + 1) as nat;
                assert(0 < cnt && cnt <= 256);
                assert(((cnt - 1) as nat) == (i as nat));
                assert(((256 - cnt) as nat) == (bit_pos as nat));
                let top_i = spec_u256_top_bits(exp@, i as nat);
                let b_n = bit_u32 as nat;
                assert(b_n == spec_u256_bit(exp@, bit_pos as nat));
                let top_next = spec_u256_top_bits(exp@, cnt);
                assert(top_next == 2 * top_i + b_n);
                assert(top_next / 2 == top_i && top_next % 2 == b_n);
                if top_next == 0 {
                    assert(top_i == 0 && b_n == 0);
                    lemma_mod_small_int(1, mv as int);
                    assert(prev_res == 1);
                    assert(prev_res * prev_res == 1) by (nonlinear_arith)
                        requires
                            prev_res == 1,
                    ;
                    assert(sq_val == 1nat % mv);
                    assert(spec_u256_val(&res) == spec_pow_mod(bv, top_next, mv));
                } else if bit_u32 != 0 {
                    assert(b_n == 1);
                    let qb = (bv / mv) as int;
                    let rb = (bv % mv) as int;
                    let sq_i = sq_val as int;
                    let bv_i = bv as int;
                    let mv_i = mv as int;
                    assert(bv_i == qb * mv_i + rb) by (nonlinear_arith)
                        requires
                            mv_i > 0,
                            qb == bv_i / mv_i,
                            rb == bv_i % mv_i,
                    ;
                    assert(sq_i >= 0 && rb >= 0) by (nonlinear_arith)
                        requires
                            sq_i >= 0,
                            rb >= 0,
                    ;
                    assert(sq_i * rb >= 0 && sq_i * bv_i >= 0) by (nonlinear_arith)
                        requires
                            sq_i >= 0,
                            rb >= 0,
                            bv_i >= 0,
                    ;
                    assert(sq_i * bv_i - sq_i * rb == (sq_i * qb) * mv_i) by (nonlinear_arith)
                        requires
                            bv_i == qb * mv_i + rb,
                    ;
                    lemma_mod_congruent_eq(sq_i * rb, sq_i * bv_i, sq_i * qb, mv_i);
                    assert((sq_val * (bv % mv)) % mv == (sq_val * bv) % mv);
                    assert(spec_pow_mod(bv, top_next, mv) == (sq_val * (bv % mv)) % mv);
                    assert(spec_u256_val(&res) == spec_pow_mod(bv, top_next, mv));
                } else {
                    assert(b_n == 0);
                    assert(spec_pow_mod(bv, top_next, mv) == sq_val);
                    assert(spec_u256_val(&res) == spec_pow_mod(bv, top_next, mv));
                }
            }
        }
        i += 1;
    }
    proof {
        lemma_top_bits_256_eq_val(exp);
    }
    res
}

// ---------------------------------------------------------------------------
// 8-Limb CIOS Montgomery Arithmetic over F_p and F_n
// ---------------------------------------------------------------------------

pub open spec fn spec_mont_params_ok(m: &U256, m0_inv: u32) -> bool {
    spec_u256_val(m) > 0
        && (((m@[0] as nat) * (m0_inv as nat) + 1) % 0x1_0000_0000) == 0
}

pub(crate) proof fn lemma_mont_domain_mul_eval(
    x: nat,
    y: nat,
    am: nat,
    bm: nat,
    out: nat,
    r: nat,
    rinv: nat,
    k: nat,
    m: nat,
)
    requires
        m > 0,
        out < m,
        am == (x * r) % m,
        bm == (y * r) % m,
        r * rinv == k * m + 1,
        (out * r) % m == (am * bm) % m,
    ensures
        out == (((x * y) % m) * r) % m,
{
    let xy_mod: nat = (x * y) % m;
    let target: nat = (xy_mod * r) % m;
    let mi = m as int;
    let xi = x as int;
    let yi = y as int;
    let ami = am as int;
    let bmi = bm as int;
    let ri = r as int;
    let xyi = xy_mod as int;
    let ti = target as int;
    assert(0 <= ti < mi) by (nonlinear_arith)
        requires
            mi > 0,
            ti == (xyi * ri) % mi,
    ;
    let qx = (xi * ri) / mi;
    let qy = (yi * ri) / mi;
    let qxy = (xi * yi) / mi;
    let qt = (xyi * ri) / mi;
    assert(xi * ri == qx * mi + ami) by (nonlinear_arith)
        requires
            mi > 0,
            qx == (xi * ri) / mi,
            ami == (xi * ri) % mi,
    ;
    assert(yi * ri == qy * mi + bmi) by (nonlinear_arith)
        requires
            mi > 0,
            qy == (yi * ri) / mi,
            bmi == (yi * ri) % mi,
    ;
    assert(xi * yi == qxy * mi + xyi) by (nonlinear_arith)
        requires
            mi > 0,
            qxy == (xi * yi) / mi,
            xyi == (xi * yi) % mi,
    ;
    assert(xyi * ri == qt * mi + ti) by (nonlinear_arith)
        requires
            mi > 0,
            qt == (xyi * ri) / mi,
            ti == (xyi * ri) % mi,
    ;
    let yr = yi * ri;
    let xyr = (xi * yi) * ri;
    let xyr2 = xyr * ri;
    assert((xi * ri) * yr == xyr2) by (nonlinear_arith)
        requires
            yr == yi * ri,
            xyr == (xi * yi) * ri,
            xyr2 == xyr * ri,
    ;
    assert(xyr == qxy * ri * mi + xyi * ri) by (nonlinear_arith)
        requires
            xyr == (xi * yi) * ri,
            xi * yi == qxy * mi + xyi,
    ;
    assert(xyr2 == qxy * ri * ri * mi + (xyi * ri) * ri) by (nonlinear_arith)
        requires
            xyr2 == xyr * ri,
            xyr == qxy * ri * mi + xyi * ri,
    ;
    assert((xyi * ri) * ri == qt * ri * mi + ti * ri) by (nonlinear_arith)
        requires
            xyi * ri == qt * mi + ti,
    ;
    assert((xi * ri) * yr == qx * yr * mi + ami * yr) by (nonlinear_arith)
        requires
            xi * ri == qx * mi + ami,
    ;
    assert(ami * yr == ami * qy * mi + ami * bmi) by (nonlinear_arith)
        requires
            yr == qy * mi + bmi,
    ;
    let kw = qx * yr + ami * qy - qxy * ri * ri - qt * ri;
    assert(kw * mi == qx * yr * mi + ami * qy * mi - qxy * ri * ri * mi - qt * ri * mi)
        by (nonlinear_arith)
        requires
            kw == qx * yr + ami * qy - qxy * ri * ri - qt * ri,
    ;
    assert(ti * ri - ami * bmi == kw * mi);
    lemma_mod_congruent_eq(ami * bmi, ti * ri, kw, mi);
    lemma_cancel_r_mod(out, target, r, rinv, k, m);
}

pub proof fn lemma_p256_constants_facts()
    ensures
        spec_u256_val(&spec_p256_p_limbs()) == spec_p256_p(),
        spec_u256_val(&spec_p256_p_minus_2_limbs()) == (spec_p256_p() - 2) as nat,
        spec_u256_val(&spec_p256_n_limbs()) == spec_p256_n(),
        spec_u256_val(&spec_p256_n_minus_2_limbs()) == (spec_p256_n() - 2) as nat,
        spec_u256_val(&spec_p256_b_limbs()) == spec_p256_b(),
        spec_p256_p() > 3,
        spec_p256_n() > 3,
        spec_p256_p() < pow_256(),
        spec_p256_n() < pow_256(),
        spec_p256_b() < spec_p256_p(),
        spec_u256_val(&spec_p256_gx_limbs()) < spec_p256_p(),
        spec_u256_val(&spec_p256_gy_limbs()) < spec_p256_p(),
        spec_mont_params_ok(&spec_p256_p_limbs(), 0x0000_0001u32),
        spec_mont_params_ok(&spec_p256_n_limbs(), 0xee00_bc4fu32),
        spec_u256_val(&spec_p256_r_mod_p_limbs()) < spec_p256_p(),
        spec_u256_val(&spec_p256_r_mod_p_limbs()) == pow_256() % spec_p256_p(),
        spec_u256_val(&spec_p256_r2_mod_p_limbs()) < spec_p256_p(),
        spec_u256_val(&spec_p256_r2_mod_p_limbs()) == (pow_256() * pow_256()) % spec_p256_p(),
        spec_u256_val(&spec_p256_r_mod_n_limbs()) < spec_p256_n(),
        spec_u256_val(&spec_p256_r_mod_n_limbs()) == pow_256() % spec_p256_n(),
        spec_u256_val(&spec_p256_r2_mod_n_limbs()) < spec_p256_n(),
        spec_u256_val(&spec_p256_r2_mod_n_limbs()) == (pow_256() * pow_256()) % spec_p256_n(),
{
    assert(spec_u256_val(&spec_p256_p_limbs()) == spec_p256_p()) by (compute_only);
    assert(spec_u256_val(&spec_p256_p_minus_2_limbs()) == (spec_p256_p() - 2) as nat)
        by (compute_only);
    assert(spec_u256_val(&spec_p256_n_limbs()) == spec_p256_n()) by (compute_only);
    assert(spec_u256_val(&spec_p256_n_minus_2_limbs()) == (spec_p256_n() - 2) as nat)
        by (compute_only);
    assert(spec_u256_val(&spec_p256_b_limbs()) == spec_p256_b()) by (compute_only);
    assert(spec_p256_p() > 3 && spec_p256_n() > 3) by (compute_only);
    assert(spec_p256_p() < pow_256() && spec_p256_n() < pow_256()) by (compute_only);
    assert(spec_p256_b() < spec_p256_p()) by (compute_only);
    assert(spec_u256_val(&spec_p256_gx_limbs()) < spec_p256_p()) by (compute_only);
    assert(spec_u256_val(&spec_p256_gy_limbs()) < spec_p256_p()) by (compute_only);
    assert(spec_mont_params_ok(&spec_p256_p_limbs(), 0x0000_0001u32)) by (compute_only);
    assert(spec_mont_params_ok(&spec_p256_n_limbs(), 0xee00_bc4fu32)) by (compute_only);
    assert(spec_u256_val(&spec_p256_r_mod_p_limbs()) < spec_p256_p()) by (compute_only);
    assert(spec_u256_val(&spec_p256_r_mod_p_limbs()) == pow_256() % spec_p256_p())
        by (compute_only);
    assert(spec_u256_val(&spec_p256_r2_mod_p_limbs()) < spec_p256_p()) by (compute_only);
    assert(
        spec_u256_val(&spec_p256_r2_mod_p_limbs()) == (pow_256() * pow_256()) % spec_p256_p()
    ) by (compute_only);
    assert(spec_u256_val(&spec_p256_r_mod_n_limbs()) < spec_p256_n()) by (compute_only);
    assert(spec_u256_val(&spec_p256_r_mod_n_limbs()) == pow_256() % spec_p256_n())
        by (compute_only);
    assert(spec_u256_val(&spec_p256_r2_mod_n_limbs()) < spec_p256_n()) by (compute_only);
    assert(
        spec_u256_val(&spec_p256_r2_mod_n_limbs()) == (pow_256() * pow_256()) % spec_p256_n()
    ) by (compute_only);
}

/// Machine-checked proof that the NIST P-256 generator `G = (G_x, G_y)` lies on
/// `y^2 = x^3 - 3x + b (mod p)`.
pub proof fn lemma_base_point_on_p256_curve()
    ensures
        spec_on_p256_affine(
            spec_u256_val(&spec_p256_gx_limbs()),
            spec_u256_val(&spec_p256_gy_limbs()),
        ),
{
    assert(
        spec_on_p256_affine(
            spec_u256_val(&spec_p256_gx_limbs()),
            spec_u256_val(&spec_p256_gy_limbs()),
        )
    ) by (compute_only);
}

/// Constant-time 8-limb Coarsely Integrated Operand Scanning (CIOS) Montgomery
/// multiplication `(a * b * 2^-256) mod m` using 32-bit limbs and 64-bit accumulators.
#[inline(never)]
pub fn u256_mont_mul(a: &U256, b: &U256, m: &U256, m0_inv: u32) -> (out: U256)
    ensures
        (spec_mont_params_ok(m, m0_inv) && spec_u256_val(b) < spec_u256_val(m))
            ==> (spec_u256_val(&out) < spec_u256_val(m)
                && (spec_u256_val(&out) * pow_256()) % spec_u256_val(m)
                    == (spec_u256_val(a) * spec_u256_val(b)) % spec_u256_val(m)),
{
    let mut t: U256 = u256_zero();
    let mut t_hi: u64 = 0;
    let ghost mut k_acc: nat = 0;
    proof {
        assert(spec_u256_val(&t) == 0);
        assert(spec_pow32(0) == 1);
        assert(spec_u256_prefix(a@, 0) == 0);
        assert(0nat * pow_256() == 0);
        assert(0nat * spec_u256_val(b) == 0);
        assert(0nat * spec_u256_val(m) == 0);
    }
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            t_hi <= 2,
            (spec_mont_params_ok(m, m0_inv) && spec_u256_val(b) < spec_u256_val(m)) ==> (
                t_hi <= 1
                && spec_u256_val(&t) + (t_hi as nat) * pow_256() < 2 * spec_u256_val(m)
                && (spec_u256_val(&t) + (t_hi as nat) * pow_256()) * spec_pow32(i as nat)
                    == spec_u256_prefix(a@, i as nat) * spec_u256_val(b)
                        + k_acc * spec_u256_val(m)
            ),
        decreases 8 - i,
    {
        let ai: u32 = a[i];
        let mut s: U256 = [0u32; 8];
        let mut carry1: u64 = 0;
        proof {
            assert(spec_u256_prefix(s@, 0) == 0);
            assert(spec_u256_prefix(t@, 0) == 0);
            assert(spec_u256_prefix(b@, 0) == 0);
            assert(spec_pow32(0) == 1);
            assert((ai as nat) * 0 == 0);
        }
        let mut j: usize = 0;
        while j < 8
            invariant
                0 <= j <= 8,
                carry1 <= 0xffff_ffffu64,
                spec_u256_prefix(s@, j as nat) + (carry1 as nat) * spec_pow32(j as nat)
                    == spec_u256_prefix(t@, j as nat)
                        + (ai as nat) * spec_u256_prefix(b@, j as nat),
            decreases 8 - j,
        {
            let ghost prev_s = s@;
            let prev_c = carry1;
            let tj = t[j];
            let bj = b[j];
            let prod: u64 = mul_u32_to_u64(ai, bj);
            let acc1: u64 = (tj as u64) + prod + prev_c;
            let (sj, next_c1) = split_u64_lo_hi(acc1);
            s[j] = sj;
            carry1 = next_c1;
            proof {
                lemma_u256_prefix_frame(prev_s, s@, j as nat);
                lemma_u256_prefix_step(s@, j as nat);
                lemma_u256_prefix_step(t@, j as nat);
                lemma_u256_prefix_step(b@, j as nat);
                let p = spec_pow32(j as nat);
                let p_next = spec_pow32((j + 1) as nat);
                assert(p_next == 0x1_0000_0000 * p);
                let sj_n = sj as nat;
                let cn = carry1 as nat;
                let tj_n = tj as nat;
                let ai_n = ai as nat;
                let bj_n = bj as nat;
                let pc_n = prev_c as nat;
                assert(sj_n * p + cn * p_next == tj_n * p + ai_n * (bj_n * p) + pc_n * p)
                    by (nonlinear_arith)
                    requires
                        sj_n + cn * 0x1_0000_0000 == tj_n + ai_n * bj_n + pc_n,
                        p_next == 0x1_0000_0000 * p,
                ;
                let ai_b_prev = ai_n * spec_u256_prefix(b@, j as nat);
                assert(ai_n * spec_u256_prefix(b@, (j + 1) as nat) == ai_b_prev + ai_n * (bj_n * p))
                    by (nonlinear_arith)
                    requires
                        spec_u256_prefix(b@, (j + 1) as nat) == spec_u256_prefix(b@, j as nat) + bj_n * p,
                        ai_b_prev == ai_n * spec_u256_prefix(b@, j as nat),
                ;
            }
            j += 1;
        }
        let s_hi: u64 = t_hi + carry1;

        let s0: u32 = s[0];
        let m0: u32 = m[0];
        let q_raw: u64 = mul_u32_to_u64(s0, m0_inv);
        let (q, _q_hi_val) = split_u64_lo_hi(q_raw);
        let ghost q_hi: u64 = _q_hi_val;

        let prod0: u64 = mul_u32_to_u64(q, m0);
        let acc0: u64 = (s0 as u64) + prod0;
        let (_rem0_val, c2_init) = split_u64_lo_hi(acc0);
        let ghost rem0: u32 = _rem0_val;
        let mut carry2: u64 = c2_init;

        let mut t_next: U256 = [0u32; 8];
        proof {
            lemma_u256_prefix_step(s@, 0);
            lemma_u256_prefix_step(m@, 0);
            assert(spec_u256_prefix(t_next@, 0) == 0);
            assert(spec_u256_prefix(s@, 0) == 0);
            assert(spec_u256_prefix(m@, 0) == 0);
            assert(spec_pow32(0) == 1);
            assert((s0 as nat) * 1 == (s0 as nat));
            assert((m0 as nat) * 1 == (m0 as nat));
            assert(0x1_0000_0000nat * 0 == 0);
            assert(spec_u256_prefix(s@, 1) == (s0 as nat));
            assert(spec_u256_prefix(m@, 1) == (m0 as nat));
            assert(spec_pow32(1) == 0x1_0000_0000);
            assert((acc0 as nat) == (s0 as nat) + (q as nat) * (m0 as nat));
        }
        let mut k: usize = 1;
        while k < 8
            invariant
                1 <= k <= 8,
                carry2 <= 0xffff_ffffu64,
                (rem0 as nat)
                    + 0x1_0000_0000 * spec_u256_prefix(t_next@, (k - 1) as nat)
                    + (carry2 as nat) * spec_pow32(k as nat)
                    == spec_u256_prefix(s@, k as nat) + (q as nat) * spec_u256_prefix(m@, k as nat),
            decreases 8 - k,
        {
            let ghost prev_tn = t_next@;
            let prev_c2 = carry2;
            let sk = s[k];
            let mk = m[k];
            let prodk: u64 = mul_u32_to_u64(q, mk);
            let acc2: u64 = (sk as u64) + prodk + prev_c2;
            let (tk_m1, next_c2) = split_u64_lo_hi(acc2);
            t_next[k - 1] = tk_m1;
            carry2 = next_c2;
            proof {
                lemma_u256_prefix_frame(prev_tn, t_next@, (k - 1) as nat);
                lemma_u256_prefix_step(t_next@, (k - 1) as nat);
                lemma_u256_prefix_step(s@, k as nat);
                lemma_u256_prefix_step(m@, k as nat);
                let p_km1 = spec_pow32((k - 1) as nat);
                let p_k = spec_pow32(k as nat);
                let p_kp1 = spec_pow32((k + 1) as nat);
                assert(p_k == 0x1_0000_0000 * p_km1);
                assert(p_kp1 == 0x1_0000_0000 * p_k);
                let t_n = tk_m1 as nat;
                let c_n = carry2 as nat;
                let sk_n = sk as nat;
                let q_n = q as nat;
                let mk_n = mk as nat;
                let pc_n = prev_c2 as nat;
                assert(
                    0x1_0000_0000 * (t_n * p_km1) + c_n * p_kp1
                        == sk_n * p_k + q_n * (mk_n * p_k) + pc_n * p_k
                ) by (nonlinear_arith)
                    requires
                        t_n + c_n * 0x1_0000_0000 == sk_n + q_n * mk_n + pc_n,
                        p_k == 0x1_0000_0000 * p_km1,
                        p_kp1 == 0x1_0000_0000 * p_k,
                ;
                let tn_prev_val = spec_u256_prefix(t_next@, (k - 1) as nat);
                assert(
                    0x1_0000_0000 * spec_u256_prefix(t_next@, k as nat)
                        == 0x1_0000_0000 * tn_prev_val + 0x1_0000_0000 * (t_n * p_km1)
                ) by (nonlinear_arith)
                    requires
                        spec_u256_prefix(t_next@, k as nat) == tn_prev_val + t_n * p_km1,
                ;
                let m_prev_val = spec_u256_prefix(m@, k as nat);
                assert(
                    q_n * spec_u256_prefix(m@, (k + 1) as nat)
                        == q_n * m_prev_val + q_n * (mk_n * p_k)
                ) by (nonlinear_arith)
                    requires
                        spec_u256_prefix(m@, (k + 1) as nat) == m_prev_val + mk_n * p_k,
                ;
            }
            k += 1;
        }
        let top: u64 = s_hi + carry2;
        let (t7, t_hi_next) = split_u64_lo_hi(top);
        assert(t_hi_next <= 2u64) by (nonlinear_arith)
            requires
                top <= 0x2_0000_0000u64,
                (t7 as nat) + (t_hi_next as nat) * 0x1_0000_0000 == (top as nat),
        ;
        let ghost prev_tn7 = t_next@;
        t_next[7] = t7;

        let ghost prev_t_val = spec_u256_val(&t);
        let ghost prev_t_hi = t_hi;
        let ghost prev_tv = prev_t_val + (prev_t_hi as nat) * pow_256();
        t = t_next;
        t_hi = t_hi_next;

        proof {
            lemma_u256_prefix_frame(prev_tn7, t@, 7);
            lemma_u256_prefix_step(t@, 7);
            lemma_u256_val_bound(&t);
            lemma_u256_val_bound(m);
            let w: nat = 0x1_0000_0000;
            let p7 = spec_pow32(7);
            let r = pow_256();
            assert(r == w * p7);
            let t_pref7 = spec_u256_prefix(t@, 7);
            let tv_cur = spec_u256_val(&t);
            assert(tv_cur == t_pref7 + (t7 as nat) * p7);
            let s_val = spec_u256_val(&s);
            let c1_n = carry1 as nat;
            let shi_n = s_hi as nat;
            let c2_n = carry2 as nat;
            let top_n = top as nat;
            let t7_n = t7 as nat;
            let thi_n = t_hi as nat;
            let rem0_n = rem0 as nat;
            let mv = spec_u256_val(m);
            let bv = spec_u256_val(b);
            let ai_n = ai as nat;
            let q_n = q as nat;
            let sv = s_val + shi_n * r;
            assert(sv == prev_tv + ai_n * bv) by (nonlinear_arith)
                requires
                    s_val + c1_n * r == prev_t_val + ai_n * bv,
                    shi_n == (prev_t_hi as nat) + c1_n,
                    prev_tv == prev_t_val + (prev_t_hi as nat) * r,
                    sv == s_val + shi_n * r,
            ;
            let new_tv = tv_cur + thi_n * r;
            assert(w * new_tv == w * t_pref7 + c2_n * r + shi_n * r) by (nonlinear_arith)
                requires
                    new_tv == tv_cur + thi_n * r,
                    tv_cur == t_pref7 + t7_n * p7,
                    r == w * p7,
                    t7_n + thi_n * w == top_n,
                    top_n == shi_n + c2_n,
            ;
            assert(rem0_n + w * new_tv == prev_tv + ai_n * bv + q_n * mv) by (nonlinear_arith)
                requires
                    rem0_n + w * t_pref7 + c2_n * r == s_val + q_n * mv,
                    sv == s_val + shi_n * r,
                    sv == prev_tv + ai_n * bv,
                    w * new_tv == w * t_pref7 + c2_n * r + shi_n * r,
            ;

            if spec_mont_params_ok(m, m0_inv) && bv < mv {
                let wi: int = 0x1_0000_0000;
                let s0_i = s0 as int;
                let m0_i = m0 as int;
                let inv_i = m0_inv as int;
                let q_i = q as int;
                let qh_i = q_hi as int;
                let c2_i = c2_init as int;
                let rem0_i = rem0 as int;
                assert((q_raw as nat) == (s0 as nat) * (m0_inv as nat));
                assert((q as nat) + (q_hi as nat) * 0x1_0000_0000 == (q_raw as nat));
                assert((acc0 as nat) == (s0 as nat) + (q as nat) * (m0 as nat));
                assert((rem0 as nat) + (c2_init as nat) * 0x1_0000_0000 == (acc0 as nat));
                let prod_m0 = m0_i * inv_i + 1;
                assert(prod_m0 % wi == 0);
                let u_i = prod_m0 / wi;
                assert(prod_m0 == u_i * wi) by (nonlinear_arith)
                    requires
                        wi > 0,
                        u_i == prod_m0 / wi,
                        prod_m0 % wi == 0,
                ;
                assert(s0_i * inv_i == q_i + qh_i * wi);
                assert(rem0_i + c2_i * wi == s0_i + q_i * m0_i);
                let d_i = s0_i * u_i - qh_i * m0_i - c2_i;
                assert(rem0_i == d_i * wi) by (nonlinear_arith)
                    requires
                        m0_i * inv_i + 1 == u_i * wi,
                        s0_i * inv_i == q_i + qh_i * wi,
                        rem0_i + c2_i * wi == s0_i + q_i * m0_i,
                        d_i == s0_i * u_i - qh_i * m0_i - c2_i,
                ;
                assert(d_i == 0 && rem0_i == 0) by (nonlinear_arith)
                    requires
                        0 <= rem0_i < wi,
                        rem0_i == d_i * wi,
                ;
                assert(rem0_n == 0);
                assert(w * new_tv == prev_tv + ai_n * bv + q_n * mv);

                assert(new_tv < 2 * mv) by (nonlinear_arith)
                    requires
                        w == 0x1_0000_0000,
                        mv > 0,
                        bv < mv,
                        prev_tv < 2 * mv,
                        ai_n < w,
                        q_n < w,
                        w * new_tv == prev_tv + ai_n * bv + q_n * mv,
                ;
                assert(thi_n <= 1) by (nonlinear_arith)
                    requires
                        mv < r,
                        new_tv < 2 * mv,
                        new_tv == tv_cur + thi_n * r,
                ;

                lemma_u256_prefix_step(a@, i as nat);
                let p_i = spec_pow32(i as nat);
                let p_ip1 = spec_pow32((i + 1) as nat);
                assert(p_ip1 == w * p_i);
                let a_pref_i = spec_u256_prefix(a@, i as nat);
                let a_pref_ip1 = spec_u256_prefix(a@, (i + 1) as nat);
                assert(a_pref_ip1 == a_pref_i + ai_n * p_i);
                let k_prev = k_acc;
                let k_next: nat = k_prev + q_n * p_i;
                assert(new_tv * p_ip1 == (w * new_tv) * p_i) by (nonlinear_arith)
                    requires
                        p_ip1 == w * p_i,
                ;
                assert((w * new_tv) * p_i == prev_tv * p_i + (ai_n * p_i) * bv + (q_n * p_i) * mv)
                    by (nonlinear_arith)
                    requires
                        w * new_tv == prev_tv + ai_n * bv + q_n * mv,
                ;
                assert(new_tv * p_ip1 == a_pref_ip1 * bv + k_next * mv) by (nonlinear_arith)
                    requires
                        new_tv * p_ip1 == prev_tv * p_i + (ai_n * p_i) * bv + (q_n * p_i) * mv,
                        prev_tv * p_i == a_pref_i * bv + k_prev * mv,
                        a_pref_ip1 == a_pref_i + ai_n * p_i,
                        k_next == k_prev + q_n * p_i,
                ;
                k_acc = k_next;
            }
        }
        i += 1;
    }

    let (diff, borrow) = u256_sub_raw(&t, m);
    let th_nz: u32 = ct_nonzero_u32(t_hi as u32);
    let nb32: u32 = 1u32 - (borrow as u32);
    let use_diff: u32 = th_nz | nb32;
    assert(
        use_diff <= 1u32
        && ((use_diff == 1u32) <==> (th_nz == 1u32 || nb32 == 1u32))
    ) by (bit_vector)
        requires
            th_nz <= 1u32,
            nb32 <= 1u32,
            use_diff == (th_nz | nb32),
    ;
    let out = u256_cmov(&t, &diff, use_diff);
    proof {
        lemma_u256_val_bound(&t);
        lemma_u256_val_bound(m);
        let mv = spec_u256_val(m);
        let bv = spec_u256_val(b);
        if spec_mont_params_ok(m, m0_inv) && bv < mv {
            let r = pow_256();
            let av = spec_u256_val(a);
            let tv_only = spec_u256_val(&t);
            let dv = spec_u256_val(&diff);
            let tv8 = tv_only + (t_hi as nat) * r;
            assert(spec_pow32(8) == r);
            assert(tv8 * r == av * bv + k_acc * mv);
            let mv_i = mv as int;
            let r_i = r as int;
            let tv8_i = tv8 as int;
            let c_sub: int = if tv8 < mv {
                assert(t_hi == 0);
                assert(th_nz == 0);
                assert(tv_only == tv8);
                assert(borrow == 1);
                assert(nb32 == 0);
                assert(use_diff == 0);
                assert(spec_u256_val(&out) == tv8);
                0
            } else {
                if t_hi == 0 {
                    assert(tv_only == tv8);
                    assert(borrow == 0);
                    assert(nb32 == 1);
                    assert(use_diff == 1);
                    assert((dv as int) == tv8_i - mv_i);
                } else {
                    assert(t_hi == 1);
                    assert((t_hi as nat) * r == r) by (nonlinear_arith)
                        requires
                            t_hi == 1,
                    ;
                    assert(th_nz == 1);
                    assert(use_diff == 1);
                    assert((tv_only as int) == tv8_i - r_i);
                    assert(tv_only < mv);
                    assert(borrow == 1);
                    assert((dv as int) == tv8_i - mv_i);
                }
                assert(spec_u256_val(&out) == (tv8 - mv) as nat);
                assert(spec_u256_val(&out) < mv);
                1
            };
            let out_i = spec_u256_val(&out) as int;
            let av_i = av as int;
            let bv_i = bv as int;
            let k_i = k_acc as int;
            assert(tv8_i == out_i + c_sub * mv_i);
            let kw = k_i - c_sub * r_i;
            assert(out_i * r_i - av_i * bv_i == kw * mv_i) by (nonlinear_arith)
                requires
                    tv8_i * r_i == av_i * bv_i + k_i * mv_i,
                    tv8_i == out_i + c_sub * mv_i,
                    kw == k_i - c_sub * r_i,
            ;
            lemma_mod_congruent_eq(av_i * bv_i, out_i * r_i, kw, mv_i);
        }
    }
    out
}


} // verus!
