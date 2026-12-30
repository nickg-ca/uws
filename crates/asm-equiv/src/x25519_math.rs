//! Pure mathematical lemmas for X25519 5×51-bit ↔ 4×64-bit packing and reduction
//! modulo `p = 2^255 - 19`, shared between `x25519_sq` and `x25519_mul`.

use vstd::prelude::*;

verus! {

use uws_tls::x25519::{FE_LIMB_MAX, FE_RED_MAX, Fe51, fe_bounded, prime_25519, spec_fe_val};

pub open spec fn p64() -> nat {
    0x1_0000_0000_0000_0000nat
}

pub open spec fn p128() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn p192() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn p256() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn p320() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn p384() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn p448() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn val4(a0: u64, a1: u64, a2: u64, a3: u64) -> nat {
    (a0 as nat)
        + (a1 as nat) * p64()
        + (a2 as nat) * p128()
        + (a3 as nat) * p192()
}

pub open spec fn val8(
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    t4: u64,
    t5: u64,
    t6: u64,
    t7: u64,
) -> nat {
    (t0 as nat)
        + (t1 as nat) * p64()
        + (t2 as nat) * p128()
        + (t3 as nat) * p192()
        + (t4 as nat) * p256()
        + (t5 as nat) * p320()
        + (t6 as nat) * p384()
        + (t7 as nat) * p448()
}

pub proof fn lemma_pow_rels()
    ensures
        p256() == p64() * p192(),
        p320() == p64() * p256(),
        p384() == p128() * p256(),
        p448() == p192() * p256(),
        p128() == p64() * p64(),
        p192() == p64() * p128(),
        prime_25519() > 0,
        p256() as int == 2 * prime_25519() + 38,
        val4(0xffff_ffff_ffff_ffffu64, 0xffff_ffff_ffff_ffffu64, 0xffff_ffff_ffff_ffffu64, 0xffff_ffff_ffff_ffffu64) + 1 == p256(),
{
    assert(p256() == p64() * p192()) by (compute_only);
    assert(p320() == p64() * p256()) by (compute_only);
    assert(p384() == p128() * p256()) by (compute_only);
    assert(p448() == p192() * p256()) by (compute_only);
    assert(p128() == p64() * p64()) by (compute_only);
    assert(p192() == p64() * p128()) by (compute_only);
    assert(p256() as int == 2 * prime_25519() + 38) by (compute_only);
    assert(prime_25519() > 0) by (compute_only);
}

pub proof fn lemma_mod_congruent_256(u: int, v: int, k: int)
    requires
        u == v + k * (p256() as int) - k * 38,
    ensures
        u % prime_25519() == v % prime_25519(),
{
    lemma_pow_rels();
    let p = prime_25519();
    assert(u == v + (2 * k) * p) by (nonlinear_arith)
        requires
            u == v + k * (p256() as int) - k * 38,
            p256() as int == 2 * p + 38;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(2 * k, v, p);
}

pub proof fn lemma_split_u64(x: u64, sh: u64)
    requires
        1u64 <= sh && sh < 64u64,
    ensures
        ((x << sh) as nat) + ((x >> ((64u64 - sh) as u64)) as nat) * p64()
            == (x as nat) * ((1u128 << (sh as u128)) as nat),
{
    let inv = (64u64 - sh) as u64;
    let hi = x >> inv;
    let lo = x << sh;
    let p_sh = 1u128 << (sh as u128);
    assert(add(lo as u128, (hi as u128) << 64u128) == ((x as u128) << (sh as u128)))
        by (bit_vector)
        requires
            1u64 <= sh && sh < 64u64,
            inv == (64u64 - sh) as u64,
            hi == (x >> inv),
            lo == (x << sh);
    assert(((hi as u128) << 64u128) == mul(hi as u128, 0x1_0000_0000_0000_0000u128))
        by (bit_vector)
        requires hi <= 0xffff_ffff_ffff_ffffu64;
    assert(((x as u128) << (sh as u128)) == mul(x as u128, 1u128 << (sh as u128)))
        by (bit_vector)
        requires 1u64 <= sh && sh < 64u64;
    assert(((hi as u128) << 64u128) as nat == (hi as nat) * p64()) by (nonlinear_arith)
        requires ((hi as u128) << 64u128) == mul(hi as u128, 0x1_0000_0000_0000_0000u128);
    assert(p_sh <= 0x8000_0000_0000_0000u128) by (bit_vector)
        requires 1u64 <= sh && sh < 64u64, p_sh == (1u128 << (sh as u128));
    assert(((x as u128) << (sh as u128)) as nat == (x as nat) * (p_sh as nat)) by (nonlinear_arith)
        requires
            p_sh <= 0x8000_0000_0000_0000u128,
            x <= 0xffff_ffff_ffff_ffffu64,
            ((x as u128) << (sh as u128)) == mul(x as u128, p_sh);
}

pub proof fn lemma_split_u64_exact(x: u64, sh: u64)
    requires
        1u64 <= sh && sh < 64u64,
    ensures
        ((x << sh) as u128) + (((x >> ((64u64 - sh) as u64)) as u128) << 64u128)
            == ((x as u128) << (sh as u128)),
{
    let inv = (64u64 - sh) as u64;
    assert(((x << sh) as u128) + (((x >> inv) as u128) << 64u128) == ((x as u128) << (sh as u128)))
        by (bit_vector)
        requires 1u64 <= sh && sh < 64u64, inv == (64u64 - sh) as u64;
}

/// Prove that shifting/adding `c` computes `38 * c` with zero overflow when `c <= 100`.
pub proof fn lemma_mul38_shifts(c: u64)
    requires
        c <= 100u64,
    ensures
        ({
            let c1 = c << 1u64;
            let c2 = c1 << 1u64;
            let rax = c1.wrapping_add(c2);
            let c3 = c2 << 3u64;
            c3.wrapping_add(rax) == c * 38u64
        }),
{
    assert((((c << 1u64) << 1u64) << 3u64).wrapping_add((c << 1u64).wrapping_add((c << 1u64) << 1u64))
        == mul(c, 38u64)) by (bit_vector)
        requires c <= 100u64;
}

/// Prove that shifting/adding `b in {0, 1}` computes `19 * b`.
pub proof fn lemma_mul19_shifts(b: u64)
    requires
        b <= 1u64,
    ensures
        ({
            let a1 = b << 1u64;
            let a2 = a1 << 3u64;
            let a3 = a2.wrapping_add(a1);
            a3.wrapping_add(b) == b * 19u64
        }),
{
    assert((((b << 1u64) << 3u64).wrapping_add(b << 1u64)).wrapping_add(b) == mul(b, 19u64))
        by (bit_vector)
        requires b <= 1u64;
}

/// Pure arithmetic proof for `pack_5x51_to_4x64`: given `fe_bounded(a, FE_LIMB_MAX)`,
/// the packed 4-limb `(r8, r9, r10, r11)` after the double `38`-fold equals `spec_fe_val(a) mod p`.
pub proof fn lemma_pack_5x51_math(
    a: Fe51,
    p0: u64,
    p1: u64,
    p2: u64,
    p3: u64,
    p4: u64,
    q0: u64,
    q1: u64,
    q2: u64,
    q3: u64,
    cf1: bool,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    cf2: bool,
)
    requires
        fe_bounded(&a, FE_LIMB_MAX),
        val4(p0, p1, p2, p3) + (p4 as nat) * p256() == spec_fe_val(&a) as nat,
        val4(q0, q1, q2, q3) + (if cf1 { p256() } else { 0nat })
            == val4(p0, p1, p2, p3) + (p4 as nat) * 38nat,
        val4(r0, r1, r2, r3) + (if cf2 { p256() } else { 0nat })
            == val4(q0, q1, q2, q3) + (if cf1 { 38nat } else { 0nat }),
    ensures
        p4 <= 100u64,
        !cf2,
        (val4(r0, r1, r2, r3) as int) % prime_25519() == spec_fe_val(&a) % prime_25519(),
{
    lemma_pow_rels();
    assert(spec_fe_val(&a) < 3 * (p256() as int)) by {
        assert(FE_LIMB_MAX == 0x0020_0000_0000_0000u64);
        assert(a@[0] <= 0x0020_0000_0000_0000u64
            && a@[1] <= 0x0020_0000_0000_0000u64
            && a@[2] <= 0x0020_0000_0000_0000u64
            && a@[3] <= 0x0020_0000_0000_0000u64
            && a@[4] <= 0x0020_0000_0000_0000u64);
    };
    assert(p4 <= 2u64);
    if cf1 {
        assert(val4(q0, q1, q2, q3) < 76nat);
        assert(val4(q0, q1, q2, q3) + 38nat < p256());
        assert(!cf2);
    } else {
        assert(!cf2);
    }
    lemma_mod_congruent_256(
        val4(r0, r1, r2, r3) as int,
        (val4(p0, p1, p2, p3) + (p4 as nat) * p256()) as int,
        -((p4 as int) + (if cf1 { 1int } else { 0int })),
    );
}

/// Pure arithmetic proof for `reduce38`: folding `(t0..t7)` into `(r0..r3)` mod `2^255 - 19`.
pub proof fn lemma_reduce38_math(
    lo: nat,
    hi: nat,
    q0: u64,
    q1: u64,
    q2: u64,
    q3: u64,
    c: u64,
    u0: u64,
    u1: u64,
    u2: u64,
    u3: u64,
    cf1: bool,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    cf2: bool,
)
    requires
        lo < p256(),
        hi < p256(),
        val4(q0, q1, q2, q3) + (c as nat) * p256() == lo + hi * 38nat,
        val4(u0, u1, u2, u3) + (if cf1 { p256() } else { 0nat })
            == val4(q0, q1, q2, q3) + (c as nat) * 38nat,
        val4(r0, r1, r2, r3) + (if cf2 { p256() } else { 0nat })
            == val4(u0, u1, u2, u3) + (if cf1 { 38nat } else { 0nat }),
    ensures
        c <= 38u64,
        !cf2,
        (val4(r0, r1, r2, r3) as int) % prime_25519() == ((lo + hi * p256()) as int) % prime_25519(),
{
    lemma_pow_rels();
    assert(lo + hi * 38nat < 39nat * p256());
    assert(c <= 38u64);
    if cf1 {
        assert(val4(u0, u1, u2, u3) < 38nat * 38nat);
        assert(val4(u0, u1, u2, u3) + 38nat < p256());
        assert(!cf2);
    } else {
        assert(!cf2);
    }
    lemma_mod_congruent_256(
        val4(r0, r1, r2, r3) as int,
        (lo + hi * p256()) as int,
        -((hi as int) + (c as int) + (if cf1 { 1int } else { 0int })),
    );
}

/// Pure arithmetic proof for unpacking `(x0, x1, x2, x3)` into 5×51-bit `Fe51` with bit 255 folded by `* 19`.
pub proof fn lemma_unpack_4x64_to_5x51_math(x0: u64, x1: u64, x2: u64, x3: u64)
    ensures
        ({
            let m51 = 0x0007_ffff_ffff_ffffu64;
            let b255 = x3 >> 63u64;
            let out: Fe51 = [
                (x0 & m51).wrapping_add(mul(b255, 19u64)),
                ((x0 >> 51u64) | (x1 << 13u64)) & m51,
                ((x1 >> 38u64) | (x2 << 26u64)) & m51,
                ((x2 >> 25u64) | (x3 << 39u64)) & m51,
                (x3 >> 12u64) & m51,
            ];
            fe_bounded(&out, FE_RED_MAX)
                && spec_fe_val(&out) % prime_25519() == (val4(x0, x1, x2, x3) as int) % prime_25519()
        }),
{
    lemma_pow_rels();
    let m51 = 0x0007_ffff_ffff_ffffu64;
    let b255 = x3 >> 63u64;
    let l0 = x0 & m51;
    let l1 = ((x0 >> 51u64) | (x1 << 13u64)) & m51;
    let l2 = ((x1 >> 38u64) | (x2 << 26u64)) & m51;
    let l3 = ((x2 >> 25u64) | (x3 << 39u64)) & m51;
    let l4 = (x3 >> 12u64) & m51;
    let o0 = l0.wrapping_add(mul(b255, 19u64));
    assert(b255 <= 1u64
        && l0 <= m51
        && l1 <= m51
        && l2 <= m51
        && l3 <= m51
        && l4 <= m51
        && o0 == l0 + b255 * 19u64
        && o0 <= FE_RED_MAX
        && l1 <= FE_RED_MAX
        && l2 <= FE_RED_MAX
        && l3 <= FE_RED_MAX
        && l4 <= FE_RED_MAX) by (bit_vector)
        requires
            m51 == 0x0007_ffff_ffff_ffffu64,
            b255 == (x3 >> 63u64),
            l0 == (x0 & m51),
            l1 == (((x0 >> 51u64) | (x1 << 13u64)) & m51),
            l2 == (((x1 >> 38u64) | (x2 << 26u64)) & m51),
            l3 == (((x2 >> 25u64) | (x3 << 39u64)) & m51),
            l4 == ((x3 >> 12u64) & m51),
            o0 == l0.wrapping_add(mul(b255, 19u64)),
            FE_RED_MAX == 0x0008_0000_0000_2000u64;
    // Bit-exact reconstruction of each limb:
    assert(x0 == (x0 & m51) + ((x0 >> 51u64) << 51u64)) by (bit_vector)
        requires m51 == 0x0007_ffff_ffff_ffffu64;
    assert(x1 == (x1 & 0x0000_003f_ffff_ffffu64) + ((x1 >> 38u64) << 38u64)) by (bit_vector);
    assert(x2 == (x2 & 0x0000_0000_01ff_ffffu64) + ((x2 >> 25u64) << 25u64)) by (bit_vector);
    assert(x3 == (x3 & 0x0000_0000_0000_0fffu64) + (((x3 >> 12u64) & m51) << 12u64) + ((x3 >> 63u64) << 63u64)) by (bit_vector)
        requires m51 == 0x0007_ffff_ffff_ffffu64;
    assert(l1 == (x0 >> 51u64) + ((x1 & 0x0000_003f_ffff_ffffu64) << 13u64)) by (bit_vector)
        requires m51 == 0x0007_ffff_ffff_ffffu64, l1 == (((x0 >> 51u64) | (x1 << 13u64)) & m51);
    assert(l2 == (x1 >> 38u64) + ((x2 & 0x0000_0000_01ff_ffffu64) << 26u64)) by (bit_vector)
        requires m51 == 0x0007_ffff_ffff_ffffu64, l2 == (((x1 >> 38u64) | (x2 << 26u64)) & m51);
    assert(l3 == (x2 >> 25u64) + ((x3 & 0x0000_0000_0000_0fffu64) << 39u64)) by (bit_vector)
        requires m51 == 0x0007_ffff_ffff_ffffu64, l3 == (((x2 >> 25u64) | (x3 << 39u64)) & m51);
    let out: Fe51 = [o0, l1, l2, l3, l4];
    let p = prime_25519();
    let t0 = x0 >> 51u64;
    let t1l = x1 & 0x0000_003f_ffff_ffffu64;
    let t1h = x1 >> 38u64;
    let t2l = x2 & 0x0000_0000_01ff_ffffu64;
    let t2h = x2 >> 25u64;
    let t3l = x3 & 0x0000_0000_0000_0fffu64;
    assert((t0 << 51u64) as int == (t0 as int) * 0x0008_0000_0000_0000int
        && (t1h << 38u64) as int == (t1h as int) * 0x0040_0000_0000int
        && (t2h << 25u64) as int == (t2h as int) * 0x0200_0000int
        && (l4 << 12u64) as int == (l4 as int) * 0x1000int
        && (b255 << 63u64) as int == (b255 as int) * 0x8000_0000_0000_0000int
        && (t1l << 13u64) as int == (t1l as int) * 0x2000int
        && (t2l << 26u64) as int == (t2l as int) * 0x0400_0000int
        && (t3l << 39u64) as int == (t3l as int) * 0x80_0000_0000int) by (bit_vector)
        requires
            t0 == (x0 >> 51u64),
            t1l == (x1 & 0x0000_003f_ffff_ffffu64),
            t1h == (x1 >> 38u64),
            t2l == (x2 & 0x0000_0000_01ff_ffffu64),
            t2h == (x2 >> 25u64),
            t3l == (x3 & 0x0000_0000_0000_0fffu64),
            l4 == ((x3 >> 12u64) & m51),
            b255 == (x3 >> 63u64);
    assert(
        (o0 as int)
            + (l1 as int) * 0x0008_0000_0000_0000int
            + (l2 as int) * 0x0040_0000_0000_0000_0000_0000_0000int
            + (l3 as int) * 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000int
            + (l4 as int) * 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
        == (x0 as int)
            + (x1 as int) * 0x1_0000_0000_0000_0000int
            + (x2 as int) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000int
            + (x3 as int) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
            - (b255 as int) * 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffedint
    ) by (nonlinear_arith)
        requires
            o0 == l0 + b255 * 19u64,
            x0 == l0 + (t0 as int) * 0x0008_0000_0000_0000int,
            x1 == t1l + (t1h as int) * 0x0040_0000_0000int,
            x2 == t2l + (t2h as int) * 0x0200_0000int,
            x3 == t3l + (l4 as int) * 0x1000int + (b255 as int) * 0x8000_0000_0000_0000int,
            l1 == t0 + (t1l as int) * 0x2000int,
            l2 == t1h + (t2l as int) * 0x0400_0000int,
            l3 == t2h + (t3l as int) * 0x80_0000_0000int;
    assert(spec_fe_val(&out) == (val4(x0, x1, x2, x3) as int) - (b255 as int) * p);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-(b255 as int), val4(x0, x1, x2, x3) as int, p);
}

/// Linear carry-propagation lemma for adding a 1-word `k` to a 4-word integer `(a0..a3)`.
pub proof fn lemma_add4_carry_chain(
    a0: u64, a1: u64, a2: u64, a3: u64, k: nat,
    r0: u64, c0: nat,
    r1: u64, c1: nat,
    r2: u64, c2: nat,
    r3: u64, c3: nat,
)
    requires
        (r0 as nat) + c0 * p64() == (a0 as nat) + k,
        (r1 as nat) + c1 * p64() == (a1 as nat) + c0,
        (r2 as nat) + c2 * p64() == (a2 as nat) + c1,
        (r3 as nat) + c3 * p64() == (a3 as nat) + c2,
    ensures
        val4(r0, r1, r2, r3) + c3 * p256() == val4(a0, a1, a2, a3) + k,
{
    lemma_pow_rels();
    assert(val4(r0, r1, r2, r3) + c3 * p256() == val4(a0, a1, a2, a3) + k)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(),
            p192() == p64() * p128(),
            p256() == p64() * p192(),
            (r0 as nat) + c0 * p64() == (a0 as nat) + k,
            (r1 as nat) + c1 * p64() == (a1 as nat) + c0,
            (r2 as nat) + c2 * p64() == (a2 as nat) + c1,
            (r3 as nat) + c3 * p64() == (a3 as nat) + c2;
}

/// Linear dual-carry (`adcx`/`adox`) lemma for `lo + 38 * hi` on 4-word integers.
pub proof fn lemma_mul38_carry_chain(
    l0: u64, l1: u64, l2: u64, l3: u64,
    h0: u64, h1: u64, h2: u64, h3: u64,
    m0l: u64, m0h: u64, m1l: u64, m1h: u64, m2l: u64, m2h: u64, m3l: u64, m3h: u64,
    t1: u64, t2: u64, t3: u64, tc: u64,
    q0: u64, q1: u64, q2: u64, q3: u64, c: u64,
    cf0: nat, of0: nat, cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, of3: nat, cf4: nat,
)
    requires
        (m0l as nat) + (m0h as nat) * p64() == 38nat * (h0 as nat),
        (m1l as nat) + (m1h as nat) * p64() == 38nat * (h1 as nat),
        (m2l as nat) + (m2h as nat) * p64() == 38nat * (h2 as nat),
        (m3l as nat) + (m3h as nat) * p64() == 38nat * (h3 as nat),
        (q0 as nat) + cf0 * p64() == (l0 as nat) + (m0l as nat),
        (t1 as nat) + of0 * p64() == (l1 as nat) + (m0h as nat),
        (q1 as nat) + cf1 * p64() == (t1 as nat) + (m1l as nat) + cf0,
        (t2 as nat) + of1 * p64() == (l2 as nat) + (m1h as nat) + of0,
        (q2 as nat) + cf2 * p64() == (t2 as nat) + (m2l as nat) + cf1,
        (t3 as nat) + of2 * p64() == (l3 as nat) + (m2h as nat) + of1,
        (q3 as nat) + cf3 * p64() == (t3 as nat) + (m3l as nat) + cf2,
        (tc as nat) + of3 * p64() == (m3h as nat) + of2,
        (c as nat) + cf4 * p64() == (tc as nat) + cf3,
    ensures
        val4(q0, q1, q2, q3) + (c as nat) * p256() + cf4 * p256() * p64()
            == val4(l0, l1, l2, l3) + val4(h0, h1, h2, h3) * 38nat,
{
    lemma_pow_rels();
    assert(val4(q0, q1, q2, q3) + (c as nat) * p256() + cf4 * p256() * p64()
        == val4(l0, l1, l2, l3) + val4(h0, h1, h2, h3) * 38nat)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(),
            p192() == p64() * p128(),
            p256() == p64() * p192(),
            (m0l as nat) + (m0h as nat) * p64() == 38nat * (h0 as nat),
            (m1l as nat) + (m1h as nat) * p64() == 38nat * (h1 as nat),
            (m2l as nat) + (m2h as nat) * p64() == 38nat * (h2 as nat),
            (m3l as nat) + (m3h as nat) * p64() == 38nat * (h3 as nat),
            (q0 as nat) + cf0 * p64() == (l0 as nat) + (m0l as nat),
            (t1 as nat) + of0 * p64() == (l1 as nat) + (m0h as nat),
            (q1 as nat) + cf1 * p64() == (t1 as nat) + (m1l as nat) + cf0,
            (t2 as nat) + of1 * p64() == (l2 as nat) + (m1h as nat) + of0,
            (q2 as nat) + cf2 * p64() == (t2 as nat) + (m2l as nat) + cf1,
            (t3 as nat) + of2 * p64() == (l3 as nat) + (m2h as nat) + of1,
            (q3 as nat) + cf3 * p64() == (t3 as nat) + (m3l as nat) + cf2,
            (tc as nat) + of3 * p64() == (m3h as nat) + of2,
            (c as nat) + cf4 * p64() == (tc as nat) + cf3;
}

/// Linear carry-propagation lemma for doubling `(u1..u7)` via `add`/`adc` self-add.
pub proof fn lemma_add7_double_chain(
    u1: u64, u2: u64, u3: u64, u4: u64, u5: u64, u6: u64, u7: u64,
    r1: u64, r2: u64, r3: u64, r4: u64, r5: u64, r6: u64, r7: u64,
    c1: nat, c2: nat, c3: nat, c4: nat, c5: nat, c6: nat, c7: nat,
)
    requires
        (r1 as nat) + c1 * p64() == (u1 as nat) + (u1 as nat),
        (r2 as nat) + c2 * p64() == (u2 as nat) + (u2 as nat) + c1,
        (r3 as nat) + c3 * p64() == (u3 as nat) + (u3 as nat) + c2,
        (r4 as nat) + c4 * p64() == (u4 as nat) + (u4 as nat) + c3,
        (r5 as nat) + c5 * p64() == (u5 as nat) + (u5 as nat) + c4,
        (r6 as nat) + c6 * p64() == (u6 as nat) + (u6 as nat) + c5,
        (r7 as nat) + c7 * p64() == (u7 as nat) + (u7 as nat) + c6,
    ensures
        val8(0u64, r1, r2, r3, r4, r5, r6, r7) + c7 * p448() * p64()
            == 2nat * val8(0u64, u1, u2, u3, u4, u5, u6, u7),
{
    lemma_pow_rels();
    assert(val8(0u64, r1, r2, r3, r4, r5, r6, r7) + c7 * p448() * p64()
        == 2nat * val8(0u64, u1, u2, u3, u4, u5, u6, u7))
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(),
            p192() == p64() * p128(),
            p256() == p64() * p192(),
            p320() == p64() * p256(),
            p384() == p64() * p320(),
            p448() == p64() * p384(),
            (r1 as nat) + c1 * p64() == (u1 as nat) + (u1 as nat),
            (r2 as nat) + c2 * p64() == (u2 as nat) + (u2 as nat) + c1,
            (r3 as nat) + c3 * p64() == (u3 as nat) + (u3 as nat) + c2,
            (r4 as nat) + c4 * p64() == (u4 as nat) + (u4 as nat) + c3,
            (r5 as nat) + c5 * p64() == (u5 as nat) + (u5 as nat) + c4,
            (r6 as nat) + c6 * p64() == (u6 as nat) + (u6 as nat) + c5,
            (r7 as nat) + c7 * p64() == (u7 as nat) + (u7 as nat) + c6;
}

/// Linear algebraic helper for adding `a1*a2*2^192` to `a0*(a1*2^64+a2*2^128+a3*2^192)`.
pub proof fn lemma_sq_phase2a_tail(
    r9: u64, r10: u64, r11_in: u64, r12_in: u64,
    lo: u64, hi: u64,
    r11_out: u64, r12_out: u64,
    cf: nat, of_: nat,
    a0: nat, a1: nat, a2: nat, a3: nat,
)
    requires
        (r9 as nat) * p64() + (r10 as nat) * p128() + (r11_in as nat) * p192() + (r12_in as nat) * p256()
            == a0 * a1 * p64() + a0 * a2 * p128() + a0 * a3 * p192(),
        (lo as nat) + (hi as nat) * p64() == a1 * a2,
        (r11_out as nat) + cf * p64() == (r11_in as nat) + (lo as nat),
        (r12_out as nat) + of_ * p64() == (r12_in as nat) + (hi as nat),
    ensures
        (r9 as nat) * p64()
            + (r10 as nat) * p128()
            + (r11_out as nat) * p192()
            + (r12_out as nat) * p256()
            + cf * p256()
            + of_ * p320()
        == a0 * a1 * p64() + a0 * a2 * p128() + a0 * a3 * p192() + a1 * a2 * p192(),
{
    lemma_pow_rels();
    assert((r9 as nat) * p64()
        + (r10 as nat) * p128()
        + (r11_out as nat) * p192()
        + (r12_out as nat) * p256()
        + cf * p256()
        + of_ * p320()
        == a0 * a1 * p64() + a0 * a2 * p128() + a0 * a3 * p192() + a1 * a2 * p192())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(),
            p192() == p64() * p128(),
            p256() == p64() * p192(),
            p320() == p64() * p256(),
            (r9 as nat) * p64() + (r10 as nat) * p128() + (r11_in as nat) * p192() + (r12_in as nat) * p256()
                == a0 * a1 * p64() + a0 * a2 * p128() + a0 * a3 * p192(),
            (lo as nat) + (hi as nat) * p64() == a1 * a2,
            (r11_out as nat) + cf * p64() == (r11_in as nat) + (lo as nat),
            (r12_out as nat) + of_ * p64() == (r12_in as nat) + (hi as nat);
}

/// Pure algebraic helper for `phase2a`: `a0 * (a1 * 2^64 + a2 * 2^128 + a3 * 2^192)`.
pub proof fn lemma_sq_phase2a_head(
    a0: u64, a1: u64, a2: u64, a3: u64,
    p0l: u64, p0h: u64, p1l: u64, p1h: u64, p2l: u64, p2h: u64,
    r9: u64, r10: u64, r11: u64, r12: u64,
    t11: u64,
    c1: nat, c2: nat, c3: nat, c4: nat,
)
    requires
        (p0l as nat) + (p0h as nat) * p64() == (a0 as nat) * (a1 as nat),
        (p1l as nat) + (p1h as nat) * p64() == (a0 as nat) * (a2 as nat),
        (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (a3 as nat),
        r9 == p0l,
        (r10 as nat) + c1 * p64() == (p0h as nat) + (p1l as nat),
        (t11 as nat) + c2 * p64() == (p1h as nat) + c1,
        (r11 as nat) + c3 * p64() == (t11 as nat) + (p2l as nat),
        (r12 as nat) + c4 * p64() == (p2h as nat) + c3,
        c3 <= 1nat,
    ensures
        c4 == 0nat,
        (r9 as nat) * p64() + (r10 as nat) * p128() + (r11 as nat) * p192() + (r12 as nat) * p256()
            == (a0 as nat) * (a1 as nat) * p64()
                + (a0 as nat) * (a2 as nat) * p128()
                + (a0 as nat) * (a3 as nat) * p192(),
{
    lemma_pow_rels();
    assert(c2 == 0nat) by {
        assert((p1h as nat) < 0xffff_ffff_ffff_ffffnat) by (nonlinear_arith)
            requires (p1l as nat) + (p1h as nat) * p64() == (a0 as nat) * (a2 as nat),
                a0 <= 0xffff_ffff_ffff_ffffu64, a2 <= 0xffff_ffff_ffff_ffffu64;
    };
    let lhs: nat = (r9 as nat) * p64() + (r10 as nat) * p128() + (r11 as nat) * p192() + (r12 as nat) * p256() + c4 * (p256() * p64());
    assert(lhs == (a0 as nat) * (a1 as nat) * p64()
        + (a0 as nat) * (a2 as nat) * p128()
        + (a0 as nat) * (a3 as nat) * p192())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            c2 == 0nat,
            lhs == (r9 as nat) * p64() + (r10 as nat) * p128() + (r11 as nat) * p192() + (r12 as nat) * p256() + c4 * (p256() * p64()),
            (p0l as nat) + (p0h as nat) * p64() == (a0 as nat) * (a1 as nat),
            (p1l as nat) + (p1h as nat) * p64() == (a0 as nat) * (a2 as nat),
            (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (a3 as nat),
            r9 == p0l,
            (r10 as nat) + c1 * p64() == (p0h as nat) + (p1l as nat),
            (t11 as nat) == (p1h as nat) + c1,
            (r11 as nat) + c3 * p64() == (t11 as nat) + (p2l as nat),
            (r12 as nat) + c4 * p64() == (p2h as nat) + c3;
    assert(c4 == 0nat) by (nonlinear_arith)
        requires
            (p2h as nat) < 0xffff_ffff_ffff_ffffnat || (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (a3 as nat),
            a0 <= 0xffff_ffff_ffff_ffffu64, a3 <= 0xffff_ffff_ffff_ffffu64,
            (r12 as nat) + c4 * p64() == (p2h as nat) + c3,
            c3 <= 1nat;
}

/// Pure algebraic helper for `phase2b1` part 1: add `a1 * a3 * 2^256`.
pub proof fn lemma_sq_phase2b1_step1(
    a0: u64, a1: u64, a2: u64, a3: u64,
    r9: u64, r10: u64, r11: u64, r12_in: u64,
    lo: u64, hi: u64,
    r12_out: u64, t13: u64, r13_out: u64, t14: u64, r14_out: u64,
    cf0: nat, of0: nat, cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat,
)
    requires
        (r9 as nat) * p64() + (r10 as nat) * p128() + (r11 as nat) * p192() + (r12_in as nat) * p256()
            + cf0 * p256() + of0 * p320()
            == (a0 as nat) * (a1 as nat) * p64() + (a0 as nat) * (a2 as nat) * p128()
                + ((a0 as nat) * (a3 as nat) + (a1 as nat) * (a2 as nat)) * p192(),
        (lo as nat) + (hi as nat) * p64() == (a1 as nat) * (a3 as nat),
        (r12_out as nat) + cf1 * p64() == (r12_in as nat) + (lo as nat) + cf0,
        (t13 as nat) + of1 * p64() == (hi as nat) + of0,
        (r13_out as nat) + cf2 * p64() == (t13 as nat) + cf1,
        (t14 as nat) + of2 * p64() == of1,
        (r14_out as nat) + cf3 * p64() == (t14 as nat) + cf2,
        cf0 <= 1nat,
        of0 <= 1nat,
        cf1 <= 1nat,
        of1 <= 1nat,
        cf2 <= 1nat,
    ensures
        cf3 == 0nat,
        of2 == 0nat,
        (r9 as nat) * p64() + (r10 as nat) * p128() + (r11 as nat) * p192()
            + (r12_out as nat) * p256() + (r13_out as nat) * p320() + (r14_out as nat) * p384()
            == (a0 as nat) * (a1 as nat) * p64() + (a0 as nat) * (a2 as nat) * p128()
                + ((a0 as nat) * (a3 as nat) + (a1 as nat) * (a2 as nat)) * p192()
                + (a1 as nat) * (a3 as nat) * p256(),
{
    lemma_pow_rels();
    assert(of0 <= 1nat && of1 <= 1nat && cf1 <= 1nat && cf2 <= 1nat && t14 <= 1nat);
    assert(of2 == 0nat);
    assert((hi as nat) < p64() - 1) by (nonlinear_arith)
        requires (lo as nat) + (hi as nat) * p64() == (a1 as nat) * (a3 as nat),
            a1 <= 0xffff_ffff_ffff_ffffu64, a3 <= 0xffff_ffff_ffff_ffffu64;
    assert(cf3 == 0nat) by {
        if of1 == 1nat {
            assert(t13 == 0u64);
            assert(cf2 == 0nat);
            assert(t14 == 1u64);
            assert(cf3 == 0nat);
        } else {
            assert(t14 == 0u64);
            assert(cf3 == 0nat);
        }
    };
    assert((r12_out as nat) * p256() + (r13_out as nat) * p320() + (r14_out as nat) * p384()
        == (r12_in as nat) * p256() + cf0 * p256() + of0 * p320() + (a1 as nat) * (a3 as nat) * p256())
        by (nonlinear_arith)
        requires
            p320() == p64() * p256(), p384() == p64() * p320(),
            cf3 == 0nat, of2 == 0nat,
            (lo as nat) + (hi as nat) * p64() == (a1 as nat) * (a3 as nat),
            (r12_out as nat) + cf1 * p64() == (r12_in as nat) + (lo as nat) + cf0,
            (t13 as nat) + of1 * p64() == (hi as nat) + of0,
            (r13_out as nat) + cf2 * p64() == (t13 as nat) + cf1,
            (t14 as nat) == of1,
            (r14_out as nat) == (t14 as nat) + cf2;
}

/// Pure algebraic helper for `phase2b1` part 2: add `a2 * a3 * 2^320` and prove `cf_out == 0`.
pub proof fn lemma_sq_phase2b1_step2(
    a0: u64, a1: u64, a2: u64, a3: u64,
    r9: u64, r10: u64, r11: u64, r12: u64, r13_in: u64, r14_in: u64,
    lo: u64, hi: u64,
    r13_out: u64, r14_out: u64, r15_out: u64,
    c1: nat, c2: nat, c3: nat,
)
    requires
        (r9 as nat) * p64() + (r10 as nat) * p128() + (r11 as nat) * p192()
            + (r12 as nat) * p256() + (r13_in as nat) * p320() + (r14_in as nat) * p384()
            == (a0 as nat) * (a1 as nat) * p64() + (a0 as nat) * (a2 as nat) * p128()
                + ((a0 as nat) * (a3 as nat) + (a1 as nat) * (a2 as nat)) * p192()
                + (a1 as nat) * (a3 as nat) * p256(),
        (lo as nat) + (hi as nat) * p64() == (a2 as nat) * (a3 as nat),
        (r13_out as nat) + c1 * p64() == (r13_in as nat) + (lo as nat),
        (r14_out as nat) + c2 * p64() == (r14_in as nat) + (hi as nat) + c1,
        (r15_out as nat) + c3 * p64() == c2,
        c1 <= 1nat,
        c2 <= 1nat,
    ensures
        c3 == 0nat,
        val8(0u64, r9, r10, r11, r12, r13_out, r14_out, r15_out)
            == (a0 as nat) * (a1 as nat) * p64() + (a0 as nat) * (a2 as nat) * p128()
                + ((a0 as nat) * (a3 as nat) + (a1 as nat) * (a2 as nat)) * p192()
                + (a1 as nat) * (a3 as nat) * p256() + (a2 as nat) * (a3 as nat) * p320(),
{
    lemma_pow_rels();
    assert(c2 <= 1nat);
    assert(c3 == 0nat);
    assert((r13_out as nat) * p320() + (r14_out as nat) * p384() + (r15_out as nat) * p448()
        == (r13_in as nat) * p320() + (r14_in as nat) * p384() + (a2 as nat) * (a3 as nat) * p320())
        by (nonlinear_arith)
        requires
            p384() == p64() * p320(), p448() == p64() * p384(),
            c3 == 0nat,
            (lo as nat) + (hi as nat) * p64() == (a2 as nat) * (a3 as nat),
            (r13_out as nat) + c1 * p64() == (r13_in as nat) + (lo as nat),
            (r14_out as nat) + c2 * p64() == (r14_in as nat) + (hi as nat) + c1,
            (r15_out as nat) == c2;
}

/// Bound check for `phase2b2`: `2 * upper_tri(a0..a3) < 2^512`.
pub proof fn lemma_sq_phase2b2_cf_zero(
    a0: u64, a1: u64, a2: u64, a3: u64,
    ut: nat, doubled: nat, c7: nat,
)
    requires
        ut == (a0 as nat) * (a1 as nat) * p64() + (a0 as nat) * (a2 as nat) * p128()
            + ((a0 as nat) * (a3 as nat) + (a1 as nat) * (a2 as nat)) * p192()
            + (a1 as nat) * (a3 as nat) * p256() + (a2 as nat) * (a3 as nat) * p320(),
        doubled + c7 * (p448() * p64()) == 2nat * ut,
    ensures
        c7 == 0nat,
{
    lemma_pow_rels();
    assert(p256() * p256() == p448() * p64()) by (compute_only);
    let x0 = a0 as nat; let x1 = a1 as nat; let x2 = a2 as nat; let x3 = a3 as nat;
    let v = val4(a0, a1, a2, a3);
    let p_64 = p64(); let p_128 = p128(); let p_192 = p192();
    let p_256 = p256(); let p_320 = p320(); let p_384 = p384();
    let s01 = x0 + x1 * p_64;
    let s23 = x2 + x3 * p_64;
    assert(v == s01 + s23 * p_128) by (nonlinear_arith)
        requires v == x0 + x1 * p_64 + x2 * p_128 + x3 * p_192,
            s01 == x0 + x1 * p_64, s23 == x2 + x3 * p_64,
            p_64 == p64(), p_128 == p128(), p_192 == p192(), p_192 == p_64 * p_128;
    assert(p128() * p128() == p256()) by (compute_only);
    assert(v * v == s01 * s01 + 2nat * s01 * s23 * p_128 + s23 * s23 * p_256) by (nonlinear_arith)
        requires v == s01 + s23 * p_128, p_256 == p_128 * p_128;
    assert(s01 * s01 >= 2nat * x0 * x1 * p_64) by (nonlinear_arith)
        requires s01 == x0 + x1 * p_64, p_128 == p_64 * p_64;
    assert(s23 * s23 * p_256 >= 2nat * x2 * x3 * p_320) by (nonlinear_arith)
        requires s23 == x2 + x3 * p_64, p_320 == p_64 * p_256;
    let t_mid: nat = x0 * x2 + (x0 * x3 + x1 * x2) * p_64 + x1 * x3 * p_128;
    assert(s01 * s23 == t_mid) by (nonlinear_arith)
        requires s01 == x0 + x1 * p_64, s23 == x2 + x3 * p_64, t_mid == x0 * x2 + (x0 * x3 + x1 * x2) * p_64 + x1 * x3 * p_128, p_128 == p_64 * p_64;
    assert(2nat * s01 * s23 * p_128 == 2nat * (t_mid * p_128)) by (nonlinear_arith)
        requires s01 * s23 == t_mid;
    assert(t_mid * p_128 == x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256) by (nonlinear_arith)
        requires t_mid == x0 * x2 + (x0 * x3 + x1 * x2) * p_64 + x1 * x3 * p_128, p_192 == p_64 * p_128, p_256 == p_128 * p_128;
    assert(2nat * ut == 2nat * x0 * x1 * p_64 + 2nat * (t_mid * p_128) + 2nat * x2 * x3 * p_320)
        by (nonlinear_arith)
        requires
            ut == x0 * x1 * p_64 + x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256 + x2 * x3 * p_320,
            t_mid * p_128 == x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256;
    assert(2nat * ut <= v * v);
    assert(v < p_256) by (nonlinear_arith)
        requires v == x0 + x1 * p_64 + x2 * p_128 + x3 * p_192,
            p_128 == p_64 * p_64, p_192 == p_64 * p_128, p_256 == p_64 * p_192,
            x0 < p_64 && x1 < p_64 && x2 < p_64 && x3 < p_64;
    vstd::arithmetic::mul::lemma_mul_strict_inequality(v as int, p_256 as int, p_256 as int);
    vstd::arithmetic::mul::lemma_mul_inequality(v as int, p_256 as int, v as int);
    assert(2nat * ut < p_256 * p_256);
    assert(c7 == 0nat) by (nonlinear_arith)
        requires doubled + c7 * (p_256 * p_256) == 2nat * ut, 2nat * ut < p_256 * p_256;
}

/// Stitch `phase3a` and `phase3b` equations into `val8(r0..r7) == val4(a0..a3)^2`.
pub proof fn lemma_sq_phase3_combine(
    a0: u64, a1: u64, a2: u64, a3: u64,
    u1: u64, u2: u64, u3: u64, u4: u64, u5: u64, u6: u64, u7: u64,
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64, r5: u64, r6: u64, r7: u64,
    c3: nat, c7: nat,
)
    requires
        val8(0u64, u1, u2, u3, u4, u5, u6, u7)
            == 2nat * (
                (a0 as nat) * (a1 as nat) * p64()
                + (a0 as nat) * (a2 as nat) * p128()
                + ((a0 as nat) * (a3 as nat) + (a1 as nat) * (a2 as nat)) * p192()
                + (a1 as nat) * (a3 as nat) * p256()
                + (a2 as nat) * (a3 as nat) * p320()
            ),
        (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128() + (r3 as nat) * p192() + c3 * p256()
            == (u1 as nat) * p64() + (u2 as nat) * p128() + (u3 as nat) * p192()
                + (a0 as nat) * (a0 as nat) + (a1 as nat) * (a1 as nat) * p128(),
        (r4 as nat) + (r5 as nat) * p64() + (r6 as nat) * p128() + (r7 as nat) * p192() + c7 * p256()
            == (u4 as nat) + (u5 as nat) * p64() + (u6 as nat) * p128() + (u7 as nat) * p192()
                + c3 + (a2 as nat) * (a2 as nat) + (a3 as nat) * (a3 as nat) * p128(),
    ensures
        c7 == 0nat,
        val8(r0, r1, r2, r3, r4, r5, r6, r7) == val4(a0, a1, a2, a3) * val4(a0, a1, a2, a3),
{
    lemma_pow_rels();
    let d0: nat = (a0 as nat) * (a0 as nat);
    let d1: nat = (a1 as nat) * (a1 as nat);
    let d2: nat = (a2 as nat) * (a2 as nat);
    let d3: nat = (a3 as nat) * (a3 as nat);
    let p_64 = p64();
    let p_128 = p128();
    let p_192 = p192();
    let p_256 = p256();
    let p_320 = p320();
    let p_384 = p384();
    let p_448 = p448();
    assert(p256() * p64() == p320() && p256() * p128() == p384() && p256() * p192() == p448() && p256() * p256() == p448() * p64()) by (compute_only);
    let rlo = val4(r0, r1, r2, r3);
    let rhi = val4(r4, r5, r6, r7);
    let ulo = (u1 as nat) * p_64 + (u2 as nat) * p_128 + (u3 as nat) * p_192;
    let uhi = val4(u4, u5, u6, u7);
    assert(val8(r0, r1, r2, r3, r4, r5, r6, r7) == rlo + rhi * p_256) by (nonlinear_arith)
        requires
            p_64 == p64(), p_128 == p128(), p_192 == p192(),
            p_256 == p256(), p_320 == p320(), p_384 == p384(), p_448 == p448(),
            rlo == val4(r0, r1, r2, r3),
            rhi == val4(r4, r5, r6, r7),
            p_256 * p_64 == p_320,
            p_256 * p_128 == p_384,
            p_256 * p_192 == p_448;
    assert(val8(0u64, u1, u2, u3, u4, u5, u6, u7) == ulo + uhi * p_256) by (nonlinear_arith)
        requires
            p_64 == p64(), p_128 == p128(), p_192 == p192(),
            p_256 == p256(), p_320 == p320(), p_384 == p384(), p_448 == p448(),
            ulo == (u1 as nat) * p_64 + (u2 as nat) * p_128 + (u3 as nat) * p_192,
            uhi == val4(u4, u5, u6, u7),
            p_256 * p_64 == p_320,
            p_256 * p_128 == p_384,
            p_256 * p_192 == p_448;
    assert(rlo + rhi * p_256 + c7 * p_256 * p_256 == ulo + uhi * p_256 + d0 + d1 * p_128 + d2 * p_256 + d3 * p_384)
        by (nonlinear_arith)
        requires
            rlo + c3 * p_256 == ulo + d0 + d1 * p_128,
            rhi + c7 * p_256 == uhi + c3 + d2 + d3 * p_128,
            p_256 * p_128 == p_384;
    let x0 = a0 as nat; let x1 = a1 as nat; let x2 = a2 as nat; let x3 = a3 as nat;
    let s01 = x0 + x1 * p_64;
    let s23 = x2 + x3 * p_64;
    assert(s01 + s23 * p_128 == x0 + x1 * p_64 + x2 * p_128 + x3 * p_192) by (nonlinear_arith)
        requires s01 == x0 + x1 * p_64, s23 == x2 + x3 * p_64, p_192 == p_64 * p_128;
    assert((s01 + s23 * p_128) * (s01 + s23 * p_128)
        == s01 * s01 + 2nat * s01 * s23 * p_128 + s23 * s23 * p_256)
        by (nonlinear_arith)
        requires p_256 == p_128 * p_128;
    assert(s01 * s01 == d0 + 2nat * x0 * x1 * p_64 + d1 * p_128)
        by (nonlinear_arith)
        requires s01 == x0 + x1 * p_64, d0 == x0 * x0, d1 == x1 * x1, p_128 == p_64 * p_64;
    assert(s23 * s23 * p_256 == d2 * p_256 + 2nat * x2 * x3 * p_320 + d3 * p_384)
        by (nonlinear_arith)
        requires s23 == x2 + x3 * p_64, d2 == x2 * x2, d3 == x3 * x3, p_320 == p_64 * p_256, p_384 == p_64 * p_320;
    assert(s01 * s23 == x0 * x2 + (x0 * x3 + x1 * x2) * p_64 + x1 * x3 * p_128)
        by (nonlinear_arith)
        requires s01 == x0 + x1 * p_64, s23 == x2 + x3 * p_64, p_128 == p_64 * p_64;
    let t_mid: nat = x0 * x2 + (x0 * x3 + x1 * x2) * p_64 + x1 * x3 * p_128;
    assert(2nat * (s01 * s23) * p_128 == 2nat * (t_mid * p_128))
        by { assert(s01 * s23 == t_mid); };
    assert(2nat * s01 * s23 * p_128 == 2nat * (s01 * s23) * p_128) by (nonlinear_arith);
    assert(t_mid * p_128 == x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256)
        by (nonlinear_arith)
        requires t_mid == x0 * x2 + (x0 * x3 + x1 * x2) * p_64 + x1 * x3 * p_128,
            p_192 == p_64 * p_128, p_256 == p_128 * p_128;
    assert(2nat * s01 * s23 * p_128
        == 2nat * (x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256));
    assert(p128() * p128() == p256()) by (compute_only);
    let v: nat = val4(a0, a1, a2, a3);
    assert(v == x0 + x1 * p_64 + x2 * p_128 + x3 * p_192);
    assert(v == s01 + s23 * p_128);
    assert(2nat * (x0 * x1 * p_64 + x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256 + x2 * x3 * p_320)
        == 2nat * x0 * x1 * p_64
            + 2nat * (x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256)
            + 2nat * x2 * x3 * p_320)
        by (nonlinear_arith);
    assert(v * v == s01 * s01 + 2nat * s01 * s23 * p_128 + s23 * s23 * p_256);
    assert(v * v == 2nat * (x0 * x1 * p_64 + x0 * x2 * p_128 + (x0 * x3 + x1 * x2) * p_192 + x1 * x3 * p_256 + x2 * x3 * p_320)
        + d0 + d1 * p_128 + d2 * p_256 + d3 * p_384);
    assert(rlo + rhi * p_256 + c7 * (p_256 * p_256) == v * v) by {
        assert(c7 * (p_256 * p_256) == c7 * p_256 * p_256) by (nonlinear_arith);
    };
    assert(v < p_256) by {
        assert(val4(a0, a1, a2, a3) <= 0xffff_ffff_ffff_ffffnat
            + 0xffff_ffff_ffff_ffffnat * p64()
            + 0xffff_ffff_ffff_ffffnat * p128()
            + 0xffff_ffff_ffff_ffffnat * p192());
    };
    vstd::arithmetic::mul::lemma_mul_strict_inequality(v as int, p_256 as int, p_256 as int);
    vstd::arithmetic::mul::lemma_mul_inequality(v as int, p_256 as int, v as int);
    assert(v * v < p_256 * p_256);
    assert(c7 == 0nat) by (nonlinear_arith)
        requires
            rlo + rhi * p_256 + c7 * (p_256 * p_256) == v * v,
            v * v < p_256 * p_256;
}

/// Stitch `phase4a1` and `phase4a2` equations into `val4(q0..q3) + c * 2^256 == lo + hi * 38`.
pub proof fn lemma_mul38_combine(
    l0: u64, l1: u64, l2: u64, l3: u64,
    h0: u64, h1: u64, h2: u64, h3: u64,
    q0: u64, q1: u64, q2: u64, q3: u64,
    m2: u64, c: u64,
    cf_m: nat, of_m: nat, cf_end: nat,
)
    requires
        (q0 as nat) + (q1 as nat) * p64() + (m2 as nat) * p128() + cf_m * p128() + of_m * p192()
            == (l0 as nat) + (l1 as nat) * p64() + (l2 as nat) * p128()
                + (h0 as nat) * 38nat + (h1 as nat) * 38nat * p64(),
        (q2 as nat) * p128() + (q3 as nat) * p192() + (c as nat) * p256() + cf_end * p256() * p64()
            == (m2 as nat) * p128() + (l3 as nat) * p192() + cf_m * p128() + of_m * p192()
                + (h2 as nat) * 38nat * p128() + (h3 as nat) * 38nat * p192(),
    ensures
        cf_end == 0nat,
        c <= 38u64,
        val4(q0, q1, q2, q3) + (c as nat) * p256()
            == val4(l0, l1, l2, l3) + val4(h0, h1, h2, h3) * 38nat,
{
    lemma_pow_rels();
    assert(val4(q0, q1, q2, q3) + (c as nat) * p256() + cf_end * p256() * p64()
        == val4(l0, l1, l2, l3) + val4(h0, h1, h2, h3) * 38nat)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (q0 as nat) + (q1 as nat) * p64() + (m2 as nat) * p128() + cf_m * p128() + of_m * p192()
                == (l0 as nat) + (l1 as nat) * p64() + (l2 as nat) * p128()
                    + (h0 as nat) * 38nat + (h1 as nat) * 38nat * p64(),
            (q2 as nat) * p128() + (q3 as nat) * p192() + (c as nat) * p256() + cf_end * p256() * p64()
                == (m2 as nat) * p128() + (l3 as nat) * p192() + cf_m * p128() + of_m * p192()
                    + (h2 as nat) * 38nat * p128() + (h3 as nat) * 38nat * p192();
    assert(val4(l0, l1, l2, l3) < p256()) by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (l0 as nat) < p64() && (l1 as nat) < p64() && (l2 as nat) < p64() && (l3 as nat) < p64();
    assert(val4(h0, h1, h2, h3) < p256()) by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (h0 as nat) < p64() && (h1 as nat) < p64() && (h2 as nat) < p64() && (h3 as nat) < p64();
    assert(val4(l0, l1, l2, l3) < p256() && val4(h0, h1, h2, h3) < p256());
    assert(val4(l0, l1, l2, l3) + val4(h0, h1, h2, h3) * 38nat < 39nat * p256());
    assert(cf_end == 0nat);
    assert(c <= 38u64);
}

/// Pure dual-carry (`mulx`/`adcx`/`adox`) helper for row 0 of 4×4 schoolbook multiplication:
/// `val4(r0, r1, r2, r3) + r4 * 2^256 == a0 * val4(b0, b1, b2, b3)`.
pub proof fn lemma_mul4_row0(
    a0: u64, b0: u64, b1: u64, b2: u64, b3: u64,
    p0l: u64, p0h: u64, p1l: u64, p1h: u64, p2l: u64, p2h: u64, p3l: u64, p3h: u64,
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64, r5: u64,
    t1: u64, t2: u64, t3: u64,
    cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, of3: nat, cf4: nat, cf5: nat,
)
    requires
        (p0l as nat) + (p0h as nat) * p64() == (a0 as nat) * (b0 as nat),
        (p1l as nat) + (p1h as nat) * p64() == (a0 as nat) * (b1 as nat),
        (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (b2 as nat),
        (p3l as nat) + (p3h as nat) * p64() == (a0 as nat) * (b3 as nat),
        r0 == p0l,
        (r1 as nat) + cf1 * p64() == (p0h as nat) + (p1l as nat),
        (t1 as nat) + of1 * p64() == (p1h as nat),
        (r2 as nat) + cf2 * p64() == (t1 as nat) + (p2l as nat) + cf1,
        (t2 as nat) + of2 * p64() == (p2h as nat) + of1,
        (r3 as nat) + cf3 * p64() == (t2 as nat) + (p3l as nat) + cf2,
        (t3 as nat) + of3 * p64() == (p3h as nat) + of2,
        (r4 as nat) + cf4 * p64() == (t3 as nat) + cf3,
        (r5 as nat) + cf5 * p64() == cf4,
        cf1 <= 1nat, of1 <= 1nat, cf2 <= 1nat, of2 <= 1nat, cf3 <= 1nat, of3 <= 1nat, cf4 <= 1nat,
    ensures
        r5 == 0u64,
        cf5 == 0nat,
        of3 == 0nat,
        val4(r0, r1, r2, r3) + (r4 as nat) * p256() == (a0 as nat) * val4(b0, b1, b2, b3),
{
    lemma_pow_rels();
    assert(of1 == 0nat && of2 == 0nat && of3 == 0nat);
    assert(val4(r0, r1, r2, r3) + (r4 as nat) * p256() + (r5 as nat) * p320() + cf5 * (p320() * p64())
        == (a0 as nat) * val4(b0, b1, b2, b3))
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(), p320() == p64() * p256(),
            (p0l as nat) + (p0h as nat) * p64() == (a0 as nat) * (b0 as nat),
            (p1l as nat) + (p1h as nat) * p64() == (a0 as nat) * (b1 as nat),
            (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (b2 as nat),
            (p3l as nat) + (p3h as nat) * p64() == (a0 as nat) * (b3 as nat),
            r0 == p0l,
            (r1 as nat) + cf1 * p64() == (p0h as nat) + (p1l as nat),
            (t1 as nat) == (p1h as nat),
            (r2 as nat) + cf2 * p64() == (t1 as nat) + (p2l as nat) + cf1,
            (t2 as nat) == (p2h as nat),
            (r3 as nat) + cf3 * p64() == (t2 as nat) + (p3l as nat) + cf2,
            (t3 as nat) == (p3h as nat),
            (r4 as nat) + cf4 * p64() == (t3 as nat) + cf3,
            (r5 as nat) + cf5 * p64() == cf4;
    assert(val4(b0, b1, b2, b3) < p256()) by (nonlinear_arith)
        requires p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (b0 as nat) < p64() && (b1 as nat) < p64() && (b2 as nat) < p64() && (b3 as nat) < p64();
    assert((a0 as nat) * val4(b0, b1, b2, b3) < p320()) by (nonlinear_arith)
        requires p320() == p64() * p256(),
            (a0 as nat) < p64(), val4(b0, b1, b2, b3) < p256();
    assert(r5 == 0u64 && cf5 == 0nat) by (nonlinear_arith)
        requires
            val4(r0, r1, r2, r3) + (r4 as nat) * p256() + (r5 as nat) * p320() + cf5 * (p320() * p64())
                == (a0 as nat) * val4(b0, b1, b2, b3),
            (a0 as nat) * val4(b0, b1, b2, b3) < p320(),
            p64() > 0;
}

/// Pure dual-carry (`mulx`/`adcx`/`adox`) helper for adding `ai * val4(b0..b3)`
/// into a 4-word accumulator slice `(acc0..acc3)` with a 5th output word `acc4`.
/// Used for rows 1, 2, and 3 of 4×4 schoolbook multiplication.
pub proof fn lemma_mul4_row_add(
    ai: u64, b0: u64, b1: u64, b2: u64, b3: u64,
    acc0: u64, acc1: u64, acc2: u64, acc3: u64,
    p0l: u64, p0h: u64, p1l: u64, p1h: u64, p2l: u64, p2h: u64, p3l: u64, p3h: u64,
    t1: u64, t2: u64, t3: u64, t4: u64,
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64,
    cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, of3: nat, cf4: nat, of4: nat, cf5: nat,
)
    requires
        (p0l as nat) + (p0h as nat) * p64() == (ai as nat) * (b0 as nat),
        (p1l as nat) + (p1h as nat) * p64() == (ai as nat) * (b1 as nat),
        (p2l as nat) + (p2h as nat) * p64() == (ai as nat) * (b2 as nat),
        (p3l as nat) + (p3h as nat) * p64() == (ai as nat) * (b3 as nat),
        (r0 as nat) + cf1 * p64() == (acc0 as nat) + (p0l as nat),
        (t1 as nat) + of1 * p64() == (acc1 as nat) + (p0h as nat),
        (r1 as nat) + cf2 * p64() == (t1 as nat) + (p1l as nat) + cf1,
        (t2 as nat) + of2 * p64() == (acc2 as nat) + (p1h as nat) + of1,
        (r2 as nat) + cf3 * p64() == (t2 as nat) + (p2l as nat) + cf2,
        (t3 as nat) + of3 * p64() == (acc3 as nat) + (p2h as nat) + of2,
        (r3 as nat) + cf4 * p64() == (t3 as nat) + (p3l as nat) + cf3,
        (t4 as nat) + of4 * p64() == (p3h as nat) + of3,
        (r4 as nat) + cf5 * p64() == (t4 as nat) + cf4,
        cf1 <= 1nat, of1 <= 1nat, cf2 <= 1nat, of2 <= 1nat, cf3 <= 1nat, of3 <= 1nat, cf4 <= 1nat, of4 <= 1nat,
    ensures
        of4 == 0nat,
        cf5 == 0nat,
        val4(r0, r1, r2, r3) + (r4 as nat) * p256()
            == val4(acc0, acc1, acc2, acc3) + (ai as nat) * val4(b0, b1, b2, b3),
{
    lemma_pow_rels();
    assert((p3h as nat) < p64() - 1) by (nonlinear_arith)
        requires (p3l as nat) + (p3h as nat) * p64() == (ai as nat) * (b3 as nat),
            ai <= 0xffff_ffff_ffff_ffffu64, b3 <= 0xffff_ffff_ffff_ffffu64;
    assert(of4 == 0nat);
    assert(val4(r0, r1, r2, r3) + (r4 as nat) * p256() + cf5 * (p256() * p64())
        == val4(acc0, acc1, acc2, acc3) + (ai as nat) * val4(b0, b1, b2, b3))
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            of4 == 0nat,
            (p0l as nat) + (p0h as nat) * p64() == (ai as nat) * (b0 as nat),
            (p1l as nat) + (p1h as nat) * p64() == (ai as nat) * (b1 as nat),
            (p2l as nat) + (p2h as nat) * p64() == (ai as nat) * (b2 as nat),
            (p3l as nat) + (p3h as nat) * p64() == (ai as nat) * (b3 as nat),
            (r0 as nat) + cf1 * p64() == (acc0 as nat) + (p0l as nat),
            (t1 as nat) + of1 * p64() == (acc1 as nat) + (p0h as nat),
            (r1 as nat) + cf2 * p64() == (t1 as nat) + (p1l as nat) + cf1,
            (t2 as nat) + of2 * p64() == (acc2 as nat) + (p1h as nat) + of1,
            (r2 as nat) + cf3 * p64() == (t2 as nat) + (p2l as nat) + cf2,
            (t3 as nat) + of3 * p64() == (acc3 as nat) + (p2h as nat) + of2,
            (r3 as nat) + cf4 * p64() == (t3 as nat) + (p3l as nat) + cf3,
            (t4 as nat) == (p3h as nat) + of3,
            (r4 as nat) + cf5 * p64() == (t4 as nat) + cf4;
    let av = val4(acc0, acc1, acc2, acc3);
    let bv = val4(b0, b1, b2, b3);
    let rv = val4(r0, r1, r2, r3);
    assert(av < p256() && bv < p256()) by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            av == (acc0 as nat) + (acc1 as nat) * p64() + (acc2 as nat) * p128() + (acc3 as nat) * p192(),
            bv == (b0 as nat) + (b1 as nat) * p64() + (b2 as nat) * p128() + (b3 as nat) * p192(),
            (acc0 as nat) < p64() && (acc1 as nat) < p64() && (acc2 as nat) < p64() && (acc3 as nat) < p64(),
            (b0 as nat) < p64() && (b1 as nat) < p64() && (b2 as nat) < p64() && (b3 as nat) < p64();
    assert(av + (ai as nat) * bv < p256() * p64())
        by (nonlinear_arith)
        requires
            av < p256(),
            bv < p256(),
            (ai as nat) <= p64() - 1;
    assert(cf5 == 0nat) by (nonlinear_arith)
        requires
            rv + (r4 as nat) * p256() + cf5 * (p256() * p64()) == av + (ai as nat) * bv,
            av + (ai as nat) * bv < p256() * p64();
}

/// Pure dual-carry (`mulx`/`adcx`/`adox`) helper for row 3 of 4×4 schoolbook multiplication,
/// where the 5th limb `acc4` is non-zero and `total < 2^512` forces `of4 == 0 && cf5 == 0`.
pub proof fn lemma_mul4_row3_add(
    a0: u64, a1: u64, a2: u64, a3: u64,
    b0: u64, b1: u64, b2: u64, b3: u64,
    lo0: u64, lo1: u64, lo2: u64,
    acc0: u64, acc1: u64, acc2: u64, acc3: u64, acc4: u64,
    p0l: u64, p0h: u64, p1l: u64, p1h: u64, p2l: u64, p2h: u64, p3l: u64, p3h: u64,
    t1: u64, t2: u64, t3: u64, t4: u64,
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64,
    cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, of3: nat, cf4: nat, of4: nat, cf5: nat,
)
    requires
        val8(lo0, lo1, lo2, acc0, acc1, acc2, acc3, acc4)
            == ((a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128()) * val4(b0, b1, b2, b3),
        (p0l as nat) + (p0h as nat) * p64() == (a3 as nat) * (b0 as nat),
        (p1l as nat) + (p1h as nat) * p64() == (a3 as nat) * (b1 as nat),
        (p2l as nat) + (p2h as nat) * p64() == (a3 as nat) * (b2 as nat),
        (p3l as nat) + (p3h as nat) * p64() == (a3 as nat) * (b3 as nat),
        (r0 as nat) + cf1 * p64() == (acc0 as nat) + (p0l as nat),
        (t1 as nat) + of1 * p64() == (acc1 as nat) + (p0h as nat),
        (r1 as nat) + cf2 * p64() == (t1 as nat) + (p1l as nat) + cf1,
        (t2 as nat) + of2 * p64() == (acc2 as nat) + (p1h as nat) + of1,
        (r2 as nat) + cf3 * p64() == (t2 as nat) + (p2l as nat) + cf2,
        (t3 as nat) + of3 * p64() == (acc3 as nat) + (p2h as nat) + of2,
        (r3 as nat) + cf4 * p64() == (t3 as nat) + (p3l as nat) + cf3,
        (t4 as nat) + of4 * p64() == (acc4 as nat) + (p3h as nat) + of3,
        (r4 as nat) + cf5 * p64() == (t4 as nat) + cf4,
        cf1 <= 1nat, of1 <= 1nat, cf2 <= 1nat, of2 <= 1nat, cf3 <= 1nat, of3 <= 1nat, cf4 <= 1nat, of4 <= 1nat,
    ensures
        val8(lo0, lo1, lo2, r0, r1, r2, r3, r4) == val4(a0, a1, a2, a3) * val4(b0, b1, b2, b3),
{
    lemma_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320() && p192() * p192() == p384()
        && p192() * p256() == p448() && p192() * p320() == p256() * p256()
        && p256() * p256() == p448() * p64()) by (compute_only);
    let av = val4(a0, a1, a2, a3);
    let bv = val4(b0, b1, b2, b3);
    let sum_hi: nat = (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128() + (r3 as nat) * p192() + (r4 as nat) * p256()
        + (of4 + cf5) * p320();
    assert(sum_hi == (acc0 as nat) + (acc1 as nat) * p64() + (acc2 as nat) * p128() + (acc3 as nat) * p192() + (acc4 as nat) * p256()
        + (a3 as nat) * bv)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(), p320() == p64() * p256(),
            sum_hi == (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128() + (r3 as nat) * p192() + (r4 as nat) * p256()
                + (of4 + cf5) * p320(),
            bv == (b0 as nat) + (b1 as nat) * p64() + (b2 as nat) * p128() + (b3 as nat) * p192(),
            (p0l as nat) + (p0h as nat) * p64() == (a3 as nat) * (b0 as nat),
            (p1l as nat) + (p1h as nat) * p64() == (a3 as nat) * (b1 as nat),
            (p2l as nat) + (p2h as nat) * p64() == (a3 as nat) * (b2 as nat),
            (p3l as nat) + (p3h as nat) * p64() == (a3 as nat) * (b3 as nat),
            (r0 as nat) + cf1 * p64() == (acc0 as nat) + (p0l as nat),
            (t1 as nat) + of1 * p64() == (acc1 as nat) + (p0h as nat),
            (r1 as nat) + cf2 * p64() == (t1 as nat) + (p1l as nat) + cf1,
            (t2 as nat) + of2 * p64() == (acc2 as nat) + (p1h as nat) + of1,
            (r2 as nat) + cf3 * p64() == (t2 as nat) + (p2l as nat) + cf2,
            (t3 as nat) + of3 * p64() == (acc3 as nat) + (p2h as nat) + of2,
            (r3 as nat) + cf4 * p64() == (t3 as nat) + (p3l as nat) + cf3,
            (t4 as nat) + of4 * p64() == (acc4 as nat) + (p3h as nat) + of3,
            (r4 as nat) + cf5 * p64() == (t4 as nat) + cf4;
    let lo_part: nat = (lo0 as nat) + (lo1 as nat) * p64() + (lo2 as nat) * p128();
    let acc_hi: nat = (acc0 as nat) + (acc1 as nat) * p64() + (acc2 as nat) * p128() + (acc3 as nat) * p192() + (acc4 as nat) * p256();
    let res_hi: nat = (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128() + (r3 as nat) * p192() + (r4 as nat) * p256();
    let a_lo: nat = (a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128();
    assert(lo_part + acc_hi * p192() == val8(lo0, lo1, lo2, acc0, acc1, acc2, acc3, acc4))
        by (nonlinear_arith)
        requires
            lo_part == (lo0 as nat) + (lo1 as nat) * p64() + (lo2 as nat) * p128(),
            acc_hi == (acc0 as nat) + (acc1 as nat) * p64() + (acc2 as nat) * p128() + (acc3 as nat) * p192() + (acc4 as nat) * p256(),
            val8(lo0, lo1, lo2, acc0, acc1, acc2, acc3, acc4) == (lo0 as nat) + (lo1 as nat) * p64() + (lo2 as nat) * p128()
                + (acc0 as nat) * p192() + (acc1 as nat) * p256() + (acc2 as nat) * p320() + (acc3 as nat) * p384() + (acc4 as nat) * p448(),
            p192() * p64() == p256(), p192() * p128() == p320(), p192() * p192() == p384(), p192() * p256() == p448();
    assert(lo_part + res_hi * p192() == val8(lo0, lo1, lo2, r0, r1, r2, r3, r4))
        by (nonlinear_arith)
        requires
            lo_part == (lo0 as nat) + (lo1 as nat) * p64() + (lo2 as nat) * p128(),
            res_hi == (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128() + (r3 as nat) * p192() + (r4 as nat) * p256(),
            val8(lo0, lo1, lo2, r0, r1, r2, r3, r4) == (lo0 as nat) + (lo1 as nat) * p64() + (lo2 as nat) * p128()
                + (r0 as nat) * p192() + (r1 as nat) * p256() + (r2 as nat) * p320() + (r3 as nat) * p384() + (r4 as nat) * p448(),
            p192() * p64() == p256(), p192() * p128() == p320(), p192() * p192() == p384(), p192() * p256() == p448();
    assert(val8(lo0, lo1, lo2, r0, r1, r2, r3, r4) + (of4 + cf5) * (p256() * p256()) == av * bv)
        by (nonlinear_arith)
        requires
            p192() * p320() == p256() * p256(),
            sum_hi == res_hi + (of4 + cf5) * p320(),
            sum_hi == acc_hi + (a3 as nat) * bv,
            lo_part + acc_hi * p192() == a_lo * bv,
            av == a_lo + (a3 as nat) * p192(),
            lo_part + res_hi * p192() == val8(lo0, lo1, lo2, r0, r1, r2, r3, r4);
    assert(av < p256() && bv < p256()) by (nonlinear_arith)
        requires p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            av == (a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128() + (a3 as nat) * p192(),
            bv == (b0 as nat) + (b1 as nat) * p64() + (b2 as nat) * p128() + (b3 as nat) * p192(),
            (a0 as nat) < p64() && (a1 as nat) < p64() && (a2 as nat) < p64() && (a3 as nat) < p64(),
            (b0 as nat) < p64() && (b1 as nat) < p64() && (b2 as nat) < p64() && (b3 as nat) < p64();
    vstd::arithmetic::mul::lemma_mul_strict_inequality(av as int, p256() as int, p256() as int);
    vstd::arithmetic::mul::lemma_mul_inequality(bv as int, p256() as int, av as int);
    assert(av * bv < p256() * p256());
    assert(of4 + cf5 == 0nat) by (nonlinear_arith)
        requires val8(lo0, lo1, lo2, r0, r1, r2, r3, r4) + (of4 + cf5) * (p256() * p256()) == av * bv,
            av * bv < p256() * p256();
}

/// Same as `lemma_mul4_row_add` when `acc4_in` is non-zero (for rows 1, 2, 3 in `x25519_mul`
/// where the 5th limb is accumulated into `t4`/`r4` — wait, `x25519_mul` rows 1/2 have
/// `acc4_in = r13 = 0` or `r14 = 0`, and row 3 has `r15` initialized directly!).
/// Combine 4 schoolbook rows into `val8(t0..t7) == val4(a0..a3) * val4(b0..b3)`.
pub proof fn lemma_mul4_combine(
    a0: u64, a1: u64, a2: u64, a3: u64,
    b0: u64, b1: u64, b2: u64, b3: u64,
    t0: u64, t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t6: u64, t7: u64,
)
    requires
        val8(t0, t1, t2, t3, t4, t5, t6, t7)
            == (a0 as nat) * val4(b0, b1, b2, b3)
                + (a1 as nat) * val4(b0, b1, b2, b3) * p64()
                + (a2 as nat) * val4(b0, b1, b2, b3) * p128()
                + (a3 as nat) * val4(b0, b1, b2, b3) * p192(),
    ensures
        val8(t0, t1, t2, t3, t4, t5, t6, t7) == val4(a0, a1, a2, a3) * val4(b0, b1, b2, b3),
{
    let bv = val4(b0, b1, b2, b3);
    assert((a0 as nat) * bv + (a1 as nat) * bv * p64() + (a2 as nat) * bv * p128() + (a3 as nat) * bv * p192()
        == ((a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128() + (a3 as nat) * p192()) * bv)
        by (nonlinear_arith);
}

/// Shift helper: multiply a 5-word value equation by `p_sh` (`p64`, `p128`, or `p192`).
pub proof fn lemma_mul4_shift_acc(
    lo: u64, r0: u64, r1: u64, r2: u64, r3: u64, r4: u64,
    acc0: u64, acc1: u64, acc2: u64, acc3: u64,
    ai: u64, bv: nat, p_sh: nat,
)
    requires
        val4(r0, r1, r2, r3) + (r4 as nat) * p256() == val4(acc0, acc1, acc2, acc3) + (ai as nat) * bv,
    ensures
        (lo as nat) + (val4(r0, r1, r2, r3) + (r4 as nat) * p256()) * p_sh
            == (lo as nat) + val4(acc0, acc1, acc2, acc3) * p_sh + (ai as nat) * bv * p_sh,
{
    assert((val4(acc0, acc1, acc2, acc3) + (ai as nat) * bv) * p_sh
        == val4(acc0, acc1, acc2, acc3) * p_sh + (ai as nat) * bv * p_sh)
        by (nonlinear_arith);
}

/// Scalar pure-math tail helper for `x25519_mul` row 0 (`[115..124]`).
pub proof fn lemma_mul4_row0_tail(
    a0: u64, b0: u64, b1: u64, b2: u64, b3: u64,
    r8: u64, r9: u64, r10_0: u64,
    p2l: u64, p2h: u64, p3l: u64, p3h: u64,
    r10_1: u64, r11_1: u64, r11_2: u64, r12_1: u64, r12_2: u64, r13_1: u64,
    cf0: nat, of0: nat, cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, cf4: nat,
)
    requires
        (r8 as nat) + (r9 as nat) * p64() + (r10_0 as nat) * p128() + cf0 * p128() + of0 * p192()
            == (a0 as nat) * (b0 as nat) + (a0 as nat) * (b1 as nat) * p64(),
        (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (b2 as nat),
        (p3l as nat) + (p3h as nat) * p64() == (a0 as nat) * (b3 as nat),
        (r10_1 as nat) + cf1 * p64() == (r10_0 as nat) + (p2l as nat) + cf0,
        (r11_1 as nat) + of1 * p64() == (p2h as nat) + of0,
        (r11_2 as nat) + cf2 * p64() == (r11_1 as nat) + (p3l as nat) + cf1,
        (r12_1 as nat) + of2 * p64() == (p3h as nat) + of1,
        (r12_2 as nat) + cf3 * p64() == (r12_1 as nat) + cf2,
        (r13_1 as nat) + cf4 * p64() == cf3,
        cf0 <= 1nat, of0 <= 1nat, cf1 <= 1nat, of1 <= 1nat, cf2 <= 1nat, cf3 <= 1nat,
    ensures
        of2 == 0nat,
        cf4 == 0nat,
        r13_1 == 0u64,
        val4(r8, r9, r10_1, r11_2) + (r12_2 as nat) * p256()
            == (a0 as nat) * val4(b0, b1, b2, b3),
{
    lemma_pow_rels();
    assert((p2h as nat) < p64() - 1) by (nonlinear_arith)
        requires (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (b2 as nat),
            a0 <= 0xffff_ffff_ffff_ffffu64, b2 <= 0xffff_ffff_ffff_ffffu64;
    assert((p3h as nat) < p64() - 1) by (nonlinear_arith)
        requires (p3l as nat) + (p3h as nat) * p64() == (a0 as nat) * (b3 as nat),
            a0 <= 0xffff_ffff_ffff_ffffu64, b3 <= 0xffff_ffff_ffff_ffffu64;
    assert(of1 == 0nat);
    assert(of2 == 0nat);
    assert(cf3 == 0nat);
    assert(cf4 == 0nat);
    assert(r13_1 == 0u64);
    let bv = val4(b0, b1, b2, b3);
    let rv = val4(r8, r9, r10_1, r11_2);
    assert(rv + (r12_2 as nat) * p256() == (a0 as nat) * bv)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            rv == (r8 as nat) + (r9 as nat) * p64() + (r10_1 as nat) * p128() + (r11_2 as nat) * p192(),
            bv == (b0 as nat) + (b1 as nat) * p64() + (b2 as nat) * p128() + (b3 as nat) * p192(),
            r13_1 == 0u64, cf4 == 0nat, of2 == 0nat,
            (r8 as nat) + (r9 as nat) * p64() + (r10_0 as nat) * p128() + cf0 * p128() + of0 * p192()
                == (a0 as nat) * (b0 as nat) + (a0 as nat) * (b1 as nat) * p64(),
            (p2l as nat) + (p2h as nat) * p64() == (a0 as nat) * (b2 as nat),
            (p3l as nat) + (p3h as nat) * p64() == (a0 as nat) * (b3 as nat),
            (r10_1 as nat) + cf1 * p64() == (r10_0 as nat) + (p2l as nat) + cf0,
            (r11_1 as nat) + of1 * p64() == (p2h as nat) + of0,
            (r11_2 as nat) + cf2 * p64() == (r11_1 as nat) + (p3l as nat) + cf1,
            (r12_1 as nat) == (p3h as nat) + of1,
            (r12_2 as nat) + cf3 * p64() == (r12_1 as nat) + cf2,
            (r13_1 as nat) == cf3;
}

/// Scalar pure-math stitch for `x25519_mul` rows 0, 1, and 2.
pub proof fn lemma_mul4_stitch_012(
    a0: u64, a1: u64, a2: u64, bv: nat,
    t0_0: u64, t0_1: u64, t0_2: u64, t0_3: u64, t0_4: u64,
    t1_1: u64, t1_2: u64, t1_3: u64, t1_4: u64, t1_5: u64,
    t2_2: u64, t2_3: u64, t2_4: u64, t2_5: u64, t2_6: u64,
)
    requires
        val4(t0_0, t0_1, t0_2, t0_3) + (t0_4 as nat) * p256() == (a0 as nat) * bv,
        val4(t1_1, t1_2, t1_3, t1_4) + (t1_5 as nat) * p256()
            == val4(t0_1, t0_2, t0_3, t0_4) + (a1 as nat) * bv,
        val4(t2_2, t2_3, t2_4, t2_5) + (t2_6 as nat) * p256()
            == val4(t1_2, t1_3, t1_4, t1_5) + (a2 as nat) * bv,
    ensures
        val8(t0_0, t1_1, t2_2, t2_3, t2_4, t2_5, t2_6, 0u64)
            == ((a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128()) * bv,
{
    lemma_pow_rels();
    let v8 = val8(t0_0, t1_1, t2_2, t2_3, t2_4, t2_5, t2_6, 0u64);
    assert(v8 == ((a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128()) * bv)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            p320() == p64() * p256(), p384() == p64() * p320(), p448() == p64() * p384(),
            v8 == (t0_0 as nat) + (t1_1 as nat) * p64() + (t2_2 as nat) * p128()
                + (t2_3 as nat) * p192() + (t2_4 as nat) * p256() + (t2_5 as nat) * p320()
                + (t2_6 as nat) * p384(),
            (t0_0 as nat) + (t0_1 as nat) * p64() + (t0_2 as nat) * p128()
                + (t0_3 as nat) * p192() + (t0_4 as nat) * p256() == (a0 as nat) * bv,
            (t1_1 as nat) + (t1_2 as nat) * p64() + (t1_3 as nat) * p128()
                + (t1_4 as nat) * p192() + (t1_5 as nat) * p256()
                == (t0_1 as nat) + (t0_2 as nat) * p64() + (t0_3 as nat) * p128()
                    + (t0_4 as nat) * p192() + (a1 as nat) * bv,
            (t2_2 as nat) + (t2_3 as nat) * p64() + (t2_4 as nat) * p128()
                + (t2_5 as nat) * p192() + (t2_6 as nat) * p256()
                == (t1_2 as nat) + (t1_3 as nat) * p64() + (t1_4 as nat) * p128()
                    + (t1_5 as nat) * p192() + (a2 as nat) * bv;
}

} // verus!
