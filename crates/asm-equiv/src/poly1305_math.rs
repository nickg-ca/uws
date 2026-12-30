use uws_tls::aead::chacha20_poly1305::{
    spec_poly1305_b1, spec_poly1305_b2, spec_poly1305_b3, spec_poly1305_b4, spec_poly1305_eval5,
    spec_poly1305_p,
};
use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_mod_adds, lemma_mul_mod_noop};
use vstd::arithmetic::mul::{
    lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_is_distributive_add,
};
use vstd::prelude::*;

verus! {

pub open spec fn b26() -> nat {
    0x0400_0000nat
}

pub open spec fn b42() -> nat {
    0x0400_0000_0000nat
}

pub open spec fn b44() -> nat {
    0x1000_0000_0000nat
}

pub open spec fn b64() -> nat {
    0x1_0000_0000_0000_0000nat
}

pub open spec fn b88() -> nat {
    0x0100_0000_0000_0000_0000_0000nat
}

pub open spec fn b130() -> nat {
    0x4_0000_0000_0000_0000_0000_0000_0000_0000nat
}

pub open spec fn m26() -> u64 {
    0x03ff_ffffu64
}

pub open spec fn m27() -> u64 {
    0x07ff_ffffu64
}

pub open spec fn m42() -> u64 {
    0x03ff_ffff_ffffu64
}

pub open spec fn m44() -> u64 {
    0x0fff_ffff_ffffu64
}

pub open spec fn eval3(l0: nat, l1: nat, l2: nat) -> int {
    (l0 as int) + (l1 as int) * (b44() as int) + (l2 as int) * (b88() as int)
}

pub open spec fn eval3_u(l0: u64, l1: u64, l2: u64) -> int {
    eval3(l0 as nat, l1 as nat, l2 as nat)
}

pub open spec fn eval5_u(h0: u64, h1: u64, h2: u64, h3: u64, h4: u64) -> int {
    spec_poly1305_eval5(h0 as int, h1 as int, h2 as int, h3 as int, h4 as int)
}

pub proof fn lemma_poly1305_p_rels()
    ensures
        spec_poly1305_p() > 0,
        b130() as int == (spec_poly1305_p() as int) + 5int,
        b44() * b44() == b88(),
        b44() * b88() == 4nat * b130(),
        b88() * b88() == 4nat * b130() * b44(),
        b42() * b88() == b130(),
        (b44() as int) % (spec_poly1305_p() as int) == b44() as int,
        (b88() as int) % (spec_poly1305_p() as int) == b88() as int,
        (b130() as int) % (spec_poly1305_p() as int) == 5int,
        ((b44() * b88()) as int) % (spec_poly1305_p() as int) == 20int,
        ((b88() * b88()) as int) % (spec_poly1305_p() as int) == (20nat * b44()) as int,
        spec_poly1305_b1() == 0x0400_0000int,
        spec_poly1305_b2() == 0x0010_0000_0000_0000int,
        spec_poly1305_b3() == 0x4000_0000_0000_0000_0000int,
        spec_poly1305_b4() == 0x0100_0000_0000_0000_0000_0000_0000int,
{
    let p = spec_poly1305_p() as int;
    assert(p > 0);
    assert(b130() as int == (spec_poly1305_p() as int) + 5int) by (compute_only);
    assert(b44() * b44() == b88()) by (compute_only);
    assert(b44() * b88() == 4nat * b130()) by (compute_only);
    assert(b88() * b88() == 4nat * b130() * b44()) by (compute_only);
    assert(b42() * b88() == b130()) by (compute_only);
    assert((b44() as int) % (spec_poly1305_p() as int) == b44() as int) by (compute_only);
    assert((b88() as int) % (spec_poly1305_p() as int) == b88() as int) by (compute_only);
    assert((b130() as int) % (spec_poly1305_p() as int) == 5int) by (compute_only);
    assert(((b44() * b88()) as int) % (spec_poly1305_p() as int) == 20int) by (compute_only);
    assert(((b88() * b88()) as int) % (spec_poly1305_p() as int) == (20nat * b44()) as int) by (compute_only);
}

/// Bitwise identity for converting 5x26-bit `r` limbs into 3x(44,44,42)-bit `r13, r14, r15`.
pub proof fn lemma_poly1305_pack_r(r0: u64, r1: u64, r2: u64, r3: u64, r4: u64)
    requires
        r0 < 0x0400_0000u64,
        r1 < 0x0400_0000u64,
        r2 < 0x0400_0000u64,
        r3 < 0x0400_0000u64,
        r4 < 0x0400_0000u64,
    ensures
        ({
            let r13 = ((r1 << 26u64) | r0) & 0x0fff_ffff_ffffu64;
            let r14 = (((r1 >> 18u64) | (r2 << 8u64)) | (r3 << 34u64)) & 0x0fff_ffff_ffffu64;
            let r15 = ((r3 >> 10u64) | (r4 << 16u64)) & (0x0fff_ffff_ffffu64 >> 2u64);
            &&& (r13 as nat) < b44()
            &&& (r14 as nat) < b44()
            &&& (r15 as nat) < b42()
            &&& eval3_u(r13, r14, r15) == eval5_u(r0, r1, r2, r3, r4)
            &&& (r14 as nat) * 5nat < b64()
            &&& (r14 as nat) * 20nat < b64()
            &&& (r15 as nat) * 5nat < b64()
            &&& (r15 as nat) * 20nat < b64()
        }),
{
    let r13 = ((r1 << 26u64) | r0) & 0x0fff_ffff_ffffu64;
    let r14 = (((r1 >> 18u64) | (r2 << 8u64)) | (r3 << 34u64)) & 0x0fff_ffff_ffffu64;
    let r15 = ((r3 >> 10u64) | (r4 << 16u64)) & (0x0fff_ffff_ffffu64 >> 2u64);
    assert(
        r13 == (r0 + ((r1 & 0x3ffffu64) << 26u64))
            && r14 == ((r1 >> 18u64) + (r2 << 8u64) + ((r3 & 0x3ffu64) << 34u64))
            && r15 == ((r3 >> 10u64) + (r4 << 16u64))
            && r13 < 0x1000_0000_0000u64
            && r14 < 0x1000_0000_0000u64
            && r15 < 0x0400_0000_0000u64
            && (r1 & 0x3ffffu64) + ((r1 >> 18u64) << 18u64) == r1
            && (r3 & 0x3ffu64) + ((r3 >> 10u64) << 10u64) == r3
            && (r1 & 0x3ffffu64) << 26u64 == (r1 & 0x3ffffu64) * 0x0400_0000u64
            && (r1 >> 18u64) << 18u64 == (r1 >> 18u64) * 0x0004_0000u64
            && r2 << 8u64 == r2 * 256u64
            && (r3 & 0x3ffu64) << 34u64 == (r3 & 0x3ffu64) * 0x0004_0000_0000u64
            && (r3 >> 10u64) << 10u64 == (r3 >> 10u64) * 1024u64
            && r4 << 16u64 == r4 * 65536u64
    ) by (bit_vector)
        requires
            r0 < 0x0400_0000u64,
            r1 < 0x0400_0000u64,
            r2 < 0x0400_0000u64,
            r3 < 0x0400_0000u64,
            r4 < 0x0400_0000u64,
            r13 == (((r1 << 26u64) | r0) & 0x0fff_ffff_ffffu64),
            r14 == ((((r1 >> 18u64) | (r2 << 8u64)) | (r3 << 34u64)) & 0x0fff_ffff_ffffu64),
            r15 == (((r3 >> 10u64) | (r4 << 16u64)) & (0x0fff_ffff_ffffu64 >> 2u64));
    assert(eval3_u(r13, r14, r15) == eval5_u(r0, r1, r2, r3, r4)) by {
        assert(
            (r13 as int) + (r14 as int) * 0x1000_0000_0000int
                + (r15 as int) * 0x0100_0000_0000_0000_0000_0000int
            == (r0 as int) + (r1 as int) * 0x0400_0000int
                + (r2 as int) * 0x0010_0000_0000_0000int
                + (r3 as int) * 0x4000_0000_0000_0000_0000int
                + (r4 as int) * 0x0100_0000_0000_0000_0000_0000_0000int
        ) by {
            let r1l = (r1 & 0x3ffffu64) as int;
            let r1h = (r1 >> 18u64) as int;
            let r3l = (r3 & 0x3ffu64) as int;
            let r3h = (r3 >> 10u64) as int;
            assert(r1 as int == r1l + r1h * 0x0004_0000int);
            assert(r3 as int == r3l + r3h * 1024int);
            assert(r13 as int == (r0 as int) + r1l * 0x0400_0000int);
            assert(r14 as int == r1h + (r2 as int) * 256int + r3l * 0x0004_0000_0000int);
            assert(r15 as int == r3h + (r4 as int) * 65536int);
            assert(
                ((r0 as int) + r1l * 0x0400_0000int)
                    + (r1h + (r2 as int) * 256int + r3l * 0x0004_0000_0000int) * 0x1000_0000_0000int
                    + (r3h + (r4 as int) * 65536int) * 0x0100_0000_0000_0000_0000_0000int
                == (r0 as int)
                    + (r1l + r1h * 0x0004_0000int) * 0x0400_0000int
                    + (r2 as int) * 0x0010_0000_0000_0000int
                    + (r3l + r3h * 1024int) * 0x4000_0000_0000_0000_0000int
                    + (r4 as int) * 0x0100_0000_0000_0000_0000_0000_0000int
            ) by (nonlinear_arith);
        };
    };
}

/// Bitwise/modular identity for converting 5x27-bit `h` limbs into reduced 3x(44,44,42)-bit `l0, l1, l2`.
pub proof fn lemma_poly1305_pack_h(h0: u64, h1: u64, h2: u64, h3: u64, h4: u64)
    requires
        h0 < 0x0800_0000u64,
        h1 < 0x0800_0000u64,
        h2 < 0x0800_0000u64,
        h3 < 0x0800_0000u64,
        h4 < 0x0800_0000u64,
    ensures
        ({
            let a0 = h0.wrapping_add(h1 << 26u64);
            let c0 = a0 >> 44u64;
            let t0 = a0 & 0x0fff_ffff_ffffu64;
            let a1 = (h2 << 8u64).wrapping_add(c0).wrapping_add(h3 << 34u64);
            let c1 = a1 >> 44u64;
            let t1 = a1 & 0x0fff_ffff_ffffu64;
            let a2 = (h4 << 16u64).wrapping_add(c1);
            let c2 = a2 >> 42u64;
            let l2 = a2 & (0x0fff_ffff_ffffu64 >> 2u64);
            let b0 = t0.wrapping_add(c2.wrapping_add(c2 << 2u64));
            let c0b = b0 >> 44u64;
            let l0 = b0 & 0x0fff_ffff_ffffu64;
            let l1 = t1.wrapping_add(c0b);
            &&& (l0 as nat) < b44()
            &&& (l1 as nat) < b44() + 128nat
            &&& (l2 as nat) < b42()
            &&& h0 as nat + (h1 as nat) * 0x0400_0000nat < b64()
            &&& (h2 as nat) * 256nat + (c0 as nat) + (h3 as nat) * 0x0004_0000_0000nat < b64()
            &&& (h4 as nat) * 65536nat + (c1 as nat) < b64()
            &&& (c2 as nat) * 5nat < b64()
            &&& (t0 as nat) + (c2 as nat) * 5nat < b64()
            &&& (t1 as nat) + (c0b as nat) < b64()
            &&& eval3_u(l0, l1, l2) % (spec_poly1305_p() as int)
                == eval5_u(h0, h1, h2, h3, h4) % (spec_poly1305_p() as int)
        }),
{
    lemma_poly1305_p_rels();
    let p = spec_poly1305_p() as int;
    let a0 = h0.wrapping_add(h1 << 26u64);
    let c0 = a0 >> 44u64;
    let t0 = a0 & 0x0fff_ffff_ffffu64;
    let a1 = (h2 << 8u64).wrapping_add(c0).wrapping_add(h3 << 34u64);
    let c1 = a1 >> 44u64;
    let t1 = a1 & 0x0fff_ffff_ffffu64;
    let a2 = (h4 << 16u64).wrapping_add(c1);
    let c2 = a2 >> 42u64;
    let l2 = a2 & (0x0fff_ffff_ffffu64 >> 2u64);
    let b0 = t0.wrapping_add(c2.wrapping_add(c2 << 2u64));
    let c0b = b0 >> 44u64;
    let l0 = b0 & 0x0fff_ffff_ffffu64;
    let l1 = t1.wrapping_add(c0b);

    assert(h1 << 26u64 == h1 * 0x0400_0000u64 && h1 * 0x0400_0000u64 < 0x0020_0000_0000_0000u64)
        by (bit_vector) requires h1 < 0x0800_0000u64;
    assert(a0 as nat == (h0 as nat) + (h1 as nat) * 0x0400_0000nat);
    assert(a0 == t0 + c0 * 0x1000_0000_0000u64 && t0 < 0x1000_0000_0000u64 && c0 <= 512u64)
        by (bit_vector)
        requires a0 < 0x0020_0000_0800_0000u64, c0 == (a0 >> 44u64), t0 == (a0 & 0x0fff_ffff_ffffu64);

    assert(
        h2 << 8u64 == h2 * 256u64 && h2 * 256u64 < 0x0000_0008_0000_0000u64
            && h3 << 34u64 == h3 * 0x0004_0000_0000u64
            && h3 * 0x0004_0000_0000u64 < 0x2000_0000_0000_0000u64
    ) by (bit_vector) requires h2 < 0x0800_0000u64, h3 < 0x0800_0000u64;
    assert(a1 as nat == (h2 as nat) * 256nat + (c0 as nat) + (h3 as nat) * 0x0004_0000_0000nat);
    assert(a1 == t1 + c1 * 0x1000_0000_0000u64 && t1 < 0x1000_0000_0000u64 && c1 <= 0x2_0001u64)
        by (bit_vector)
        requires a1 < 0x2000_0009_0000_0000u64, c1 == (a1 >> 44u64), t1 == (a1 & 0x0fff_ffff_ffffu64);

    assert(h4 << 16u64 == h4 * 65536u64 && h4 * 65536u64 < 0x0000_0800_0000_0000u64)
        by (bit_vector) requires h4 < 0x0800_0000u64;
    assert(a2 as nat == (h4 as nat) * 65536nat + (c1 as nat));
    assert(
        a2 == l2 + c2 * 0x0400_0000_0000u64 && l2 < 0x0400_0000_0000u64 && c2 <= 3u64
            && c2.wrapping_add(c2 << 2u64) == c2 * 5u64
    ) by (bit_vector)
        requires
            a2 < 0x0000_0800_0003_0000u64,
            c2 == (a2 >> 42u64),
            l2 == (a2 & (0x0fff_ffff_ffffu64 >> 2u64));

    assert(b0 as nat == (t0 as nat) + (c2 as nat) * 5nat);
    assert(b0 == l0 + c0b * 0x1000_0000_0000u64 && l0 < 0x1000_0000_0000u64 && c0b <= 1u64)
        by (bit_vector)
        requires
            b0 < 0x1000_0000_0010u64,
            c0b == (b0 >> 44u64),
            l0 == (b0 & 0x0fff_ffff_ffffu64);
    assert(l1 as nat == (t1 as nat) + (c0b as nat));

    // Prove eval5_u(h) == eval3_u(l0, l1, l2) + c2 * p
    assert(eval5_u(h0, h1, h2, h3, h4) == eval3_u(l0, l1, l2) + (c2 as int) * p) by {
        assert(b130() as int == p + 5int);
        assert(
            (h0 as int) + (h1 as int) * 0x0400_0000int
                + (h2 as int) * 0x0010_0000_0000_0000int
                + (h3 as int) * 0x4000_0000_0000_0000_0000int
                + (h4 as int) * 0x0100_0000_0000_0000_0000_0000_0000int
            == (a0 as int)
                + ((h2 as int) * 256int + (h3 as int) * 0x0004_0000_0000int) * (b44() as int)
                + ((h4 as int) * 65536int) * (b88() as int)
        ) by (nonlinear_arith)
            requires a0 as int == (h0 as int) + (h1 as int) * 0x0400_0000int;
        assert(eval3_u(l0, l1, l2) + (c2 as int) * (b130() as int)
            == eval3_u(t0, t1, l2) + (c2 as int) * 5int + (c2 as int) * (b130() as int));
    };
    assert(((eval3_u(l0, l1, l2)) + (c2 as int) * p) % p == eval3_u(l0, l1, l2) % p) by {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(c2 as int, eval3_u(l0, l1, l2), p);
    };
}

/// Split 16-byte message block `(rax, rdx)` plus `hibi << 16` into 3x(44,44,42)-bit limbs.
pub proof fn lemma_poly1305_block_msg_split(rax: u64, rdx: u64, hibi: u64)
    requires
        hibi <= 0x0100_0000u64,
    ensures
        ({
            let t0 = rax & 0xffff_ffffu64;
            let t1 = rax >> 32u64;
            let t2 = rdx & 0xffff_ffffu64;
            let t3 = rdx >> 32u64;
            let m0 = rax & 0x0fff_ffff_ffffu64;
            let m1 = ((rax >> 44u64) | (rdx << 20u64)) & 0x0fff_ffff_ffffu64;
            let m2 = (rdx >> 24u64).wrapping_add(hibi << 16u64);
            &&& hibi << 16u64 == hibi * 65536u64
            &&& (m0 as nat) < b44()
            &&& (m1 as nat) < b44()
            &&& (m2 as nat) < 0x0200_0000_0000nat
            &&& (rdx >> 24u64) + (hibi << 16u64) < 0x0200_0000_0000u64
            &&& eval3_u(m0, m1, m2)
                == (t0 as int)
                    + (t1 as int) * 0x1_0000_0000int
                    + (t2 as int) * 0x1_0000_0000_0000_0000int
                    + (t3 as int) * 0x1_0000_0000_0000_0000_0000_0000int
                    + (hibi as int) * spec_poly1305_b4()
        }),
{
    let t0 = rax & 0xffff_ffffu64;
    let t1 = rax >> 32u64;
    let t2 = rdx & 0xffff_ffffu64;
    let t3 = rdx >> 32u64;
    let m0 = rax & 0x0fff_ffff_ffffu64;
    let m1 = ((rax >> 44u64) | (rdx << 20u64)) & 0x0fff_ffff_ffffu64;
    let m2 = (rdx >> 24u64).wrapping_add(hibi << 16u64);
    assert(
        rax == t0 + (t1 << 32u64)
            && rdx == t2 + (t3 << 32u64)
            && (t1 << 32u64) == t1 * 0x1_0000_0000u64
            && (t3 << 32u64) == t3 * 0x1_0000_0000u64
            && rax == m0 + ((rax >> 44u64) * 0x1000_0000_0000u64)
            && rdx == (rdx & 0xff_ffffu64) + ((rdx >> 24u64) * 0x0100_0000u64)
            && m1 == (rax >> 44u64) + ((rdx & 0xff_ffffu64) * 0x10_0000u64)
            && m0 < 0x1000_0000_0000u64
            && m1 < 0x1000_0000_0000u64
            && (rdx >> 24u64) < 0x0100_0000_0000u64
            && (hibi << 16u64) == hibi * 65536u64
            && (hibi << 16u64) <= 0x0100_0000_0000u64
    ) by (bit_vector)
        requires
            hibi <= 0x0100_0000u64,
            t0 == (rax & 0xffff_ffffu64),
            t1 == (rax >> 32u64),
            t2 == (rdx & 0xffff_ffffu64),
            t3 == (rdx >> 32u64),
            m0 == (rax & 0x0fff_ffff_ffffu64),
            m1 == (((rax >> 44u64) | (rdx << 20u64)) & 0x0fff_ffff_ffffu64),
            m2 == ((rdx >> 24u64).wrapping_add(hibi << 16u64));
    assert(eval3_u(m0, m1, m2)
        == (rax as int) + (rdx as int) * (b64() as int) + (hibi as int) * spec_poly1305_b4()) by {
        assert((b44() as int) * 0x10_0000int == b64() as int) by (compute_only);
        assert((b88() as int) == 0x0100_0000int * (b64() as int)) by (compute_only);
        assert(65536int * (b88() as int) == spec_poly1305_b4()) by (compute_only);
        assert(
            (m0 as int)
                + ((rax >> 44u64) as int + (rdx & 0xff_ffffu64) as int * 0x10_0000int) * (b44() as int)
                + ((rdx >> 24u64) as int + (hibi as int) * 65536int) * (b88() as int)
            == ((m0 as int) + (rax >> 44u64) as int * (b44() as int))
                + ((rdx & 0xff_ffffu64) as int + (rdx >> 24u64) as int * 0x0100_0000int) * (b64() as int)
                + (hibi as int) * spec_poly1305_b4()
        ) by (nonlinear_arith)
            requires
                (b44() as int) * 0x10_0000int == b64() as int,
                (b88() as int) == 0x0100_0000int * (b64() as int),
                65536int * (b88() as int) == spec_poly1305_b4();
    };
    assert((rax as int) + (rdx as int) * (b64() as int)
        == (t0 as int)
            + (t1 as int) * 0x1_0000_0000int
            + (t2 as int) * 0x1_0000_0000_0000_0000int
            + (t3 as int) * 0x1_0000_0000_0000_0000_0000_0000int) by (nonlinear_arith)
        requires
            rax as int == (t0 as int) + (t1 as int) * 0x1_0000_0000int,
            rdx as int == (t2 as int) + (t3 as int) * 0x1_0000_0000int,
            b64() as int == 0x1_0000_0000_0000_0000int;
}

proof fn lemma_expand_3x3(
    a0: int, a1: int, a2: int, r0: int, r1: int, r2: int,
    b44: int, b88: int, b130: int,
)
    requires
        b44 * b44 == b88,
        b44 * b88 == 4int * b130,
        b88 * b88 == 4int * b130 * b44,
    ensures
        (a0 + a1 * b44 + a2 * b88) * (r0 + r1 * b44 + r2 * b88)
            == (a0 * r0)
                + (a0 * r1 + a1 * r0) * b44
                + (a0 * r2 + a1 * r1 + a2 * r0) * b88
                + (a1 * r2 + a2 * r1) * (4int * b130)
                + (a2 * r2) * (4int * b130 * b44),
{
    let rv = r0 + r1 * b44 + r2 * b88;
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(rv, a0 + a1 * b44, a2 * b88);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(rv, a0, a1 * b44);
    lemma_mul_is_distributive_add(a0, r0 + r1 * b44, r2 * b88);
    lemma_mul_is_distributive_add(a0, r0, r1 * b44);
    lemma_mul_is_associative(a0, r1, b44);
    lemma_mul_is_associative(a0, r2, b88);
    lemma_mul_is_distributive_add(a1 * b44, r0 + r1 * b44, r2 * b88);
    lemma_mul_is_distributive_add(a1 * b44, r0, r1 * b44);
    lemma_mul_is_commutative(a1 * b44, r0);
    lemma_mul_is_associative(r0, a1, b44);
    lemma_mul_is_commutative(r0, a1);
    lemma_mul_is_associative(a1, b44, r1 * b44);
    lemma_mul_is_commutative(b44, r1 * b44);
    lemma_mul_is_associative(r1, b44, b44);
    lemma_mul_is_associative(a1, r1, b88);
    lemma_mul_is_associative(a1, b44, r2 * b88);
    lemma_mul_is_commutative(b44, r2 * b88);
    lemma_mul_is_associative(r2, b88, b44);
    lemma_mul_is_commutative(b88, b44);
    lemma_mul_is_associative(a1, r2, 4int * b130);
    lemma_mul_is_distributive_add(a2 * b88, r0 + r1 * b44, r2 * b88);
    lemma_mul_is_distributive_add(a2 * b88, r0, r1 * b44);
    lemma_mul_is_commutative(a2 * b88, r0);
    lemma_mul_is_associative(r0, a2, b88);
    lemma_mul_is_commutative(r0, a2);
    lemma_mul_is_associative(a2, b88, r1 * b44);
    lemma_mul_is_commutative(b88, r1 * b44);
    lemma_mul_is_associative(r1, b44, b88);
    lemma_mul_is_associative(a2, r1, 4int * b130);
    lemma_mul_is_associative(a2, b88, r2 * b88);
    lemma_mul_is_commutative(b88, r2 * b88);
    lemma_mul_is_associative(r2, b88, b88);
    lemma_mul_is_associative(a2, r2, 4int * b130 * b44);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b44, a0 * r1, a1 * r0);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b88, a0 * r2 + a1 * r1, a2 * r0);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b88, a0 * r2, a1 * r1);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(4int * b130, a1 * r2, a2 * r1);
}

/// Core 3x3 schoolbook multiply-and-reduce identity modulo `p = 2^130 - 5`.
pub proof fn lemma_poly1305_mul3_mod_math(
    a0: u64, a1: u64, a2: u64,
    r0: u64, r1: u64, r2: u64,
    s0: nat, s1: nat, s2: nat,
    t0: u64, t1: u64, nl2: u64,
    c0: nat, c1: nat, c2: nat,
    nl0: u64, nl1: u64, c_last: u64,
)
    requires
        (a0 as nat) < 2nat * b44(),
        (a1 as nat) < 2nat * b44() + 128nat,
        (a2 as nat) < 2nat * b42(),
        (r0 as nat) < b44(),
        (r1 as nat) < b44(),
        (r2 as nat) < b42(),
        s0 == (a0 as nat) * (r0 as nat)
            + (a1 as nat) * (20nat * (r2 as nat))
            + (a2 as nat) * (20nat * (r1 as nat)),
        t0 as nat == s0 % b44(),
        c0 == s0 / b44(),
        s1 == c0
            + (a0 as nat) * (r1 as nat)
            + (a1 as nat) * (r0 as nat)
            + (a2 as nat) * (20nat * (r2 as nat)),
        t1 as nat == s1 % b44(),
        c1 == s1 / b44(),
        s2 == c1
            + (a0 as nat) * (r2 as nat)
            + (a1 as nat) * (r1 as nat)
            + (a2 as nat) * (r0 as nat),
        nl2 as nat == s2 % b42(),
        c2 == s2 / b42(),
        (t0 as nat) + 5nat * c2 == (nl0 as nat) + (c_last as nat) * b44(),
        (nl0 as nat) < b44(),
        (nl1 as nat) == (t1 as nat) + (c_last as nat),
    ensures
        s0 < b64() * b64(),
        s1 < b64() * b64(),
        s2 < b64() * b64(),
        (nl0 as nat) < b44(),
        (nl1 as nat) < b44() + 128nat,
        (nl2 as nat) < b42(),
        eval3_u(nl0, nl1, nl2) % (spec_poly1305_p() as int)
            == (eval3_u(a0, a1, a2) * eval3_u(r0, r1, r2)) % (spec_poly1305_p() as int),
{
    lemma_poly1305_p_rels();
    let p = spec_poly1305_p() as int;
    // Upper bounds on s0, s1, s2 and carries
    assert(s0 < 44nat * b88() && c0 < 44nat * b44() && s0 < b64() * b64()) by {
        assert(b44() * b44() == b88());
        assert(44nat * b88() < b64() * b64()) by (compute_only);
        assert((a0 as nat) * (r0 as nat) < 2nat * b88()) by (nonlinear_arith)
            requires (a0 as nat) < 2nat * b44(), (r0 as nat) < b44(), b44() * b44() == b88();
        assert((a1 as nat) * (20nat * (r2 as nat)) < 20nat * b88()) by (nonlinear_arith)
            requires (a1 as nat) < 2nat * b44() + 128nat, (r2 as nat) < b42(),
                b44() == 4nat * b42(), b44() * b44() == b88(), b44() > 1000nat;
        assert((a2 as nat) * (20nat * (r1 as nat)) < 20nat * b88()) by (nonlinear_arith)
            requires (a2 as nat) < 2nat * b42(), (r1 as nat) < b44(),
                b44() == 4nat * b42(), b44() * b44() == b88();
        assert(s0 / b44() < 44nat * b44()) by (nonlinear_arith)
            requires s0 < 44nat * b88(), b44() * b44() == b88(), b44() > 0;
    };
    assert(s1 < 12nat * b88() && c1 < 12nat * b44() && s1 < b64() * b64()) by {
        assert(12nat * b88() < b64() * b64()) by (compute_only);
        assert((a0 as nat) * (r1 as nat) < 2nat * b88()) by (nonlinear_arith)
            requires (a0 as nat) < 2nat * b44(), (r1 as nat) < b44(), b44() * b44() == b88();
        assert((a1 as nat) * (r0 as nat) < 3nat * b88()) by (nonlinear_arith)
            requires (a1 as nat) < 2nat * b44() + 128nat, (r0 as nat) < b44(),
                b44() * b44() == b88(), b44() > 1000nat;
        assert((a2 as nat) * (20nat * (r2 as nat)) < 4nat * b88()) by (nonlinear_arith)
            requires (a2 as nat) < 2nat * b42(), (r2 as nat) < b42(),
                b44() == 4nat * b42(), b44() * b44() == b88();
        assert(44nat * b44() < b88()) by (compute_only);
        assert(c0 < b88());
        assert(s1 / b44() < 12nat * b44()) by (nonlinear_arith)
            requires s1 < 12nat * b88(), b44() * b44() == b88(), b44() > 0;
    };
    assert(s2 < 6nat * b88() && c2 < 24nat * b44() && s2 < b64() * b64()) by {
        assert(6nat * b88() < b64() * b64()) by (compute_only);
        assert((a0 as nat) * (r2 as nat) < b88()) by (nonlinear_arith)
            requires (a0 as nat) < 2nat * b44(), (r2 as nat) < b42(),
                b44() == 4nat * b42(), b44() * b44() == b88();
        assert((a1 as nat) * (r1 as nat) < 3nat * b88()) by (nonlinear_arith)
            requires (a1 as nat) < 2nat * b44() + 128nat, (r1 as nat) < b44(),
                b44() * b44() == b88(), b44() > 1000nat;
        assert((a2 as nat) * (r0 as nat) < b88()) by (nonlinear_arith)
            requires (a2 as nat) < 2nat * b42(), (r0 as nat) < b44(),
                b44() == 4nat * b42(), b44() * b44() == b88();
        assert(12nat * b44() < b88()) by (compute_only);
        assert(c1 < b88());
        assert(s2 / b42() < 24nat * b44()) by (nonlinear_arith)
            requires s2 < 6nat * b88(), b44() * b44() == b88(), b44() == 4nat * b42(), b42() > 0;
    };
    assert((c_last as nat) < 128nat && (nl1 as nat) < b44() + 128nat) by {
        assert((t0 as nat) < b44());
        assert((t1 as nat) < b44());
        assert(5nat * c2 < 120nat * b44());
        assert((c_last as nat) < 128nat) by (nonlinear_arith)
            requires
                (t0 as nat) < b44(),
                5nat * c2 < 120nat * b44(),
                (t0 as nat) + 5nat * c2 == (nl0 as nat) + (c_last as nat) * b44(),
                b44() > 0;
    };

    // Exact algebraic identity:
    //   eval3_u(a) * eval3_u(r)
    //     = s0 + s1*b44 + s2*b88 + (a1*r2 + a2*r1)*p*4 + a2*r2*p*4*b44
    //       - c0*b44 - c1*b88
    //   and s0 + s1*b44 + s2*b88 = t0 + t1*b44 + nl2*b88 + c2*b130 + c0*b44 + c1*b88
    //                            = eval3_u(nl0, nl1, nl2) + c2*p
    let a_val = eval3_u(a0, a1, a2);
    let r_val = eval3_u(r0, r1, r2);
    let k_p: int =
        (c2 as int)
        + 4int * ((a1 as int) * (r2 as int) + (a2 as int) * (r1 as int))
        + 4int * (b44() as int) * ((a2 as int) * (r2 as int));
    assert(a_val * r_val == eval3_u(nl0, nl1, nl2) + k_p * p) by {
        assert((b44() as int) * (b44() as int) == b88() as int);
        assert((b44() as int) * (b88() as int) == 4int * (b130() as int));
        assert((b88() as int) * (b88() as int) == 4int * (b130() as int) * (b44() as int));
        assert((b42() as int) * (b88() as int) == b130() as int);
        assert((b130() as int) == p + 5int);
        assert(s0 as int == (t0 as int) + (c0 as int) * (b44() as int));
        assert(s1 as int == (t1 as int) + (c1 as int) * (b44() as int));
        assert(s2 as int == (nl2 as int) + (c2 as int) * (b42() as int));
        assert(
            (s0 as int) + (s1 as int) * (b44() as int) + (s2 as int) * (b88() as int)
                - (c0 as int) * (b44() as int) - (c1 as int) * (b88() as int)
            == eval3_u(nl0, nl1, nl2) + (c2 as int) * p
        ) by {
            assert((t0 as int) + 5int * (c2 as int) == (nl0 as int) + (c_last as int) * (b44() as int));
            assert(nl1 as int == (t1 as int) + (c_last as int));
            assert((s1 as int) * (b44() as int) == (t1 as int) * (b44() as int) + (c1 as int) * (b88() as int))
                by (nonlinear_arith)
                requires s1 as int == (t1 as int) + (c1 as int) * (b44() as int),
                    (b44() as int) * (b44() as int) == b88() as int;
            assert((s2 as int) * (b88() as int) == (nl2 as int) * (b88() as int) + (c2 as int) * (b130() as int))
                by (nonlinear_arith)
                requires s2 as int == (nl2 as int) + (c2 as int) * (b42() as int),
                    (b42() as int) * (b88() as int) == b130() as int;
            assert((c2 as int) * (b130() as int) == (c2 as int) * p + 5int * (c2 as int))
                by (nonlinear_arith)
                requires (b130() as int) == p + 5int;
        };
        let d0: int = (a0 as int) * (r0 as int);
        let d1: int = (a0 as int) * (r1 as int) + (a1 as int) * (r0 as int);
        let d2: int = (a0 as int) * (r2 as int) + (a1 as int) * (r1 as int) + (a2 as int) * (r0 as int);
        let d3: int = (a1 as int) * (r2 as int) + (a2 as int) * (r1 as int);
        let d4: int = (a2 as int) * (r2 as int);
        let b44_i: int = b44() as int;
        let b88_i: int = b88() as int;
        let b130_i: int = b130() as int;
        lemma_expand_3x3(a0 as int, a1 as int, a2 as int, r0 as int, r1 as int, r2 as int, b44_i, b88_i, b130_i);
        assert(
            (s0 as int) + (s1 as int) * b44_i + (s2 as int) * b88_i
                - (c0 as int) * b44_i - (c1 as int) * b88_i
            == d0 + 20int * d3 + d1 * b44_i + 20int * d4 * b44_i + d2 * b88_i
        ) by {
            assert(s0 as int == d0 + 20int * d3) by (nonlinear_arith)
                requires s0 as int == (a0 as int) * (r0 as int)
                    + (a1 as int) * (20int * (r2 as int))
                    + (a2 as int) * (20int * (r1 as int)),
                    d0 == (a0 as int) * (r0 as int),
                    d3 == (a1 as int) * (r2 as int) + (a2 as int) * (r1 as int);
            assert(s1 as int == (c0 as int) + d1 + 20int * d4) by (nonlinear_arith)
                requires s1 as int == (c0 as int) + (a0 as int) * (r1 as int)
                    + (a1 as int) * (r0 as int)
                    + (a2 as int) * (20int * (r2 as int)),
                    d1 == (a0 as int) * (r1 as int) + (a1 as int) * (r0 as int),
                    d4 == (a2 as int) * (r2 as int);
            assert(s2 as int == (c1 as int) + d2);
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b44_i, (c0 as int) + d1, 20int * d4);
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b44_i, c0 as int, d1);
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b88_i, c1 as int, d2);
        };
        assert(
            d3 * (4int * b130_i) == 20int * d3 + 4int * d3 * p
                && d4 * (4int * b130_i * b44_i)
                    == 20int * d4 * b44_i + 4int * b44_i * d4 * p
        ) by (nonlinear_arith) requires b130_i == p + 5int;
        assert(k_p * p == (c2 as int) * p + 4int * d3 * p + 4int * b44_i * d4 * p) by (nonlinear_arith)
            requires k_p == (c2 as int) + 4int * d3 + 4int * b44_i * d4;
    };
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(k_p, eval3_u(nl0, nl1, nl2), p);
}

/// Final carry reduction `[182..197]`: reduces `(l0 < b44, l1 < b44+128, l2 < b42)` to
/// `(fl0 < b44, fl1 <= b44, fl2 < b42)` preserving value modulo `p = 2^130 - 5`.
pub proof fn lemma_poly1305_final_reduce(l0: u64, l1: u64, l2: u64)
    requires
        (l0 as nat) < b44(),
        (l1 as nat) < b44() + 128nat,
        (l2 as nat) < b42(),
    ensures
        ({
            let c1 = l1 >> 44u64;
            let t1 = l1 & 0x0fff_ffff_ffffu64;
            let a2 = l2.wrapping_add(c1);
            let c2 = a2 >> 42u64;
            let fl2 = a2 & (0x0fff_ffff_ffffu64 >> 2u64);
            let a0 = l0.wrapping_add(c2.wrapping_add(c2 << 2u64));
            let c0 = a0 >> 44u64;
            let fl0 = a0 & 0x0fff_ffff_ffffu64;
            let fl1 = t1.wrapping_add(c0);
            &&& c1 <= 1u64
            &&& c2 <= 1u64
            &&& c0 <= 1u64
            &&& (l2 as nat) + (c1 as nat) < b64()
            &&& (l0 as nat) + (c2 as nat) * 5nat < b64()
            &&& (t1 as nat) + (c0 as nat) < b64()
            &&& (fl0 as nat) < b44()
            &&& (fl1 as nat) <= b44()
            &&& (fl1 as nat) == b44() ==> fl2 == 0u64
            &&& (fl2 as nat) < b42()
            &&& eval3_u(fl0, fl1, fl2) % (spec_poly1305_p() as int)
                == eval3_u(l0, l1, l2) % (spec_poly1305_p() as int)
        }),
{
    lemma_poly1305_p_rels();
    let p = spec_poly1305_p() as int;
    let c1 = l1 >> 44u64;
    let t1 = l1 & 0x0fff_ffff_ffffu64;
    let a2 = l2.wrapping_add(c1);
    let c2 = a2 >> 42u64;
    let fl2 = a2 & (0x0fff_ffff_ffffu64 >> 2u64);
    let a0 = l0.wrapping_add(c2.wrapping_add(c2 << 2u64));
    let c0 = a0 >> 44u64;
    let fl0 = a0 & 0x0fff_ffff_ffffu64;
    let fl1 = t1.wrapping_add(c0);

    assert(c1 <= 1u64 && t1 < 0x1000_0000_0000u64 && l1 == t1 + c1 * 0x1000_0000_0000u64)
        by (bit_vector)
        requires l1 < 0x1000_0000_0080u64, c1 == (l1 >> 44u64), t1 == (l1 & 0x0fff_ffff_ffffu64);
    assert(a2 as nat == (l2 as nat) + (c1 as nat));
    assert(
        c2 <= 1u64 && fl2 < 0x0400_0000_0000u64 && a2 == fl2 + c2 * 0x0400_0000_0000u64
            && c2.wrapping_add(c2 << 2u64) == c2 * 5u64
    ) by (bit_vector)
        requires
            a2 <= 0x0400_0000_0000u64,
            c2 == (a2 >> 42u64),
            fl2 == (a2 & (0x0fff_ffff_ffffu64 >> 2u64));
    assert(a0 as nat == (l0 as nat) + (c2 as nat) * 5nat);
    assert(c0 <= 1u64 && fl0 < 0x1000_0000_0000u64 && a0 == fl0 + c0 * 0x1000_0000_0000u64)
        by (bit_vector)
        requires a0 <= 0x1000_0000_0004u64, c0 == (a0 >> 44u64), fl0 == (a0 & 0x0fff_ffff_ffffu64);
    assert(fl1 as nat == (t1 as nat) + (c0 as nat));
    assert(eval3_u(l0, l1, l2) == eval3_u(fl0, fl1, fl2) + (c2 as int) * p) by {
        assert(b130() as int == p + 5int);
        assert((b44() as int) * (b44() as int) == b88() as int);
        assert((b42() as int) * (b88() as int) == b130() as int);
        assert((c2 as int) * (b130() as int) == (c2 as int) * p + 5int * (c2 as int))
            by (nonlinear_arith) requires (b130() as int) == p + 5int;
    };
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(c2 as int, eval3_u(fl0, fl1, fl2), p);
}

/// Unpack `[199..222]`: converts 3 limbs `(fl0 < b44, fl1 <= b44, fl2 < b42)` to 5x26-bit limbs.
pub proof fn lemma_poly1305_unpack_5(fl0: u64, fl1: u64, fl2: u64)
    requires
        (fl0 as nat) < b44(),
        (fl1 as nat) <= b44(),
        (fl1 as nat) == b44() ==> fl2 == 0u64,
        (fl2 as nat) < b42(),
    ensures
        ({
            let o0 = fl0 & 0x03ff_ffffu64;
            let o1 = (fl0 >> 26u64) | ((fl1 & 0xffu64) << 18u64);
            let o2 = (fl1 >> 8u64) & 0x03ff_ffffu64;
            let o3 = (fl1 >> 34u64).wrapping_add((fl2 & 0xffffu64) << 10u64);
            let o4 = fl2 >> 16u64;
            &&& o0 < 0x0400_0000u64
            &&& o1 < 0x0400_0000u64
            &&& o2 < 0x0400_0000u64
            &&& o3 < 0x0400_0000u64
            &&& o4 < 0x0400_0000u64
            &&& eval5_u(o0, o1, o2, o3, o4) == eval3_u(fl0, fl1, fl2)
        }),
{
    let o0 = fl0 & 0x03ff_ffffu64;
    let o1 = (fl0 >> 26u64) | ((fl1 & 0xffu64) << 18u64);
    let o2 = (fl1 >> 8u64) & 0x03ff_ffffu64;
    let o3 = (fl1 >> 34u64).wrapping_add((fl2 & 0xffffu64) << 10u64);
    let o4 = fl2 >> 16u64;
    assert(
        o0 < 0x0400_0000u64
            && o1 < 0x0400_0000u64
            && o2 < 0x0400_0000u64
            && o3 < 0x0400_0000u64
            && o4 < 0x0400_0000u64
            && fl0 == o0 + (fl0 >> 26u64) * 0x0400_0000u64
            && o1 == (fl0 >> 26u64) + (fl1 & 0xffu64) * 0x0004_0000u64
            && fl1 == (fl1 & 0xffu64) + o2 * 256u64 + (fl1 >> 34u64) * 0x0004_0000_0000u64
            && o3 == (fl1 >> 34u64) + (fl2 & 0xffffu64) * 1024u64
            && fl2 == (fl2 & 0xffffu64) + o4 * 65536u64
    ) by (bit_vector)
        requires
            fl0 < 0x1000_0000_0000u64,
            fl1 <= 0x1000_0000_0000u64,
            fl1 < 0x1000_0000_0000u64 || fl2 == 0u64,
            fl2 < 0x0400_0000_0000u64,
            o0 == (fl0 & 0x03ff_ffffu64),
            o1 == ((fl0 >> 26u64) | ((fl1 & 0xffu64) << 18u64)),
            o2 == ((fl1 >> 8u64) & 0x03ff_ffffu64),
            o3 == ((fl1 >> 34u64).wrapping_add((fl2 & 0xffffu64) << 10u64)),
            o4 == (fl2 >> 16u64);
    assert(eval5_u(o0, o1, o2, o3, o4) == eval3_u(fl0, fl1, fl2)) by {
        assert(
            (o0 as int)
                + ((fl0 >> 26u64) as int + (fl1 & 0xffu64) as int * 0x0004_0000int) * 0x0400_0000int
                + (o2 as int) * 0x0010_0000_0000_0000int
                + ((fl1 >> 34u64) as int + (fl2 & 0xffffu64) as int * 1024int) * 0x4000_0000_0000_0000_0000int
                + (o4 as int) * 0x0100_0000_0000_0000_0000_0000_0000int
            == ((o0 as int) + (fl0 >> 26u64) as int * 0x0400_0000int)
                + ((fl1 & 0xffu64) as int + (o2 as int) * 256int + (fl1 >> 34u64) as int * 0x0004_0000_0000int) * (b44() as int)
                + ((fl2 & 0xffffu64) as int + (o4 as int) * 65536int) * (b88() as int)
        ) by (nonlinear_arith);
    };
}

/// Congruence helper: `(a % p == b % p) ==> ((a + x) * r) % p == ((b + x) * r) % p`.
pub proof fn lemma_poly1305_step_congr(a: int, b: int, x: int, r: int)
    requires
        a % (spec_poly1305_p() as int) == b % (spec_poly1305_p() as int),
    ensures
        ((a + x) * r) % (spec_poly1305_p() as int) == ((b + x) * r) % (spec_poly1305_p() as int),
{
    let p = spec_poly1305_p() as int;
    assert(p > 0) by { lemma_poly1305_p_rels(); };
    lemma_add_mod_noop(a, x, p);
    lemma_add_mod_noop(b, x, p);
    assert((a + x) % p == (b + x) % p);
    lemma_mul_mod_noop(a + x, r, p);
    lemma_mul_mod_noop(b + x, r, p);
}

/// 64-bit `shrd(lo, hi, 44)` and `shrd(lo, hi, 42)` arithmetic facts.
pub proof fn lemma_shrd_44_42_math(lo: u64, hi: u64)
    ensures
        (((lo >> 44u64) | (hi << 20u64)) as nat) * b44() + ((lo & 0x0fff_ffff_ffffu64) as nat)
            == (lo as nat) + (hi as nat) * b64()
            || (hi as nat) >= b44(),
        (((lo >> 42u64) | (hi << 22u64)) as nat) * b42() + ((lo & 0x03ff_ffff_ffffu64) as nat)
            == (lo as nat) + (hi as nat) * b64()
            || (hi as nat) >= b42(),
{
    assert(
        hi >= 0x1000_0000_0000u64
            || ((((lo >> 44u64) | (hi << 20u64)) == (lo >> 44u64) + hi * 0x10_0000u64)
                && (lo == (lo & 0x0fff_ffff_ffffu64) + (lo >> 44u64) * 0x1000_0000_0000u64))
    ) by (bit_vector);
    assert(
        hi >= 0x0400_0000_0000u64
            || ((((lo >> 42u64) | (hi << 22u64)) == (lo >> 42u64) + hi * 0x40_0000u64)
                && (lo == (lo & 0x03ff_ffff_ffffu64) + (lo >> 42u64) * 0x0400_0000_0000u64))
    ) by (bit_vector);
    if hi < 0x1000_0000_0000u64 {
        assert((0x10_0000nat) * b44() == b64()) by (compute_only);
        assert(((lo >> 44u64) as nat + (hi as nat) * 0x10_0000nat) * b44()
            == (lo >> 44u64) as nat * b44() + (hi as nat) * b64()) by (nonlinear_arith)
            requires (0x10_0000nat) * b44() == b64();
    }
    if hi < 0x0400_0000_0000u64 {
        assert((0x40_0000nat) * b42() == b64()) by (compute_only);
        assert(((lo >> 42u64) as nat + (hi as nat) * 0x40_0000nat) * b42()
            == (lo >> 42u64) as nat * b42() + (hi as nat) * b64()) by (nonlinear_arith)
            requires (0x40_0000nat) * b42() == b64();
    }
}

} // verus!
