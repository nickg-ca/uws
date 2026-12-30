//! Pure mathematical CIOS Montgomery multiplication lemmas for 6×64-bit P-384 arithmetic.

use vstd::prelude::*;

verus! {

use uws_tls::p384::arith::{pow_384, pow_64, spec_u384x64_val, U384x64};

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

pub open spec fn val6(l0: u64, l1: u64, l2: u64, l3: u64, l4: u64, l5: u64) -> nat {
    (l0 as nat)
        + (l1 as nat) * p64()
        + (l2 as nat) * p128()
        + (l3 as nat) * p192()
        + (l4 as nat) * p256()
        + (l5 as nat) * p320()
}

pub open spec fn val7(l0: u64, l1: u64, l2: u64, l3: u64, l4: u64, l5: u64, l6: u64) -> nat {
    val6(l0, l1, l2, l3, l4, l5) + (l6 as nat) * p384()
}

pub open spec fn val8(l0: u64, l1: u64, l2: u64, l3: u64, l4: u64, l5: u64, l6: u64, l7: u64) -> nat {
    val7(l0, l1, l2, l3, l4, l5, l6) + (l7 as nat) * p448()
}

pub proof fn lemma_p384_pow_rels()
    ensures
        p64() == pow_64(),
        p384() == pow_384(),
        p128() == p64() * p64(),
        p192() == p64() * p128(),
        p256() == p64() * p192(),
        p320() == p64() * p256(),
        p384() == p64() * p320(),
        p448() == p64() * p384(),
        p384() == p64() * p64() * p64() * p64() * p64() * p64(),
{
    assert(p64() == pow_64()) by (compute_only);
    assert(p384() == pow_384()) by (compute_only);
    assert(p128() == p64() * p64()) by (compute_only);
    assert(p192() == p64() * p128()) by (compute_only);
    assert(p256() == p64() * p192()) by (compute_only);
    assert(p320() == p64() * p256()) by (compute_only);
    assert(p384() == p64() * p320()) by (compute_only);
    assert(p448() == p64() * p384()) by (compute_only);
    assert(p384() == p64() * p64() * p64() * p64() * p64() * p64()) by (compute_only);
}

/// Core CIOS reduction divisibility lemma:
/// if `(m0 * m0_inv + 1) % 2^64 == 0` and `q = (u0 * m0_inv) % 2^64`,
/// then `(u0 + q * m0) % 2^64 == 0`.
pub proof fn lemma_cios_q_cancels_low(u0: u64, m0: u64, m0_inv: u64, q: u64)
    requires
        ((m0 as nat) * (m0_inv as nat) + 1) % p64() == 0,
        (q as nat) == ((u0 as nat) * (m0_inv as nat)) % p64(),
    ensures
        ((u0 as nat) + (q as nat) * (m0 as nat)) % p64() == 0,
{
    let base = p64() as int;
    assert(base > 0);
    let q_int = q as int;
    let prod = (u0 as int) * (m0_inv as int);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(prod, m0 as int, base);
    assert((q_int * (m0 as int)) % base == (prod * (m0 as int)) % base) by {
        assert(q_int == prod % base);
    };
    assert(prod * (m0 as int) == (u0 as int) * ((m0 as int) * (m0_inv as int))) by (nonlinear_arith)
        requires prod == (u0 as int) * (m0_inv as int);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(u0 as int, q_int * (m0 as int), base);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(u0 as int, (u0 as int) * ((m0 as int) * (m0_inv as int)), base);
    assert((u0 as int) + (u0 as int) * ((m0 as int) * (m0_inv as int))
        == (u0 as int) * ((m0 as int) * (m0_inv as int) + 1)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(u0 as int, (m0 as int) * (m0_inv as int) + 1, base);
    assert(((u0 as int) + q_int * (m0 as int)) % base == 0);
}

/// Single CIOS round invariant & bound:
/// Given `t_in < 2 * m`, `b < m`, and `t_out * 2^64 == t_in + ai * b + q * m`:
/// - `t_out < 2 * m`
/// - `(t_out * r_pow_next) % m == (a_pref_next * b) % m` when `(t_in * r_pow) % m == (a_pref * b) % m`.
pub proof fn lemma_cios_round_invariant(
    t_in: nat,
    ai: u64,
    b: nat,
    q: u64,
    m: nat,
    t_out: nat,
    a_pref: nat,
    r_pow: nat,
)
    requires
        m > 0,
        t_out * p64() == t_in + (ai as nat) * b + (q as nat) * m,
        (t_in * r_pow) % m == (a_pref * b) % m,
    ensures
        (t_in < 2 * m && b < m) ==> t_out < 2 * m,
        (t_out * (r_pow * p64())) % m == ((a_pref + (ai as nat) * r_pow) * b) % m,
{
    if t_in < 2 * m && b < m {
        assert(t_out * p64() < 2 * m * p64()) by (nonlinear_arith)
            requires
                t_in < 2 * m,
                b < m,
                ai <= 0xffff_ffff_ffff_ffffu64,
                q <= 0xffff_ffff_ffff_ffffu64,
                t_out * p64() == t_in + (ai as nat) * b + (q as nat) * m;
        assert(t_out < 2 * m) by (nonlinear_arith)
            requires t_out * p64() < 2 * m * p64(), p64() > 0;
    }
    let lhs: int = (t_out as int) * ((r_pow as int) * (p64() as int));
    assert(lhs == ((t_out as int) * (p64() as int)) * (r_pow as int)) by (nonlinear_arith)
        requires lhs == (t_out as int) * ((r_pow as int) * (p64() as int));
    assert((t_out as int) * (p64() as int) == (t_in as int) + (ai as int) * (b as int) + (q as int) * (m as int));
    assert(lhs == (t_in as int) * (r_pow as int)
        + ((ai as int) * (r_pow as int)) * (b as int)
        + ((q as int) * (r_pow as int)) * (m as int)) by (nonlinear_arith)
        requires
            lhs == ((t_out as int) * (p64() as int)) * (r_pow as int),
            (t_out as int) * (p64() as int) == (t_in as int) + (ai as int) * (b as int) + (q as int) * (m as int);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        (q as int) * (r_pow as int),
        (t_in as int) * (r_pow as int) + ((ai as int) * (r_pow as int)) * (b as int),
        m as int,
    );
    vstd::arithmetic::div_mod::lemma_add_mod_noop(
        (t_in as int) * (r_pow as int),
        ((ai as int) * (r_pow as int)) * (b as int),
        m as int,
    );
    vstd::arithmetic::div_mod::lemma_add_mod_noop(
        (a_pref as int) * (b as int),
        ((ai as int) * (r_pow as int)) * (b as int),
        m as int,
    );
    assert((a_pref as int) * (b as int) + ((ai as int) * (r_pow as int)) * (b as int)
        == ((a_pref as int) + (ai as int) * (r_pow as int)) * (b as int)) by (nonlinear_arith);
}

/// Final conditional subtraction proof: given `t < 2 * m` and `m < 2^384`,
/// `if t >= m { t - m } else { t }` yields `out < m` and `out % m == t % m`.
pub proof fn lemma_cios_final_sub_math(t: nat, m: nat, diff: nat, borrow: bool)
    requires
        m > 0,
        m < p384(),
        t < 2 * m,
        diff + m == t + (if borrow { p448() } else { 0nat }),
        diff < p448(),
    ensures
        borrow <==> t < m,
        ({
            let out = if borrow { t } else { diff };
            out < m && out % m == t % m
        }),
{
    lemma_p384_pow_rels();
    assert(m < p448());
    assert(t < 2 * p384());
    assert(t < p448());
    if borrow {
        assert(t < m);
    } else {
        assert(t >= m);
        assert(diff == t - m);
        assert(diff < m);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-1int, t as int, m as int);
    }
}

/// Bridge from `val6` to `uws_tls::p384::arith::spec_u384x64_val`.
pub proof fn lemma_val6_eq_u384x64_val(a: U384x64)
    ensures
        val6(a[0], a[1], a[2], a[3], a[4], a[5]) == spec_u384x64_val(&a),
{
    assert(p64() == uws_tls::p384::arith::pow_64()
        && p128() == uws_tls::p384::arith::pow_128()
        && p192() == uws_tls::p384::arith::pow_192()
        && p256() == uws_tls::p384::arith::pow_256()
        && p320() == uws_tls::p384::arith::pow_320()) by (compute_only);
}

/// Every 6×64-bit integer fits strictly below `2^384`.
pub proof fn lemma_val6_lt_p384(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64)
    ensures
        val6(a0, a1, a2, a3, a4, a5) < p384(),
{
    lemma_p384_pow_rels();
    assert((a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128()
        + (a3 as nat) * p192() + (a4 as nat) * p256() + (a5 as nat) * p320() < p384())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            p320() == p64() * p256(), p384() == p64() * p320(),
            (a0 as nat) < p64() && (a1 as nat) < p64() && (a2 as nat) < p64()
                && (a3 as nat) < p64() && (a4 as nat) < p64() && (a5 as nat) < p64();
}

/// One dual-carry (`mulx`/`adcx`/`adox`) limb step:
/// `(r_j, t_{j+1}) + (cf_{j+1}, of_{j+1}) * 2^64 == (t_j, a_{j+1}) + k * x_j + (cf_j, of_j)`
/// scaled to a running sum `acc`.
proof fn lemma_muladd_step(
    k: u64, xj: u64, pl: u64, ph: u64,
    tj: u64, aj1: u64, rj: u64, tj1: u64,
    cfj: nat, ofj: nat, cfj1: nat, ofj1: nat,
    wt: nat,
)
    requires
        (pl as nat) + (ph as nat) * p64() == (k as nat) * (xj as nat),
        (rj as nat) + cfj1 * p64() == (tj as nat) + (pl as nat) + cfj,
        (tj1 as nat) + ofj1 * p64() == (aj1 as nat) + (ph as nat) + ofj,
    ensures
        ((rj as nat) + ((tj1 as nat) + cfj1 + ofj1 * p64()) * p64()) * wt
            == ((tj as nat) + (aj1 as nat) * p64() + cfj + ofj * p64() + (k as nat) * (xj as nat)) * wt,
{
    assert((rj as nat) + ((tj1 as nat) + cfj1 + ofj1 * p64()) * p64()
        == (tj as nat) + (aj1 as nat) * p64() + cfj + ofj * p64() + (k as nat) * (xj as nat))
        by (nonlinear_arith)
        requires
            (pl as nat) + (ph as nat) * p64() == (k as nat) * (xj as nat),
            (rj as nat) + cfj1 * p64() == (tj as nat) + (pl as nat) + cfj,
            (tj1 as nat) + ofj1 * p64() == (aj1 as nat) + (ph as nat) + ofj;
}

/// Reusable dual-carry (`mulx`/`adcx`/`adox`) 6-limb multiply-accumulate helper:
/// `val8(r0..r7) == val8(a0..a7) + k * val6(x0..x5)` with `cf_end == 0 && of_end == 0`,
/// given `val8(a0..a7) + k * val6(x0..x5) < 2^512`.
pub proof fn lemma_mul6_add_8(
    k: u64, x0: u64, x1: u64, x2: u64, x3: u64, x4: u64, x5: u64,
    a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64,
    p0l: u64, p0h: u64, p1l: u64, p1h: u64, p2l: u64, p2h: u64,
    p3l: u64, p3h: u64, p4l: u64, p4h: u64, p5l: u64, p5h: u64,
    t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t6: u64, t7: u64,
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64, r5: u64, r6: u64, r7: u64,
    cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, of3: nat,
    cf4: nat, of4: nat, cf5: nat, of5: nat, cf6: nat, of6: nat,
    cf7: nat, of7: nat, cf8: nat,
)
    requires
        val8(a0, a1, a2, a3, a4, a5, a6, a7) + (k as nat) * val6(x0, x1, x2, x3, x4, x5) < p448() * p64(),
        (p0l as nat) + (p0h as nat) * p64() == (k as nat) * (x0 as nat),
        (p1l as nat) + (p1h as nat) * p64() == (k as nat) * (x1 as nat),
        (p2l as nat) + (p2h as nat) * p64() == (k as nat) * (x2 as nat),
        (p3l as nat) + (p3h as nat) * p64() == (k as nat) * (x3 as nat),
        (p4l as nat) + (p4h as nat) * p64() == (k as nat) * (x4 as nat),
        (p5l as nat) + (p5h as nat) * p64() == (k as nat) * (x5 as nat),
        (r0 as nat) + cf1 * p64() == (a0 as nat) + (p0l as nat),
        (t1 as nat) + of1 * p64() == (a1 as nat) + (p0h as nat),
        (r1 as nat) + cf2 * p64() == (t1 as nat) + (p1l as nat) + cf1,
        (t2 as nat) + of2 * p64() == (a2 as nat) + (p1h as nat) + of1,
        (r2 as nat) + cf3 * p64() == (t2 as nat) + (p2l as nat) + cf2,
        (t3 as nat) + of3 * p64() == (a3 as nat) + (p2h as nat) + of2,
        (r3 as nat) + cf4 * p64() == (t3 as nat) + (p3l as nat) + cf3,
        (t4 as nat) + of4 * p64() == (a4 as nat) + (p3h as nat) + of3,
        (r4 as nat) + cf5 * p64() == (t4 as nat) + (p4l as nat) + cf4,
        (t5 as nat) + of5 * p64() == (a5 as nat) + (p4h as nat) + of4,
        (r5 as nat) + cf6 * p64() == (t5 as nat) + (p5l as nat) + cf5,
        (t6 as nat) + of6 * p64() == (a6 as nat) + (p5h as nat) + of5,
        (r6 as nat) + cf7 * p64() == (t6 as nat) + cf6,
        (t7 as nat) + of7 * p64() == (a7 as nat) + of6,
        (r7 as nat) + cf8 * p64() == (t7 as nat) + cf7,
    ensures
        of7 == 0nat,
        cf8 == 0nat,
        val8(r0, r1, r2, r3, r4, r5, r6, r7)
            == val8(a0, a1, a2, a3, a4, a5, a6, a7) + (k as nat) * val6(x0, x1, x2, x3, x4, x5),
{
    lemma_p384_pow_rels();
    let p_64 = p64(); let p_128 = p128(); let p_192 = p192();
    let p_256 = p256(); let p_320 = p320(); let p_384 = p384(); let p_448 = p448();
    assert(p384() * p64() == p448() && p384() * p128() == p448() * p64()
        && p320() * p64() == p384() && p320() * p128() == p448()
        && p256() * p64() == p320() && p256() * p128() == p384()
        && p192() * p64() == p256() && p192() * p128() == p320()
        && p128() * p64() == p192() && p128() * p128() == p256()) by (compute_only);
    // Purely 1-limb linear steps (zero blowup in Z3!).
    let e0: nat = (r0 as nat) + cf1 * p_64;
    let f1: nat = (t1 as nat) + of1 * p_64;
    lemma_muladd_step(k, x0, p0l, p0h, a0, a1, r0, t1, 0, 0, cf1, of1, 1);
    lemma_muladd_step(k, x1, p1l, p1h, t1, a2, r1, t2, cf1, of1, cf2, of2, p_64);
    lemma_muladd_step(k, x2, p2l, p2h, t2, a3, r2, t3, cf2, of2, cf3, of3, p_128);
    lemma_muladd_step(k, x3, p3l, p3h, t3, a4, r3, t4, cf3, of3, cf4, of4, p_192);
    lemma_muladd_step(k, x4, p4l, p4h, t4, a5, r4, t5, cf4, of4, cf5, of5, p_256);
    lemma_muladd_step(k, x5, p5l, p5h, t5, a6, r5, t6, cf5, of5, cf6, of6, p_320);
    assert((r6 as nat) + (r7 as nat) * p_64 + (of7 + cf8) * p_128
        == (t6 as nat) + (a7 as nat) * p_64 + cf6 + of6 * p_64)
        by (nonlinear_arith)
        requires
            p_128 == p_64 * p_64,
            (r6 as nat) + cf7 * p_64 == (t6 as nat) + cf6,
            (t7 as nat) + of7 * p_64 == (a7 as nat) + of6,
            (r7 as nat) + cf8 * p_64 == (t7 as nat) + cf7;
    assert((r0 as nat) + ((t1 as nat) + cf1 + of1 * p_64) * p_64
        == (a0 as nat) + (a1 as nat) * p_64 + (k as nat) * (x0 as nat));
    // Build the partial sums one limb at a time (each assertion is 1 trivial linear rewrite!).
    let s1: nat = (r0 as nat) + (r1 as nat) * p_64 + ((t2 as nat) + cf2 + of2 * p_64) * p_128;
    assert(s1 == (a0 as nat) + (a1 as nat) * p_64 + (a2 as nat) * p_128
        + (k as nat) * ((x0 as nat) + (x1 as nat) * p_64)) by {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(k as int, x0 as int, (x1 as int) * (p_64 as int));
        vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x1 as int, p_64 as int);
    };
    let s2: nat = (r0 as nat) + (r1 as nat) * p_64 + (r2 as nat) * p_128 + ((t3 as nat) + cf3 + of3 * p_64) * p_192;
    assert(s2 == (a0 as nat) + (a1 as nat) * p_64 + (a2 as nat) * p_128 + (a3 as nat) * p_192
        + (k as nat) * ((x0 as nat) + (x1 as nat) * p_64 + (x2 as nat) * p_128)) by {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(
            k as int,
            (x0 as int) + (x1 as int) * (p_64 as int),
            (x2 as int) * (p_128 as int),
        );
        vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x2 as int, p_128 as int);
    };
    let s3: nat = (r0 as nat) + (r1 as nat) * p_64 + (r2 as nat) * p_128 + (r3 as nat) * p_192
        + ((t4 as nat) + cf4 + of4 * p_64) * p_256;
    assert(s3 == (a0 as nat) + (a1 as nat) * p_64 + (a2 as nat) * p_128 + (a3 as nat) * p_192 + (a4 as nat) * p_256
        + (k as nat) * ((x0 as nat) + (x1 as nat) * p_64 + (x2 as nat) * p_128 + (x3 as nat) * p_192)) by {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(
            k as int,
            (x0 as int) + (x1 as int) * (p_64 as int) + (x2 as int) * (p_128 as int),
            (x3 as int) * (p_192 as int),
        );
        vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x3 as int, p_192 as int);
    };
    let s4: nat = (r0 as nat) + (r1 as nat) * p_64 + (r2 as nat) * p_128 + (r3 as nat) * p_192 + (r4 as nat) * p_256
        + ((t5 as nat) + cf5 + of5 * p_64) * p_320;
    assert(s4 == (a0 as nat) + (a1 as nat) * p_64 + (a2 as nat) * p_128 + (a3 as nat) * p_192 + (a4 as nat) * p_256 + (a5 as nat) * p_320
        + (k as nat) * ((x0 as nat) + (x1 as nat) * p_64 + (x2 as nat) * p_128 + (x3 as nat) * p_192 + (x4 as nat) * p_256)) by {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(
            k as int,
            (x0 as int) + (x1 as int) * (p_64 as int) + (x2 as int) * (p_128 as int) + (x3 as int) * (p_192 as int),
            (x4 as int) * (p_256 as int),
        );
        vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x4 as int, p_256 as int);
    };
    let s5: nat = (r0 as nat) + (r1 as nat) * p_64 + (r2 as nat) * p_128 + (r3 as nat) * p_192 + (r4 as nat) * p_256 + (r5 as nat) * p_320
        + ((t6 as nat) + cf6 + of6 * p_64) * p_384;
    let v_x = val6(x0, x1, x2, x3, x4, x5);
    assert(s5 == (a0 as nat) + (a1 as nat) * p_64 + (a2 as nat) * p_128 + (a3 as nat) * p_192 + (a4 as nat) * p_256 + (a5 as nat) * p_320 + (a6 as nat) * p_384
        + (k as nat) * v_x) by {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(
            k as int,
            (x0 as int) + (x1 as int) * (p_64 as int) + (x2 as int) * (p_128 as int) + (x3 as int) * (p_192 as int) + (x4 as int) * (p_256 as int),
            (x5 as int) * (p_320 as int),
        );
        vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x5 as int, p_320 as int);
    };
    let v_r = val8(r0, r1, r2, r3, r4, r5, r6, r7);
    let v_a = val8(a0, a1, a2, a3, a4, a5, a6, a7);
    assert(v_r + (of7 + cf8) * (p_448 * p_64) == v_a + (k as nat) * v_x);
    if of7 + cf8 >= 1nat {
        vstd::arithmetic::mul::lemma_mul_inequality(1int, (of7 + cf8) as int, (p_448 * p_64) as int);
        assert(false);
    }
    assert(of7 + cf8 == 0nat);
}

/// Prove `val8(r0..r7) == t_in + a_i * b + q * m` implies `r0 == 0` and `val7(r1..r7) * 2^64 == ...`.
pub proof fn lemma_cios_low_zero_shift(
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64, r5: u64, r6: u64, r7: u64,
    u0: u64, q: u64, m0: u64, m0_inv: u64,
)
    requires
        ((m0 as nat) * (m0_inv as nat) + 1) % p64() == 0,
        (q as nat) == ((u0 as nat) * (m0_inv as nat)) % p64(),
        (r0 as nat) % p64() == ((u0 as nat) + (q as nat) * (m0 as nat)) % p64(),
    ensures
        r0 == 0u64,
        val8(0u64, r1, r2, r3, r4, r5, r6, r7) == val7(r1, r2, r3, r4, r5, r6, r7) * p64(),
{
    lemma_p384_pow_rels();
    lemma_cios_q_cancels_low(u0, m0, m0_inv, q);
    vstd::arithmetic::div_mod::lemma_small_mod(r0 as nat, p64());
    assert(r0 == 0u64);
    let v7 = val7(r1, r2, r3, r4, r5, r6, r7);
    let v8 = val8(0u64, r1, r2, r3, r4, r5, r6, r7);
    assert(v8 == v7 * p64())
        by (nonlinear_arith)
        requires
            v7 == (r1 as nat) + (r2 as nat) * p64() + (r3 as nat) * p128()
                + (r4 as nat) * p192() + (r5 as nat) * p256() + (r6 as nat) * p320() + (r7 as nat) * p384(),
            v8 == (r1 as nat) * p64() + (r2 as nat) * p128()
                + (r3 as nat) * p192() + (r4 as nat) * p256() + (r5 as nat) * p320() + (r6 as nat) * p384() + (r7 as nat) * p448(),
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            p320() == p64() * p256(), p384() == p64() * p320(), p448() == p64() * p384();
}

/// 7-limb subtraction carry chain matching `sub`/`sbb [rsi..rsi+0x28]; sbb r12, 0`.
pub proof fn lemma_sub7_borrow_chain(
    t0: u64, t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t6: u64,
    m0: u64, m1: u64, m2: u64, m3: u64, m4: u64, m5: u64,
    d0: u64, b0: nat,
    d1: u64, b1: nat,
    d2: u64, b2: nat,
    d3: u64, b3: nat,
    d4: u64, b4: nat,
    d5: u64, b5: nat,
    d6: u64, b6: nat,
)
    requires
        (d0 as nat) + (m0 as nat) == (t0 as nat) + b0 * p64(),
        (d1 as nat) + (m1 as nat) + b0 == (t1 as nat) + b1 * p64(),
        (d2 as nat) + (m2 as nat) + b1 == (t2 as nat) + b2 * p64(),
        (d3 as nat) + (m3 as nat) + b2 == (t3 as nat) + b3 * p64(),
        (d4 as nat) + (m4 as nat) + b3 == (t4 as nat) + b4 * p64(),
        (d5 as nat) + (m5 as nat) + b4 == (t5 as nat) + b5 * p64(),
        (d6 as nat) + b5 == (t6 as nat) + b6 * p64(),
    ensures
        val7(d0, d1, d2, d3, d4, d5, d6) + val6(m0, m1, m2, m3, m4, m5)
            == val7(t0, t1, t2, t3, t4, t5, t6) + b6 * p448(),
{
    lemma_p384_pow_rels();
    let vd = val7(d0, d1, d2, d3, d4, d5, d6);
    let vm = val6(m0, m1, m2, m3, m4, m5);
    let vt = val7(t0, t1, t2, t3, t4, t5, t6);
    assert(vd + vm == vt + b6 * p448())
        by (nonlinear_arith)
        requires
            vd == (d0 as nat) + (d1 as nat) * p64() + (d2 as nat) * p128()
                + (d3 as nat) * p192() + (d4 as nat) * p256() + (d5 as nat) * p320() + (d6 as nat) * p384(),
            vm == (m0 as nat) + (m1 as nat) * p64() + (m2 as nat) * p128()
                + (m3 as nat) * p192() + (m4 as nat) * p256() + (m5 as nat) * p320(),
            vt == (t0 as nat) + (t1 as nat) * p64() + (t2 as nat) * p128()
                + (t3 as nat) * p192() + (t4 as nat) * p256() + (t5 as nat) * p320() + (t6 as nat) * p384(),
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            p320() == p64() * p256(), p384() == p64() * p320(), p448() == p64() * p384(),
            (d0 as nat) + (m0 as nat) == (t0 as nat) + b0 * p64(),
            (d1 as nat) + (m1 as nat) + b0 == (t1 as nat) + b1 * p64(),
            (d2 as nat) + (m2 as nat) + b1 == (t2 as nat) + b2 * p64(),
            (d3 as nat) + (m3 as nat) + b2 == (t3 as nat) + b3 * p64(),
            (d4 as nat) + (m4 as nat) + b3 == (t4 as nat) + b4 * p64(),
            (d5 as nat) + (m5 as nat) + b4 == (t5 as nat) + b5 * p64(),
            (d6 as nat) + b5 == (t6 as nat) + b6 * p64();
}

/// First half (limbs 0..2) of 6-limb dual-carry multiply-accumulate.
pub proof fn lemma_mul3_lo_eq(
    k: u64, x0: u64, x1: u64, x2: u64,
    a0: u64, a1: u64, a2: u64, a3: u64,
    p0l: u64, p0h: u64, p1l: u64, p1h: u64, p2l: u64, p2h: u64,
    r0: u64, r1: u64, r2: u64,
    t1: u64, t2: u64, t3: u64,
    cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, of3: nat,
)
    requires
        (p0l as nat) + (p0h as nat) * p64() == (k as nat) * (x0 as nat),
        (p1l as nat) + (p1h as nat) * p64() == (k as nat) * (x1 as nat),
        (p2l as nat) + (p2h as nat) * p64() == (k as nat) * (x2 as nat),
        (r0 as nat) + cf1 * p64() == (a0 as nat) + (p0l as nat),
        (t1 as nat) + of1 * p64() == (a1 as nat) + (p0h as nat),
        (r1 as nat) + cf2 * p64() == (t1 as nat) + (p1l as nat) + cf1,
        (t2 as nat) + of2 * p64() == (a2 as nat) + (p1h as nat) + of1,
        (r2 as nat) + cf3 * p64() == (t2 as nat) + (p2l as nat) + cf2,
        (t3 as nat) + of3 * p64() == (a3 as nat) + (p2h as nat) + of2,
    ensures
        (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128()
            + ((t3 as nat) + cf3 + of3 * p64()) * p192()
        == (a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128() + (a3 as nat) * p192()
            + (k as nat) * ((x0 as nat) + (x1 as nat) * p64() + (x2 as nat) * p128()),
{
    lemma_p384_pow_rels();
    lemma_muladd_step(k, x0, p0l, p0h, a0, a1, r0, t1, 0, 0, cf1, of1, 1);
    lemma_muladd_step(k, x1, p1l, p1h, t1, a2, r1, t2, cf1, of1, cf2, of2, p64());
    lemma_muladd_step(k, x2, p2l, p2h, t2, a3, r2, t3, cf2, of2, cf3, of3, p128());
    let p_64 = p64(); let p_128 = p128(); let p_192 = p192();
    assert(p128() * p64() == p192() && p128() * p128() == p256()) by (compute_only);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(k as int, x0 as int, (x1 as int) * (p_64 as int));
    vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x1 as int, p_64 as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(
        k as int,
        (x0 as int) + (x1 as int) * (p_64 as int),
        (x2 as int) * (p_128 as int),
    );
    vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x2 as int, p_128 as int);
}

/// Middle half (limbs 3..5) of 6-limb dual-carry multiply-accumulate with incoming `(cf0, of0)`.
pub proof fn lemma_mul3_mid_eq(
    k: u64, x0: u64, x1: u64, x2: u64,
    a0: u64, a1: u64, a2: u64, a3: u64,
    cf0: nat, of0: nat,
    p0l: u64, p0h: u64, p1l: u64, p1h: u64, p2l: u64, p2h: u64,
    r0: u64, r1: u64, r2: u64,
    t1: u64, t2: u64, t3: u64,
    cf1: nat, of1: nat, cf2: nat, of2: nat, cf3: nat, of3: nat,
)
    requires
        (p0l as nat) + (p0h as nat) * p64() == (k as nat) * (x0 as nat),
        (p1l as nat) + (p1h as nat) * p64() == (k as nat) * (x1 as nat),
        (p2l as nat) + (p2h as nat) * p64() == (k as nat) * (x2 as nat),
        (r0 as nat) + cf1 * p64() == (a0 as nat) + (p0l as nat) + cf0,
        (t1 as nat) + of1 * p64() == (a1 as nat) + (p0h as nat) + of0,
        (r1 as nat) + cf2 * p64() == (t1 as nat) + (p1l as nat) + cf1,
        (t2 as nat) + of2 * p64() == (a2 as nat) + (p1h as nat) + of1,
        (r2 as nat) + cf3 * p64() == (t2 as nat) + (p2l as nat) + cf2,
        (t3 as nat) + of3 * p64() == (a3 as nat) + (p2h as nat) + of2,
    ensures
        (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128()
            + ((t3 as nat) + cf3 + of3 * p64()) * p192()
        == (a0 as nat) + cf0 + of0 * p64()
            + (a1 as nat) * p64() + (a2 as nat) * p128() + (a3 as nat) * p192()
            + (k as nat) * ((x0 as nat) + (x1 as nat) * p64() + (x2 as nat) * p128()),
{
    lemma_p384_pow_rels();
    lemma_muladd_step(k, x0, p0l, p0h, a0, a1, r0, t1, cf0, of0, cf1, of1, 1);
    lemma_muladd_step(k, x1, p1l, p1h, t1, a2, r1, t2, cf1, of1, cf2, of2, p64());
    lemma_muladd_step(k, x2, p2l, p2h, t2, a3, r2, t3, cf2, of2, cf3, of3, p128());
    let p_64 = p64(); let p_128 = p128();
    assert(p128() * p64() == p192() && p128() * p128() == p256()) by (compute_only);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(k as int, x0 as int, (x1 as int) * (p_64 as int));
    vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x1 as int, p_64 as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(
        k as int,
        (x0 as int) + (x1 as int) * (p_64 as int),
        (x2 as int) * (p_128 as int),
    );
    vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x2 as int, p_128 as int);
}

/// Tail carry lemma for the last 3 `adcx`/`adox`/`adcx` instructions of `mul3_hi_b`.
pub proof fn lemma_mul3_tail_eq(
    a6: u64, a7: u64, cf6: nat, of6: nat,
    r6: u64, cf7: nat,
    t7: u64, of7: nat,
    r7: u64, cf8: nat,
)
    requires
        (r6 as nat) + cf7 * p64() == (a6 as nat) + cf6,
        (t7 as nat) + of7 * p64() == (a7 as nat) + of6,
        (r7 as nat) + cf8 * p64() == (t7 as nat) + cf7,
    ensures
        (r6 as nat) + (r7 as nat) * p64() + (of7 + cf8) * p128()
            == (a6 as nat) + cf6 + of6 * p64() + (a7 as nat) * p64(),
{
    lemma_p384_pow_rels();
    assert(p64() * p64() == p128()) by (compute_only);
    assert((r6 as nat) + cf7 * p64() == (a6 as nat) + cf6);
    assert(((t7 as nat) + of7 * p64()) * p64() == ((a7 as nat) + of6) * p64());
    assert(((r7 as nat) + cf8 * p64()) * p64() == ((t7 as nat) + cf7) * p64());
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(p64() as int, t7 as int, (of7 * p64()) as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(p64() as int, a7 as int, of6 as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(p64() as int, r7 as int, (cf8 * p64()) as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(p64() as int, t7 as int, cf7 as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(p128() as int, of7 as int, cf8 as int);
    vstd::arithmetic::mul::lemma_mul_is_associative(of7 as int, p64() as int, p64() as int);
    vstd::arithmetic::mul::lemma_mul_is_associative(cf8 as int, p64() as int, p64() as int);
    assert((of7 as int) * (p128() as int) == ((of7 as int) * (p64() as int)) * (p64() as int));
    assert((cf8 as int) * (p128() as int) == ((cf8 as int) * (p64() as int)) * (p64() as int));
}

/// Second half (limbs 3..5 + carry tail) of 6-limb dual-carry multiply-accumulate.
pub proof fn lemma_mul3_hi_eq(
    k: u64, x3: u64, x4: u64, x5: u64,
    t3: u64, a4: u64, a5: u64, a6: u64, a7: u64,
    cf3: nat, of3: nat,
    p3l: u64, p3h: u64, p4l: u64, p4h: u64, p5l: u64, p5h: u64,
    r3: u64, r4: u64, r5: u64, r6: u64, r7: u64,
    t4: u64, t5: u64, t6: u64, t7: u64,
    cf4: nat, of4: nat, cf5: nat, of5: nat, cf6: nat, of6: nat, cf7: nat, of7: nat, cf8: nat,
)
    requires
        (p3l as nat) + (p3h as nat) * p64() == (k as nat) * (x3 as nat),
        (p4l as nat) + (p4h as nat) * p64() == (k as nat) * (x4 as nat),
        (p5l as nat) + (p5h as nat) * p64() == (k as nat) * (x5 as nat),
        (r3 as nat) + cf4 * p64() == (t3 as nat) + (p3l as nat) + cf3,
        (t4 as nat) + of4 * p64() == (a4 as nat) + (p3h as nat) + of3,
        (r4 as nat) + cf5 * p64() == (t4 as nat) + (p4l as nat) + cf4,
        (t5 as nat) + of5 * p64() == (a5 as nat) + (p4h as nat) + of4,
        (r5 as nat) + cf6 * p64() == (t5 as nat) + (p5l as nat) + cf5,
        (t6 as nat) + of6 * p64() == (a6 as nat) + (p5h as nat) + of5,
        (r6 as nat) + cf7 * p64() == (t6 as nat) + cf6,
        (t7 as nat) + of7 * p64() == (a7 as nat) + of6,
        (r7 as nat) + cf8 * p64() == (t7 as nat) + cf7,
    ensures
        (r3 as nat) + (r4 as nat) * p64() + (r5 as nat) * p128() + (r6 as nat) * p192()
            + (r7 as nat) * p256() + (of7 + cf8) * p320()
        == (t3 as nat) + cf3 + of3 * p64()
            + (a4 as nat) * p64() + (a5 as nat) * p128() + (a6 as nat) * p192() + (a7 as nat) * p256()
            + (k as nat) * ((x3 as nat) + (x4 as nat) * p64() + (x5 as nat) * p128()),
{
    lemma_p384_pow_rels();
    lemma_muladd_step(k, x3, p3l, p3h, t3, a4, r3, t4, cf3, of3, cf4, of4, 1);
    lemma_muladd_step(k, x4, p4l, p4h, t4, a5, r4, t5, cf4, of4, cf5, of5, p64());
    lemma_muladd_step(k, x5, p5l, p5h, t5, a6, r5, t6, cf5, of5, cf6, of6, p128());
    let p_64 = p64(); let p_128 = p128(); let p_192 = p192();
    assert(p128() * p64() == p192() && p128() * p128() == p256() && p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    assert((r6 as nat) + (r7 as nat) * p_64 + (of7 + cf8) * p_128
        == (t6 as nat) + (a7 as nat) * p_64 + cf6 + of6 * p_64)
        by (nonlinear_arith)
        requires
            p_128 == p_64 * p_64,
            (r6 as nat) + cf7 * p_64 == (t6 as nat) + cf6,
            (t7 as nat) + of7 * p_64 == (a7 as nat) + of6,
            (r7 as nat) + cf8 * p_64 == (t7 as nat) + cf7;
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(k as int, x3 as int, (x4 as int) * (p_64 as int));
    vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x4 as int, p_64 as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(
        k as int,
        (x3 as int) + (x4 as int) * (p_64 as int),
        (x5 as int) * (p_128 as int),
    );
    vstd::arithmetic::mul::lemma_mul_is_associative(k as int, x5 as int, p_128 as int);
}

proof fn lemma_mul_sum6_right(a: nat, b: nat, c: nat, d: nat, e: nat, f: nat, m: nat)
    ensures
        (a + b + c + d + e + f) * m
            == a * m + b * m + c * m + d * m + e * m + f * m,
{
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(m as int, (a + b + c + d + e) as int, f as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(m as int, (a + b + c + d) as int, e as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(m as int, (a + b + c) as int, d as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(m as int, (a + b) as int, c as int);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(m as int, a as int, b as int);
}

/// Stitch `lemma_mul3_lo_eq` and `lemma_mul3_hi_eq` and prove `of7 == 0 && cf8 == 0`.
pub proof fn lemma_mul3_pair_combine(
    k: u64, x0: u64, x1: u64, x2: u64, x3: u64, x4: u64, x5: u64,
    a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64,
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64, r5: u64, r6: u64, r7: u64,
    t3: u64, cf3: nat, of3: nat, of7: nat, cf8: nat,
)
    requires
        val8(a0, a1, a2, a3, a4, a5, a6, a7) + (k as nat) * val6(x0, x1, x2, x3, x4, x5) < p448() * p64(),
        (r0 as nat) + (r1 as nat) * p64() + (r2 as nat) * p128()
            + ((t3 as nat) + cf3 + of3 * p64()) * p192()
        == (a0 as nat) + (a1 as nat) * p64() + (a2 as nat) * p128() + (a3 as nat) * p192()
            + (k as nat) * ((x0 as nat) + (x1 as nat) * p64() + (x2 as nat) * p128()),
        (r3 as nat) + (r4 as nat) * p64() + (r5 as nat) * p128() + (r6 as nat) * p192()
            + (r7 as nat) * p256() + (of7 + cf8) * p320()
        == (t3 as nat) + cf3 + of3 * p64()
            + (a4 as nat) * p64() + (a5 as nat) * p128() + (a6 as nat) * p192() + (a7 as nat) * p256()
            + (k as nat) * ((x3 as nat) + (x4 as nat) * p64() + (x5 as nat) * p128()),
    ensures
        of7 == 0nat,
        cf8 == 0nat,
        val8(r0, r1, r2, r3, r4, r5, r6, r7)
            == val8(a0, a1, a2, a3, a4, a5, a6, a7) + (k as nat) * val6(x0, x1, x2, x3, x4, x5),
{
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320() && p192() * p192() == p384()
        && p192() * p256() == p448() && p192() * p320() == p448() * p64()) by (compute_only);
    let p_192 = p192();
    let xlo: nat = (x0 as nat) + (x1 as nat) * p64() + (x2 as nat) * p128();
    let xhi: nat = (x3 as nat) + (x4 as nat) * p64() + (x5 as nat) * p128();
    let v_x = val6(x0, x1, x2, x3, x4, x5);
    assert(v_x == xlo + xhi * p_192) by {
        assert((x3 as nat) * p_192 + ((x4 as nat) * p64()) * p_192 + ((x5 as nat) * p128()) * p_192
            == (x3 as nat) * p_192 + (x4 as nat) * p256() + (x5 as nat) * p320()) by {
            vstd::arithmetic::mul::lemma_mul_is_associative(x4 as int, p64() as int, p_192 as int);
            vstd::arithmetic::mul::lemma_mul_is_associative(x5 as int, p128() as int, p_192 as int);
        };
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(p_192 as int, x3 as int, (x4 as int) * (p64() as int));
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(p_192 as int, (x3 as int) + (x4 as int) * (p64() as int), (x5 as int) * (p128() as int));
    };
    let v_r = val8(r0, r1, r2, r3, r4, r5, r6, r7);
    let v_a = val8(a0, a1, a2, a3, a4, a5, a6, a7);
    assert(v_r + (of7 + cf8) * (p448() * p64()) == v_a + (k as nat) * v_x) by {
        let p_64 = p64();
        let p_128 = p128();
        let p_256 = p256();
        let p_320 = p320();
        let p_384 = p384();
        let p_448 = p448();
        let c: nat = (t3 as nat) + cf3 + of3 * p_64;
        let eq_hi_lhs: nat = (r3 as nat) + (r4 as nat) * p_64 + (r5 as nat) * p_128 + (r6 as nat) * p_192 + (r7 as nat) * p_256 + (of7 + cf8) * p_320;
        let eq_hi_rhs: nat = c + (a4 as nat) * p_64 + (a5 as nat) * p_128 + (a6 as nat) * p_192 + (a7 as nat) * p_256 + (k as nat) * xhi;
        assert(eq_hi_lhs * p_192 == eq_hi_rhs * p_192);
        lemma_mul_sum6_right(r3 as nat, (r4 as nat) * p_64, (r5 as nat) * p_128, (r6 as nat) * p_192, (r7 as nat) * p_256, (of7 + cf8) * p_320, p_192);
        vstd::arithmetic::mul::lemma_mul_is_associative(r4 as int, p_64 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(r5 as int, p_128 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(r6 as int, p_192 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(r7 as int, p_256 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_associative((of7 + cf8) as int, p_320 as int, p_192 as int);
        lemma_mul_sum6_right(c, (a4 as nat) * p_64, (a5 as nat) * p_128, (a6 as nat) * p_192, (a7 as nat) * p_256, (k as nat) * xhi, p_192);
        vstd::arithmetic::mul::lemma_mul_is_associative(a4 as int, p_64 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(a5 as int, p_128 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(a6 as int, p_192 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(a7 as int, p_256 as int, p_192 as int);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(k as int, xlo as int, (xhi as int) * (p_192 as int));
        vstd::arithmetic::mul::lemma_mul_is_associative(k as int, xhi as int, p_192 as int);
    };
    if of7 + cf8 >= 1nat {
        vstd::arithmetic::mul::lemma_mul_inequality(1int, (of7 + cf8) as int, (p448() * p64()) as int);
        assert(false);
    }
    assert(of7 + cf8 == 0nat);
}

pub proof fn lemma_p384_mulb_bound(m: nat, b: nat, t_in: nat, ai: u64)
    requires m < p384(), b < m, t_in < 2 * m,
    ensures t_in + (ai as nat) * b < p448() * p64(),
{
    lemma_p384_pow_rels();
    assert(t_in + (ai as nat) * b < p448() * p64()) by (nonlinear_arith)
        requires m < p384(), b < m, t_in < 2 * m, (ai as nat) <= p64() - 1,
            p448() == p64() * p384(), p64() >= 4;
}

pub proof fn lemma_p384_mulm_bound(m: nat, b: nat, ai: u64, u: nat, q: u64)
    requires m < p384(), b < m, u <= 2 * m + (ai as nat) * b,
    ensures u + (q as nat) * m < p448() * p64(),
{
    lemma_p384_pow_rels();
    assert(u + (q as nat) * m < p448() * p64()) by (nonlinear_arith)
        requires m < p384(), b < m, u <= 2 * m + (ai as nat) * b,
            (ai as nat) <= p64() - 1, (q as nat) <= p64() - 1,
            p448() == p64() * p384(), p64() >= 4;
}

pub proof fn lemma_p384_mulb_bound_uncond(b: nat, t_in: nat, ai: u64)
    requires b < p384(), t_in < p448(),
    ensures t_in + (ai as nat) * b < p448() * p64(),
{
    lemma_p384_pow_rels();
    assert(t_in + (ai as nat) * b < p448() * p64()) by (nonlinear_arith)
        requires b < p384(), t_in < p448(), (ai as nat) <= p64() - 1,
            p448() == p64() * p384(), p64() >= 4;
}

pub proof fn lemma_p384_mulm_bound_uncond(m: nat, b: nat, ai: u64, u: nat, q: u64)
    requires m < p384(), b < p384(), u < p448() + (ai as nat) * b,
    ensures u + (q as nat) * m < p448() * p64(),
{
    lemma_p384_pow_rels();
    assert(u + (q as nat) * m < p448() * p64()) by (nonlinear_arith)
        requires m < p384(), b < p384(), u < p448() + (ai as nat) * b,
            (ai as nat) <= p64() - 1, (q as nat) <= p64() - 1,
            p448() == p64() * p384(), p64() >= 4;
}

pub proof fn lemma_p384_val7_lt_p448(d0: u64, d1: u64, d2: u64, d3: u64, d4: u64, d5: u64, d6: u64)
    ensures val7(d0, d1, d2, d3, d4, d5, d6) < p448(),
{
    lemma_p384_pow_rels();
    lemma_val6_lt_p384(d0, d1, d2, d3, d4, d5);
    assert(val6(d0, d1, d2, d3, d4, d5) + (d6 as nat) * p384() < p448()) by (nonlinear_arith)
        requires val6(d0, d1, d2, d3, d4, d5) < p384(), (d6 as nat) < p64(), p448() == p64() * p384();
}

pub proof fn lemma_p384_val7_hi_zero(d0: u64, d1: u64, d2: u64, d3: u64, d4: u64, d5: u64, d6: u64)
    requires val7(d0, d1, d2, d3, d4, d5, d6) < p384(),
    ensures d6 == 0u64, val6(d0, d1, d2, d3, d4, d5) == val7(d0, d1, d2, d3, d4, d5, d6),
{
    if d6 >= 1u64 {
        vstd::arithmetic::mul::lemma_mul_inequality(1int, d6 as int, p384() as int);
        assert(false);
    }
}

} // verus!
