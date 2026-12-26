//! NIST P-384 primality, Fermat's Little Theorem, and Weierstrass Abelian group proofs.

use vstd::prelude::*;

#[cfg(verus_only)]
use super::verify_arith::*;
#[cfg(verus_only)]
use super::verify_curve::*;

verus! {

#[cfg(verus_only)]
use crate::math::{lemma_egcd_divisible, lemma_egcd_props, lemma_euclid_prime, lemma_exists_prime_divisor, lemma_fermat_little, lemma_gcd2_eq, lemma_mod_congruent_eq, lemma_mod_small_int, lemma_pow_mod4_eq, lemma_pow_mod_eq_pow, lemma_ring_3x2_shift, lemma_ring_assoc_abab_nonzero, lemma_ring_assoc_abab_y2_zero, lemma_ring_assoc_generic_x, lemma_ring_assoc_generic_y, lemma_ring_mul_add2, lemma_ring_mul_assoc3, lemma_ring_zero_mul, spec_egcd, spec_is_prime, spec_lucas_factor_ok, spec_lucas_opt_ok, spec_no_div_upto, spec_pow, spec_pow_mod, spec_pow_mod4, spec_prime_opt, spec_strip_factor, spec_strip_opt};


// ===========================================================================
// 2b. P-384 Primality, Fermat's Little Theorem & Textbook Affine Group Law
// ===========================================================================

proof fn lemma_p384_no_div_upto_sound(q: nat, bound: nat, d: nat)
    requires
        2 <= d <= bound,
        spec_no_div_upto(q, bound),
    ensures
        q % d != 0,
    decreases bound,
{
    if bound >= 5 && d <= bound - 4 {
        lemma_p384_no_div_upto_sound(q, (bound - 4) as nat, d);
    }
}

proof fn lemma_p384_small_prime(q: nat)
    requires
        2 <= q < 1024,
        spec_no_div_upto(q, if q <= 32 { (q - 1) as nat } else { 31 }),
    ensures
        spec_is_prime(q),
{
    assert forall|d: nat| 2 <= d < q implies #[trigger] (q % d) != 0 by {
        if q <= 32 {
            lemma_p384_no_div_upto_sound(q, (q - 1) as nat, d);
        } else if d <= 31 {
            lemma_p384_no_div_upto_sound(q, 31, d);
        } else if q % d == 0 {
            let e = q / d;
            assert(q == d * e && 2 <= e <= 31) by (nonlinear_arith)
                requires
                    q < 1024,
                    32 <= d < q,
                    e == q / d,
                    q % d == 0,
            ;
            lemma_mod_congruent_eq(0, q as int, d as int, e as int);
            lemma_mod_small_int(0, e as int);
            lemma_p384_no_div_upto_sound(q, 31, e);
        }
    }
}

proof fn lemma_p384_strip_preserves_other_prime(m: nat, f: nat, steps: nat, p_div: nat)
    requires
        m >= 1,
        spec_is_prime(f),
        spec_is_prime(p_div),
        p_div != f,
        m % p_div == 0,
    ensures
        spec_strip_factor(m, f, steps) >= 1,
        spec_strip_factor(m, f, steps) % p_div == 0,
    decreases steps,
{
    if steps > 0 && f >= 2 && m > 0 && m % f == 0 {
        let mf = m / f;
        assert(m == mf * f && mf >= 1 && mf < m) by (nonlinear_arith)
            requires
                f >= 2,
                m >= 1,
                mf == m / f,
                m % f == 0,
        ;
        lemma_euclid_prime(p_div, mf, f);
        if f % p_div == 0 {
            if p_div > f {
                lemma_mod_small_int(f as int, p_div as int);
            }
            assert(false);
        }
        lemma_p384_strip_preserves_other_prime(mf, f, (steps - 1) as nat, p_div);
    }
}

proof fn lemma_p384_strip_opt_other(m: nat, qi: nat, p_div: nat)
    requires
        m >= 1,
        spec_prime_opt(qi),
        spec_is_prime(p_div),
        p_div != qi,
        m % p_div == 0,
    ensures
        spec_strip_opt(m, qi) >= 1,
        spec_strip_opt(m, qi) % p_div == 0,
{
    if qi != 0 {
        lemma_p384_strip_preserves_other_prime(m, qi, 30, p_div);
    }
}

proof fn lemma_p384_pow_add(base: nat, e1: nat, e2: nat)
    ensures
        spec_pow(base, e1 + e2) == spec_pow(base, e1) * spec_pow(base, e2),
    decreases e1,
{
    if e1 == 0 {
        assert(1nat * spec_pow(base, e2) == spec_pow(base, e2));
    } else {
        lemma_p384_pow_add(base, (e1 - 1) as nat, e2);
        let p1 = spec_pow(base, (e1 - 1) as nat);
        let p2 = spec_pow(base, e2);
        assert(e1 + e2 > 0 && ((e1 + e2 - 1) as nat) == ((e1 - 1) as nat) + e2);
        assert(base * (p1 * p2) == (base * p1) * p2) by (nonlinear_arith);
    }
}

proof fn lemma_p384_pow_mul(base: nat, e1: nat, e2: nat)
    ensures
        spec_pow(base, e1 * e2) == spec_pow(spec_pow(base, e1), e2),
    decreases e2,
{
    if e2 == 0 {
        assert(e1 * 0 == 0);
    } else {
        let e2m1 = (e2 - 1) as nat;
        assert(e1 * e2 == e1 + e1 * e2m1) by (nonlinear_arith)
            requires
                e2 > 0,
                e2m1 == (e2 - 1) as nat,
        ;
        lemma_p384_pow_add(base, e1, e1 * e2m1);
        lemma_p384_pow_mul(base, e1, e2m1);
    }
}

proof fn lemma_p384_pow_one_mod(b: nat, exp: nat, d: nat)
    requires
        d > 1,
        b % d == 1,
    ensures
        spec_pow(b, exp) % d == 1,
    decreases exp,
{
    lemma_mod_small_int(1, d as int);
    if exp > 0 {
        lemma_p384_pow_one_mod(b, (exp - 1) as nat, d);
        let prev = spec_pow(b, (exp - 1) as nat);
        lemma_int_mul_mod_congr(b as int, 1, prev as int, 1, d as int);
        assert(((b * prev) as int) == (b as int) * (prev as int));
        vstd::arithmetic::div_mod::lemma_mod_bound((b * prev) as int, d as int);
    }
}

proof fn lemma_p384_lucas_order_gcd(q: nat, g: nat, d: nat)
    requires
        q >= 3,
        1 <= g < q,
        spec_pow_mod(g, (q - 1) as nat, q) == 1,
        spec_is_prime(d),
        q % d == 0,
    ensures
        ({
            let c = spec_egcd((q - 1) as nat, (d - 1) as nat).0;
            c >= 1
                && ((q - 1) as nat) % c == 0
                && ((d - 1) as nat) % c == 0
                && spec_pow(g, c) % d == 1
        }),
{
    let qm1 = (q - 1) as nat;
    let dm1 = (d - 1) as nat;
    let di = d as int;
    lemma_pow_mod_eq_pow(g, qm1, q);
    let p_qm1 = spec_pow(g, qm1);
    let kq = p_qm1 / q;
    let kd = q / d;
    assert((p_qm1 as int) - 1 == ((kq * kd) as int) * di) by (nonlinear_arith)
        requires
            q >= 3,
            d >= 2,
            kq == p_qm1 / q,
            p_qm1 % q == 1,
            kd == q / d,
            q % d == 0,
            di == d as int,
    ;
    lemma_mod_congruent_eq(1, p_qm1 as int, (kq * kd) as int, di);
    lemma_mod_small_int(1, di);
    vstd::arithmetic::div_mod::lemma_mod_bound(p_qm1 as int, di);
    assert(p_qm1 % d == 1);

    if g % d == 0 {
        let qm2 = (q - 2) as nat;
        assert(qm1 == 1 + qm2 && p_qm1 == g * spec_pow(g, qm2));
        lemma_mod_small_int(0, di);
        lemma_int_mul_mod_congr(g as int, 0, spec_pow(g, qm2) as int, spec_pow(g, qm2) as int, di);
        assert(false);
    }

    lemma_fermat_little(d, g);
    lemma_pow_mod_eq_pow(g, dm1, d);
    let p_dm1 = spec_pow(g, dm1);
    assert(p_dm1 % d == 1);

    lemma_egcd_props(qm1, dm1);
    let (c, x, y) = spec_egcd(qm1, dm1);
    let gc = spec_pow(g, c);
    vstd::arithmetic::div_mod::lemma_mod_bound(gc as int, di);
    if x >= 0 && y >= 0 {
        let nx = x as nat;
        let ny = y as nat;
        assert(qm1 * nx + dm1 * ny == c) by (nonlinear_arith)
            requires
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
                x >= 0 && y >= 0 && nx == x as nat && ny == y as nat,
        ;
        lemma_p384_pow_add(g, qm1 * nx, dm1 * ny);
        lemma_p384_pow_mul(g, qm1, nx);
        lemma_p384_pow_mul(g, dm1, ny);
        lemma_p384_pow_one_mod(p_qm1, nx, d);
        lemma_p384_pow_one_mod(p_dm1, ny, d);
        lemma_int_mul_mod_congr(spec_pow(p_qm1, nx) as int, 1, spec_pow(p_dm1, ny) as int, 1, di);
    } else if x >= 0 && y < 0 {
        let nx = x as nat;
        let ny = (-y) as nat;
        assert(qm1 * nx == c + dm1 * ny) by (nonlinear_arith)
            requires
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
                x >= 0 && y < 0 && nx == x as nat && ny == (-y) as nat,
        ;
        lemma_p384_pow_mul(g, qm1, nx);
        lemma_p384_pow_one_mod(p_qm1, nx, d);
        lemma_p384_pow_add(g, c, dm1 * ny);
        lemma_p384_pow_mul(g, dm1, ny);
        lemma_p384_pow_one_mod(p_dm1, ny, d);
        lemma_int_mul_mod_congr(gc as int, gc as int, spec_pow(p_dm1, ny) as int, 1, di);
    } else if x < 0 && y >= 0 {
        let nx = (-x) as nat;
        let ny = y as nat;
        assert(dm1 * ny == c + qm1 * nx) by (nonlinear_arith)
            requires
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
                x < 0 && y >= 0 && nx == (-x) as nat && ny == y as nat,
        ;
        lemma_p384_pow_mul(g, dm1, ny);
        lemma_p384_pow_one_mod(p_dm1, ny, d);
        lemma_p384_pow_add(g, c, qm1 * nx);
        lemma_p384_pow_mul(g, qm1, nx);
        lemma_p384_pow_one_mod(p_qm1, nx, d);
        lemma_int_mul_mod_congr(gc as int, gc as int, spec_pow(p_qm1, nx) as int, 1, di);
    } else {
        assert(false) by (nonlinear_arith)
            requires
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
                c >= 1,
                x < 0 && y < 0,
        ;
    }
}

pub open spec fn spec_pocklington_cert3_ok(
    q: nat,
    g: nat,
    f_part: nat,
    f1: nat,
    f2: nat,
    f3: nat,
) -> bool {
    q >= 3
        && 1 <= g < q
        && f_part >= 2
        && ((q - 1) as nat) % f_part == 0
        && f_part * f_part > q
        && spec_pow_mod4(g, (q - 1) as nat, q) == 1
        && spec_lucas_opt_ok(q, g, f1)
        && spec_lucas_opt_ok(q, g, f2)
        && spec_lucas_opt_ok(q, g, f3)
        && {
            let m1 = spec_strip_opt(f_part, f1);
            let m2 = spec_strip_opt(m1, f2);
            let m3 = spec_strip_opt(m2, f3);
            m3 == 1
        }
}

proof fn lemma_pocklington_small_prime_divisor(q: nat, f_part: nat, k: nat) -> (d: nat)
    requires
        q >= 3,
        2 <= k < q,
        q % k == 0,
        f_part * f_part > q,
    ensures
        spec_is_prime(d),
        d < f_part,
        q % d == 0,
{
    let m: nat = if k * k <= q { k } else { q / k };
    assert(2 <= m && m * m <= q && q % m == 0) by {
        if k * k > q {
            let qk = q / k;
            assert(q == qk * k && 2 <= qk && qk * qk <= q) by (nonlinear_arith)
                requires
                    2 <= k < q,
                    k * k > q,
                    qk == q / k,
                    q % k == 0,
            ;
            lemma_mod_congruent_eq(0, q as int, k as int, qk as int);
            lemma_mod_small_int(0, qk as int);
        }
    };
    let d = lemma_exists_prime_divisor(m);
    let qm = q / m;
    let md = m / d;
    assert(q == (qm * md) * d && d < f_part) by (nonlinear_arith)
        requires
            2 <= d <= m,
            m * m <= q,
            f_part * f_part > q,
            qm == q / m && q % m == 0,
            md == m / d && m % d == 0,
    ;
    lemma_mod_congruent_eq(0, q as int, (qm * md) as int, d as int);
    lemma_mod_small_int(0, d as int);
    d
}

proof fn lemma_pocklington_find_factor_dividing_quotient(
    qm1: nat,
    f_part: nat,
    c: nat,
    f1: nat,
    f2: nat,
    f3: nat,
) -> (p_div: nat)
    requires
        f_part >= 2,
        qm1 % f_part == 0,
        1 <= c < f_part,
        qm1 % c == 0,
        spec_prime_opt(f1),
        spec_prime_opt(f2),
        spec_prime_opt(f3),
        spec_strip_opt(spec_strip_opt(spec_strip_opt(f_part, f1), f2), f3) == 1,
    ensures
        spec_is_prime(p_div),
        f_part % p_div == 0,
        (qm1 / c) % p_div == 0,
        p_div == f1 || p_div == f2 || p_div == f3,
{
    lemma_egcd_props(f_part, c);
    let (g_fc, xf, yc) = spec_egcd(f_part, c);
    let uf = f_part / g_fc;
    let cf = c / g_fc;
    assert(f_part == uf * g_fc && c == cf * g_fc && uf >= 2) by (nonlinear_arith)
        requires
            g_fc >= 1,
            c >= 1 && c < f_part,
            uf == f_part / g_fc && f_part % g_fc == 0,
            cf == c / g_fc && c % g_fc == 0,
    ;
    let p_div = lemma_exists_prime_divisor(uf);
    let ufp = uf / p_div;
    assert(uf == ufp * p_div && f_part == (ufp * g_fc) * p_div) by (nonlinear_arith)
        requires
            f_part == uf * g_fc,
            p_div >= 2,
            ufp == uf / p_div && uf % p_div == 0,
    ;
    lemma_mod_congruent_eq(0, f_part as int, (ufp * g_fc) as int, p_div as int);
    lemma_mod_small_int(0, p_div as int);
    assert(f_part % p_div == 0);

    if p_div != f1 && p_div != f2 && p_div != f3 {
        let s1 = spec_strip_opt(f_part, f1);
        let s2 = spec_strip_opt(s1, f2);
        lemma_p384_strip_opt_other(f_part, f1, p_div);
        lemma_p384_strip_opt_other(s1, f2, p_div);
        lemma_p384_strip_opt_other(s2, f3, p_div);
        lemma_mod_small_int(1, p_div as int);
        assert(false);
    }

    let u = qm1 / c;
    let kf = qm1 / f_part;
    assert(qm1 == c * u && qm1 == f_part * kf && cf * u == uf * kf) by (nonlinear_arith)
        requires
            c >= 1 && u == qm1 / c && qm1 % c == 0,
            f_part >= 2 && kf == qm1 / f_part && qm1 % f_part == 0,
            g_fc >= 1 && f_part == uf * g_fc && c == cf * g_fc,
    ;
    assert((uf as int) * xf + (cf as int) * yc == 1) by (nonlinear_arith)
        requires
            g_fc >= 1,
            f_part == uf * g_fc && c == cf * g_fc,
            (f_part as int) * xf + (c as int) * yc == (g_fc as int),
    ;
    let wu = (ufp as int) * (xf * (u as int) + (kf as int) * yc);
    assert((u as int) == wu * (p_div as int)) by (nonlinear_arith)
        requires
            uf == ufp * p_div,
            cf * u == uf * kf,
            (uf as int) * xf + (cf as int) * yc == 1,
            wu == (ufp as int) * (xf * (u as int) + (kf as int) * yc),
    ;
    lemma_mod_congruent_eq(0, u as int, wu, p_div as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(u as int, p_div as int);
    assert(u % p_div == 0);
    p_div
}

proof fn lemma_pocklington_contradict_lucas_factor(
    q: nat,
    g: nat,
    d: nat,
    c: nat,
    p_div: nat,
)
    requires
        q >= 3,
        spec_is_prime(d),
        q % d == 0,
        c >= 1,
        ((q - 1) as nat) % c == 0,
        spec_pow(g, c) % d == 1,
        spec_is_prime(p_div),
        (((q - 1) as nat) / c) % p_div == 0,
        spec_lucas_factor_ok(q, g, p_div),
    ensures
        false,
{
    let qm1 = (q - 1) as nat;
    let u = qm1 / c;
    let up = u / p_div;
    let exp_i = qm1 / p_div;
    assert(u == up * p_div && qm1 == (c * up) * p_div) by (nonlinear_arith)
        requires
            c >= 1 && u == qm1 / c && qm1 % c == 0,
            p_div >= 2 && up == u / p_div && u % p_div == 0,
    ;
    assert(exp_i == c * up) by (nonlinear_arith)
        requires
            p_div >= 2,
            exp_i == qm1 / p_div,
            qm1 == (c * up) * p_div,
    ;
    lemma_p384_pow_mul(g, c, up);
    lemma_p384_pow_one_mod(spec_pow(g, c), up, d);
    let p_ei = spec_pow(g, exp_i);
    assert(p_ei % d == 1);

    let r = spec_pow_mod4(g, exp_i, q);
    lemma_pow_mod4_eq(g, exp_i, q);
    lemma_pow_mod_eq_pow(g, exp_i, q);
    let k_pei = p_ei / q;
    let qd = q / d;
    assert((p_ei as int) - (r as int) == ((k_pei * qd) as int) * (d as int))
        by (nonlinear_arith)
        requires
            q >= 3 && d >= 2,
            r == p_ei % q && k_pei == p_ei / q,
            qd == q / d && q % d == 0,
    ;
    lemma_mod_congruent_eq(r as int, p_ei as int, (k_pei * qd) as int, d as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(r as int, d as int);
    assert(r % d == 1);
    let rm1 = (r - 1) as nat;
    let k_rm1 = r / d;
    assert(rm1 == k_rm1 * d) by (nonlinear_arith)
        requires
            r >= 2 && d >= 2,
            rm1 == (r - 1) as nat,
            k_rm1 == r / d && r % d == 1,
    ;
    lemma_mod_congruent_eq(0, rm1 as int, k_rm1 as int, d as int);
    lemma_mod_small_int(0, d as int);
    assert(rm1 % d == 0);

    lemma_gcd2_eq(rm1, q);
    lemma_egcd_divisible(rm1, q, d);
    lemma_mod_small_int(1, d as int);
    assert(false);
}

/// Pocklington-Lehmer primality criterion: if `f_part | (q - 1)` with `f_part^2 > q`,
/// `g^(q - 1) == 1 (mod q)`, and every prime divisor `f_i` of `f_part` satisfies
/// `gcd(g^((q - 1) / f_i) - 1, q) == 1`, then `q` is prime.
proof fn lemma_pocklington_prime_3(
    q: nat,
    g: nat,
    f_part: nat,
    f1: nat,
    f2: nat,
    f3: nat,
)
    requires
        spec_pocklington_cert3_ok(q, g, f_part, f1, f2, f3),
        spec_prime_opt(f1),
        spec_prime_opt(f2),
        spec_prime_opt(f3),
    ensures
        spec_is_prime(q),
{
    assert forall|k: nat| 2 <= k < q implies #[trigger] (q % k) != 0 by {
        if q % k == 0 {
            let d = lemma_pocklington_small_prime_divisor(q, f_part, k);
            let qm1 = (q - 1) as nat;
            let dm1 = (d - 1) as nat;
            lemma_pow_mod4_eq(g, qm1, q);
            lemma_p384_lucas_order_gcd(q, g, d);
            let c = spec_egcd(qm1, dm1).0;
            let dmc = dm1 / c;
            assert(dm1 == dmc * c && c <= dm1 && c < f_part) by (nonlinear_arith)
                requires
                    d >= 2 && dm1 == (d - 1) as nat,
                    d < f_part,
                    c >= 1,
                    dmc == dm1 / c,
                    dm1 % c == 0,
            ;
            let p_div = lemma_pocklington_find_factor_dividing_quotient(qm1, f_part, c, f1, f2, f3);
            assert(spec_lucas_factor_ok(q, g, p_div));
            lemma_pocklington_contradict_lucas_factor(q, g, d, c, p_div);
        }
    }
}

/// Machine-checked Pocklington primality proof for the NIST P-384 field modulus
/// `p_384 = 2^384 - 2^128 - 2^96 + 2^32 - 1`.
#[verifier::rlimit(40)]
pub proof fn lemma_p384_p_is_prime()
    ensures
        spec_is_prime(spec_p384_p()),
{
    assert(spec_no_div_upto(2, 1) && spec_no_div_upto(3, 2) && spec_no_div_upto(233, 31) && spec_no_div_upto(937, 31)) by (compute_only);
    lemma_p384_small_prime(2);
    lemma_p384_small_prime(3);
    lemma_p384_small_prime(233);
    lemma_p384_small_prime(937);

    assert(spec_pocklington_cert3_ok(8389, 2, 233, 233, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(8389, 2, 233, 233, 0, 0);
    assert(spec_pocklington_cert3_ok(38557, 2, 324, 3, 2, 0)) by (compute_only);
    lemma_pocklington_prime_3(38557, 2, 324, 3, 2, 0);
    assert(spec_pocklington_cert3_ok(363557, 2, 937, 937, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(363557, 2, 937, 937, 0, 0);
    assert(spec_pocklington_cert3_ok(532247449, 2, 363557, 363557, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(532247449, 2, 363557, 363557, 0, 0);
    assert(spec_pocklington_cert3_ok(44925942675193, 2, 532247449, 532247449, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(44925942675193, 2, 532247449, 532247449, 0, 0);
    assert(spec_pocklington_cert3_ok(35581458644053887931343, 2, 44925942675193, 44925942675193, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(35581458644053887931343, 2, 44925942675193, 44925942675193, 0, 0);
    assert(spec_pocklington_cert3_ok(23964610537191310276190549303, 2, 35581458644053887931343, 35581458644053887931343, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(23964610537191310276190549303, 2, 35581458644053887931343, 35581458644053887931343, 0, 0);
    assert(spec_pocklington_cert3_ok(862725979338887169942859774909, 2, 23964610537191310276190549303, 23964610537191310276190549303, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(862725979338887169942859774909, 2, 23964610537191310276190549303, 23964610537191310276190549303, 0, 0);
    assert(spec_pocklington_cert3_ok(20705423504133292078628634597817, 2, 862725979338887169942859774909, 862725979338887169942859774909, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(20705423504133292078628634597817, 2, 862725979338887169942859774909, 862725979338887169942859774909, 0, 0);
    let q10: nat = 413244619895455989650825325680172591660047nat;
    assert(spec_pocklington_cert3_ok(413244619895455989650825325680172591660047nat, 2, 20705423504133292078628634597817, 20705423504133292078628634597817, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(q10, 2, 20705423504133292078628634597817, 20705423504133292078628634597817, 0, 0);
    let q11: nat = 12397338596863679689524759770405177749801411nat;
    assert(spec_pocklington_cert3_ok(12397338596863679689524759770405177749801411nat, 2, 413244619895455989650825325680172591660047nat, 413244619895455989650825325680172591660047nat, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(q11, 2, q10, q10, 0, 0);
    let q12: nat = 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097nat;
    let f12: nat = 4009977101918820339551972696939961846568891209943603nat;
    assert(spec_pocklington_cert3_ok(19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097nat, 2, 4009977101918820339551972696939961846568891209943603nat, 12397338596863679689524759770405177749801411nat, 38557, 8389)) by (compute_only);
    lemma_pocklington_prime_3(q12, 2, f12, q11, 38557, 8389);
    let p_lit: nat = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319nat;
    assert(spec_pocklington_cert3_ok(39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319nat, 2, 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097nat, 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097nat, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(p_lit, 2, q12, q12, 0, 0);
    lemma_u384_expand_12(spec_p384_p_limbs()@);
    assert(spec_p384_p() == p_lit);
}

/// Machine-checked Pocklington primality proof for the NIST P-384 subgroup order `n_384`.
#[verifier::rlimit(80)]
pub proof fn lemma_p384_n_is_prime()
    ensures
        spec_is_prime(spec_p384_n()),
{
    assert(spec_no_div_upto(73, 31) && spec_no_div_upto(233, 31) && spec_no_div_upto(251, 31)) by (compute_only);
    lemma_p384_small_prime(73);
    lemma_p384_small_prime(233);
    lemma_p384_small_prime(251);

    assert(spec_pocklington_cert3_ok(272109983, 2, 17009, 233, 73, 0)) by (compute_only);
    lemma_pocklington_prime_3(272109983, 2, 17009, 233, 73, 0);
    assert(spec_pocklington_cert3_ok(228572385721, 2, 272109983, 272109983, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(228572385721, 2, 272109983, 272109983, 0, 0);
    assert(spec_pocklington_cert3_ok(23314383343543, 2, 228572385721, 228572385721, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(23314383343543, 2, 228572385721, 228572385721, 0, 0);
    assert(spec_pocklington_cert3_ok(426632512014427833817, 2, 23314383343543, 23314383343543, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(426632512014427833817, 2, 23314383343543, 23314383343543, 0, 0);
    assert(spec_pocklington_cert3_ok(1495199339761412565498084319, 2, 426632512014427833817, 426632512014427833817, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(1495199339761412565498084319, 2, 426632512014427833817, 426632512014427833817, 0, 0);
    assert(spec_pocklington_cert3_ok(17942392077136950785977011829, 2, 1495199339761412565498084319, 1495199339761412565498084319, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(17942392077136950785977011829, 2, 1495199339761412565498084319, 1495199339761412565498084319, 0, 0);
    let q7: nat = 1059392654943455286185473617842338478315215895509773412096307nat;
    let f7: nat = 4503540411361374647280229969079nat;
    assert(spec_pocklington_cert3_ok(1059392654943455286185473617842338478315215895509773412096307nat, 2, 4503540411361374647280229969079nat, 17942392077136950785977011829, 251, 0)) by (compute_only);
    lemma_pocklington_prime_3(q7, 2, f7, 17942392077136950785977011829, 251, 0);
    let q8: nat = 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471nat;
    assert(spec_pocklington_cert3_ok(3055465788140352002733946906144561090641249606160407884365391979704929268480326390471nat, 2, 1059392654943455286185473617842338478315215895509773412096307nat, 1059392654943455286185473617842338478315215895509773412096307nat, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(q8, 2, q7, q7, 0, 0);
    let n_lit: nat = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643nat;
    assert(spec_pocklington_cert3_ok(39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643nat, 2, 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471nat, 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471nat, 0, 0)) by (compute_only);
    lemma_pocklington_prime_3(n_lit, 2, q8, q8, 0, 0);
    lemma_u384_expand_12(spec_p384_n_limbs()@);
    assert(spec_p384_n() == n_lit);
}

pub(crate) proof fn lemma_p384_pow_mod_eq_shared(base: nat, exp: nat, m: nat)
    ensures
        spec_p384_pow_mod(base, exp, m) == spec_pow_mod(base, exp, m),
    decreases exp,
{
    reveal(spec_p384_pow_mod);
    if m > 0 && exp > 0 {
        lemma_p384_pow_mod_eq_shared(base, exp / 2, m);
    }
}

/// Canonical field inverse `a^(p_384 - 2) mod p_384` in `F_{p384}` (with `0 -> 0`).
pub open spec fn spec_p384_fp_inv(a: nat) -> nat {
    let p = spec_p384_p();
    spec_p384_pow_mod(a % p, (p - 2) as nat, p)
}

/// Canonical scalar inverse `s^(n_384 - 2) mod n_384` in `F_{n384}` (with `0 -> 0`).
pub open spec fn spec_p384_fn_inv(s: nat) -> nat {
    let n = spec_p384_n();
    spec_p384_pow_mod(s % n, (n - 2) as nat, n)
}

/// Fermat's Little Theorem in `F_{p384}`: for `a % p_384 != 0` (including any `0 < a < p_384`),
/// `(a * spec_p384_fp_inv(a)) % p_384 == 1`.
pub proof fn lemma_p384_fp_inv_mul(a: nat)
    requires
        a % spec_p384_p() != 0 || (0 < a && a < spec_p384_p()),
    ensures
        spec_p384_fp_inv(a) < spec_p384_p(),
        spec_p384_fp_inv(a) != 0,
        (a * spec_p384_fp_inv(a)) % spec_p384_p() == 1,
        ((a % spec_p384_p()) * spec_p384_fp_inv(a)) % spec_p384_p() == 1,
{
    lemma_p384_constants_facts();
    lemma_p384_p_is_prime();
    let p = spec_p384_p();
    let pi = p as int;
    if 0 < a && a < p {
        lemma_mod_small_int(a as int, pi);
    }
    let ar = a % p;
    lemma_int_mod_idemp(a as int, pi);
    assert(ar % p != 0);
    lemma_fermat_little(p, ar);
    lemma_p384_pow_mod_eq_shared(ar, (p - 2) as nat, p);
    let inv = spec_p384_fp_inv(a);
    lemma_p384_pow_mod_bound(ar, (p - 2) as nat, p);
    assert((ar * inv) % p == 1);
    lemma_int_mul_mod_congr(a as int, ar as int, inv as int, inv as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound((a * inv) as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound((ar * inv) as int, pi);
    if inv == 0 {
        assert(ar * 0 == 0);
        lemma_mod_small_int(0, pi);
        assert(false);
    }
}

/// Fermat's Little Theorem in `F_{n384}`: for `1 <= s < n_384`, `(s * spec_p384_fn_inv(s)) % n_384 == 1`.
pub proof fn lemma_p384_fn_inv_mul(s: nat)
    requires
        1 <= s < spec_p384_n(),
    ensures
        spec_p384_fn_inv(s) < spec_p384_n(),
        spec_p384_fn_inv(s) != 0,
        spec_p384_fn_inv(s) == spec_p384_pow_mod(s, (spec_p384_n() - 2) as nat, spec_p384_n()),
        (s * spec_p384_fn_inv(s)) % spec_p384_n() == 1,
{
    lemma_p384_constants_facts();
    lemma_p384_n_is_prime();
    let n = spec_p384_n();
    lemma_mod_small_int(s as int, n as int);
    assert(s % n == s && s % n != 0);
    lemma_fermat_little(n, s);
    lemma_p384_pow_mod_eq_shared(s, (n - 2) as nat, n);
    lemma_p384_pow_mod_bound(s, (n - 2) as nat, n);
    let inv = spec_p384_fn_inv(s);
    if inv == 0 {
        assert(s * 0 == 0);
        lemma_mod_small_int(0, n as int);
        assert(false);
    }
}

/// Cancellation in prime field `F_{p384}`: if `c % p != 0` and `(c * x) % p == (c * y) % p`, then `x % p == y % p`.
proof fn lemma_p384_fp_cancel(c: int, x: int, y: int)
    requires
        c % (spec_p384_p() as int) != 0,
        (c * x) % (spec_p384_p() as int) == (c * y) % (spec_p384_p() as int),
    ensures
        x % (spec_p384_p() as int) == y % (spec_p384_p() as int),
{
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    lemma_int_mod_idemp(c, pi);
    let cr: nat = (c % pi) as nat;
    assert((cr % p) as int == c % pi);
    lemma_p384_fp_inv_mul(cr);
    let ci = spec_p384_fp_inv(cr) as int;
    assert(((cr as int) * ci) % pi == 1);
    lemma_mod_small_int(1, pi);
    lemma_int_mul_mod_congr(c, cr as int, ci, ci, pi);
    assert((c * ci) % pi == 1);
    lemma_int_mul_mod_congr(ci, ci, c * x, c * y, pi);
    assert(ci * (c * x) == (c * ci) * x && ci * (c * y) == (c * ci) * y) by (nonlinear_arith);
    lemma_int_mul_mod_congr(c * ci, 1, x, x, pi);
    lemma_int_mul_mod_congr(c * ci, 1, y, y, pi);
    lemma_int_mod_idemp(x, pi);
    lemma_int_mod_idemp(y, pi);
}

proof fn lemma_p384_fp_nonzero_prod(a: int, b: int)
    requires
        a % (spec_p384_p() as int) != 0,
        b % (spec_p384_p() as int) != 0,
    ensures
        (a * b) % (spec_p384_p() as int) != 0,
{
    lemma_p384_constants_facts();
    let pi = spec_p384_p() as int;
    if (a * b) % pi == 0 {
        lemma_mod_small_int(0, pi);
        assert((a * 0) % pi == 0);
        lemma_p384_fp_cancel(a, b, 0);
    }
}

/// Textbook affine point on NIST P-384 (`Infinity` or canonical `Finite { x, y }`).
pub enum P384Affine {
    Infinity,
    Finite { x: nat, y: nat },
}

pub open spec fn spec_p384_aff_x(pt: P384Affine) -> nat {
    match pt { P384Affine::Finite { x, .. } => x, P384Affine::Infinity => 0 }
}

pub open spec fn spec_p384_aff_y(pt: P384Affine) -> nat {
    match pt { P384Affine::Finite { y, .. } => y, P384Affine::Infinity => 0 }
}

/// Well-formedness of a textbook affine P-384 point (`Infinity` or `spec_on_p384_affine(x, y)`).
pub open spec fn spec_p384_affine_wf(pt: P384Affine) -> bool {
    match pt {
        P384Affine::Infinity => true,
        P384Affine::Finite { x, y } => spec_on_p384_affine(x, y),
    }
}

/// Affine point negation `-(x, y) = (x, (-y) mod p)` on NIST P-384.
pub open spec fn spec_p384_neg_affine(pt: P384Affine) -> P384Affine {
    let p = spec_p384_p();
    match pt {
        P384Affine::Infinity => P384Affine::Infinity,
        P384Affine::Finite { x, y } => P384Affine::Finite { x, y: ((p - (y % p)) as nat) % p },
    }
}

/// Textbook affine Weierstrass chord-and-tangent addition on NIST P-384 (`y^2 = x^3 - 3x + b mod p`).
pub open spec fn spec_p384_add_affine(p1: P384Affine, p2: P384Affine) -> P384Affine {
    let p = spec_p384_p();
    match (p1, p2) {
        (P384Affine::Infinity, _) => p2,
        (_, P384Affine::Infinity) => p1,
        (P384Affine::Finite { x: x1, y: y1 }, P384Affine::Finite { x: x2, y: y2 }) => {
            if x1 == x2 {
                if (y1 + y2) % p == 0 {
                    P384Affine::Infinity
                } else {
                    let lam = (((3 * x1 * x1 + ((p - 3) as nat)) % p)
                        * spec_p384_fp_inv((2 * y1) % p))
                        % p;
                    let x3 = ((lam * lam + 2 * p - 2 * x1) as nat) % p;
                    let y3 = ((lam * ((x1 + p - x3) as nat) + p - y1) as nat) % p;
                    P384Affine::Finite { x: x3, y: y3 }
                }
            } else {
                let lam = ((((y2 + p - y1) as nat) % p)
                    * spec_p384_fp_inv(((x2 + p - x1) as nat) % p))
                    % p;
                let x3 = ((lam * lam + 2 * p - x1 - x2) as nat) % p;
                let y3 = ((lam * ((x1 + p - x3) as nat) + p - y1) as nat) % p;
                P384Affine::Finite { x: x3, y: y3 }
            }
        }
    }
}

/// NIST P-384 generator `G` as a textbook affine point.
pub open spec fn spec_p384_g() -> P384Affine {
    P384Affine::Finite { x: spec_p384_gx(), y: spec_p384_gy() }
}

/// Projective-to-affine map `(X : Y : Z) -> (X * Z^-2 mod p, Y * Z^-3 mod p)` (or `Infinity` if `Z mod p == 0`).
pub open spec fn spec_p384_jac_to_affine(pt: P384JacSpec) -> P384Affine {
    let p = spec_p384_p();
    let z = pt.z % p;
    if z == 0 {
        P384Affine::Infinity
    } else {
        let zi = spec_p384_fp_inv(z);
        let zi2 = (zi * zi) % p;
        let zi3 = (zi2 * zi) % p;
        P384Affine::Finite {
            x: ((pt.x % p) * zi2) % p,
            y: ((pt.y % p) * zi3) % p,
        }
    }
}

proof fn lemma_p384_on_affine_iff_err(x: nat, y: nat)
    ensures
        spec_on_p384_affine(x, y)
            <==> (x < spec_p384_p()
                && y < spec_p384_p()
                && spec_p384_curve_err_int(x as int, y as int, 1) % (spec_p384_p() as int) == 0),
{
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    if x < p && y < p {
        lemma_on_p384_jacobian_iff_err(x, y, 1);
        reveal(spec_on_p384_jacobian_vals);
        assert(1nat * 1nat == 1nat);
        assert((((p - 3) as nat) * x) * 1nat == ((p - 3) as nat) * x);
        assert(spec_p384_b() * 1nat == spec_p384_b());
    }
}

proof fn lemma_p384_ring_cube_diff(a: int, b: int)
    by (nonlinear_arith)
    ensures
        (a * a * a - 3 * a) - (b * b * b - 3 * b) == (a - b) * (a * a + a * b + b * b - 3),
{
}

proof fn lemma_p384_ring_chord_cancel(dyi: int, syi: int, dxi: int, li: int)
    by (nonlinear_arith)
    ensures
        dyi * syi - (dyi - li * dxi) * syi == dxi * (li * syi),
{
}

proof fn lemma_p384_ring_unified_rel2_alt(y1i: int, y2i: int, dxi: int, li: int)
    by (nonlinear_arith)
    ensures
        2 * li * y1i + (li * li) * dxi == li * (y1i + y2i) - li * (y2i - y1i - li * dxi),
{
}

proof fn lemma_p384_ring_unified_y3_sq(y1i: int, d13: int, li: int)
    by (nonlinear_arith)
    ensures
        (li * (-d13) - y1i) * (li * (-d13) - y1i) - y1i * y1i
            == ((li * li) * d13) * d13 + d13 * (2 * li * y1i),
        ((li * li) * d13) * d13 == d13 * ((li * li) * d13),
{
}

proof fn lemma_p384_ring_unified_d13(x1i: int, x2i: int, l2: int)
    by (nonlinear_arith)
    ensures
        l2 * (l2 - x1i - x2i - x1i)
            - ((l2 - x1i - x2i) * (l2 - x1i - x2i) + (l2 - x1i - x2i) * x1i + x1i * x1i - 3)
            == l2 * (x2i - x1i) - (x1i * x1i + x1i * x2i + x2i * x2i - 3),
{
}

/// Unified slope relation for any finite affine sum `p1 + p2 = Finite { x3, y3 }` on P-384:
/// returns `lam < p` such that `y2 - y1 == lam*(x2 - x1) (mod p)`,
/// `lam*(y1 + y2) == x1^2 + x1*x2 + x2^2 - 3 (mod p)`, `x3 == lam^2 - x1 - x2 (mod p)`,
/// and `y3 == lam*(x1 - x3) - y1 (mod p)`.
proof fn lemma_p384_add_affine_unified(
    x1: nat,
    y1: nat,
    x2: nat,
    y2: nat,
) -> (lam: nat)
    requires
        spec_on_p384_affine(x1, y1),
        spec_on_p384_affine(x2, y2),
        !(x1 == x2 && (y1 + y2) % spec_p384_p() == 0),
    ensures
        lam < spec_p384_p(),
        ({
            let sum = spec_p384_add_affine(
                P384Affine::Finite { x: x1, y: y1 },
                P384Affine::Finite { x: x2, y: y2 },
            );
            let pi = spec_p384_p() as int;
            let x1i = x1 as int;
            let y1i = y1 as int;
            let x2i = x2 as int;
            let y2i = y2 as int;
            let x3 = spec_p384_aff_x(sum);
            let y3 = spec_p384_aff_y(sum);
            let x3i = x3 as int;
            let y3i = y3 as int;
            let li = lam as int;
            spec_p384_affine_wf(sum)
            && sum != P384Affine::Infinity
            && sum == (P384Affine::Finite { x: x3, y: y3 })
            && (x1 == x2 ==> (y1 == y2 && y1 != 0 && ((2 * y1i * li - (3 * x1i * x1i - 3)) % pi == 0)))
            && ((y2i - y1i - li * (x2i - x1i)) % pi == 0)
            && ((li * (y1i + y2i) - (x1i * x1i + x1i * x2i + x2i * x2i - 3)) % pi == 0)
            && ((x3i - (li * li - x1i - x2i)) % pi == 0)
            && ((y3i - (li * (x1i - x3i) - y1i)) % pi == 0)
            && ((y3i - (-y2i - li * (x3i - x2i))) % pi == 0)
        }),
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    lemma_p384_on_affine_iff_err(x1, y1);
    lemma_p384_on_affine_iff_err(x2, y2);
    reveal(spec_p384_curve_err_int);
    let p = spec_p384_p();
    let pi = p as int;
    let bi = spec_p384_b() as int;
    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let e1 = y1i * y1i - (x1i * x1i * x1i - 3 * x1i + bi);
    let e2 = y2i * y2i - (x2i * x2i * x2i - 3 * x2i + bi);
    assert(1int * 1int == 1int);
    assert(3 * x1i * 1int == 3 * x1i && 3 * x2i * 1int == 3 * x2i && bi * 1int == bi);
    assert(spec_p384_curve_err_int(x1i, y1i, 1) == e1 && spec_p384_curve_err_int(x2i, y2i, 1) == e2);
    assert(e1 % pi == 0 && e2 % pi == 0);
    lemma_mod_small_int(0, pi);

    let lam: nat = if x1 == x2 {
        (((3 * x1 * x1 + ((p - 3) as nat)) % p) * spec_p384_fp_inv((2 * y1) % p)) % p
    } else {
        ((((y2 + p - y1) as nat) % p) * spec_p384_fp_inv(((x2 + p - x1) as nat) % p)) % p
    };
    vstd::arithmetic::div_mod::lemma_mod_bound(lam as int, pi);
    let li = lam as int;
    let x3 = ((lam * lam + 2 * p - (if x1 == x2 { 2 * x1 } else { x1 + x2 })) as nat) % p;
    let y3 = ((lam * ((x1 + p - x3) as nat) + p - y1) as nat) % p;
    vstd::arithmetic::div_mod::lemma_mod_bound(x3 as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(y3 as int, pi);
    let x3i = x3 as int;
    let y3i = y3 as int;

    if x1 == x2 {
        lemma_int_sub_mod_congr(e2, 0, e1, 0, pi);
        lemma_ring_3x2_shift(y1i, y2i);
        assert(y2i + y1i == y1i + y2i);
        assert(e2 - e1 == (y2i - y1i) * (y1i + y2i));
        assert(((y1i + y2i) as nat) % p == (y1 + y2) % p);
        vstd::arithmetic::div_mod::lemma_mod_bound(y1i + y2i, pi);
        assert((y1i + y2i) % pi != 0);
        if (y2i - y1i) % pi != 0 {
            lemma_p384_fp_nonzero_prod(y2i - y1i, y1i + y2i);
            assert(false);
        }
        if y2 != y1 {
            let dy_pos: nat = (y2 + p - y1) as nat;
            lemma_mod_congruent_eq(y2i - y1i, dy_pos as int, 1, pi);
            lemma_p384_lt_2p_mod_zero_eq_p(dy_pos, p);
            assert(false);
        }
        assert(y1 == y2 && y1 != 0);
        if (2 * y1) % p == 0 {
            lemma_p384_lt_2p_mod_zero_eq_p(2 * y1, p);
            assert((2 * y1) % 2 == 0);
            assert(false);
        }
        let dy = (2 * y1) % p;
        lemma_mod_small_int(dy as int, pi);
        lemma_p384_fp_inv_mul(dy);
        let dyi = spec_p384_fp_inv(dy);
        let num = (3 * x1 * x1 + ((p - 3) as nat)) % p;
        lemma_int_mod_idemp((3 * x1 * x1 + ((p - 3) as nat)) as int, pi);
        lemma_int_mod_idemp((2 * y1) as int, pi);
        lemma_int_mod_idemp((num * dyi) as int, pi);
        assert(((2 * y1) as int) == 2 * y1i && (dy as int) == (2 * y1i) % pi);
        assert(li == ((num * dyi) as int) % pi);
        assert((num as int) == (3 * x1i * x1i + pi - 3) % pi);
        lemma_int_mul_mod_congr(2 * y1i, dy as int, li, (num * dyi) as int, pi);
        lemma_ring_mul_assoc3(dy as int, num as int, dyi as int);
        lemma_ring_mul_assoc3(dy as int, num as int, 1);
        lemma_ring_mul_assoc3(num as int, dy as int, dyi as int);
        assert((dy as int) * ((num * dyi) as int) == (num as int) * ((dy * dyi) as int));
        lemma_mod_small_int(1, pi);
        assert(((dy * dyi) as int) % pi == 1);
        lemma_int_mul_mod_congr(num as int, 3 * x1i * x1i + pi - 3, (dy * dyi) as int, 1, pi);
        assert((3 * x1i * x1i + pi - 3) * 1 == 3 * x1i * x1i + pi - 3);
        lemma_mod_congruent_eq(3 * x1i * x1i - 3, 3 * x1i * x1i + pi - 3, 1, pi);
        lemma_int_mod_eq_iff_sub_mod_zero(2 * y1i * li, 3 * x1i * x1i - 3, pi);
        assert((2 * y1i * li - (3 * x1i * x1i - 3)) % pi == 0);
        lemma_ring_zero_mul(li);
        assert(x2i - x1i == 0 && li * (x2i - x1i) == 0);
        assert(y2i - y1i - li * (x2i - x1i) == 0);
        lemma_ring_mul_add2(y1i, y1i, li);
        lemma_ring_mul_assoc3(2, y1i, li);
        lemma_ring_mul_assoc3(y1i, li, 1);
        assert(2 * y1i == y1i + y1i);
        assert(li * (y1i + y2i) == 2 * y1i * li);
        lemma_ring_mul_assoc3(3, x1i, x1i);
        assert(x1i * x1i + x1i * x2i + x2i * x2i == 3 * x1i * x1i);
        assert(
            li * (y1i + y2i) - (x1i * x1i + x1i * x2i + x2i * x2i - 3)
                == 2 * y1i * li - (3 * x1i * x1i - 3)
        );
    } else {
        let dx_raw: nat = (x2 + p - x1) as nat;
        let dx = dx_raw % p;
        vstd::arithmetic::div_mod::lemma_mod_bound(dx_raw as int, pi);
        lemma_mod_congruent_eq(x2i - x1i, dx_raw as int, 1, pi);
        if dx == 0 {
            lemma_p384_lt_2p_mod_zero_eq_p(dx_raw, p);
            assert(false);
        }
        lemma_mod_small_int(dx as int, pi);
        lemma_p384_fp_inv_mul(dx);
        let dxi = spec_p384_fp_inv(dx);
        let dy_raw: nat = (y2 + p - y1) as nat;
        let dy = dy_raw % p;
        lemma_int_mod_idemp(dx_raw as int, pi);
        lemma_int_mod_idemp(dy_raw as int, pi);
        lemma_int_mod_idemp((dy * dxi) as int, pi);
        lemma_mod_congruent_eq(y2i - y1i, dy_raw as int, 1, pi);
        assert((dx as int) == (dx_raw as int) % pi && (dy as int) == (dy_raw as int) % pi);
        assert(li == ((dy * dxi) as int) % pi);
        lemma_int_mul_mod_congr(li, (dy * dxi) as int, x2i - x1i, dx as int, pi);
        lemma_ring_mul_assoc3(dy as int, dxi as int, dx as int);
        lemma_ring_mul_assoc3(dxi as int, dx as int, 1);
        assert(((dy * dxi) as int) * (dx as int) == (dy as int) * ((dx * dxi) as int));
        lemma_mod_small_int(1, pi);
        assert(((dx * dxi) as int) % pi == 1);
        lemma_int_mul_mod_congr(dy as int, y2i - y1i, (dx * dxi) as int, 1, pi);
        assert((y2i - y1i) * 1 == y2i - y1i);
        lemma_int_mod_eq_iff_sub_mod_zero(y2i - y1i, li * (x2i - x1i), pi);
        assert(((y2i - y1i) - li * (x2i - x1i)) % pi == 0);

        lemma_int_sub_mod_congr(e2, 0, e1, 0, pi);
        let x_quad = x1i * x1i + x1i * x2i + x2i * x2i - 3;
        lemma_p384_ring_cube_diff(x2i, x1i);
        assert(x2i * x2i + x2i * x1i + x1i * x1i - 3 == x_quad) by {
            lemma_ring_mul_assoc3(x2i, x1i, 1);
        };
        lemma_ring_3x2_shift(y1i, y2i);
        assert(y2i + y1i == y1i + y2i);
        assert(e2 - e1 == (y2i - y1i) * (y1i + y2i) - (x2i - x1i) * x_quad);
        lemma_p384_ring_chord_cancel(y2i - y1i, y1i + y2i, x2i - x1i, li);
        lemma_ring_mul_add2(li * (y1i + y2i), x_quad, x2i - x1i);
        assert(
            (y2i - y1i) * (y1i + y2i) - (x2i - x1i) * x_quad
                - ((y2i - y1i) - li * (x2i - x1i)) * (y1i + y2i)
                == (x2i - x1i) * (li * (y1i + y2i) - x_quad)
        );
        lemma_int_mul_mod_congr((y2i - y1i) - li * (x2i - x1i), 0, y1i + y2i, y1i + y2i, pi);
        lemma_ring_zero_mul(y1i + y2i);
        assert(0 * (y1i + y2i) == 0);
        lemma_int_sub_mod_congr(
            e2 - e1,
            0,
            ((y2i - y1i) - li * (x2i - x1i)) * (y1i + y2i),
            0,
            pi,
        );
        let rel = li * (y1i + y2i) - x_quad;
        assert(((x2i - x1i) * rel) % pi == 0);
        lemma_ring_zero_mul(x2i - x1i);
        assert(((x2i - x1i) * 0) % pi == 0);
        lemma_p384_fp_cancel(x2i - x1i, rel, 0);
    }

    let x_sub: nat = if x1 == x2 { 2 * x1 } else { x1 + x2 };
    assert((x_sub as int) == x1i + x2i && x_sub < 2 * p);
    let x3_raw_nat: nat = (lam * lam + 2 * p - x_sub) as nat;
    assert((lam * lam) as int == li * li);
    assert((x3_raw_nat as int) - (li * li - x1i - x2i) == 2 * pi);
    lemma_mod_congruent_eq(li * li - x1i - x2i, x3_raw_nat as int, 2, pi);
    lemma_mod_small_int(x3i, pi);
    assert(x3i == (x3_raw_nat as int) % pi);
    lemma_int_mod_eq_iff_sub_mod_zero(x3i, li * li - x1i - x2i, pi);

    let dx13: nat = (x1 + p - x3) as nat;
    let y3_raw_nat: nat = (lam * dx13 + p - y1) as nat;
    assert((dx13 as int) == x1i + pi - x3i && (lam * dx13) as int == li * (x1i + pi - x3i));
    assert(x1i + pi - x3i == (x1i - x3i) + pi);
    lemma_ring_mul_add2(x1i - x3i, pi, li);
    lemma_ring_mul_add2(li, 1, pi);
    assert((y3_raw_nat as int) - (li * (x1i - x3i) - y1i) == (li + 1) * pi);
    lemma_mod_congruent_eq(li * (x1i - x3i) - y1i, y3_raw_nat as int, li + 1, pi);
    lemma_mod_small_int(y3i, pi);
    assert(y3i == (y3_raw_nat as int) % pi);
    lemma_int_mod_eq_iff_sub_mod_zero(y3i, li * (x1i - x3i) - y1i, pi);

    lemma_mod_small_int(0, pi);
    lemma_ring_mul_add2(x1i - x3i, x2i - x1i, li);
    lemma_ring_mul_add2(x3i, x2i, li);
    lemma_ring_mul_add2(x2i, x3i, li);
    assert((x1i - x3i) + (x2i - x1i) == x2i - x3i);
    assert(li * (x2i - x3i) == -(li * (x3i - x2i)));
    assert(
        (y3i - (-y2i - li * (x3i - x2i)))
            == (y3i - (li * (x1i - x3i) - y1i)) + (y2i - y1i - li * (x2i - x1i))
    );
    lemma_int_add_mod_congr(
        y3i - (li * (x1i - x3i) - y1i),
        0,
        y2i - y1i - li * (x2i - x1i),
        0,
        pi,
    );

    let x3_ideal = li * li - x1i - x2i;
    let y3_ideal = li * (x1i - x3_ideal) - y1i;
    assert(x3i % pi == x3_ideal % pi);
    lemma_int_sub_mod_congr(x1i, x1i, x3i, x3_ideal, pi);
    lemma_int_mul_mod_congr(li, li, x1i - x3i, x1i - x3_ideal, pi);
    lemma_int_sub_mod_congr(li * (x1i - x3i), li * (x1i - x3_ideal), y1i, y1i, pi);
    assert(y3i % pi == y3_ideal % pi);
    lemma_curve_err_mod_congr(x3i, y3i, 1, x3_ideal, y3_ideal, 1);

    let rel1 = y2i - y1i - li * (x2i - x1i);
    let rel2 = li * (y1i + y2i) - (x1i * x1i + x1i * x2i + x2i * x2i - 3);
    let l2 = li * li;
    let rel2_alt = 2 * li * y1i + l2 * (x2i - x1i) - (x1i * x1i + x1i * x2i + x2i * x2i - 3);
    lemma_p384_ring_unified_rel2_alt(y1i, y2i, x2i - x1i, li);
    assert(rel2_alt == rel2 - li * rel1);
    let e3_ideal = y3_ideal * y3_ideal - (x3_ideal * x3_ideal * x3_ideal - 3 * x3_ideal + bi);
    let d13 = x3_ideal - x1i;
    assert(x1i - x3_ideal == -d13);
    lemma_p384_ring_unified_y3_sq(y1i, d13, li);
    lemma_p384_ring_cube_diff(x3_ideal, x1i);
    lemma_p384_ring_unified_d13(x1i, x2i, l2);
    lemma_ring_mul_add2(
        l2 * d13,
        x3_ideal * x3_ideal + x3_ideal * x1i + x1i * x1i - 3,
        d13,
    );
    lemma_ring_mul_add2(
        2 * li * y1i,
        l2 * (x2i - x1i) - (x1i * x1i + x1i * x2i + x2i * x2i - 3),
        d13,
    );
    assert(e3_ideal == e1 + d13 * rel2_alt);
    lemma_int_mul_mod_congr(li, li, rel1, 0, pi);
    lemma_ring_zero_mul(li);
    assert(li * 0 == 0);
    lemma_int_sub_mod_congr(rel2, 0, li * rel1, 0, pi);
    lemma_int_mul_mod_congr(d13, d13, rel2_alt, 0, pi);
    lemma_ring_zero_mul(d13);
    assert(d13 * 0 == 0);
    lemma_int_add_mod_congr(e1, 0, d13 * rel2_alt, 0, pi);
    assert(3 * x3_ideal * 1int == 3 * x3_ideal);
    assert(spec_p384_curve_err_int(x3_ideal, y3_ideal, 1) == e3_ideal);
    assert(spec_p384_curve_err_int(x3i, y3i, 1) % pi == 0);
    lemma_p384_on_affine_iff_err(x3, y3);
    lam
}

pub proof fn lemma_p384_add_affine_wf(p1: P384Affine, p2: P384Affine)
    requires
        spec_p384_affine_wf(p1),
        spec_p384_affine_wf(p2),
    ensures
        spec_p384_affine_wf(spec_p384_add_affine(p1, p2)),
{
    match (p1, p2) {
        (P384Affine::Finite { x: x1, y: y1 }, P384Affine::Finite { x: x2, y: y2 }) => {
            if !(x1 == x2 && (y1 + y2) % spec_p384_p() == 0) {
                let _ = lemma_p384_add_affine_unified(x1, y1, x2, y2);
            }
        }
        _ => {}
    }
}

pub proof fn lemma_p384_neg_affine_wf(pt: P384Affine)
    requires
        spec_p384_affine_wf(pt),
    ensures
        spec_p384_affine_wf(spec_p384_neg_affine(pt)),
        spec_p384_neg_affine(spec_p384_neg_affine(pt)) == pt,
{
    lemma_p384_constants_facts();
    if let P384Affine::Finite { x, y } = pt {
        let p = spec_p384_p();
        let pi = p as int;
        lemma_mod_small_int(y as int, pi);
        let ny_raw: nat = (p - y) as nat;
        let ny: nat = ny_raw % p;
        lemma_int_mod_idemp(ny_raw as int, pi);
        assert((ny as int) == (ny_raw as int) % pi && (ny_raw as int) == pi - (y as int));
        lemma_p384_on_affine_iff_err(x, y);
        lemma_mod_congruent_eq(-(y as int), ny_raw as int, 1, pi);
        lemma_int_mod_idemp(ny as int, pi);
        lemma_curve_err_mod_congr(x as int, ny as int, 1, x as int, -(y as int), 1);
        reveal(spec_p384_curve_err_int);
        assert((-(y as int)) * (-(y as int)) == (y as int) * (y as int)) by (nonlinear_arith);
        lemma_p384_on_affine_iff_err(x, ny);
        if y == 0 {
            lemma_mod_congruent_eq(0, p as int, 1, pi);
            lemma_mod_small_int(0, pi);
            assert(ny == 0);
        } else {
            lemma_mod_small_int((p - y) as int, pi);
            assert(ny == (p - y) as nat);
            lemma_mod_small_int(ny as int, pi);
            lemma_mod_small_int((p - ny) as int, pi);
        }
    }
}

/// Projecting a curve-valid Jacobian point `(X : Y : Z)` yields a well-formed `P384Affine` point,
/// and recovers `X == ax * Z^2 (mod p)`, `Y == ay * Z^3 (mod p)`.
pub proof fn lemma_p384_jac_to_affine_wf(pt: P384JacSpec)
    requires
        spec_on_p384_jacobian_vals(pt.x, pt.y, pt.z),
    ensures
        spec_p384_affine_wf(spec_p384_jac_to_affine(pt)),
        match spec_p384_jac_to_affine(pt) {
            P384Affine::Infinity => (pt.z % spec_p384_p()) == 0,
            P384Affine::Finite { x: ax, y: ay } => {
                let p = spec_p384_p();
                let pi = p as int;
                let z = (pt.z % p) as int;
                (pt.z % p) != 0
                && ((pt.x % p) as int) % pi == ((ax as int) * z * z) % pi
                && ((pt.y % p) as int) % pi == ((ay as int) * z * z * z) % pi
            }
        },
{
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let x = pt.x % p;
    let y = pt.y % p;
    let z = pt.z % p;
    if z != 0 {
        lemma_on_p384_jacobian_mod_reduce(pt.x, pt.y, pt.z);
        lemma_on_p384_jacobian_iff_err(x, y, z);
        lemma_mod_small_int(z as int, pi);
        lemma_p384_fp_inv_mul(z);
        let zi = spec_p384_fp_inv(z);
        let zi2 = (zi * zi) % p;
        let zi3 = (zi2 * zi) % p;
        let ax = (x * zi2) % p;
        let ay = (y * zi3) % p;
        lemma_int_mod_idemp((zi * zi) as int, pi);
        lemma_int_mod_idemp((zi2 * zi) as int, pi);
        lemma_int_mod_idemp((x * zi2) as int, pi);
        lemma_int_mod_idemp((y * zi3) as int, pi);
        lemma_mod_small_int(1, pi);

        let z_i = z as int;
        let zi_i = zi as int;
        assert((zi2 as int) == (zi_i * zi_i) % pi && (zi3 as int) == ((zi2 as int) * zi_i) % pi);
        assert((ax as int) == ((x as int) * (zi2 as int)) % pi);
        assert((ay as int) == ((y as int) * (zi3 as int)) % pi);
        assert(((z * zi) as int) == z_i * zi_i && (z_i * zi_i) % pi == 1);
        lemma_int_mul_mod_congr(z_i * zi_i, 1, z_i * zi_i, 1, pi);
        assert((z_i * zi_i) * (z_i * zi_i) == (z_i * z_i) * (zi_i * zi_i)) by (nonlinear_arith);
        lemma_int_mul_mod_congr(z_i * z_i, z_i * z_i, zi2 as int, zi_i * zi_i, pi);
        assert(((z_i * z_i) * (zi2 as int)) % pi == 1);

        lemma_int_mul_mod_congr((z_i * z_i) * (zi2 as int), 1, z_i * zi_i, 1, pi);
        assert(((z_i * z_i) * (zi2 as int)) * (z_i * zi_i) == (z_i * z_i * z_i) * ((zi2 as int) * zi_i))
            by (nonlinear_arith);
        lemma_int_mul_mod_congr(z_i * z_i * z_i, z_i * z_i * z_i, zi3 as int, (zi2 as int) * zi_i, pi);
        assert(((z_i * z_i * z_i) * (zi3 as int)) % pi == 1);

        lemma_int_mul_mod_congr(ax as int, (x as int) * (zi2 as int), z_i * z_i, z_i * z_i, pi);
        assert(((x as int) * (zi2 as int)) * (z_i * z_i) == (x as int) * ((z_i * z_i) * (zi2 as int)))
            by (nonlinear_arith);
        lemma_int_mul_mod_congr(x as int, x as int, (z_i * z_i) * (zi2 as int), 1, pi);
        lemma_mod_small_int(x as int, pi);
        assert(((ax as int) * z_i * z_i) == (ax as int) * (z_i * z_i)) by (nonlinear_arith);
        assert(((ax as int) * z_i * z_i) % pi == (x as int) % pi);

        lemma_int_mul_mod_congr(ay as int, (y as int) * (zi3 as int), z_i * z_i * z_i, z_i * z_i * z_i, pi);
        assert(((y as int) * (zi3 as int)) * (z_i * z_i * z_i) == (y as int) * ((z_i * z_i * z_i) * (zi3 as int)))
            by (nonlinear_arith);
        lemma_int_mul_mod_congr(y as int, y as int, (z_i * z_i * z_i) * (zi3 as int), 1, pi);
        lemma_mod_small_int(y as int, pi);
        assert(((ay as int) * z_i * z_i * z_i) == (ay as int) * (z_i * z_i * z_i)) by (nonlinear_arith);
        assert(((ay as int) * z_i * z_i * z_i) % pi == (y as int) % pi);

        lemma_curve_err_mod_congr(x as int, y as int, z_i, (ax as int) * z_i * z_i, (ay as int) * z_i * z_i * z_i, z_i);
        reveal(spec_p384_curve_err_int);
        let axi = ax as int;
        let ayi = ay as int;
        let bi = spec_p384_b() as int;
        let z2 = z_i * z_i;
        let z3 = z2 * z_i;
        let z4 = z2 * z2;
        let z6 = z4 * z2;
        let err_aff = ayi * ayi - (axi * axi * axi - 3 * axi + bi);
        assert(ayi * z_i * z_i * z_i == ayi * z3 && axi * z_i * z_i == axi * z2 && z3 * z3 == z6 && z2 * z2 * z2 == z6)
            by (nonlinear_arith)
            requires
                z2 == z_i * z_i,
                z3 == z2 * z_i,
                z4 == z2 * z2,
                z6 == z4 * z2,
        ;
        assert((ayi * z3) * (ayi * z3) == (ayi * ayi) * z6) by (nonlinear_arith)
            requires z3 * z3 == z6;
        assert(
            (axi * z2) * (axi * z2) * (axi * z2) == (axi * axi * axi) * z6
                && 3 * (axi * z2) * z4 == (3 * axi) * z6
        ) by (nonlinear_arith)
            requires z2 * z2 * z2 == z6 && z2 * z4 == z6;
        assert(
            (ayi * ayi) * z6 - ((axi * axi * axi) * z6 - (3 * axi) * z6 + bi * z6)
                == z6 * err_aff
        ) by (nonlinear_arith)
            requires err_aff == ayi * ayi - (axi * axi * axi - 3 * axi + bi);
        assert((z6 * err_aff) % pi == 0);
        lemma_p384_fp_nonzero_prod(z_i, z_i);
        lemma_p384_fp_nonzero_prod(z2, z2);
        lemma_p384_fp_nonzero_prod(z4, z2);
        lemma_mod_small_int(0, pi);
        assert(z6 * 0 == 0);
        assert((z6 * 0) % pi == 0);
        lemma_p384_fp_cancel(z6, err_aff, 0);
        assert(1int * 1int == 1int && 3 * axi * 1int == 3 * axi && bi * 1int == bi);
        assert(spec_p384_curve_err_int(axi, ayi, 1) == err_aff);
        lemma_p384_on_affine_iff_err(ax, ay);
    }
}

/// Refinement theorem: Jacobian point doubling refines textbook affine point addition `P + P`.
#[verifier::rlimit(25)]
pub proof fn lemma_p384_jac_double_affine(pt: P384JacSpec)
    requires
        spec_on_p384_jacobian_vals(pt.x, pt.y, pt.z),
    ensures
        spec_p384_jac_to_affine(spec_p384_jac_double(pt))
            == spec_p384_add_affine(spec_p384_jac_to_affine(pt), spec_p384_jac_to_affine(pt)),
{
    lemma_p384_constants_facts();
    lemma_p384_jac_to_affine_wf(pt);
    lemma_p384_jac_double_on_curve(pt);
    let out = spec_p384_jac_double(pt);
    lemma_p384_jac_to_affine_wf(out);
    reveal(spec_p384_jac_double);
    let p = spec_p384_p();
    let pi = p as int;
    let x1 = (pt.x % p) as int;
    let y1 = (pt.y % p) as int;
    let z1 = (pt.z % p) as int;
    lemma_mod_small_int(0, pi);
    if z1 == 0 {
        assert(out.z % p == 0);
    } else {
        let ax = spec_p384_aff_x(spec_p384_jac_to_affine(pt));
        let ay = spec_p384_aff_y(spec_p384_jac_to_affine(pt));
        assert(spec_p384_jac_to_affine(pt) == (P384Affine::Finite { x: ax, y: ay }));
        let axi = ax as int;
        let ayi = ay as int;
        lemma_mod_small_int(z1, pi);
        lemma_p384_fp_nonzero_prod(z1, z1);
        lemma_p384_fp_nonzero_prod(z1 * z1, z1);
        if y1 == 0 {
            assert((0 * z1 * z1 * z1) % pi == 0);
            lemma_p384_fp_cancel(z1 * z1 * z1, ayi, 0);
            lemma_mod_small_int(ayi, pi);
            assert(ay == 0 && (ay + ay) % p == 0);
            assert(out.z % p == 0);
        } else {
            if ay == 0 {
                assert(((ay as int) * z1 * z1 * z1) == 0);
                lemma_mod_small_int(y1, pi);
                assert(false);
            }
            assert((ay + ay) % p != 0) by (nonlinear_arith)
                requires
                    0 < ay < p,
                    p % 2 == 1,
            ;
            let lam = lemma_p384_add_affine_unified(ax, ay, ax, ay);
            let li = lam as int;
            let aff_sum = spec_p384_add_affine(spec_p384_jac_to_affine(pt), spec_p384_jac_to_affine(pt));
            let x_aff = spec_p384_aff_x(aff_sum);
            let y_aff = spec_p384_aff_y(aff_sum);
            let xai = x_aff as int;
            let yai = y_aff as int;
            lemma_mod_small_int(x1, pi);
            lemma_mod_small_int(y1, pi);
            lemma_mod_small_int(z1, pi);
            lemma_mod_small_int(2, pi);
            assert(2int % pi != 0);
            lemma_p384_fp_nonzero_prod(2, y1);
            lemma_p384_fp_nonzero_prod(2 * y1, z1);
            let z3 = (2 * y1 * z1) % pi;
            lemma_int_mod_idemp(2 * y1 * z1, pi);
            assert((out.z % p) as int == z3 && z3 != 0);
            let ox = spec_p384_aff_x(spec_p384_jac_to_affine(out));
            let oy = spec_p384_aff_y(spec_p384_jac_to_affine(out));

            let m = 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
            let s = 4 * x1 * y1 * y1;
            let x3 = (m * m - 2 * s) % pi;
            let y3 = (m * (s - x3) - 8 * y1 * y1 * y1 * y1) % pi;
            lemma_int_mod_idemp(m * m - 2 * s, pi);
            lemma_int_mod_idemp(m * (s - x3) - 8 * y1 * y1 * y1 * y1, pi);
            assert(((out.x % p) as int) == x3 && ((out.y % p) as int) == y3);

            let z1_2 = z1 * z1;
            let z1_3 = z1_2 * z1;
            let z1_4 = z1_2 * z1_2;
            assert(axi * z1 * z1 == axi * z1_2 && ayi * z1 * z1 * z1 == ayi * z1_3)
                by (nonlinear_arith) requires z1_2 == z1 * z1 && z1_3 == z1_2 * z1;
            lemma_int_mul_mod_congr(x1, axi * z1_2, x1, axi * z1_2, pi);
            assert((axi * z1_2) * (axi * z1_2) == axi * axi * z1_4) by (nonlinear_arith)
                requires z1_4 == z1_2 * z1_2;
            assert(m == 3 * (x1 * x1) - 3 * z1_4) by (nonlinear_arith)
                requires z1_2 == z1 * z1 && z1_4 == z1_2 * z1_2 && m == 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
            lemma_int_mul_mod_congr(3, 3, x1 * x1, axi * axi * z1_4, pi);
            lemma_int_sub_mod_congr(3 * (x1 * x1), 3 * (axi * axi * z1_4), 3 * z1_4, 3 * z1_4, pi);
            assert(3 * (axi * axi * z1_4) - 3 * z1_4 == (3 * axi * axi - 3) * z1_4) by (nonlinear_arith);
            lemma_int_mod_eq_iff_sub_mod_zero(2 * ayi * li, 3 * axi * axi - 3, pi);
            lemma_int_mul_mod_congr((3 * axi * axi - 3), 2 * ayi * li, z1_4, z1_4, pi);

            lemma_int_mul_mod_congr(2, 2, y1, ayi * z1_3, pi);
            lemma_int_mul_mod_congr(2 * y1, 2 * (ayi * z1_3), z1, z1, pi);
            assert(2 * (ayi * z1_3) * z1 == 2 * ayi * z1_4) by (nonlinear_arith)
                requires z1_2 == z1 * z1 && z1_3 == z1_2 * z1 && z1_4 == z1_2 * z1_2;
            assert(z3 % pi == (2 * ayi * z1_4) % pi);
            lemma_int_mul_mod_congr(li, li, z3, 2 * ayi * z1_4, pi);
            assert(li * (2 * ayi * z1_4) == (2 * ayi * li) * z1_4) by (nonlinear_arith);
            assert(m % pi == (li * z3) % pi);

            lemma_int_mul_mod_congr(4, 4, x1, axi * z1_2, pi);
            lemma_int_mul_mod_congr(y1, ayi * z1_3, y1, ayi * z1_3, pi);
            lemma_int_mul_mod_congr(4 * x1, 4 * (axi * z1_2), y1 * y1, (ayi * z1_3) * (ayi * z1_3), pi);
            lemma_int_mul_mod_congr(z3, 2 * ayi * z1_4, z3, 2 * ayi * z1_4, pi);
            assert(4 * (axi * z1_2) * ((ayi * z1_3) * (ayi * z1_3)) == axi * ((2 * ayi * z1_4) * (2 * ayi * z1_4)))
                by (nonlinear_arith)
                requires z1_2 == z1 * z1 && z1_3 == z1_2 * z1 && z1_4 == z1_2 * z1_2;
            lemma_int_mul_mod_congr(axi, axi, z3 * z3, (2 * ayi * z1_4) * (2 * ayi * z1_4), pi);
            assert(s == (4 * x1) * (y1 * y1)) by (nonlinear_arith)
                requires s == 4 * x1 * y1 * y1;
            assert(s % pi == (axi * (z3 * z3)) % pi);

            lemma_int_mul_mod_congr(m, li * z3, m, li * z3, pi);
            lemma_int_mul_mod_congr(2, 2, s, axi * (z3 * z3), pi);
            lemma_int_sub_mod_congr(m * m, (li * z3) * (li * z3), 2 * s, 2 * (axi * (z3 * z3)), pi);
            assert((li * z3) * (li * z3) - 2 * (axi * (z3 * z3)) == (li * li - 2 * axi) * (z3 * z3))
                by (nonlinear_arith);
            assert(li * li - axi - axi == li * li - 2 * axi);
            lemma_int_mod_eq_iff_sub_mod_zero(xai, li * li - 2 * axi, pi);
            lemma_int_mul_mod_congr(xai, li * li - 2 * axi, z3 * z3, z3 * z3, pi);
            assert(
                (z3 * z3) * (ox as int) == (ox as int) * z3 * z3
                && (z3 * z3) * xai == xai * (z3 * z3)
            ) by (nonlinear_arith);
            lemma_p384_fp_nonzero_prod(z3, z3);
            lemma_p384_fp_cancel(z3 * z3, ox as int, xai);
            lemma_mod_small_int(ox as int, pi);
            lemma_mod_small_int(xai, pi);
            assert(ox == x_aff);

            assert(x3 % pi == (xai * (z3 * z3)) % pi);
            lemma_int_sub_mod_congr(s, axi * (z3 * z3), x3, xai * (z3 * z3), pi);
            assert(axi * (z3 * z3) - xai * (z3 * z3) == (axi - xai) * (z3 * z3))
                by (nonlinear_arith);
            lemma_int_mul_mod_congr(m, li * z3, s - x3, (axi - xai) * (z3 * z3), pi);
            lemma_int_mul_mod_congr(y1 * y1, (ayi * z1_3) * (ayi * z1_3), y1 * y1, (ayi * z1_3) * (ayi * z1_3), pi);
            lemma_int_mul_mod_congr(8, 8, (y1 * y1) * (y1 * y1), ((ayi * z1_3) * (ayi * z1_3)) * ((ayi * z1_3) * (ayi * z1_3)), pi);
            lemma_int_mul_mod_congr(z3 * z3, (2 * ayi * z1_4) * (2 * ayi * z1_4), z3, 2 * ayi * z1_4, pi);
            lemma_int_mul_mod_congr(ayi, ayi, (z3 * z3) * z3, ((2 * ayi * z1_4) * (2 * ayi * z1_4)) * (2 * ayi * z1_4), pi);
            assert(
                8 * (((ayi * z1_3) * (ayi * z1_3)) * ((ayi * z1_3) * (ayi * z1_3)))
                    == ayi * (((2 * ayi * z1_4) * (2 * ayi * z1_4)) * (2 * ayi * z1_4))
            ) by (nonlinear_arith)
                requires z1_2 == z1 * z1 && z1_3 == z1_2 * z1 && z1_4 == z1_2 * z1_2;
            assert(8 * y1 * y1 * y1 * y1 == 8 * ((y1 * y1) * (y1 * y1))) by (nonlinear_arith);
            lemma_int_sub_mod_congr(
                m * (s - x3),
                (li * z3) * ((axi - xai) * (z3 * z3)),
                8 * y1 * y1 * y1 * y1,
                ayi * ((z3 * z3) * z3),
                pi,
            );
            assert(
                (li * z3) * ((axi - xai) * (z3 * z3)) - ayi * ((z3 * z3) * z3)
                    == (li * (axi - xai) - ayi) * (z3 * z3 * z3)
            ) by (nonlinear_arith);
            lemma_int_mod_eq_iff_sub_mod_zero(yai, li * (axi - xai) - ayi, pi);
            lemma_int_mul_mod_congr(yai, li * (axi - xai) - ayi, z3 * z3 * z3, z3 * z3 * z3, pi);
            assert(
                (z3 * z3 * z3) * (oy as int) == (oy as int) * z3 * z3 * z3
                && (z3 * z3 * z3) * yai == yai * (z3 * z3 * z3)
            ) by (nonlinear_arith);
            lemma_p384_fp_nonzero_prod(z3 * z3, z3);
            lemma_p384_fp_cancel(z3 * z3 * z3, oy as int, yai);
            lemma_mod_small_int(oy as int, pi);
            lemma_mod_small_int(yai, pi);
            assert(oy == y_aff);
        }
    }
}

/// Refinement theorem: Jacobian point addition refines textbook affine point addition `P1 + P2`.
#[verifier::rlimit(25)]
pub proof fn lemma_p384_jac_add_affine(p1: P384JacSpec, p2: P384JacSpec)
    requires
        spec_on_p384_jacobian_vals(p1.x, p1.y, p1.z),
        spec_on_p384_jacobian_vals(p2.x, p2.y, p2.z),
    ensures
        spec_p384_jac_to_affine(spec_p384_jac_add(p1, p2))
            == spec_p384_add_affine(spec_p384_jac_to_affine(p1), spec_p384_jac_to_affine(p2)),
{
    lemma_p384_constants_facts();
    lemma_p384_jac_to_affine_wf(p1);
    lemma_p384_jac_to_affine_wf(p2);
    lemma_p384_jac_add_on_curve(p1, p2);
    let out = spec_p384_jac_add(p1, p2);
    lemma_p384_jac_to_affine_wf(out);
    reveal(spec_p384_jac_add);
    let p = spec_p384_p();
    let pi = p as int;
    let x1 = (p1.x % p) as int;
    let y1 = (p1.y % p) as int;
    let z1 = (p1.z % p) as int;
    let x2 = (p2.x % p) as int;
    let y2 = (p2.y % p) as int;
    let z2 = (p2.z % p) as int;
    lemma_mod_small_int(0, pi);
    if z1 == 0 {
        lemma_int_mod_idemp(p2.x as int, pi);
        lemma_int_mod_idemp(p2.y as int, pi);
        lemma_int_mod_idemp(p2.z as int, pi);
        assert(out.x % p == p2.x % p && out.y % p == p2.y % p && out.z % p == p2.z % p);
    } else if z2 == 0 {
        lemma_int_mod_idemp(p1.x as int, pi);
        lemma_int_mod_idemp(p1.y as int, pi);
        lemma_int_mod_idemp(p1.z as int, pi);
        assert(out.x % p == p1.x % p && out.y % p == p1.y % p && out.z % p == p1.z % p);
    } else {
        let ax1 = spec_p384_aff_x(spec_p384_jac_to_affine(p1));
        let ay1 = spec_p384_aff_y(spec_p384_jac_to_affine(p1));
        let ax2 = spec_p384_aff_x(spec_p384_jac_to_affine(p2));
        let ay2 = spec_p384_aff_y(spec_p384_jac_to_affine(p2));
        let ax1i = ax1 as int;
        let ay1i = ay1 as int;
        let ax2i = ax2 as int;
        let ay2i = ay2 as int;
        assert(spec_p384_jac_to_affine(p1) == (P384Affine::Finite { x: ax1, y: ay1 }));
        assert(spec_p384_jac_to_affine(p2) == (P384Affine::Finite { x: ax2, y: ay2 }));
        lemma_mod_small_int(z1, pi);
        lemma_mod_small_int(z2, pi);
        lemma_p384_fp_nonzero_prod(z1, z2);
        let z12 = z1 * z2;
        let z12_2 = z12 * z12;
        let z12_3 = z12_2 * z12;
        lemma_p384_fp_nonzero_prod(z12, z12);
        lemma_p384_fp_nonzero_prod(z12_2, z12);

        let u1 = (x1 * z2 * z2) % pi;
        let u2 = (x2 * z1 * z1) % pi;
        let s1 = (y1 * z2 * z2 * z2) % pi;
        let s2 = (y2 * z1 * z1 * z1) % pi;
        lemma_int_mod_idemp(x1 * z2 * z2, pi);
        lemma_int_mod_idemp(x2 * z1 * z1, pi);
        lemma_int_mod_idemp(y1 * z2 * z2 * z2, pi);
        lemma_int_mod_idemp(y2 * z1 * z1 * z1, pi);

        let z1_2 = z1 * z1;
        let z2_2 = z2 * z2;
        let z1_3 = z1_2 * z1;
        let z2_3 = z2_2 * z2;
        assert(z1_2 * z2_2 == z12_2) by (nonlinear_arith)
            requires z1_2 == z1 * z1 && z2_2 == z2 * z2 && z12 == z1 * z2 && z12_2 == z12 * z12;
        assert(z1_3 * z2_3 == z12_3) by (nonlinear_arith)
            requires
                z1_3 == z1_2 * z1 && z2_3 == z2_2 * z2 && z12 == z1 * z2
                && z1_2 * z2_2 == z12_2 && z12_3 == z12_2 * z12;
        assert(x1 * z2 * z2 == x1 * z2_2 && (ax1i * z1 * z1) * z2_2 == ax1i * (z1_2 * z2_2))
            by (nonlinear_arith) requires z1_2 == z1 * z1 && z2_2 == z2 * z2;
        assert(x2 * z1 * z1 == x2 * z1_2 && (ax2i * z2 * z2) * z1_2 == ax2i * (z1_2 * z2_2))
            by (nonlinear_arith) requires z1_2 == z1 * z1 && z2_2 == z2 * z2;
        assert(y1 * z2 * z2 * z2 == y1 * z2_3 && (ay1i * z1 * z1 * z1) * z2_3 == ay1i * (z1_3 * z2_3))
            by (nonlinear_arith) requires z1_3 == z1 * z1 * z1 && z2_3 == z2 * z2 * z2;
        assert(y2 * z1 * z1 * z1 == y2 * z1_3 && (ay2i * z2 * z2 * z2) * z1_3 == ay2i * (z1_3 * z2_3))
            by (nonlinear_arith) requires z1_3 == z1 * z1 * z1 && z2_3 == z2 * z2 * z2;
        lemma_int_mul_mod_congr(x1, ax1i * z1 * z1, z2_2, z2_2, pi);
        lemma_int_mul_mod_congr(x2, ax2i * z2 * z2, z1_2, z1_2, pi);
        lemma_int_mul_mod_congr(y1, ay1i * z1 * z1 * z1, z2_3, z2_3, pi);
        lemma_int_mul_mod_congr(y2, ay2i * z2 * z2 * z2, z1_3, z1_3, pi);

        if u1 == u2 {
            assert((z12_2 * ax1i) == ax1i * z12_2 && (z12_2 * ax2i) == ax2i * z12_2)
                by (nonlinear_arith);
            lemma_p384_fp_cancel(z12_2, ax1i, ax2i);
            lemma_mod_small_int(ax1i, pi);
            lemma_mod_small_int(ax2i, pi);
            assert(ax1 == ax2);
            if s1 == s2 {
                assert((z12_3 * ay1i) == ay1i * z12_3 && (z12_3 * ay2i) == ay2i * z12_3)
                    by (nonlinear_arith);
                lemma_p384_fp_cancel(z12_3, ay1i, ay2i);
                lemma_mod_small_int(ay1i, pi);
                lemma_mod_small_int(ay2i, pi);
                assert(ay1 == ay2);
                lemma_p384_jac_double_affine(p1);
            } else {
                if ay1 == ay2 {
                    assert(false);
                }
                lemma_p384_on_affine_iff_err(ax1, ay1);
                lemma_p384_on_affine_iff_err(ax2, ay2);
                reveal(spec_p384_curve_err_int);
                let bi = spec_p384_b() as int;
                let e1 = ay1i * ay1i - (ax1i * ax1i * ax1i - 3 * ax1i + bi);
                let e2 = ay2i * ay2i - (ax2i * ax2i * ax2i - 3 * ax2i + bi);
                assert(1int * 1int == 1int && 3 * ax1i * 1int == 3 * ax1i && 3 * ax2i * 1int == 3 * ax2i && bi * 1int == bi);
                assert(spec_p384_curve_err_int(ax1i, ay1i, 1) == e1 && spec_p384_curve_err_int(ax2i, ay2i, 1) == e2);
                lemma_int_sub_mod_congr(e2, 0, e1, 0, pi);
                assert(e2 - e1 == (ay2i - ay1i) * (ay1i + ay2i)) by (nonlinear_arith)
                    requires
                        ax1i == ax2i,
                        e1 == ay1i * ay1i - (ax1i * ax1i * ax1i - 3 * ax1i + bi),
                        e2 == ay2i * ay2i - (ax2i * ax2i * ax2i - 3 * ax2i + bi),
                ;
                if (ay2i - ay1i) % pi == 0 {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ay2i - ay1i, pi);
                    let qy = (ay2i - ay1i) / pi;
                    assert(false) by (nonlinear_arith)
                        requires
                            pi > 3 && 0 <= ay1i < pi && 0 <= ay2i < pi && ay1i != ay2i,
                            qy == (ay2i - ay1i) / pi,
                            (ay2i - ay1i) == pi * qy + ((ay2i - ay1i) % pi),
                            (ay2i - ay1i) % pi == 0,
                    ;
                }
                if (ay1i + ay2i) % pi != 0 {
                    lemma_p384_fp_nonzero_prod(ay2i - ay1i, ay1i + ay2i);
                    assert(false);
                }
                vstd::arithmetic::div_mod::lemma_mod_bound(ay1i + ay2i, pi);
                assert((ay1 + ay2) % p == 0);
                assert(out.z % p == 0);
            }
        } else {
            if ax1 == ax2 {
                assert(false);
            }
            assert(spec_p384_jac_to_affine(p1) == (P384Affine::Finite { x: ax1, y: ay1 }));
            assert(spec_p384_jac_to_affine(p2) == (P384Affine::Finite { x: ax2, y: ay2 }));
            let lam = lemma_p384_add_affine_unified(ax1, ay1, ax2, ay2);
            let li = lam as int;
            let aff_sum = spec_p384_add_affine(
                P384Affine::Finite { x: ax1, y: ay1 },
                P384Affine::Finite { x: ax2, y: ay2 },
            );
            let x_aff = spec_p384_aff_x(aff_sum);
            let y_aff = spec_p384_aff_y(aff_sum);
            assert(aff_sum == (P384Affine::Finite { x: x_aff, y: y_aff }));
            let xai = x_aff as int;
            let yai = y_aff as int;
            assert(((ay2i - ay1i) - li * (ax2i - ax1i)) % pi == 0);
            assert((xai - (li * li - ax1i - ax2i)) % pi == 0);
            assert((yai - (li * (ax1i - xai) - ay1i)) % pi == 0);

            let h = u2 - u1;
            let r = s2 - s1;
            let v = u1 * h * h;
            let x3 = (r * r - h * h * h - 2 * v) % pi;
            let y3 = (r * (v - x3) - s1 * h * h * h) % pi;
            let z3 = (z1 * z2 * h) % pi;
            lemma_int_mod_idemp(r * r - h * h * h - 2 * v, pi);
            lemma_int_mod_idemp(r * (v - x3) - s1 * h * h * h, pi);
            lemma_int_mod_idemp(z1 * z2 * h, pi);
            assert(((out.x % p) as int) == x3 && ((out.y % p) as int) == y3 && ((out.z % p) as int) == z3);

            let dx = ax2i - ax1i;
            let dy = ay2i - ay1i;
            lemma_int_sub_mod_congr(u2, ax2i * z12_2, u1, ax1i * z12_2, pi);
            assert(ax2i * z12_2 - ax1i * z12_2 == dx * z12_2) by (nonlinear_arith)
                requires dx == ax2i - ax1i;
            assert(h % pi == (dx * z12_2) % pi);
            if h % pi == 0 {
                lemma_int_mod_idemp(u1, pi);
                lemma_int_mod_idemp(u2, pi);
                lemma_int_mod_eq_iff_sub_mod_zero(u2, u1, pi);
                assert(false);
            }
            lemma_p384_fp_nonzero_prod(z12, h);
            assert(z1 * z2 * h == z12 * h) by (nonlinear_arith) requires z12 == z1 * z2;
            assert(z3 != 0);
            let ox = spec_p384_aff_x(spec_p384_jac_to_affine(out));
            let oy = spec_p384_aff_y(spec_p384_jac_to_affine(out));

            lemma_int_mul_mod_congr(z12, z12, h, dx * z12_2, pi);
            assert(z12 * (dx * z12_2) == dx * z12_3) by (nonlinear_arith)
                requires z12_2 == z12 * z12 && z12_3 == z12_2 * z12;
            assert(z3 % pi == (dx * z12_3) % pi);

            lemma_int_sub_mod_congr(s2, ay2i * z12_3, s1, ay1i * z12_3, pi);
            assert(ay2i * z12_3 - ay1i * z12_3 == dy * z12_3) by (nonlinear_arith)
                requires dy == ay2i - ay1i;
            lemma_int_mod_eq_iff_sub_mod_zero(dy, li * dx, pi);
            lemma_int_mul_mod_congr(dy, li * dx, z12_3, z12_3, pi);
            lemma_int_mul_mod_congr(li, li, z3, dx * z12_3, pi);
            assert((li * dx) * z12_3 == li * (dx * z12_3)) by (nonlinear_arith);
            assert(r % pi == (li * z3) % pi);

            lemma_int_mul_mod_congr(h, dx * z12_2, h, dx * z12_2, pi);
            lemma_int_mul_mod_congr(h * h, (dx * z12_2) * (dx * z12_2), h, dx * z12_2, pi);
            lemma_int_mul_mod_congr(z3, dx * z12_3, z3, dx * z12_3, pi);
            lemma_int_mul_mod_congr(dx, dx, z3 * z3, (dx * z12_3) * (dx * z12_3), pi);
            assert(
                ((dx * z12_2) * (dx * z12_2)) * (dx * z12_2) == dx * ((dx * z12_3) * (dx * z12_3))
                && h * h * h == (h * h) * h
            ) by (nonlinear_arith)
                requires z12_2 == z12 * z12 && z12_3 == z12_2 * z12;
            assert((h * h * h) % pi == (dx * (z3 * z3)) % pi);

            lemma_int_mul_mod_congr(u1, ax1i * z12_2, h * h, (dx * z12_2) * (dx * z12_2), pi);
            lemma_int_mul_mod_congr(ax1i, ax1i, z3 * z3, (dx * z12_3) * (dx * z12_3), pi);
            assert(
                (ax1i * z12_2) * ((dx * z12_2) * (dx * z12_2)) == ax1i * ((dx * z12_3) * (dx * z12_3))
                && v == u1 * (h * h)
            ) by (nonlinear_arith)
                requires z12_2 == z12 * z12 && z12_3 == z12_2 * z12 && v == u1 * h * h;
            assert(v % pi == (ax1i * (z3 * z3)) % pi);

            lemma_int_mul_mod_congr(r, li * z3, r, li * z3, pi);
            lemma_int_mul_mod_congr(2, 2, v, ax1i * (z3 * z3), pi);
            lemma_int_sub_mod_congr(r * r, (li * z3) * (li * z3), h * h * h, dx * (z3 * z3), pi);
            lemma_int_sub_mod_congr(
                r * r - h * h * h,
                (li * z3) * (li * z3) - dx * (z3 * z3),
                2 * v,
                2 * (ax1i * (z3 * z3)),
                pi,
            );
            assert(
                (li * z3) * (li * z3) - dx * (z3 * z3) - 2 * (ax1i * (z3 * z3))
                    == (li * li - ax1i - ax2i) * (z3 * z3)
            ) by (nonlinear_arith) requires dx == ax2i - ax1i;
            lemma_int_mod_eq_iff_sub_mod_zero(xai, li * li - ax1i - ax2i, pi);
            lemma_int_mul_mod_congr(xai, li * li - ax1i - ax2i, z3 * z3, z3 * z3, pi);
            lemma_ring_mul_assoc3(ox as int, z3, z3);
            lemma_ring_mul_assoc3(z3 * z3, ox as int, 1);
            lemma_ring_mul_assoc3(z3 * z3, xai, 1);
            lemma_p384_fp_nonzero_prod(z3, z3);
            lemma_p384_fp_cancel(z3 * z3, ox as int, xai);
            lemma_mod_small_int(ox as int, pi);
            lemma_mod_small_int(xai, pi);
            assert(ox == x_aff);

            assert(x3 % pi == (xai * (z3 * z3)) % pi);
            lemma_int_sub_mod_congr(v, ax1i * (z3 * z3), x3, xai * (z3 * z3), pi);
            assert(ax1i * (z3 * z3) - xai * (z3 * z3) == (ax1i - xai) * (z3 * z3))
                by (nonlinear_arith);
            lemma_int_mul_mod_congr(r, li * z3, v - x3, (ax1i - xai) * (z3 * z3), pi);
            lemma_int_mul_mod_congr(s1, ay1i * z12_3, h * h * h, dx * (z3 * z3), pi);
            lemma_int_mul_mod_congr(z3 * z3, z3 * z3, z3, dx * z12_3, pi);
            lemma_int_mul_mod_congr(ay1i, ay1i, (z3 * z3) * z3, (z3 * z3) * (dx * z12_3), pi);
            assert(
                (ay1i * z12_3) * (dx * (z3 * z3)) == ay1i * ((z3 * z3) * (dx * z12_3))
                && s1 * h * h * h == s1 * (h * h * h)
            ) by (nonlinear_arith);
            lemma_int_sub_mod_congr(
                r * (v - x3),
                (li * z3) * ((ax1i - xai) * (z3 * z3)),
                s1 * h * h * h,
                ay1i * ((z3 * z3) * z3),
                pi,
            );
            assert(
                (li * z3) * ((ax1i - xai) * (z3 * z3)) - ay1i * ((z3 * z3) * z3)
                    == (li * (ax1i - xai) - ay1i) * (z3 * z3 * z3)
            ) by (nonlinear_arith);
            lemma_int_mod_eq_iff_sub_mod_zero(yai, li * (ax1i - xai) - ay1i, pi);
            lemma_int_mul_mod_congr(yai, li * (ax1i - xai) - ay1i, z3 * z3 * z3, z3 * z3 * z3, pi);
            lemma_ring_mul_assoc3((oy as int) * z3, z3, z3);
            lemma_ring_mul_assoc3(oy as int, z3, z3 * z3);
            lemma_ring_mul_assoc3(z3 * z3 * z3, oy as int, 1);
            lemma_ring_mul_assoc3(z3 * z3 * z3, yai, 1);
            lemma_p384_fp_nonzero_prod(z3 * z3, z3);
            lemma_p384_fp_cancel(z3 * z3 * z3, oy as int, yai);
            lemma_mod_small_int(oy as int, pi);
            lemma_mod_small_int(yai, pi);
            assert(oy == y_aff);
        }
    }
}

// ---------------------------------------------------------------------------
// Weierstrass Abelian Group Laws on `spec_p384_add_affine`
// ---------------------------------------------------------------------------

pub(crate) proof fn lemma_p384_p_gt_3()
    ensures
        spec_p384_p() > 3,
        spec_p384_p() % 2 == 1,
{
    assert(spec_p384_p() > 3 && spec_p384_p() % 2 == 1) by (compute_only);
}

proof fn lemma_p384_mod_self_zero_pos(p: nat)
    requires
        p > 0,
    ensures
        p % p == 0,
{
    lemma_mod_congruent_eq(0, p as int, 1, p as int);
    lemma_mod_small_int(0, p as int);
}

proof fn lemma_p384_lt_2p_mod_zero_eq_p(s: nat, p: nat)
    requires
        p > 0,
        0 < s < 2 * p,
        s % p == 0,
    ensures
        s == p,
{
    let pi = p as int;
    if s < p {
        lemma_mod_small_int(s as int, pi);
        assert(false);
    } else {
        let d: int = (s as int) - pi;
        lemma_mod_congruent_eq(d, s as int, 1, pi);
        lemma_mod_small_int(d, pi);
        assert(d == 0);
    }
}

pub(crate) proof fn lemma_p384_mod_idem_nat(a: nat, m: nat)
    requires
        m > 0,
    ensures
        a % m < m,
        (a % m) % m == a % m,
{
    lemma_int_mod_idemp(a as int, m as int);
}

pub(crate) proof fn lemma_p384_mod_mul_nat(a1: nat, a2: nat, b1: nat, b2: nat, m: nat)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 * b1) % m == (a2 * b2) % m,
{
    lemma_int_mul_mod_congr(a1 as int, a2 as int, b1 as int, b2 as int, m as int);
}

proof fn lemma_p384_fp_nonzero_prod_nat(a: nat, b: nat)
    requires
        a % spec_p384_p() != 0,
        b % spec_p384_p() != 0,
    ensures
        (a * b) % spec_p384_p() != 0,
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    lemma_p384_fp_nonzero_prod(a as int, b as int);
}

proof fn lemma_p384_ring_sec12_shift(x1i: int, x2i: int)
    by (nonlinear_arith)
    ensures
        (x1i * x1i + x1i * x2i + x2i * x2i - 3)
            - (3 * x2i * (x1i - x2i) + (x1i - x2i) * (x1i - x2i))
            == 3 * x2i * x2i - 3,
{
}

proof fn lemma_p384_ring_u4_shift(y2i: int, li: int, x2i: int, u1: int)
    by (nonlinear_arith)
    ensures
        (2 * y2i * li + (li * li) * u1) - (3 * x2i * u1 + u1 * u1)
            == 2 * y2i * li + u1 * (li * li - 3 * x2i - u1),
{
}

proof fn lemma_p384_ring_x_num_expand(s: int, d1: int, d2: int, u: int)
    by (nonlinear_arith)
    ensures
        (s * s - u) * ((d1 * d1) * (d2 * d2))
            == ((s * d1) * (s * d1)) * (d2 * d2) - u * ((d1 * d1) * (d2 * d2)),
        (s * s - u) * ((d2 * d2) * (d1 * d1))
            == ((s * d1) * (s * d1)) * (d2 * d2) - u * ((d2 * d2) * (d1 * d1)),
{
}

proof fn lemma_p384_ring_y_den_split(s: int, d1: int, d2: int, t: int)
    by (nonlinear_arith)
    ensures
        ((d1 * d1) * (d2 * d2)) * (s * t) == (s * (d1 * d1)) * (t * (d2 * d2)),
{
}

proof fn lemma_p384_ring_sq_mul(a: int, b: int)
    by (nonlinear_arith)
    ensures
        (a * a) * (b * b) == (a * b) * (a * b),
{
}

proof fn lemma_p384_scale_1_or_2(y_scale: nat, a: int)
    requires
        y_scale == 1 || y_scale == 2,
    ensures
        y_scale == 1 ==> (y_scale as int) * a == a,
        y_scale == 2 ==> (y_scale as int) * a == 2 * a,
{
    if y_scale == 1 {
        assert(1int * a == a);
    } else {
        assert(2int * a == 2 * a);
    }
}

proof fn lemma_p384_fp_unique_quotient(num: nat, den: nat, q: nat)
    requires
        den % spec_p384_p() != 0,
        q < spec_p384_p(),
        (q * den) % spec_p384_p() == num % spec_p384_p(),
    ensures
        q == ((num % spec_p384_p()) * spec_p384_fp_inv(den % spec_p384_p())) % spec_p384_p(),
        q == (num * spec_p384_fp_inv(den)) % spec_p384_p(),
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    lemma_p384_fp_inv_mul(den);
    let inv = spec_p384_fp_inv(den);
    lemma_p384_mod_idem_nat(den, p);
    assert(spec_p384_fp_inv(den % p) == inv);
    let target = ((num % p) * inv) % p;
    lemma_p384_mod_idem_nat(num, p);
    lemma_p384_mod_idem_nat(inv, p);
    lemma_p384_mod_mul_nat(num % p, num, inv, inv, p);
    assert(target == (num * inv) % p);
    lemma_p384_mod_idem_nat(num * inv, p);
    lemma_p384_mod_mul_nat(den, den, target, num * inv, p);
    lemma_ring_mul_assoc3(num as int, inv as int, 1);
    lemma_ring_mul_assoc3(den as int, inv as int, num as int);
    lemma_ring_mul_assoc3(den as int, num as int, inv as int);
    assert((den as int) * ((num * inv) as int) == ((den * inv) as int) * (num as int));
    lemma_mod_small_int(1, pi);
    lemma_p384_mod_mul_nat(den * inv, 1, num, num, p);
    assert(1nat * num == num);
    assert((den * target) % p == num % p);
    lemma_ring_mul_assoc3(den as int, q as int, 1);
    assert(den * q == q * den);
    lemma_p384_fp_cancel(den as int, q as int, target as int);
    lemma_mod_small_int(q as int, pi);
    lemma_mod_small_int(target as int, pi);
}

proof fn lemma_p384_fp_same_square_eq_or_neg(a: nat, b: nat)
    requires
        a < spec_p384_p(),
        b < spec_p384_p(),
        (a * a) % spec_p384_p() == (b * b) % spec_p384_p(),
    ensures
        a == b || (a + b) % spec_p384_p() == 0,
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    let diff: nat = (a + p - b) as nat;
    let sum: nat = a + b;
    let ai = a as int;
    let bi = b as int;
    assert((diff as int) == (ai - bi) + pi);
    lemma_ring_mul_add2(ai - bi, pi, sum as int);
    lemma_ring_3x2_shift(bi, ai);
    lemma_ring_mul_assoc3(pi, sum as int, 1);
    assert((diff as int) * (sum as int) == (ai * ai - bi * bi) + (sum as int) * pi);
    lemma_int_sub_mod_congr(ai * ai, bi * bi, bi * bi, bi * bi, pi);
    lemma_mod_small_int(0, pi);
    assert((ai * ai - bi * bi) % pi == 0);
    lemma_mod_congruent_eq(ai * ai - bi * bi, (diff as int) * (sum as int), sum as int, pi);
    assert(((diff * sum) % p) as int == ((diff as int) * (sum as int)) % pi);
    assert((diff * sum) % p == 0);
    lemma_p384_p_is_prime();
    lemma_euclid_prime(p, diff, sum);
    if diff % p == 0 {
        lemma_p384_lt_2p_mod_zero_eq_p(diff, p);
        assert(a == b);
    }
}

proof fn lemma_p384_same_x_eq_or_neg(x: nat, y1: nat, y2: nat)
    requires
        spec_on_p384_affine(x, y1),
        spec_on_p384_affine(x, y2),
    ensures
        y1 == y2 || (y1 + y2) % spec_p384_p() == 0,
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_fp_same_square_eq_or_neg(y1, y2);
}

proof fn lemma_p384_certify_dbl_with_slope(x1: nat, y1: nat, lam: nat, x3: nat, y3: nat)
    requires
        x1 < spec_p384_p(),
        y1 < spec_p384_p(),
        y1 != 0,
        lam < spec_p384_p(),
        x3 < spec_p384_p(),
        y3 < spec_p384_p(),
        (lam * ((2 * y1) % spec_p384_p())) % spec_p384_p()
            == (3 * x1 * x1 + ((spec_p384_p() - 3) as nat)) % spec_p384_p(),
        x3 == ((lam * lam + 2 * spec_p384_p() - 2 * x1) as nat) % spec_p384_p(),
        y3 == ((lam * ((x1 + spec_p384_p() - x3) as nat) + spec_p384_p() - y1) as nat)
            % spec_p384_p(),
    ensures
        spec_p384_add_affine(
            P384Affine::Finite { x: x1, y: y1 },
            P384Affine::Finite { x: x1, y: y1 },
        ) == (P384Affine::Finite { x: x3, y: y3 }),
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    lemma_mod_small_int(2, p as int);
    lemma_mod_small_int(y1 as int, p as int);
    lemma_p384_fp_nonzero_prod_nat(2, y1);
    assert(y1 + y1 == 2 * y1);
    assert((y1 + y1) % p != 0);
    let den = (2 * y1) % p;
    lemma_p384_mod_idem_nat(2 * y1, p);
    let num = 3 * x1 * x1 + ((p - 3) as nat);
    lemma_p384_fp_unique_quotient(num, den, lam);
    assert(spec_p384_fp_inv(den % p) == spec_p384_fp_inv(den));
}

proof fn lemma_p384_certify_add_with_slope(
    x1: nat,
    y1: nat,
    x2: nat,
    y2: nat,
    lam: nat,
    x3: nat,
    y3: nat,
)
    requires
        x1 < spec_p384_p(),
        y1 < spec_p384_p(),
        x2 < spec_p384_p(),
        y2 < spec_p384_p(),
        x1 != x2,
        lam < spec_p384_p(),
        x3 < spec_p384_p(),
        y3 < spec_p384_p(),
        (lam * (((x2 + spec_p384_p() - x1) as nat) % spec_p384_p())) % spec_p384_p()
            == ((y2 + spec_p384_p() - y1) as nat) % spec_p384_p(),
        x3 == ((lam * lam + 2 * spec_p384_p() - x1 - x2) as nat) % spec_p384_p(),
        y3 == ((lam * ((x1 + spec_p384_p() - x3) as nat) + spec_p384_p() - y1) as nat)
            % spec_p384_p(),
    ensures
        spec_p384_add_affine(
            P384Affine::Finite { x: x1, y: y1 },
            P384Affine::Finite { x: x2, y: y2 },
        ) == (P384Affine::Finite { x: x3, y: y3 }),
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let dx_raw: nat = (x2 + p - x1) as nat;
    if dx_raw % p == 0 {
        lemma_p384_lt_2p_mod_zero_eq_p(dx_raw, p);
        assert(false);
    }
    let den = dx_raw % p;
    lemma_p384_mod_idem_nat(dx_raw, p);
    let num = (y2 + p - y1) as nat;
    lemma_p384_fp_unique_quotient(num, den, lam);
    assert(spec_p384_fp_inv(den % p) == spec_p384_fp_inv(den));
}

proof fn lemma_p384_y_zero_not_on_curve_pm1()
    ensures
        !spec_on_p384_affine(1, 0),
        !spec_on_p384_affine((spec_p384_p() - 1) as nat, 0),
{
    assert(!spec_on_p384_affine(1, 0)) by (compute_only);
    assert(!spec_on_p384_affine((spec_p384_p() - 1) as nat, 0)) by (compute_only);
}

proof fn lemma_p384_no_curve_point_with_3x2_eq_3(x: nat)
    requires
        spec_on_p384_affine(x, 0),
    ensures
        (3 * (x as int) * (x as int) + ((spec_p384_p() as int) - 3)) % (spec_p384_p() as int) != 0,
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    let xi = x as int;
    if (3 * xi * xi + (pi - 3)) % pi == 0 {
        lemma_ring_mul_assoc3(3, xi, xi);
        lemma_ring_mul_add2(xi * xi, 1, 3);
        assert(3 * xi * xi + (pi - 3) == 3 * (xi * xi - 1) + pi);
        lemma_mod_congruent_eq(3 * (xi * xi - 1), 3 * xi * xi + (pi - 3), 1, pi);
        lemma_mod_small_int(3, pi);
        lemma_mod_small_int(0, pi);
        assert((3int * 0int) % pi == 0);
        lemma_p384_fp_cancel(3, xi * xi - 1, 0);
        lemma_int_add_mod_congr(xi * xi - 1, 0, 1, 1, pi);
        lemma_mod_small_int(1, pi);
        assert(((x * x) % p) as int == (xi * xi) % pi);
        assert((1nat * 1nat) % p == 1);
        lemma_p384_fp_same_square_eq_or_neg(x, 1);
        if x != 1 {
            lemma_p384_lt_2p_mod_zero_eq_p(x + 1, p);
            assert(x == (p - 1) as nat);
        }
        lemma_p384_y_zero_not_on_curve_pm1();
    }
}

proof fn lemma_p384_diff_nonzero_mod_p(a: nat, b: nat) -> (d: nat)
    requires
        a < spec_p384_p(),
        b < spec_p384_p(),
        a != b,
    ensures
        d == (a + spec_p384_p() - b) as nat,
        d % spec_p384_p() != 0,
        (d * d) % spec_p384_p() != 0,
        (d as int) % (spec_p384_p() as int) == ((a as int) - (b as int)) % (spec_p384_p() as int),
        ((d * d) as int) % (spec_p384_p() as int)
            == (((a as int) - (b as int)) * ((a as int) - (b as int))) % (spec_p384_p() as int),
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    let d: nat = (a + p - b) as nat;
    if d % p == 0 {
        lemma_p384_lt_2p_mod_zero_eq_p(d, p);
        assert(false);
    }
    lemma_p384_fp_nonzero_prod_nat(d, d);
    lemma_mod_congruent_eq((a as int) - (b as int), d as int, 1, pi);
    lemma_int_mul_mod_congr(d as int, (a as int) - (b as int), d as int, (a as int) - (b as int), pi);
    d
}

/// Identity law: `Infinity + P == P` and `P + Infinity == P`.
pub proof fn lemma_p384_add_identity(pt: P384Affine)
    ensures
        spec_p384_add_affine(P384Affine::Infinity, pt) == pt,
        spec_p384_add_affine(pt, P384Affine::Infinity) == pt,
{
}

/// Sum of two well-formed points is `Infinity` iff `p2 == -p1`.
pub proof fn lemma_p384_add_eq_infinity_iff(p1: P384Affine, p2: P384Affine)
    requires
        spec_p384_affine_wf(p1),
        spec_p384_affine_wf(p2),
    ensures
        (spec_p384_add_affine(p1, p2) == P384Affine::Infinity)
            <==> (p2 == spec_p384_neg_affine(p1)),
        match (p1, p2) {
            (P384Affine::Finite { x: x1, y: y1 }, P384Affine::Finite { x: x2, y: y2 }) =>
                (p2 == spec_p384_neg_affine(p1)) <==> (x1 == x2 && (y1 + y2) % spec_p384_p() == 0),
            _ => true,
        },
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    match (p1, p2) {
        (P384Affine::Finite { x: x1, y: y1 }, P384Affine::Finite { x: x2, y: y2 }) => {
            lemma_mod_small_int(y1 as int, pi);
            assert(y1 % p == y1);
            lemma_p384_mod_self_zero_pos(p);
            if y1 == 0 {
                lemma_mod_small_int(y2 as int, pi);
                assert((0 + y2) % p == y2);
            } else {
                let ny1: nat = (p - y1) as nat;
                lemma_mod_small_int(ny1 as int, pi);
                assert((y1 + ny1) == p);
                if (y1 + y2) % p == 0 {
                    lemma_p384_lt_2p_mod_zero_eq_p(y1 + y2, p);
                    assert(y2 == ny1);
                }
            }
        }
        _ => {}
    }
}

/// Inverse law: `P + (-P) == Infinity` and `(-P) + P == Infinity`.
pub proof fn lemma_p384_add_inverse(pt: P384Affine)
    requires
        spec_p384_affine_wf(pt),
    ensures
        spec_p384_add_affine(pt, spec_p384_neg_affine(pt)) == P384Affine::Infinity,
        spec_p384_add_affine(spec_p384_neg_affine(pt), pt) == P384Affine::Infinity,
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_neg_affine_wf(pt);
    lemma_p384_add_eq_infinity_iff(pt, spec_p384_neg_affine(pt));
    lemma_p384_add_eq_infinity_iff(spec_p384_neg_affine(pt), pt);
}

/// Laurent Théry's unified chord/tangent slope characterization on P-384.
proof fn lemma_p384_unified_slope(x1: nat, y1: nat, x2: nat, y2: nat) -> (lam: nat)
    requires
        spec_on_p384_affine(x1, y1),
        spec_on_p384_affine(x2, y2),
        !(x1 == x2 && (y1 + y2) % spec_p384_p() == 0),
    ensures
        lam < spec_p384_p(),
        match spec_p384_add_affine(
            P384Affine::Finite { x: x1, y: y1 },
            P384Affine::Finite { x: x2, y: y2 },
        ) {
            P384Affine::Infinity => false,
            P384Affine::Finite { x: x4, y: y4 } => {
                let p = spec_p384_p();
                let pi = p as int;
                let x1i = x1 as int;
                let y1i = y1 as int;
                let x2i = x2 as int;
                let y2i = y2 as int;
                let x4i = x4 as int;
                let y4i = y4 as int;
                let li = lam as int;
                let u1 = x1i - x2i;
                let u4_s = li * li - 3 * x2i - u1;
                spec_on_p384_affine(x4, y4)
                    && x4 == ((lam * lam + 2 * p - x1 - x2) as nat) % p
                    && y4 == ((lam * ((x1 + p - x4) as nat) + p - y1) as nat) % p
                    && x4i == (li * li - x1i - x2i) % pi
                    && y4i == (li * (x1i - x4i) - y1i) % pi
                    && x4i % pi == (li * li - x1i - x2i) % pi
                    && y4i % pi == (li * (x1i - x4i) - y1i) % pi
                    && (y1i - y2i) % pi == (li * u1) % pi
                    && (x4i - x2i) % pi == u4_s % pi
                    && (y4i + y2i) % pi == (-(li * (x4i - x2i))) % pi
                    && (2 * y2i * li + u1 * u4_s) % pi == (3 * x2i * x2i + (pi - 3)) % pi
            }
        },
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    let lam = lemma_p384_add_affine_unified(x1, y1, x2, y2);
    let sum = spec_p384_add_affine(
        P384Affine::Finite { x: x1, y: y1 },
        P384Affine::Finite { x: x2, y: y2 },
    );
    let (x4, y4) = match sum {
        P384Affine::Finite { x, y } => (x, y),
        P384Affine::Infinity => { return lam; }
    };
    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;
    let li = lam as int;
    let u1 = x1i - x2i;
    let u4_s = li * li - 3 * x2i - u1;

    lemma_mod_small_int(x4i, pi);
    lemma_mod_small_int(y4i, pi);
    lemma_int_mod_eq_iff_sub_mod_zero(x4i, li * li - x1i - x2i, pi);
    lemma_int_mod_eq_iff_sub_mod_zero(y4i, li * (x1i - x4i) - y1i, pi);
    lemma_int_mod_eq_iff_sub_mod_zero(y4i, -y2i - li * (x4i - x2i), pi);
    lemma_int_mod_eq_iff_sub_mod_zero(y2i - y1i, li * (x2i - x1i), pi);
    lemma_int_mod_eq_iff_sub_mod_zero(
        li * (y1i + y2i),
        x1i * x1i + x1i * x2i + x2i * x2i - 3,
        pi,
    );

    let x4_raw: nat = (lam * lam + 2 * p - x1 - x2) as nat;
    assert((x4_raw as int) == (li * li - x1i - x2i) + 2 * pi);
    lemma_mod_congruent_eq(li * li - x1i - x2i, x4_raw as int, 2, pi);
    assert((x4_raw % p) as int == (x4_raw as int) % pi);

    let dx14: nat = (x1 + p - x4) as nat;
    let y4_raw: nat = (lam * dx14 + p - y1) as nat;
    lemma_ring_mul_add2(x1i - x4i, pi, li);
    lemma_ring_mul_add2(li, 1, pi);
    assert((y4_raw as int) == li * (x1i - x4i) - y1i + (li + 1) * pi);
    lemma_mod_congruent_eq(li * (x1i - x4i) - y1i, y4_raw as int, li + 1, pi);
    assert((y4_raw % p) as int == (y4_raw as int) % pi);

    lemma_int_sub_mod_congr(0, 0, y2i - y1i, li * (x2i - x1i), pi);
    lemma_ring_mul_add2(x2i, x1i, li);
    lemma_ring_mul_add2(x1i, x2i, li);
    assert(0 - (y2i - y1i) == y1i - y2i && 0 - li * (x2i - x1i) == li * u1);

    lemma_int_sub_mod_congr(x4i, li * li - x1i - x2i, x2i, x2i, pi);
    assert((li * li - x1i - x2i) - x2i == u4_s);

    lemma_int_add_mod_congr(y4i, -y2i - li * (x4i - x2i), y2i, y2i, pi);
    assert((-y2i - li * (x4i - x2i)) + y2i == -(li * (x4i - x2i)));

    lemma_int_add_mod_congr(2 * y2i, 2 * y2i, y1i - y2i, li * u1, pi);
    assert(2 * y2i + (y1i - y2i) == y1i + y2i);
    lemma_int_mul_mod_congr(li, li, y1i + y2i, 2 * y2i + li * u1, pi);
    lemma_ring_mul_add2(2 * y2i, li * u1, li);
    lemma_ring_mul_assoc3(li, 2 * y2i, 1);
    lemma_ring_mul_assoc3(li, li, u1);
    assert(li * (2 * y2i + li * u1) == 2 * y2i * li + (li * li) * u1);

    let shift = 3 * x2i * u1 + u1 * u1;
    lemma_int_sub_mod_congr(
        2 * y2i * li + (li * li) * u1,
        x1i * x1i + x1i * x2i + x2i * x2i - 3,
        shift,
        shift,
        pi,
    );
    lemma_p384_ring_u4_shift(y2i, li, x2i, u1);
    lemma_p384_ring_sec12_shift(x1i, x2i);
    lemma_mod_congruent_eq(3 * x2i * x2i - 3, 3 * x2i * x2i + (pi - 3), 1, pi);
    lam
}

/// Commutativity law: `P1 + P2 == P2 + P1`.
pub proof fn lemma_p384_add_comm(p1: P384Affine, p2: P384Affine)
    requires
        spec_p384_affine_wf(p1),
        spec_p384_affine_wf(p2),
    ensures
        spec_p384_add_affine(p1, p2) == spec_p384_add_affine(p2, p1),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    match (p1, p2) {
        (P384Affine::Finite { x: x1, y: y1 }, P384Affine::Finite { x: x2, y: y2 }) => {
            lemma_p384_add_eq_infinity_iff(p1, p2);
            lemma_p384_add_eq_infinity_iff(p2, p1);
            if x1 == x2 {
                if (y1 + y2) % p != 0 {
                    lemma_p384_same_x_eq_or_neg(x1, y1, y2);
                    assert(p1 == p2);
                } else {
                    assert(y1 + y2 == y2 + y1);
                }
            } else {
                let lam = lemma_p384_unified_slope(x1, y1, x2, y2);
                let sum = spec_p384_add_affine(p1, p2);
                let (x4, y4) = match sum {
                    P384Affine::Finite { x, y } => (x, y),
                    P384Affine::Infinity => { return; }
                };
                let li = lam as int;
                let dx = lemma_p384_diff_nonzero_mod_p(x1, x2);
                let dy: nat = (y1 + p - y2) as nat;
                lemma_mod_congruent_eq((y1 as int) - (y2 as int), dy as int, 1, pi);
                lemma_p384_mod_idem_nat(dx, p);
                lemma_int_mul_mod_congr(li, li, (dx % p) as int, (x1 as int) - (x2 as int), pi);
                assert(((lam * (dx % p)) % p) as int == (li * ((dx % p) as int)) % pi);
                assert((dy % p) as int == (dy as int) % pi);

                lemma_int_sub_mod_congr(
                    (y4 as int) + (y2 as int),
                    -(li * ((x4 as int) - (x2 as int))),
                    y2 as int,
                    y2 as int,
                    pi,
                );
                let dx24: nat = (x2 + p - x4) as nat;
                let y4_alt: nat = (lam * dx24 + p - y2) as nat;
                lemma_ring_mul_add2(x4 as int, x2 as int, li);
                lemma_ring_mul_add2(x2 as int, x4 as int, li);
                assert(
                    -(li * ((x4 as int) - (x2 as int))) - (y2 as int)
                        == li * ((x2 as int) - (x4 as int)) - (y2 as int)
                );
                lemma_ring_mul_add2((x2 as int) - (x4 as int), pi, li);
                lemma_ring_mul_add2(li, 1, pi);
                assert(
                    (y4_alt as int)
                        == li * ((x2 as int) - (x4 as int)) - (y2 as int) + (li + 1) * pi
                );
                lemma_mod_congruent_eq(
                    li * ((x2 as int) - (x4 as int)) - (y2 as int),
                    y4_alt as int,
                    li + 1,
                    pi,
                );
                lemma_mod_small_int(y4 as int, pi);
                assert((y4_alt % p) as int == (y4_alt as int) % pi);
                assert(x2 + x1 == x1 + x2);
                lemma_p384_certify_add_with_slope(x2, y2, x1, y1, lam, x4, y4);
            }
        }
        _ => {
            lemma_p384_add_identity(p1);
            lemma_p384_add_identity(p2);
        }
    }
}

proof fn lemma_p384_neg_coord_congr(y: nat) -> (ny: nat)
    requires
        y < spec_p384_p(),
    ensures
        ny == ((spec_p384_p() - (y % spec_p384_p())) as nat) % spec_p384_p(),
        ny < spec_p384_p(),
        (ny as int) % (spec_p384_p() as int) == (-(y as int)) % (spec_p384_p() as int),
        (y == 0) <==> (ny == 0),
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    lemma_mod_small_int(y as int, pi);
    let ny = ((p - (y % p)) as nat) % p;
    if y == 0 {
        lemma_p384_mod_self_zero_pos(p);
        lemma_mod_small_int(0, pi);
    } else {
        lemma_mod_small_int((p - y) as int, pi);
        lemma_mod_congruent_eq(-(y as int), (p - y) as int, 1, pi);
    }
    ny
}

/// Homomorphism of negation: `-(P1 + P2) == (-P1) + (-P2)`.
#[verifier::rlimit(40)]
pub proof fn lemma_p384_neg_add(p1: P384Affine, p2: P384Affine)
    requires
        spec_p384_affine_wf(p1),
        spec_p384_affine_wf(p2),
    ensures
        spec_p384_neg_affine(spec_p384_add_affine(p1, p2))
            == spec_p384_add_affine(spec_p384_neg_affine(p1), spec_p384_neg_affine(p2)),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    lemma_p384_neg_affine_wf(p1);
    lemma_p384_neg_affine_wf(p2);
    if p1 == P384Affine::Infinity || p2 == P384Affine::Infinity {
        lemma_p384_add_identity(p1);
        lemma_p384_add_identity(p2);
        lemma_p384_add_identity(spec_p384_neg_affine(p1));
        lemma_p384_add_identity(spec_p384_neg_affine(p2));
        return;
    }
    lemma_p384_add_eq_infinity_iff(p1, p2);
    if spec_p384_add_affine(p1, p2) == P384Affine::Infinity {
        lemma_p384_add_eq_infinity_iff(spec_p384_neg_affine(p1), spec_p384_neg_affine(p2));
        return;
    }
    let (x1, y1) = match p1 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x2, y2) = match p2 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let lam = lemma_p384_unified_slope(x1, y1, x2, y2);
    let sum = spec_p384_add_affine(p1, p2);
    let (x4, y4) = match sum { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let ny1 = lemma_p384_neg_coord_congr(y1);
    let ny2 = lemma_p384_neg_coord_congr(y2);
    let ny4 = lemma_p384_neg_coord_congr(y4);
    let nlam = lemma_p384_neg_coord_congr(lam);
    let li = lam as int;
    let nli = nlam as int;

    lemma_int_mul_mod_congr(nli, -li, nli, -li, pi);
    lemma_ring_mul_assoc3(-li, li, 1);
    assert((-li) * (-li) == li * li);
    let x4_n_raw: nat = (nlam * nlam + 2 * p - x1 - x2) as nat;
    lemma_mod_congruent_eq(nli * nli - (x1 as int) - (x2 as int), x4_n_raw as int, 2, pi);
    lemma_int_sub_mod_congr(
        nli * nli,
        li * li,
        (x1 as int) + (x2 as int),
        (x1 as int) + (x2 as int),
        pi,
    );
    lemma_mod_small_int(x4 as int, pi);
    assert((x4_n_raw % p) == x4);

    let dx14: nat = (x1 + p - x4) as nat;
    let ny4_raw: nat = (nlam * dx14 + p - ny1) as nat;
    lemma_ring_mul_add2((x1 as int) - (x4 as int), pi, nli);
    lemma_ring_mul_add2(nli, 1, pi);
    assert(
        (ny4_raw as int) == nli * ((x1 as int) - (x4 as int)) - (ny1 as int) + (nli + 1) * pi
    );
    lemma_mod_congruent_eq(
        nli * ((x1 as int) - (x4 as int)) - (ny1 as int),
        ny4_raw as int,
        nli + 1,
        pi,
    );
    lemma_int_mul_mod_congr(nli, -li, (x1 as int) - (x4 as int), (x1 as int) - (x4 as int), pi);
    lemma_int_sub_mod_congr(
        nli * ((x1 as int) - (x4 as int)),
        (-li) * ((x1 as int) - (x4 as int)),
        ny1 as int,
        -(y1 as int),
        pi,
    );
    lemma_ring_mul_assoc3(li, (x1 as int) - (x4 as int), 1);
    assert(
        (-li) * ((x1 as int) - (x4 as int)) - (-(y1 as int))
            == -(li * ((x1 as int) - (x4 as int)) - (y1 as int))
    );
    lemma_int_sub_mod_congr(0, 0, y4 as int, li * ((x1 as int) - (x4 as int)) - (y1 as int), pi);
    lemma_mod_small_int(ny4 as int, pi);
    assert((ny4_raw % p) == ny4);

    if x1 == x2 {
        lemma_p384_same_x_eq_or_neg(x1, y1, y2);
        assert(y1 == y2 && y1 != 0 && ny1 == ny2 && ny1 != 0);
        lemma_ring_zero_mul(li * li - 3 * (x1 as int) - ((x1 as int) - (x1 as int)));
        assert(((x1 as int) - (x1 as int)) == 0);
        lemma_int_mul_mod_congr(2, 2, ny1 as int, -(y1 as int), pi);
        lemma_p384_mod_idem_nat(2 * ny1, p);
        lemma_int_mul_mod_congr(nli, -li, ((2 * ny1) % p) as int, 2 * (-(y1 as int)), pi);
        lemma_ring_mul_assoc3(2, y1 as int, 1);
        lemma_ring_mul_assoc3(-li, 2 * (y1 as int), 1);
        lemma_ring_mul_assoc3(li, 2 * (y1 as int), 1);
        assert((-li) * (2 * (-(y1 as int))) == 2 * (y1 as int) * li);
        assert(((nlam * ((2 * ny1) % p)) % p) as int == (nli * (((2 * ny1) % p) as int)) % pi);
        assert(
            ((3 * x1 * x1 + ((p - 3) as nat)) % p) as int
                == (3 * (x1 as int) * (x1 as int) + (pi - 3)) % pi
        );
        lemma_p384_certify_dbl_with_slope(x1, ny1, nlam, x4, ny4);
    } else {
        let dx = lemma_p384_diff_nonzero_mod_p(x2, x1);
        lemma_p384_mod_idem_nat(dx, p);
        lemma_int_mul_mod_congr(nli, -li, (dx % p) as int, (x2 as int) - (x1 as int), pi);
        lemma_ring_mul_assoc3(li, (x2 as int) - (x1 as int), 1);
        lemma_ring_mul_add2(x2 as int, x1 as int, li);
        lemma_ring_mul_add2(x1 as int, x2 as int, li);
        assert((-li) * ((x2 as int) - (x1 as int)) == li * ((x1 as int) - (x2 as int)));
        let ndy: nat = (ny2 + p - ny1) as nat;
        lemma_mod_congruent_eq((ny2 as int) - (ny1 as int), ndy as int, 1, pi);
        lemma_int_sub_mod_congr(ny2 as int, -(y2 as int), ny1 as int, -(y1 as int), pi);
        assert((-(y2 as int)) - (-(y1 as int)) == (y1 as int) - (y2 as int));
        assert(((nlam * (dx % p)) % p) as int == (nli * ((dx % p) as int)) % pi);
        assert((ndy % p) as int == (ndy as int) % pi);
        lemma_p384_certify_add_with_slope(x1, ny1, x2, ny2, nlam, x4, ny4);
    }
}

/// Two-point cancellation law: `(P1 + P2) + (-P2) == P1`.
#[verifier::rlimit(40)]
pub proof fn lemma_p384_add_cancel(p1: P384Affine, p2: P384Affine)
    requires
        spec_p384_affine_wf(p1),
        spec_p384_affine_wf(p2),
    ensures
        spec_p384_add_affine(spec_p384_add_affine(p1, p2), spec_p384_neg_affine(p2)) == p1,
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    lemma_p384_neg_affine_wf(p2);
    if p1 == P384Affine::Infinity {
        lemma_p384_add_identity(p2);
        lemma_p384_add_inverse(p2);
        return;
    }
    if p2 == P384Affine::Infinity {
        lemma_p384_add_identity(p1);
        return;
    }
    lemma_p384_add_eq_infinity_iff(p1, p2);
    if spec_p384_add_affine(p1, p2) == P384Affine::Infinity {
        lemma_p384_neg_affine_wf(p1);
        lemma_p384_add_identity(spec_p384_neg_affine(p2));
        return;
    }
    let (x1, y1) = match p1 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x2, y2) = match p2 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let lam = lemma_p384_unified_slope(x1, y1, x2, y2);
    let sum = spec_p384_add_affine(p1, p2);
    let (x4, y4) = match sum { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let ny2 = lemma_p384_neg_coord_congr(y2);
    let nlam = lemma_p384_neg_coord_congr(lam);
    let li = lam as int;
    let nli = nlam as int;
    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;

    lemma_int_mul_mod_congr(nli, -li, nli, -li, pi);
    lemma_ring_mul_assoc3(-li, li, 1);
    assert((-li) * (-li) == li * li);
    let x1_raw: nat = (nlam * nlam + 2 * p - x4 - x2) as nat;
    lemma_mod_congruent_eq(nli * nli - x4i - x2i, x1_raw as int, 2, pi);
    lemma_int_sub_mod_congr(nli * nli, li * li, x4i, li * li - x1i - x2i, pi);
    lemma_int_sub_mod_congr(nli * nli - x4i, li * li - (li * li - x1i - x2i), x2i, x2i, pi);
    assert(li * li - (li * li - x1i - x2i) - x2i == x1i);
    lemma_mod_small_int(x1i, pi);
    assert((x1_raw % p) == x1);

    let dx41: nat = (x4 + p - x1) as nat;
    let y1_raw: nat = (nlam * dx41 + p - y4) as nat;
    lemma_ring_mul_add2(x4i - x1i, pi, nli);
    lemma_ring_mul_add2(nli, 1, pi);
    assert((y1_raw as int) == nli * (x4i - x1i) - y4i + (nli + 1) * pi);
    lemma_mod_congruent_eq(nli * (x4i - x1i) - y4i, y1_raw as int, nli + 1, pi);
    lemma_int_mul_mod_congr(nli, -li, x4i - x1i, x4i - x1i, pi);
    lemma_int_sub_mod_congr(
        nli * (x4i - x1i),
        (-li) * (x4i - x1i),
        y4i,
        li * (x1i - x4i) - y1i,
        pi,
    );
    lemma_ring_mul_assoc3(li, x4i - x1i, 1);
    lemma_ring_mul_add2(x4i, x1i, li);
    lemma_ring_mul_add2(x1i, x4i, li);
    assert((-li) * (x4i - x1i) - (li * (x1i - x4i) - y1i) == y1i);
    lemma_mod_small_int(y1i, pi);
    assert((y1_raw % p) == y1);

    if x4 == x2 {
        lemma_ring_zero_mul(li);
        assert((x4i - x2i) == 0 && -(li * (x4i - x2i)) == 0);
        lemma_int_sub_mod_congr(y4i + y2i, 0, y2i, y2i, pi);
        lemma_mod_small_int(y4i, pi);
        lemma_mod_small_int(ny2 as int, pi);
        assert(y4 == ny2);
        let u1 = x1i - x2i;
        let u4_s = li * li - 3 * x2i - u1;
        assert(x4i - x2i == 0);
        lemma_mod_small_int(0, pi);
        lemma_ring_zero_mul(u1);
        lemma_int_mul_mod_congr(u1, u1, u4_s, 0, pi);
        assert(u1 * 0 == 0);
        lemma_int_sub_mod_congr(2 * y2i * li + u1 * u4_s, 3 * x2i * x2i + (pi - 3), u1 * u4_s, 0, pi);
        if y2 == 0 {
            lemma_ring_zero_mul(li);
            assert(2 * y2i * li == 0);
            lemma_p384_no_curve_point_with_3x2_eq_3(x2);
        }
        assert(ny2 != 0);
        lemma_int_mul_mod_congr(2, 2, ny2 as int, -y2i, pi);
        lemma_p384_mod_idem_nat(2 * ny2, p);
        lemma_int_mul_mod_congr(nli, -li, ((2 * ny2) % p) as int, 2 * (-y2i), pi);
        lemma_ring_mul_assoc3(2, y2i, 1);
        lemma_ring_mul_assoc3(-li, 2 * y2i, 1);
        lemma_ring_mul_assoc3(li, 2 * y2i, 1);
        assert((-li) * (2 * (-y2i)) == 2 * y2i * li);
        assert(((nlam * ((2 * ny2) % p)) % p) as int == (nli * (((2 * ny2) % p) as int)) % pi);
        assert(((3 * x2 * x2 + ((p - 3) as nat)) % p) as int == (3 * x2i * x2i + (pi - 3)) % pi);
        lemma_p384_certify_dbl_with_slope(x2, ny2, nlam, x1, y1);
    } else {
        let dx = lemma_p384_diff_nonzero_mod_p(x2, x4);
        lemma_p384_mod_idem_nat(dx, p);
        lemma_int_mul_mod_congr(nli, -li, (dx % p) as int, x2i - x4i, pi);
        lemma_ring_mul_assoc3(li, x2i - x4i, 1);
        lemma_ring_mul_add2(x2i, x4i, li);
        lemma_ring_mul_add2(x4i, x2i, li);
        assert((-li) * (x2i - x4i) == li * (x4i - x2i));
        let dy: nat = (ny2 + p - y4) as nat;
        lemma_mod_congruent_eq((ny2 as int) - y4i, dy as int, 1, pi);
        lemma_int_sub_mod_congr(ny2 as int, -y2i, y4i, y4i, pi);
        assert(-y2i - y4i == -(y4i + y2i));
        lemma_int_sub_mod_congr(0, 0, y4i + y2i, -(li * (x4i - x2i)), pi);
        assert(0 - (-(li * (x4i - x2i))) == li * (x4i - x2i));
        assert(((nlam * (dx % p)) % p) as int == (nli * ((dx % p) as int)) % pi);
        assert((dy % p) as int == (dy as int) % pi);
        lemma_p384_certify_add_with_slope(x4, y4, x2, ny2, nlam, x1, y1);
    }
}

#[verifier::rlimit(30)]
proof fn lemma_p384_two_slopes_eq_coords(
    xl: nat,
    yl: nat,
    xr: nat,
    yr: nat,
    x2i: int,
    sa: int,
    sb: int,
    da_nat: nat,
    db_nat: nat,
    da: int,
    na: int,
    db: int,
    nb: int,
    ua: int,
    ub: int,
    xa_rel: int,
    xb_rel: int,
    dy_scaled: int,
    y_scale: nat,
)
    requires
        xl < spec_p384_p(),
        yl < spec_p384_p(),
        xr < spec_p384_p(),
        yr < spec_p384_p(),
        da_nat % spec_p384_p() != 0,
        db_nat % spec_p384_p() != 0,
        y_scale == 1 || y_scale == 2,
        ({
            let pi = spec_p384_p() as int;
            let z = 3 * x2i;
            let uxl = (xl as int) - x2i + z;
            let uxr = (xr as int) - x2i + z;
            let den_s = (da * da) * (db * db);
            (da_nat as int) % pi == da % pi
                && (db_nat as int) % pi == db % pi
                && (sa * da) % pi == na % pi
                && (sb * db) % pi == nb % pi
                && uxl % pi == (sa * sa - ua) % pi
                && uxr % pi == (sb * sb - ub) % pi
                && ((na * na) * (db * db) - ua * den_s) % pi
                    == ((nb * nb) * (da * da) - ub * den_s) % pi
                && if y_scale == 1 {
                    ((yl as int) - (yr as int)) % pi
                        == (sa * (xa_rel - uxl) - sb * (xb_rel - uxr) + dy_scaled) % pi
                        && (na * da * ((xa_rel + ub) * (db * db) - nb * nb)
                            - nb * db * ((xb_rel + ua) * (da * da) - na * na)
                            + dy_scaled * den_s)
                            % pi
                            == 0
                } else {
                    (2 * ((yl as int) - (yr as int))) % pi
                        == ((2 * sa) * (xa_rel - uxl) - (2 * sb) * (xb_rel - uxr) + dy_scaled) % pi
                        && (2 * na * da * ((xa_rel + ub) * (db * db) - nb * nb)
                            - 2 * nb * db * ((xb_rel + ua) * (da * da) - na * na)
                            + dy_scaled * den_s)
                            % pi
                            == 0
                }
        }),
    ensures
        xl == xr,
        yl == yr,
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    let z = 3 * x2i;
    let xli = xl as int;
    let yli = yl as int;
    let xri = xr as int;
    let yri = yr as int;
    let uxl = xli - x2i + z;
    let uxr = xri - x2i + z;
    let sc_y = y_scale as int;
    let den_s = (da * da) * (db * db);
    lemma_p384_scale_1_or_2(y_scale, yli - yri);
    lemma_p384_scale_1_or_2(y_scale, sa);
    lemma_p384_scale_1_or_2(y_scale, sb);
    lemma_p384_scale_1_or_2(y_scale, na);
    lemma_p384_scale_1_or_2(y_scale, nb);

    let da2_nat = da_nat * da_nat;
    let db2_nat = db_nat * db_nat;
    lemma_p384_fp_nonzero_prod_nat(da_nat, da_nat);
    lemma_p384_fp_nonzero_prod_nat(db_nat, db_nat);
    let den_nat = da2_nat * db2_nat;
    lemma_p384_fp_nonzero_prod_nat(da2_nat, db2_nat);
    lemma_int_mul_mod_congr(da_nat as int, da, da_nat as int, da, pi);
    lemma_int_mul_mod_congr(db_nat as int, db, db_nat as int, db, pi);
    lemma_int_mul_mod_congr(da2_nat as int, da * da, db2_nat as int, db * db, pi);
    assert((den_nat as int) % pi == den_s % pi);

    lemma_int_mul_mod_congr(uxl, sa * sa - ua, den_nat as int, den_s, pi);
    lemma_int_mul_mod_congr(sa * da, na, sa * da, na, pi);
    lemma_int_mul_mod_congr((sa * da) * (sa * da), na * na, db * db, db * db, pi);
    lemma_int_sub_mod_congr(
        ((sa * da) * (sa * da)) * (db * db),
        (na * na) * (db * db),
        ua * den_s,
        ua * den_s,
        pi,
    );
    lemma_p384_ring_x_num_expand(sa, da, db, ua);

    lemma_int_mul_mod_congr(uxr, sb * sb - ub, den_nat as int, den_s, pi);
    lemma_int_mul_mod_congr(sb * db, nb, sb * db, nb, pi);
    lemma_int_mul_mod_congr((sb * db) * (sb * db), nb * nb, da * da, da * da, pi);
    lemma_int_sub_mod_congr(
        ((sb * db) * (sb * db)) * (da * da),
        (nb * nb) * (da * da),
        ub * den_s,
        ub * den_s,
        pi,
    );
    lemma_p384_ring_x_num_expand(sb, db, da, ub);
    lemma_ring_mul_assoc3(da * da, db * db, 1);

    lemma_int_sub_mod_congr(
        uxl * (den_nat as int),
        (nb * nb) * (da * da) - ub * den_s,
        uxr * (den_nat as int),
        (nb * nb) * (da * da) - ub * den_s,
        pi,
    );
    lemma_ring_mul_add2(uxl, uxr, den_nat as int);
    lemma_ring_mul_assoc3(xli - xri, den_nat as int, 1);
    assert(uxl - uxr == xli - xri);
    assert(uxl * (den_nat as int) - uxr * (den_nat as int) == (den_nat as int) * (xli - xri));
    lemma_mod_small_int(0, pi);
    lemma_ring_zero_mul(den_nat as int);
    assert(((den_nat as int) * 0) % pi == 0);
    lemma_p384_fp_cancel(den_nat as int, xli - xri, 0);
    lemma_int_add_mod_congr(xli - xri, 0, xri, xri, pi);
    lemma_mod_small_int(xli, pi);
    lemma_mod_small_int(xri, pi);
    assert(xl == xr && uxl == uxr);

    lemma_int_sub_mod_congr(xa_rel, xa_rel, uxr, sb * sb - ub, pi);
    lemma_int_sub_mod_congr(xb_rel, xb_rel, uxl, sa * sa - ua, pi);
    assert(xa_rel - (sb * sb - ub) == (xa_rel + ub) - sb * sb);
    assert(xb_rel - (sa * sa - ua) == (xb_rel + ua) - sa * sa);
    lemma_int_mul_mod_congr(sc_y * sa, sc_y * sa, xa_rel - uxr, (xa_rel + ub) - sb * sb, pi);
    lemma_int_mul_mod_congr(sc_y * sb, sc_y * sb, xb_rel - uxl, (xb_rel + ua) - sa * sa, pi);
    lemma_int_sub_mod_congr(
        (sc_y * sa) * (xa_rel - uxr),
        (sc_y * sa) * ((xa_rel + ub) - sb * sb),
        (sc_y * sb) * (xb_rel - uxl),
        (sc_y * sb) * ((xb_rel + ua) - sa * sa),
        pi,
    );
    lemma_int_add_mod_congr(
        (sc_y * sa) * (xa_rel - uxr) - (sc_y * sb) * (xb_rel - uxl),
        (sc_y * sa) * ((xa_rel + ub) - sb * sb) - (sc_y * sb) * ((xb_rel + ua) - sa * sa),
        dy_scaled,
        dy_scaled,
        pi,
    );
    assert(
        (sc_y * sa) * (xa_rel - uxl) - (sc_y * sb) * (xb_rel - uxr) + dy_scaled
            == (sc_y * sa) * (xa_rel - uxr) - (sc_y * sb) * (xb_rel - uxl) + dy_scaled
    );

    let sden_nat: nat = y_scale * den_nat;
    lemma_mod_small_int(sc_y, pi);
    lemma_p384_fp_nonzero_prod_nat(y_scale, den_nat);
    lemma_int_mul_mod_congr(
        den_nat as int,
        den_s,
        sc_y * (yli - yri),
        (sc_y * sa) * ((xa_rel + ub) - sb * sb) - (sc_y * sb) * ((xb_rel + ua) - sa * sa)
            + dy_scaled,
        pi,
    );
    lemma_ring_mul_assoc3(den_nat as int, sc_y, yli - yri);
    lemma_ring_mul_assoc3(den_nat as int, sc_y, 1);
    assert((den_nat as int) * (sc_y * (yli - yri)) == (sden_nat as int) * (yli - yri));

    let qb = (xa_rel + ub) * (db * db) - (sb * db) * (sb * db);
    let qb_s = (xa_rel + ub) * (db * db) - nb * nb;
    let qa = (xb_rel + ua) * (da * da) - (sa * da) * (sa * da);
    let qa_s = (xb_rel + ua) * (da * da) - na * na;
    lemma_int_sub_mod_congr((xa_rel + ub) * (db * db), (xa_rel + ub) * (db * db), (sb * db) * (sb * db), nb * nb, pi);
    lemma_int_sub_mod_congr((xb_rel + ua) * (da * da), (xb_rel + ua) * (da * da), (sa * da) * (sa * da), na * na, pi);
    lemma_int_mul_mod_congr(sc_y, sc_y, sa * da, na, pi);
    lemma_int_mul_mod_congr(sc_y * (sa * da), sc_y * na, da, da, pi);
    lemma_int_mul_mod_congr((sc_y * (sa * da)) * da, (sc_y * na) * da, qb, qb_s, pi);
    lemma_int_mul_mod_congr(sc_y, sc_y, sb * db, nb, pi);
    lemma_int_mul_mod_congr(sc_y * (sb * db), sc_y * nb, db, db, pi);
    lemma_int_mul_mod_congr((sc_y * (sb * db)) * db, (sc_y * nb) * db, qa, qa_s, pi);
    lemma_int_sub_mod_congr(
        ((sc_y * (sa * da)) * da) * qb,
        ((sc_y * na) * da) * qb_s,
        ((sc_y * (sb * db)) * db) * qa,
        ((sc_y * nb) * db) * qa_s,
        pi,
    );
    lemma_int_add_mod_congr(
        ((sc_y * (sa * da)) * da) * qb - ((sc_y * (sb * db)) * db) * qa,
        ((sc_y * na) * da) * qb_s - ((sc_y * nb) * db) * qa_s,
        dy_scaled * den_s,
        dy_scaled * den_s,
        pi,
    );

    let term_a = (sc_y * sa) * ((xa_rel + ub) - sb * sb);
    let term_b = (sc_y * sb) * ((xb_rel + ua) - sa * sa);
    lemma_ring_mul_add2(term_a - term_b, dy_scaled, den_s);
    lemma_ring_mul_assoc3(den_s, term_a - term_b + dy_scaled, 1);
    lemma_ring_mul_add2(term_a, term_b, den_s);
    lemma_ring_mul_assoc3(den_s, term_a - term_b, 1);
    lemma_ring_mul_assoc3(den_s, term_a, 1);
    lemma_ring_mul_assoc3(den_s, term_b, 1);
    lemma_ring_mul_assoc3(den_s, dy_scaled, 1);

    lemma_p384_ring_y_den_split(sc_y * sa, da, db, (xa_rel + ub) - sb * sb);
    lemma_ring_mul_assoc3(sc_y * sa, da, da);
    lemma_ring_mul_assoc3(sc_y, sa, da);
    lemma_ring_mul_add2(xa_rel + ub, sb * sb, db * db);
    lemma_p384_ring_sq_mul(sb, db);
    assert(den_s * term_a == ((sc_y * (sa * da)) * da) * qb);

    lemma_ring_mul_assoc3(da * da, db * db, 1);
    lemma_p384_ring_y_den_split(sc_y * sb, db, da, (xb_rel + ua) - sa * sa);
    lemma_ring_mul_assoc3(sc_y * sb, db, db);
    lemma_ring_mul_assoc3(sc_y, sb, db);
    lemma_ring_mul_add2(xb_rel + ua, sa * sa, da * da);
    lemma_p384_ring_sq_mul(sa, da);
    assert(den_s * term_b == ((sc_y * (sb * db)) * db) * qa);

    assert(
        den_s * (term_a - term_b + dy_scaled)
            == ((sc_y * (sa * da)) * da) * qb - ((sc_y * (sb * db)) * db) * qa + dy_scaled * den_s
    );

    lemma_ring_zero_mul(sden_nat as int);
    assert(((sden_nat as int) * 0) % pi == 0);
    lemma_p384_fp_cancel(sden_nat as int, yli - yri, 0);
    lemma_int_add_mod_congr(yli - yri, 0, yri, yri, pi);
    lemma_mod_small_int(yli, pi);
    lemma_mod_small_int(yri, pi);
}

/// Generic non-degenerate 3-point associativity on P-384.
#[verifier::rlimit(80)]
proof fn lemma_p384_assoc_generic(x1: nat, y1: nat, x2: nat, y2: nat, x3: nat, y3: nat)
    requires
        spec_on_p384_affine(x1, y1),
        spec_on_p384_affine(x2, y2),
        spec_on_p384_affine(x3, y3),
        !(x1 == x2 && (y1 + y2) % spec_p384_p() == 0),
        !(x2 == x3 && (y2 + y3) % spec_p384_p() == 0),
        match (
            spec_p384_add_affine(
                P384Affine::Finite { x: x1, y: y1 },
                P384Affine::Finite { x: x2, y: y2 },
            ),
            spec_p384_add_affine(
                P384Affine::Finite { x: x2, y: y2 },
                P384Affine::Finite { x: x3, y: y3 },
            ),
        ) {
            (P384Affine::Finite { x: x4, .. }, P384Affine::Finite { x: x5, .. }) =>
                x4 != x3 && x1 != x5,
            _ => false,
        },
    ensures
        spec_p384_add_affine(
            spec_p384_add_affine(
                P384Affine::Finite { x: x1, y: y1 },
                P384Affine::Finite { x: x2, y: y2 },
            ),
            P384Affine::Finite { x: x3, y: y3 },
        ) == spec_p384_add_affine(
            P384Affine::Finite { x: x1, y: y1 },
            spec_p384_add_affine(
                P384Affine::Finite { x: x2, y: y2 },
                P384Affine::Finite { x: x3, y: y3 },
            ),
        ),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    let p1 = P384Affine::Finite { x: x1, y: y1 };
    let p2 = P384Affine::Finite { x: x2, y: y2 };
    let p3 = P384Affine::Finite { x: x3, y: y3 };
    lemma_p384_add_comm(p2, p3);
    assert(!(x3 == x2 && (y3 + y2) % p == 0)) by {
        assert(y2 + y3 == y3 + y2);
    };
    let l1n = lemma_p384_unified_slope(x1, y1, x2, y2);
    let l2n = lemma_p384_unified_slope(x3, y3, x2, y2);

    let p4 = spec_p384_add_affine(p1, p2);
    let p5 = spec_p384_add_affine(p2, p3);
    let (x4, y4) = match p4 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x5, y5) = match p5 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    lemma_p384_add_comm(p4, p3);
    let s1n = lemma_p384_unified_slope(x3, y3, x4, y4);
    let s2n = lemma_p384_unified_slope(x1, y1, x5, y5);
    let p6_l = spec_p384_add_affine(p3, p4);
    let p6_r = spec_p384_add_affine(p1, p5);
    let (x6_l, y6_l) = match p6_l { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x6_r, y6_r) = match p6_r { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };

    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x3i = x3 as int;
    let y3i = y3 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;
    let x5i = x5 as int;
    let y5i = y5 as int;
    let x6_li = x6_l as int;
    let y6_li = y6_l as int;
    let x6_ri = x6_r as int;
    let y6_ri = y6_r as int;
    let l1 = l1n as int;
    let l2 = l2n as int;
    let s1 = s1n as int;
    let s2 = s2n as int;

    let u1 = x1i - x2i;
    let u3 = x3i - x2i;
    let z = 3 * x2i;
    let w = 2 * y2i;
    let u4_s = l1 * l1 - z - u1;
    let u5_s = l2 * l2 - z - u3;
    assert(z == l1 * l1 - u1 - u4_s);
    let t = (w * l1 + u1 * u4_s) - (w * l2 + u3 * u5_s);
    lemma_int_sub_mod_congr(
        w * l1 + u1 * u4_s,
        3 * x2i * x2i + (pi - 3),
        w * l2 + u3 * u5_s,
        3 * x2i * x2i + (pi - 3),
        pi,
    );
    lemma_mod_small_int(0, pi);
    assert(t % pi == 0);

    let dx_l = u3 - u4_s;
    let dy_l = w + l2 * u3 + l1 * u4_s;
    let dx_r = u5_s - u1;
    let dy_r = -w - l2 * u5_s - l1 * u1;

    let d_l = lemma_p384_diff_nonzero_mod_p(x3, x4);
    let d_r = lemma_p384_diff_nonzero_mod_p(x5, x1);
    lemma_int_sub_mod_congr(u3, u3, x4i - x2i, u4_s, pi);
    assert(u3 - (x4i - x2i) == x3i - x4i);
    lemma_int_sub_mod_congr(x5i - x2i, u5_s, u1, u1, pi);
    assert((x5i - x2i) - u1 == x5i - x1i);

    lemma_int_mul_mod_congr(s1, s1, x3i - x4i, dx_l, pi);
    lemma_int_mul_mod_congr(l1, l1, x4i - x2i, u4_s, pi);
    lemma_int_sub_mod_congr(y3i - y2i, l2 * u3, y4i + y2i, -(l1 * (x4i - x2i)), pi);
    lemma_int_add_mod_congr(w, w, (y3i - y2i) - (y4i + y2i), l2 * u3 - (-(l1 * (x4i - x2i))), pi);
    lemma_int_add_mod_congr(w + l2 * u3, w + l2 * u3, l1 * (x4i - x2i), l1 * u4_s, pi);
    assert(w + ((y3i - y2i) - (y4i + y2i)) == y3i - y4i);
    assert(w + (l2 * u3 - (-(l1 * (x4i - x2i)))) == w + l2 * u3 + l1 * (x4i - x2i));

    lemma_int_sub_mod_congr(0, 0, y1i - y5i, s2 * (x1i - x5i), pi);
    lemma_ring_mul_add2(x1i, x5i, s2);
    lemma_ring_mul_add2(x5i, x1i, s2);
    assert(0 - (y1i - y5i) == y5i - y1i && 0 - s2 * (x1i - x5i) == s2 * (x5i - x1i));
    lemma_int_mul_mod_congr(s2, s2, x5i - x1i, dx_r, pi);
    lemma_int_mul_mod_congr(l2, l2, x5i - x2i, u5_s, pi);
    lemma_int_sub_mod_congr(y5i + y2i, -(l2 * (x5i - x2i)), y1i - y2i, l1 * u1, pi);
    lemma_int_sub_mod_congr((y5i + y2i) - (y1i - y2i), -(l2 * (x5i - x2i)) - l1 * u1, w, w, pi);
    lemma_int_sub_mod_congr(-w - l1 * u1, -w - l1 * u1, l2 * (x5i - x2i), l2 * u5_s, pi);
    assert((y5i + y2i) - (y1i - y2i) - w == y5i - y1i);
    assert(-(l2 * (x5i - x2i)) - l1 * u1 - w == -w - l1 * u1 - l2 * (x5i - x2i));
    assert(-w - l1 * u1 - l2 * u5_s == dy_r);

    lemma_int_sub_mod_congr(x6_li, s1 * s1 - x3i - x4i, x2i - z, x2i - z, pi);
    lemma_int_add_mod_congr(u3, u3, x4i - x2i, u4_s, pi);
    lemma_int_sub_mod_congr(s1 * s1, s1 * s1, x3i + x4i - 2 * x2i, u3 + u4_s, pi);
    assert((s1 * s1 - x3i - x4i) - (x2i - z) == s1 * s1 - (x3i + x4i - 2 * x2i));
    assert(u3 + (x4i - x2i) == x3i + x4i - 2 * x2i && u3 + u4_s == u4_s + u3);

    lemma_int_sub_mod_congr(x6_ri, s2 * s2 - x1i - x5i, x2i - z, x2i - z, pi);
    lemma_int_add_mod_congr(u1, u1, x5i - x2i, u5_s, pi);
    lemma_int_sub_mod_congr(s2 * s2, s2 * s2, x1i + x5i - 2 * x2i, u1 + u5_s, pi);
    assert((s2 * s2 - x1i - x5i) - (x2i - z) == s2 * s2 - (x1i + x5i - 2 * x2i));
    assert(u1 + (x5i - x2i) == x1i + x5i - 2 * x2i);

    lemma_int_sub_mod_congr(y6_li, s1 * (x3i - x6_li) - y3i, y6_ri, s2 * (x1i - x6_ri) - y1i, pi);
    lemma_int_sub_mod_congr(y1i - y2i, l1 * u1, y3i - y2i, l2 * u3, pi);
    lemma_int_add_mod_congr(
        s1 * (x3i - x6_li) - s2 * (x1i - x6_ri),
        s1 * (x3i - x6_li) - s2 * (x1i - x6_ri),
        (y1i - y2i) - (y3i - y2i),
        l1 * u1 - l2 * u3,
        pi,
    );
    assert(
        (s1 * (x3i - x6_li) - y3i) - (s2 * (x1i - x6_ri) - y1i)
            == s1 * (x3i - x6_li) - s2 * (x1i - x6_ri) + ((y1i - y2i) - (y3i - y2i))
    );
    assert((u3 + z) - (x6_li - x2i + z) == x3i - x6_li);
    assert((u1 + z) - (x6_ri - x2i + z) == x1i - x6_ri);
    assert(1 * (y6_li - y6_ri) == y6_li - y6_ri && 1 * s1 == s1 && 1 * s2 == s2);

    let cx = lemma_ring_assoc_generic_x(u1, u3, u4_s, w, l1, l2);
    let cy = lemma_ring_assoc_generic_y(u1, u3, u4_s, w, l1, l2);
    lemma_int_mul_mod_congr(cx, cx, t, 0, pi);
    lemma_int_mul_mod_congr(cy, cy, t, 0, pi);
    lemma_ring_zero_mul(cx);
    lemma_ring_zero_mul(cy);
    assert(cx * 0 == 0 && cy * 0 == 0);
    let den_s = (dx_l * dx_l) * (dx_r * dx_r);
    let lhs_x = (dy_l * dy_l) * (dx_r * dx_r) - (u4_s + u3) * den_s;
    let rhs_x = (dy_r * dy_r) * (dx_l * dx_l) - (u1 + u5_s) * den_s;
    lemma_int_add_mod_congr(lhs_x - rhs_x, 0, rhs_x, rhs_x, pi);
    assert((lhs_x - rhs_x) + rhs_x == lhs_x);
    assert((u3 + z) + (u1 + u5_s) == u1 + l2 * l2);
    assert((u1 + z) + (u4_s + u3) == u3 + l1 * l1);
    assert(1 * dy_l == dy_l && 1 * dy_r == dy_r);
    lemma_p384_two_slopes_eq_coords(
        x6_l, y6_l, x6_r, y6_r, x2i, s1, s2, d_l, d_r, dx_l, dy_l, dx_r, dy_r,
        u4_s + u3, u1 + u5_s, u3 + z, u1 + z, l1 * u1 - l2 * u3, 1,
    );
}

/// Subcase `y2 == 0` of `lemma_p384_add_assoc_abab`.
#[verifier::rlimit(25)]
proof fn lemma_p384_add_assoc_abab_y2_zero(a: P384Affine, b: P384Affine)
    requires
        spec_p384_affine_wf(a),
        spec_p384_affine_wf(b),
        a != P384Affine::Infinity,
        b != P384Affine::Infinity,
        spec_p384_add_affine(a, b) != P384Affine::Infinity,
        spec_p384_aff_y(b) == 0,
        spec_p384_aff_y(spec_p384_add_affine(a, b)) != 0,
        spec_p384_aff_x(spec_p384_add_affine(a, b)) != spec_p384_aff_x(b),
    ensures
        spec_p384_add_affine(spec_p384_add_affine(a, b), spec_p384_add_affine(a, b))
            == spec_p384_add_affine(a, spec_p384_add_affine(b, spec_p384_add_affine(a, b))),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    let c = spec_p384_add_affine(a, b);
    lemma_p384_add_affine_wf(a, b);
    lemma_p384_add_eq_infinity_iff(a, b);
    let (x1, y1) = match a { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x2, y2) = match b { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x4, y4) = match c { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let l1n = lemma_p384_unified_slope(x1, y1, x2, y2);
    lemma_mod_small_int(2, pi);
    lemma_mod_small_int(y4 as int, pi);
    lemma_p384_fp_nonzero_prod_nat(2, y4);
    assert(((y4 + y4) % p) == ((2 * y4) % p) && ((2 * y4) % p) != 0);
    let sc_n = lemma_p384_unified_slope(x4, y4, x4, y4);
    let lhs_pt = spec_p384_add_affine(c, c);
    let (xl, yl) = match lhs_pt { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;
    let xli = xl as int;
    let yli = yl as int;
    let l1 = l1n as int;
    let sc = sc_n as int;
    let u1 = x1i - x2i;
    let z = 3 * x2i;
    let u4_s = l1 * l1 - z - u1;
    assert(z == l1 * l1 - u1 - u4_s);

    lemma_int_sub_mod_congr(xli, sc * sc - x4i - x4i, x2i - z, x2i - z, pi);
    lemma_int_mul_mod_congr(2, 2, x4i - x2i, u4_s, pi);
    lemma_int_sub_mod_congr(sc * sc, sc * sc, 2 * (x4i - x2i), 2 * u4_s, pi);
    assert((sc * sc - x4i - x4i) - (x2i - z) == sc * sc - 2 * (x4i - x2i));
    lemma_int_add_mod_congr(x4i - x2i, u4_s, x2i - xli, x2i - xli, pi);
    assert((x4i - x2i) + (x2i - xli) == x4i - xli);
    assert(u4_s + (x2i - xli) == (u4_s + z) - (xli - x2i + z));

    lemma_mod_small_int(0, pi);
    assert(0nat % p == 0);
    lemma_p384_mod_self_zero_pos(p);
    assert(spec_p384_neg_affine(b) == b);
    lemma_p384_add_comm(b, c);
    lemma_p384_add_cancel(a, b);
    if y1 == 0 {
        if x1 != x2 {
            let d12 = lemma_p384_diff_nonzero_mod_p(x1, x2);
            lemma_int_mul_mod_congr(l1, l1, u1, d12 as int, pi);
            lemma_ring_mul_assoc3(l1, d12 as int, 1);
            lemma_ring_zero_mul(l1);
            lemma_ring_zero_mul(d12 as int);
            assert(y1i - y2i == 0 && ((d12 as int) * 0) % pi == 0);
            lemma_p384_fp_cancel(d12 as int, l1, 0);
            lemma_int_sub_mod_congr(0, 0, l1, 0, pi);
            lemma_int_mul_mod_congr(-l1, 0, x4i - x2i, x4i - x2i, pi);
            lemma_ring_mul_assoc3(l1, x4i - x2i, 1);
            lemma_ring_zero_mul(x4i - x2i);
            assert(y4i + y2i == y4i);
            lemma_mod_small_int(y4i, pi);
        } else {
            assert(a == b);
            assert(spec_p384_neg_affine(a) == a);
            lemma_p384_add_inverse(a);
        }
        return;
    }
    lemma_mod_small_int(y1i, pi);
    lemma_p384_fp_nonzero_prod_nat(2, y1);
    assert(((y1 + y1) % p) == ((2 * y1) % p) && ((2 * y1) % p) != 0);
    let sa_n = lemma_p384_unified_slope(x1, y1, x1, y1);
    let rhs_pt = spec_p384_add_affine(a, a);
    let (xr, yr) = match rhs_pt { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let sa = sa_n as int;
    let xri = xr as int;
    let yri = yr as int;

    lemma_ring_zero_mul(l1);
    assert(y1i - y2i == y1i && y4i + y2i == y4i && 2 * y2i * l1 == 0);
    lemma_int_mul_mod_congr(-l1, -l1, x4i - x2i, u4_s, pi);
    lemma_ring_mul_assoc3(l1, x4i - x2i, 1);
    lemma_ring_mul_assoc3(l1, u4_s, 1);

    let num_c = u1 * u4_s + 2 * z * u4_s + 3 * u4_s * u4_s;
    let den_c = -2 * l1 * u4_s;
    let num_a = u1 * u4_s + 2 * z * u1 + 3 * u1 * u1;
    let den_a = 2 * l1 * u1;

    lemma_int_mul_mod_congr(2, 2, y4i, -(l1 * u4_s), pi);
    lemma_ring_mul_assoc3(2, l1, u4_s);
    lemma_ring_mul_assoc3(2, -(l1 * u4_s), 1);
    lemma_ring_mul_assoc3(2 * y4i, sc, 1);
    lemma_ring_mul_assoc3(-2, l1, u4_s);
    lemma_ring_zero_mul(sc * sc - 3 * x4i - (x4i - x4i));
    assert(2 * (-(l1 * u4_s)) == den_c && (x4i - x4i) == 0);
    assert(0 * (sc * sc - 3 * x4i - (x4i - x4i)) == 0);
    lemma_int_mul_mod_congr(sc, sc, 2 * y4i, den_c, pi);
    lemma_int_mul_mod_congr(x4i - x2i, u4_s, x4i - x2i, u4_s, pi);
    lemma_int_mul_mod_congr(2 * z, 2 * z, x4i - x2i, u4_s, pi);
    lemma_int_mul_mod_congr(3, 3, (x4i - x2i) * (x4i - x2i), u4_s * u4_s, pi);
    lemma_int_add_mod_congr(3 * x2i * x2i + (pi - 3), u1 * u4_s, (2 * z) * (x4i - x2i), (2 * z) * u4_s, pi);
    lemma_int_add_mod_congr(
        3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i),
        u1 * u4_s + (2 * z) * u4_s,
        3 * ((x4i - x2i) * (x4i - x2i)),
        3 * (u4_s * u4_s),
        pi,
    );
    lemma_ring_3x2_shift(x2i, x4i);
    lemma_ring_mul_assoc3(3, u4_s, u4_s);
    assert(3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i) + 3 * ((x4i - x2i) * (x4i - x2i))
        == 3 * x4i * x4i + (pi - 3));
    assert(u1 * u4_s + (2 * z) * u4_s + 3 * (u4_s * u4_s) == num_c);

    lemma_int_mul_mod_congr(2, 2, y1i, l1 * u1, pi);
    lemma_ring_mul_assoc3(2, l1, u1);
    lemma_ring_mul_assoc3(2 * y1i, sa, 1);
    lemma_ring_zero_mul(sa * sa - 3 * x1i - (x1i - x1i));
    assert(2 * (l1 * u1) == den_a && (x1i - x1i) == 0);
    assert(0 * (sa * sa - 3 * x1i - (x1i - x1i)) == 0);
    lemma_int_mul_mod_congr(sa, sa, 2 * y1i, den_a, pi);
    lemma_int_add_mod_congr(3 * x2i * x2i + (pi - 3), u1 * u4_s, (2 * z) * u1 + 3 * (u1 * u1), (2 * z) * u1 + 3 * (u1 * u1), pi);
    lemma_ring_3x2_shift(x2i, x1i);
    lemma_ring_mul_assoc3(3, u1, u1);
    assert(3 * x2i * x2i + (pi - 3) + ((2 * z) * u1 + 3 * (u1 * u1)) == 3 * x1i * x1i + (pi - 3));

    lemma_int_sub_mod_congr(xri, sa * sa - x1i - x1i, x2i - z, x2i - z, pi);
    assert((sa * sa - x1i - x1i) - (x2i - z) == sa * sa - 2 * u1);
    lemma_int_sub_mod_congr(yli, sc * (x4i - xli) - y4i, yri, sa * (x1i - xri) - y1i, pi);
    lemma_int_mul_mod_congr(sc, sc, x4i - xli, (u4_s + z) - (xli - x2i + z), pi);
    lemma_int_sub_mod_congr(y1i, l1 * u1, y4i, -(l1 * u4_s), pi);
    lemma_ring_mul_add2(u4_s, u1, l1);
    assert((sc * (x4i - xli) - y4i) - (sa * (x1i - xri) - y1i) == sc * (x4i - xli) - sa * (x1i - xri) + (y1i - y4i));
    assert(l1 * u1 - (-(l1 * u4_s)) == l1 * (u4_s + u1));
    assert((u1 + z) - (xri - x2i + z) == x1i - xri);
    lemma_int_sub_mod_congr(
        sc * (x4i - xli),
        sc * ((u4_s + z) - (xli - x2i + z)),
        sa * (x1i - xri),
        sa * ((u1 + z) - (xri - x2i + z)),
        pi,
    );
    lemma_int_add_mod_congr(
        sc * (x4i - xli) - sa * (x1i - xri),
        sc * ((u4_s + z) - (xli - x2i + z)) - sa * ((u1 + z) - (xri - x2i + z)),
        y1i - y4i,
        l1 * (u4_s + u1),
        pi,
    );
    assert(1 * (yli - yri) == yli - yri && 1 * sc == sc && 1 * sa == sa);

    lemma_ring_assoc_abab_y2_zero(u1, u4_s, l1);
    assert(1 * num_c == num_c && 1 * num_a == num_a);
    lemma_mod_small_int(0, pi);
    assert(((2 * y4) as int) % pi == den_c % pi);
    assert(((2 * y1) as int) % pi == den_a % pi);
    assert((sc * den_c) % pi == num_c % pi);
    assert((sa * den_a) % pi == num_a % pi);
    assert((xli - x2i + z) % pi == (sc * sc - 2 * u4_s) % pi);
    assert((xri - x2i + z) % pi == (sa * sa - 2 * u1) % pi);
    assert((yli - yri) % pi == (sc * ((u4_s + z) - (xli - x2i + z)) - sa * ((u1 + z) - (xri - x2i + z)) + l1 * (u4_s + u1)) % pi);
    lemma_p384_two_slopes_eq_coords(
        xl, yl, xr, yr, x2i, sc, sa, 2 * y4, 2 * y1, den_c, num_c, den_a, num_a,
        2 * u4_s, 2 * u1, u4_s + z, u1 + z, l1 * (u4_s + u1), 1,
    );
    assert(lhs_pt == rhs_pt);
    assert(spec_p384_add_affine(b, c) == a);
}

/// Degenerate 2-point doubling-sum law: `(A + B) + (A + B) == A + (B + (A + B))`.
#[verifier::rlimit(25)]
proof fn lemma_p384_add_assoc_abab(a: P384Affine, b: P384Affine)
    requires
        spec_p384_affine_wf(a),
        spec_p384_affine_wf(b),
    ensures
        spec_p384_add_affine(spec_p384_add_affine(a, b), spec_p384_add_affine(a, b))
            == spec_p384_add_affine(a, spec_p384_add_affine(b, spec_p384_add_affine(a, b))),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    if a == P384Affine::Infinity || b == P384Affine::Infinity {
        lemma_p384_add_identity(a);
        lemma_p384_add_identity(b);
        lemma_p384_add_identity(spec_p384_add_affine(a, b));
        lemma_p384_add_identity(spec_p384_add_affine(b, b));
        return;
    }
    let c = spec_p384_add_affine(a, b);
    lemma_p384_add_affine_wf(a, b);
    lemma_p384_add_eq_infinity_iff(a, b);
    if c == P384Affine::Infinity {
        lemma_p384_add_identity(P384Affine::Infinity);
        lemma_p384_add_identity(b);
        lemma_p384_add_inverse(a);
        return;
    }
    let (x1, y1) = match a { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x2, y2) = match b { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x4, y4) = match c { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };

    if y4 == 0 {
        lemma_mod_small_int(0, pi);
        assert(0nat % p == 0);
        lemma_p384_mod_self_zero_pos(p);
        assert(spec_p384_neg_affine(c) == c);
        lemma_p384_add_inverse(c);
        lemma_p384_add_cancel(a, b);
        lemma_p384_neg_affine_wf(b);
        lemma_p384_neg_add(c, spec_p384_neg_affine(b));
        lemma_p384_add_comm(c, b);
        lemma_p384_add_inverse(a);
        return;
    }
    if x4 == x2 {
        lemma_p384_same_x_eq_or_neg(x4, y4, y2);
        if y4 == y2 {
            assert(c == b);
            lemma_p384_add_cancel(a, b);
            lemma_p384_add_inverse(b);
        } else {
            assert(y2 + y4 == y4 + y2);
            lemma_p384_add_eq_infinity_iff(b, c);
            assert(c == spec_p384_neg_affine(b));
            lemma_p384_add_cancel(a, b);
            lemma_p384_add_inverse(b);
            lemma_p384_add_identity(a);
        }
        return;
    }
    if y2 == 0 {
        lemma_p384_add_assoc_abab_y2_zero(a, b);
        return;
    }

    let l1n = lemma_p384_unified_slope(x1, y1, x2, y2);
    lemma_mod_small_int(2, pi);
    lemma_mod_small_int(y4 as int, pi);
    lemma_p384_fp_nonzero_prod_nat(2, y4);
    assert(((y4 + y4) % p) == ((2 * y4) % p) && ((2 * y4) % p) != 0);
    let sc_n = lemma_p384_unified_slope(x4, y4, x4, y4);
    let lhs_pt = spec_p384_add_affine(c, c);
    let (xl, yl) = match lhs_pt { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };

    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;
    let xli = xl as int;
    let yli = yl as int;
    let l1 = l1n as int;
    let sc = sc_n as int;
    let u1 = x1i - x2i;
    let z = 3 * x2i;
    let u4_s = l1 * l1 - z - u1;
    assert(z == l1 * l1 - u1 - u4_s);

    lemma_int_sub_mod_congr(xli, sc * sc - x4i - x4i, x2i - z, x2i - z, pi);
    lemma_int_mul_mod_congr(2, 2, x4i - x2i, u4_s, pi);
    lemma_int_sub_mod_congr(sc * sc, sc * sc, 2 * (x4i - x2i), 2 * u4_s, pi);
    assert((sc * sc - x4i - x4i) - (x2i - z) == sc * sc - 2 * (x4i - x2i));
    lemma_int_add_mod_congr(x4i - x2i, u4_s, x2i - xli, x2i - xli, pi);
    assert((x4i - x2i) + (x2i - xli) == x4i - xli);
    assert(u4_s + (x2i - xli) == (u4_s + z) - (xli - x2i + z));

    lemma_p384_add_comm(b, c);
    let l2n = lemma_p384_unified_slope(x4, y4, x2, y2);
    let d = spec_p384_add_affine(c, b);
    let (x5, y5) = match d { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let l2 = l2n as int;
    let x5i = x5 as int;
    let y5i = y5 as int;

    let w_s = -(l1 + l2) * u4_s;
    lemma_int_sub_mod_congr(y4i + y2i, -(l1 * (x4i - x2i)), y4i - y2i, l2 * (x4i - x2i), pi);
    assert((y4i + y2i) - (y4i - y2i) == 2 * y2i);
    lemma_ring_mul_add2(l1, l2, x4i - x2i);
    lemma_ring_mul_assoc3(l1 + l2, x4i - x2i, 1);
    assert(-(l1 * (x4i - x2i)) - l2 * (x4i - x2i) == (-(l1 + l2)) * (x4i - x2i));
    lemma_int_mul_mod_congr(-(l1 + l2), -(l1 + l2), x4i - x2i, u4_s, pi);

    let u5_s = l2 * l2 - l1 * l1 + u1;
    let dx_r = l2 * l2 - l1 * l1;
    lemma_int_sub_mod_congr(l2 * l2 - z, l2 * l2 - z, x4i - x2i, u4_s, pi);
    assert((l2 * l2 - z) - u4_s == u5_s);
    lemma_int_sub_mod_congr(x5i - x2i, u5_s, u1, u1, pi);
    assert((x5i - x2i) - u1 == x5i - x1i && u5_s - u1 == dx_r);

    if x5 == x1 {
        lemma_mod_small_int(0, pi);
        assert(x5i - x1i == 0 && dx_r % pi == 0);
        let sl_nat: nat = (l2n + l1n) as nat;
        let dl_nat: nat = (l2n + p - l1n) as nat;
        lemma_mod_congruent_eq(l2 - l1, dl_nat as int, 1, pi);
        lemma_int_mul_mod_congr(dl_nat as int, l2 - l1, sl_nat as int, l2 + l1, pi);
        lemma_ring_3x2_shift(l1, l2);
        assert((l2 - l1) * (l2 + l1) == dx_r);
        assert(((dl_nat * sl_nat) % p) as int == ((dl_nat as int) * (sl_nat as int)) % pi);
        lemma_p384_p_is_prime();
        lemma_euclid_prime(p, dl_nat, sl_nat);
        if sl_nat % p == 0 {
            assert(((sl_nat % p) as int) == (l1 + l2) % pi);
            lemma_int_sub_mod_congr(0, 0, l1 + l2, 0, pi);
            lemma_int_mul_mod_congr(-(l1 + l2), 0, x4i - x2i, x4i - x2i, pi);
            lemma_ring_zero_mul(x4i - x2i);
            assert(0 * (x4i - x2i) == 0);
            lemma_mod_small_int(y2i, pi);
            lemma_p384_fp_nonzero_prod_nat(2, y2);
            assert(((2 * y2) % p) as int == (2 * y2i) % pi);
        } else {
            assert(((dl_nat % p) as int) == (dl_nat as int) % pi);
            lemma_int_add_mod_congr(l2 - l1, 0, l1, l1, pi);
            lemma_mod_small_int(l2, pi);
            lemma_mod_small_int(l1, pi);
            assert(l2 == l1);
            lemma_int_add_mod_congr(y4i + y2i, -(l1 * (x4i - x2i)), y4i - y2i, l1 * (x4i - x2i), pi);
            assert((y4i + y2i) + (y4i - y2i) == 2 * y4i);
            assert(-(l1 * (x4i - x2i)) + l1 * (x4i - x2i) == 0);
            assert(((2 * y4) % p) as int == (2 * y4i) % pi);
        }
        return;
    }

    let s2_n = lemma_p384_unified_slope(x1, y1, x5, y5);
    let rhs_pt = spec_p384_add_affine(a, d);
    let (xr, yr) = match rhs_pt { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let s2 = s2_n as int;
    let xri = xr as int;
    let yri = yr as int;

    let t_s = w_s * l1 + u1 * u4_s;
    let num_s1 = t_s + 2 * z * u4_s + 3 * u4_s * u4_s;
    let den_s1 = -2 * l1 * u4_s - w_s;
    let dy_r = -w_s - l2 * u5_s - l1 * u1;

    lemma_int_mul_mod_congr(-l1, -l1, x4i - x2i, u4_s, pi);
    lemma_ring_mul_assoc3(l1, x4i - x2i, 1);
    lemma_int_sub_mod_congr(y4i + y2i, (-l1) * u4_s, y2i, y2i, pi);
    assert((y4i + y2i) - y2i == y4i);
    lemma_int_mul_mod_congr(2, 2, y4i, (-l1) * u4_s - y2i, pi);
    lemma_ring_mul_assoc3(2, -l1, u4_s);
    lemma_ring_mul_add2((-l1) * u4_s, y2i, 2);
    assert(2 * ((-l1) * u4_s - y2i) == -2 * l1 * u4_s - 2 * y2i);
    lemma_int_sub_mod_congr(-2 * l1 * u4_s, -2 * l1 * u4_s, 2 * y2i, w_s, pi);

    lemma_int_mul_mod_congr(sc, sc, 2 * y4i, den_s1, pi);
    lemma_ring_mul_assoc3(2 * y4i, sc, 1);
    lemma_ring_zero_mul(sc * sc - 3 * x4i - (x4i - x4i));
    assert((x4i - x4i) == 0 && 0 * (sc * sc - 3 * x4i - (x4i - x4i)) == 0);
    lemma_int_mul_mod_congr(2 * y2i, w_s, l1, l1, pi);
    lemma_int_add_mod_congr((2 * y2i) * l1, w_s * l1, u1 * u4_s, u1 * u4_s, pi);
    lemma_int_mul_mod_congr(x4i - x2i, u4_s, x4i - x2i, u4_s, pi);
    lemma_int_mul_mod_congr(2 * z, 2 * z, x4i - x2i, u4_s, pi);
    lemma_int_mul_mod_congr(3, 3, (x4i - x2i) * (x4i - x2i), u4_s * u4_s, pi);
    lemma_int_add_mod_congr(3 * x2i * x2i + (pi - 3), t_s, (2 * z) * (x4i - x2i), (2 * z) * u4_s, pi);
    lemma_int_add_mod_congr(
        3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i),
        t_s + (2 * z) * u4_s,
        3 * ((x4i - x2i) * (x4i - x2i)),
        3 * (u4_s * u4_s),
        pi,
    );
    lemma_ring_3x2_shift(x2i, x4i);
    lemma_ring_mul_assoc3(3, u4_s, u4_s);
    assert(3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i) + 3 * ((x4i - x2i) * (x4i - x2i))
        == 3 * x4i * x4i + (pi - 3));
    assert(t_s + (2 * z) * u4_s + 3 * (u4_s * u4_s) == num_s1);

    lemma_int_sub_mod_congr(0, 0, y1i - y5i, s2 * (x1i - x5i), pi);
    lemma_ring_mul_add2(x1i, x5i, s2);
    lemma_ring_mul_add2(x5i, x1i, s2);
    assert(0 - (y1i - y5i) == y5i - y1i && 0 - s2 * (x1i - x5i) == s2 * (x5i - x1i));
    lemma_int_mul_mod_congr(s2, s2, x5i - x1i, dx_r, pi);
    lemma_int_mul_mod_congr(-l2, -l2, x5i - x2i, u5_s, pi);
    lemma_ring_mul_assoc3(l2, x5i - x2i, 1);
    lemma_ring_mul_assoc3(l2, u5_s, 1);
    lemma_int_sub_mod_congr(y5i + y2i, (-l2) * u5_s, y1i - y2i, l1 * u1, pi);
    lemma_int_sub_mod_congr((y5i + y2i) - (y1i - y2i), (-l2) * u5_s - l1 * u1, 2 * y2i, w_s, pi);
    assert((y5i + y2i) - (y1i - y2i) - 2 * y2i == y5i - y1i);
    assert((-l2) * u5_s - l1 * u1 - w_s == dy_r);

    lemma_int_sub_mod_congr(xri, s2 * s2 - x1i - x5i, x2i - z, x2i - z, pi);
    lemma_int_add_mod_congr(u1, u1, x5i - x2i, u5_s, pi);
    lemma_int_sub_mod_congr(s2 * s2, s2 * s2, x1i + x5i - 2 * x2i, u1 + u5_s, pi);
    assert((s2 * s2 - x1i - x5i) - (x2i - z) == s2 * s2 - (x1i + x5i - 2 * x2i));
    assert(u1 + (x5i - x2i) == x1i + x5i - 2 * x2i);

    lemma_int_sub_mod_congr(yli, sc * (x4i - xli) - y4i, yri, s2 * (x1i - xri) - y1i, pi);
    lemma_int_mul_mod_congr(2, 2, yli - yri, (sc * (x4i - xli) - y4i) - (s2 * (x1i - xri) - y1i), pi);
    lemma_int_mul_mod_congr(2 * sc, 2 * sc, x4i - xli, (u4_s + z) - (xli - x2i + z), pi);
    lemma_ring_mul_assoc3(2, sc, x4i - xli);
    lemma_ring_mul_assoc3(2, s2, x1i - xri);
    lemma_ring_mul_assoc3(l1, u4_s, 1);
    lemma_ring_mul_add2(u4_s, u1, 2 * l1);
    lemma_ring_mul_assoc3(2, l1, u4_s);
    lemma_ring_mul_assoc3(2, l1, u1);
    assert((u1 + z) - (xri - x2i + z) == x1i - xri);
    lemma_int_sub_mod_congr(
        (2 * sc) * (x4i - xli),
        (2 * sc) * ((u4_s + z) - (xli - x2i + z)),
        (2 * s2) * (x1i - xri),
        (2 * s2) * ((u1 + z) - (xri - x2i + z)),
        pi,
    );
    lemma_int_mul_mod_congr(2, 2, y1i - y2i, l1 * u1, pi);
    lemma_int_mul_mod_congr(2, 2, y4i + y2i, (-l1) * u4_s, pi);
    lemma_int_mul_mod_congr(2, 2, 2 * y2i, w_s, pi);
    lemma_int_sub_mod_congr(2 * (y1i - y2i), 2 * (l1 * u1), 2 * (y4i + y2i), 2 * ((-l1) * u4_s), pi);
    lemma_int_add_mod_congr(
        2 * (y1i - y2i) - 2 * (y4i + y2i),
        2 * (l1 * u1) - 2 * ((-l1) * u4_s),
        2 * (2 * y2i),
        2 * w_s,
        pi,
    );
    assert(2 * (l1 * u1) - 2 * ((-l1) * u4_s) + 2 * w_s == 2 * w_s + 2 * l1 * (u4_s + u1));
    lemma_int_add_mod_congr(
        (2 * sc) * (x4i - xli) - (2 * s2) * (x1i - xri),
        (2 * sc) * ((u4_s + z) - (xli - x2i + z)) - (2 * s2) * ((u1 + z) - (xri - x2i + z)),
        2 * (y1i - y2i) - 2 * (y4i + y2i) + 2 * (2 * y2i),
        2 * w_s + 2 * l1 * (u4_s + u1),
        pi,
    );
    assert(
        2 * ((sc * (x4i - xli) - y4i) - (s2 * (x1i - xri) - y1i))
            == (2 * sc) * (x4i - xli) - (2 * s2) * (x1i - xri)
                + (2 * (y1i - y2i) - 2 * (y4i + y2i) + 2 * (2 * y2i))
    );

    let dr_nat = lemma_p384_diff_nonzero_mod_p(x5, x1);
    lemma_ring_assoc_abab_nonzero(u1, u4_s, l1, l2);
    lemma_mod_small_int(0, pi);
    lemma_p384_two_slopes_eq_coords(
        xl, yl, xr, yr, x2i, sc, s2, 2 * y4, dr_nat, den_s1, num_s1, dx_r, dy_r,
        2 * u4_s, u1 + u5_s, u4_s + z, u1 + z, 2 * w_s + 2 * l1 * (u4_s + u1), 2,
    );
}

/// Full Weierstrass associativity law: `(P1 + P2) + P3 == P1 + (P2 + P3)` for all well-formed
/// points `P1, P2, P3` on NIST P-384.
pub proof fn lemma_p384_add_assoc(p1: P384Affine, p2: P384Affine, p3: P384Affine)
    requires
        spec_p384_affine_wf(p1),
        spec_p384_affine_wf(p2),
        spec_p384_affine_wf(p3),
    ensures
        spec_p384_add_affine(spec_p384_add_affine(p1, p2), p3)
            == spec_p384_add_affine(p1, spec_p384_add_affine(p2, p3)),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    let p4 = spec_p384_add_affine(p1, p2);
    let p5 = spec_p384_add_affine(p2, p3);
    lemma_p384_add_affine_wf(p1, p2);
    lemma_p384_add_affine_wf(p2, p3);
    if p1 == P384Affine::Infinity || p2 == P384Affine::Infinity || p3 == P384Affine::Infinity {
        lemma_p384_add_identity(p1);
        lemma_p384_add_identity(p2);
        lemma_p384_add_identity(p3);
        lemma_p384_add_identity(p4);
        lemma_p384_add_identity(p5);
        return;
    }

    if p4 == P384Affine::Infinity {
        lemma_p384_add_identity(p3);
        lemma_p384_add_eq_infinity_iff(p1, p2);
        lemma_p384_neg_affine_wf(p1);
        lemma_p384_add_comm(p1, p5);
        lemma_p384_add_comm(p2, p3);
        lemma_p384_add_cancel(p3, p2);
        return;
    }
    if p5 == P384Affine::Infinity {
        lemma_p384_add_identity(p1);
        lemma_p384_add_eq_infinity_iff(p2, p3);
        lemma_p384_add_cancel(p1, p2);
        return;
    }
    if spec_p384_add_affine(p4, p3) == P384Affine::Infinity {
        lemma_p384_add_eq_infinity_iff(p4, p3);
        lemma_p384_add_cancel(p1, p2);
        lemma_p384_neg_affine_wf(p2);
        lemma_p384_neg_add(p4, spec_p384_neg_affine(p2));
        lemma_p384_add_comm(p3, p2);
        lemma_p384_add_inverse(p1);
        return;
    }
    if spec_p384_add_affine(p1, p5) == P384Affine::Infinity {
        lemma_p384_add_eq_infinity_iff(p1, p5);
        lemma_p384_neg_affine_wf(p1);
        lemma_p384_add_comm(p2, p3);
        lemma_p384_add_cancel(p3, p2);
        lemma_p384_neg_affine_wf(p2);
        lemma_p384_neg_affine_wf(p3);
        lemma_p384_neg_add(p5, spec_p384_neg_affine(p2));
        lemma_p384_neg_affine_wf(p4);
        lemma_p384_add_inverse(p4);
        return;
    }

    lemma_p384_add_eq_infinity_iff(p1, p2);
    lemma_p384_add_eq_infinity_iff(p2, p3);
    lemma_p384_add_eq_infinity_iff(p4, p3);
    lemma_p384_add_eq_infinity_iff(p1, p5);
    let (x1, y1) = match p1 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x2, y2) = match p2 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x3, y3) = match p3 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x4, y4) = match p4 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };
    let (x5, y5) = match p5 { P384Affine::Finite { x, y } => (x, y), P384Affine::Infinity => { return; } };

    if x4 == x3 {
        lemma_p384_same_x_eq_or_neg(x4, y4, y3);
        assert(p3 == p4);
        lemma_p384_add_assoc_abab(p1, p2);
        return;
    }
    if x1 == x5 {
        lemma_p384_same_x_eq_or_neg(x1, y1, y5);
        assert(p1 == p5);
        lemma_p384_add_comm(p2, p3);
        lemma_p384_add_comm(spec_p384_add_affine(p5, p2), p3);
        lemma_p384_add_comm(p2, p5);
        lemma_p384_add_assoc_abab(p3, p2);
        return;
    }
    lemma_p384_assoc_generic(x1, y1, x2, y2, x3, y3);
}


} // verus!
