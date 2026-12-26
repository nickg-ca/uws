//! Generic big-integer limb/byte framing, machine-checked number theory
//! (extended GCD, Euclid's lemma, Fermat's Little Theorem, Lucas primality),
//! and small widening/splitting exec helpers.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Big-integer limb / byte prefix specs & framing lemmas
// ---------------------------------------------------------------------------

pub open spec fn spec_pow32(i: nat) -> nat
    decreases i,
{
    if i == 0 {
        1
    } else {
        0x1_0000_0000 * spec_pow32((i - 1) as nat)
    }
}

pub open spec fn spec_u256_prefix(a: Seq<u32>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        spec_u256_prefix(a, (n - 1) as nat)
            + (a[(n - 1) as int] as nat) * spec_pow32((n - 1) as nat)
    }
}

pub open spec fn spec_be_bytes_prefix(b: Seq<u8>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        spec_be_bytes_prefix(b, (n - 1) as nat) * 256 + (b[(n - 1) as int] as nat)
    }
}

pub open spec fn spec_pow_mod(base: nat, exp: nat, m: nat) -> nat
    decreases exp,
{
    if m == 0 {
        0
    } else if exp == 0 {
        1nat % m
    } else {
        let half = spec_pow_mod(base, exp / 2, m);
        let sq = (half * half) % m;
        if exp % 2 == 1 {
            (sq * (base % m)) % m
        } else {
            sq
        }
    }
}

pub(crate) proof fn lemma_pow32_pos(i: nat)
    ensures
        spec_pow32(i) >= 1,
    decreases i,
{
    if i > 0 {
        lemma_pow32_pos((i - 1) as nat);
    }
}

pub(crate) proof fn lemma_u256_prefix_frame(a: Seq<u32>, b: Seq<u32>, n: nat)
    requires
        n <= a.len(),
        n <= b.len(),
        forall|k: int| 0 <= k < n ==> a[k] == b[k],
    ensures
        spec_u256_prefix(a, n) == spec_u256_prefix(b, n),
    decreases n,
{
    if n > 0 {
        lemma_u256_prefix_frame(a, b, (n - 1) as nat);
    }
}

pub(crate) proof fn lemma_u256_prefix_step(a: Seq<u32>, idx: nat)
    requires
        idx < a.len(),
    ensures
        spec_u256_prefix(a, idx + 1)
            == spec_u256_prefix(a, idx) + (a[idx as int] as nat) * spec_pow32(idx),
{
    let np1: nat = idx + 1;
    assert(np1 > 0 && ((np1 - 1) as nat) == idx);
}

pub(crate) proof fn lemma_u256_prefix_bound(a: Seq<u32>, n: nat)
    requires
        n <= a.len(),
    ensures
        spec_u256_prefix(a, n) < spec_pow32(n),
    decreases n,
{
    if n > 0 {
        lemma_u256_prefix_bound(a, (n - 1) as nat);
        lemma_pow32_pos((n - 1) as nat);
        let prev = spec_u256_prefix(a, (n - 1) as nat);
        let p = spec_pow32((n - 1) as nat);
        let limb = a[(n - 1) as int] as nat;
        assert(limb <= 0xffff_ffff);
        assert(prev + limb * p < 0x1_0000_0000 * p) by (nonlinear_arith)
            requires
                prev < p,
                limb <= 0xffff_ffff,
                p >= 1,
        ;
    }
}

pub(crate) proof fn lemma_u256_prefix_injective(a: Seq<u32>, b: Seq<u32>, n: nat)
    requires
        n <= a.len(),
        n <= b.len(),
    ensures
        (spec_u256_prefix(a, n) == spec_u256_prefix(b, n))
            <==> (forall|k: int| 0 <= k < n ==> a[k] == b[k]),
    decreases n,
{
    if n > 0 {
        lemma_u256_prefix_injective(a, b, (n - 1) as nat);
        if spec_u256_prefix(a, n) == spec_u256_prefix(b, n) {
            lemma_u256_prefix_bound(a, (n - 1) as nat);
            lemma_u256_prefix_bound(b, (n - 1) as nat);
            let ra = spec_u256_prefix(a, (n - 1) as nat);
            let rb = spec_u256_prefix(b, (n - 1) as nat);
            let qa = a[(n - 1) as int] as nat;
            let qb = b[(n - 1) as int] as nat;
            let p = spec_pow32((n - 1) as nat);
            assert(qa == qb && ra == rb) by (nonlinear_arith)
                requires
                    ra < p,
                    rb < p,
                    ra + qa * p == rb + qb * p,
            ;
            assert(a[(n - 1) as int] == b[(n - 1) as int]);
        } else {
            if forall|k: int| 0 <= k < n ==> a[k] == b[k] {
                lemma_u256_prefix_frame(a, b, n);
            }
        }
    }
}

pub(crate) proof fn lemma_u256_prefix_zero_iff(a: Seq<u32>, n: nat)
    requires
        n <= a.len(),
    ensures
        (spec_u256_prefix(a, n) == 0) <==> (forall|k: int| 0 <= k < n ==> a[k] == 0u32),
    decreases n,
{
    if n > 0 {
        lemma_u256_prefix_zero_iff(a, (n - 1) as nat);
        lemma_pow32_pos((n - 1) as nat);
        let prev = spec_u256_prefix(a, (n - 1) as nat);
        let limb = a[(n - 1) as int] as nat;
        let p = spec_pow32((n - 1) as nat);
        if prev + limb * p == 0 {
            assert(prev == 0 && limb == 0) by (nonlinear_arith)
                requires
                    prev + limb * p == 0,
                    p >= 1,
            ;
            assert(a[(n - 1) as int] == 0u32);
        }
        if forall|k: int| 0 <= k < n ==> a[k] == 0u32 {
            assert(forall|k: int| 0 <= k < n - 1 ==> a[k] == 0u32);
            assert(limb == 0);
        }
    }
}

pub(crate) proof fn lemma_be_bytes_frame(a: Seq<u8>, b: Seq<u8>, n: nat)
    requires
        n <= a.len(),
        n <= b.len(),
        forall|k: int| 0 <= k < n ==> a[k] == b[k],
    ensures
        spec_be_bytes_prefix(a, n) == spec_be_bytes_prefix(b, n),
    decreases n,
{
    if n > 0 {
        lemma_be_bytes_frame(a, b, (n - 1) as nat);
    }
}

pub(crate) proof fn lemma_be_bytes_word_step(b: Seq<u8>, off: nat)
    requires
        off + 4 <= b.len(),
    ensures
        spec_be_bytes_prefix(b, off + 4)
            == spec_be_bytes_prefix(b, off) * 0x1_0000_0000
                + (b[off as int] as nat) * 0x100_0000
                + (b[(off + 1) as int] as nat) * 0x1_0000
                + (b[(off + 2) as int] as nat) * 0x100
                + (b[(off + 3) as int] as nat),
{
    let p0 = spec_be_bytes_prefix(b, off);
    let p1 = spec_be_bytes_prefix(b, off + 1);
    let p2 = spec_be_bytes_prefix(b, off + 2);
    let p3 = spec_be_bytes_prefix(b, off + 3);
    let p4 = spec_be_bytes_prefix(b, off + 4);
    assert(p1 == p0 * 256 + (b[off as int] as nat));
    assert(p2 == p1 * 256 + (b[(off + 1) as int] as nat));
    assert(p3 == p2 * 256 + (b[(off + 2) as int] as nat));
    assert(p4 == p3 * 256 + (b[(off + 3) as int] as nat));
}


pub(crate) proof fn lemma_mod_congruent_eq(u: int, v: int, k: int, m: int)
    requires
        m > 0,
        v - u == k * m,
    ensures
        u % m == v % m,
{
    let qu = u / m;
    let ru = u % m;
    let qv = v / m;
    let rv = v % m;
    assert(u == qu * m + ru && 0 <= ru < m) by (nonlinear_arith)
        requires
            m > 0,
            qu == u / m,
            ru == u % m,
    ;
    assert(v == qv * m + rv && 0 <= rv < m) by (nonlinear_arith)
        requires
            m > 0,
            qv == v / m,
            rv == v % m,
    ;
    let dq = qu + k - qv;
    assert(rv - ru == dq * m) by (nonlinear_arith)
        requires
            u == qu * m + ru,
            v == qv * m + rv,
            v - u == k * m,
            dq == qu + k - qv,
    ;
    assert(dq == 0) by (nonlinear_arith)
        requires
            m > 0,
            -m < rv - ru < m,
            rv - ru == dq * m,
    ;
}

pub(crate) proof fn lemma_mod_small_int(x: int, m: int)
    requires
        0 <= x < m,
    ensures
        x % m == x,
        (x as nat) % (m as nat) == (x as nat),
{
    let q = x / m;
    let r = x % m;
    assert(x == q * m + r && 0 <= r < m && q == 0) by (nonlinear_arith)
        requires
            0 <= x < m,
            q == x / m,
            r == x % m,
    ;
    assert(((x as nat) % (m as nat)) as int == x % m);
}


#[inline]
pub fn mul_u32_to_u64(x: u32, y: u32) -> (out: u64)
    ensures
        (out as nat) == (x as nat) * (y as nat),
        out <= 0xffff_fffe_0000_0001u64,
{
    let xu: u64 = x as u64;
    let yu: u64 = y as u64;
    assert((xu as nat) * (yu as nat) <= 0xffff_fffe_0000_0001nat) by (nonlinear_arith)
        requires
            xu <= 0xffff_ffffu64,
            yu <= 0xffff_ffffu64,
    ;
    xu * yu
}

#[inline]
pub fn split_u64_lo_hi(x: u64) -> (res: (u32, u64))
    ensures
        res.1 <= 0xffff_ffffu64,
        (res.0 as nat) + (res.1 as nat) * 0x1_0000_0000 == (x as nat),
{
    let lo64: u64 = x & 0xffff_ffffu64;
    let hi: u64 = x >> 32;
    assert(
        lo64 <= 0xffff_ffffu64
        && hi <= 0xffff_ffffu64
        && lo64 == x % 0x1_0000_0000u64
        && hi == x / 0x1_0000_0000u64
    ) by (bit_vector)
        requires
            lo64 == (x & 0xffff_ffffu64),
            hi == (x >> 32u64),
    ;
    let lo: u32 = lo64 as u32;
    (lo, hi)
}


// ---------------------------------------------------------------------------
// Machine-Checked Number Theory: Euclid's Lemma, Fermat's Little Theorem,
// and Lucas Primality Certificates for `spec_p256_p()` and `spec_p256_n()`
// ---------------------------------------------------------------------------

pub(crate) proof fn lemma_mod_div_decomp_int(a: int, m: int)
    requires
        m > 0,
    ensures
        0 <= a % m < m,
        a == (a / m) * m + (a % m),
{
    let q = a / m;
    let r = a % m;
    assert(0 <= r < m && a == q * m + r) by (nonlinear_arith)
        requires
            m > 0,
            q == a / m,
            r == a % m,
    ;
}

pub(crate) proof fn lemma_mod_idem_nat(a: nat, m: nat)
    requires
        m > 0,
    ensures
        a % m < m,
        (a % m) % m == a % m,
{
    lemma_mod_div_decomp_int(a as int, m as int);
    lemma_mod_small_int((a % m) as int, m as int);
}

pub(crate) proof fn lemma_mod_add_int(a1: int, a2: int, b1: int, b2: int, m: int)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 + b1) % m == (a2 + b2) % m,
{
    lemma_mod_div_decomp_int(a1, m);
    lemma_mod_div_decomp_int(a2, m);
    lemma_mod_div_decomp_int(b1, m);
    lemma_mod_div_decomp_int(b2, m);
    let qa1 = a1 / m;
    let qa2 = a2 / m;
    let qb1 = b1 / m;
    let qb2 = b2 / m;
    let k = (qa2 - qa1) + (qb2 - qb1);
    assert((a2 + b2) - (a1 + b1) == k * m) by (nonlinear_arith)
        requires
            a1 == qa1 * m + (a1 % m),
            a2 == qa2 * m + (a2 % m),
            b1 == qb1 * m + (b1 % m),
            b2 == qb2 * m + (b2 % m),
            a1 % m == a2 % m,
            b1 % m == b2 % m,
            k == (qa2 - qa1) + (qb2 - qb1),
    ;
    lemma_mod_congruent_eq(a1 + b1, a2 + b2, k, m);
}

pub(crate) proof fn lemma_mod_sub_int(a1: int, a2: int, b1: int, b2: int, m: int)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 - b1) % m == (a2 - b2) % m,
{
    lemma_mod_div_decomp_int(a1, m);
    lemma_mod_div_decomp_int(a2, m);
    lemma_mod_div_decomp_int(b1, m);
    lemma_mod_div_decomp_int(b2, m);
    let qa1 = a1 / m;
    let qa2 = a2 / m;
    let qb1 = b1 / m;
    let qb2 = b2 / m;
    let k = (qa2 - qa1) - (qb2 - qb1);
    assert((a2 - b2) - (a1 - b1) == k * m) by (nonlinear_arith)
        requires
            a1 == qa1 * m + (a1 % m),
            a2 == qa2 * m + (a2 % m),
            b1 == qb1 * m + (b1 % m),
            b2 == qb2 * m + (b2 % m),
            a1 % m == a2 % m,
            b1 % m == b2 % m,
            k == (qa2 - qa1) - (qb2 - qb1),
    ;
    lemma_mod_congruent_eq(a1 - b1, a2 - b2, k, m);
}

pub(crate) proof fn lemma_mod_mul_int(a1: int, a2: int, b1: int, b2: int, m: int)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 * b1) % m == (a2 * b2) % m,
{
    lemma_mod_div_decomp_int(a1, m);
    lemma_mod_div_decomp_int(a2, m);
    lemma_mod_div_decomp_int(b1, m);
    lemma_mod_div_decomp_int(b2, m);
    let qa1 = a1 / m;
    let qa2 = a2 / m;
    let qb1 = b1 / m;
    let qb2 = b2 / m;
    let ra = a1 % m;
    let rb = b1 % m;
    let da = qa2 - qa1;
    let db = qb2 - qb1;
    assert(a2 == a1 + da * m) by (nonlinear_arith)
        requires
            a1 == qa1 * m + ra,
            a2 == qa2 * m + ra,
            da == qa2 - qa1,
    ;
    assert(b2 == b1 + db * m) by (nonlinear_arith)
        requires
            b1 == qb1 * m + rb,
            b2 == qb2 * m + rb,
            db == qb2 - qb1,
    ;
    let dab = da * db;
    let t1 = a1 * db;
    let t2 = da * b1;
    let t3 = dab * m;
    let dam = da * m;
    let dbm = db * m;
    assert((a1 + dam) * (b1 + dbm) == a1 * b1 + a1 * dbm + dam * b1 + dam * dbm)
        by (nonlinear_arith);
    assert(a1 * dbm == t1 * m) by (nonlinear_arith)
        requires
            dbm == db * m,
            t1 == a1 * db,
    ;
    assert(dam * b1 == t2 * m) by (nonlinear_arith)
        requires
            dam == da * m,
            t2 == da * b1,
    ;
    assert(dam * dbm == t3 * m) by (nonlinear_arith)
        requires
            dam == da * m,
            dbm == db * m,
            dab == da * db,
            t3 == dab * m,
    ;
    let k = t1 + t2 + t3;
    assert(t1 * m + t2 * m + t3 * m == k * m) by (nonlinear_arith)
        requires
            k == t1 + t2 + t3,
    ;
    assert(a2 * b2 == (a1 + dam) * (b1 + dbm));
    assert(a2 * b2 - a1 * b1 == k * m);
    lemma_mod_congruent_eq(a1 * b1, a2 * b2, k, m);
}

pub(crate) proof fn lemma_mod_mul_nat(a1: nat, a2: nat, b1: nat, b2: nat, m: nat)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 * b1) % m == (a2 * b2) % m,
{
    lemma_mod_mul_int(a1 as int, a2 as int, b1 as int, b2 as int, m as int);
}

/// Elementary mathematical primality predicate over `nat`.
pub open spec fn spec_is_prime(q: nat) -> bool {
    q >= 2 && forall|d: nat| 2 <= d < q ==> #[trigger] (q % d) != 0
}

/// Every integer `m >= 2` has a prime divisor `2 <= d <= m`.
pub proof fn lemma_exists_prime_divisor(m: nat) -> (d: nat)
    requires
        m >= 2,
    ensures
        2 <= d <= m,
        m % d == 0,
        spec_is_prime(d),
    decreases m,
{
    if spec_is_prime(m) {
        assert(m % m == 0) by (nonlinear_arith)
            requires
                m >= 2,
        ;
        m
    } else {
        let k = choose|k: nat| 2 <= k < m && #[trigger] (m % k) == 0;
        let d = lemma_exists_prime_divisor(k);
        let q1 = m / k;
        let q2 = k / d;
        assert(m == q1 * k) by (nonlinear_arith)
            requires
                k >= 2,
                q1 == m / k,
                m % k == 0,
        ;
        assert(k == q2 * d) by (nonlinear_arith)
            requires
                d >= 2,
                q2 == k / d,
                k % d == 0,
        ;
        let q12 = q1 * q2;
        assert(m == q12 * d) by (nonlinear_arith)
            requires
                m == q1 * k,
                k == q2 * d,
                q12 == q1 * q2,
        ;
        lemma_mod_congruent_eq(0, m as int, q12 as int, d as int);
        lemma_mod_small_int(0, d as int);
        d
    }
}

/// Extended Euclidean algorithm returning `(g, x, y)` such that `a * x + b * y == g`.
pub open spec fn spec_egcd(a: nat, b: nat) -> (nat, int, int)
    decreases b,
{
    if b == 0 {
        (a, 1int, 0int)
    } else {
        let (g, x1, y1) = spec_egcd(b, a % b);
        (g, y1, x1 - ((a / b) as int) * y1)
    }
}

/// Pure `nat` Euclidean GCD matching `spec_egcd(a, b).0`.
pub open spec fn spec_gcd(a: nat, b: nat) -> nat
    decreases b,
{
    if b == 0 {
        a
    } else {
        spec_gcd(b, a % b)
    }
}

pub proof fn lemma_egcd_props(a: nat, b: nat)
    ensures
        ({
            let (g, x, y) = spec_egcd(a, b);
            g == spec_gcd(a, b)
                && (a as int) * x + (b as int) * y == (g as int)
                && ((a > 0 || b > 0) ==> (g >= 1 && a % g == 0 && b % g == 0))
        }),
    decreases b,
{
    if b == 0 {
        if a > 0 {
            assert(a % a == 0 && 0nat % a == 0) by (nonlinear_arith)
                requires
                    a > 0,
            ;
        }
    } else {
        lemma_mod_div_decomp_int(a as int, b as int);
        let r = a % b;
        let q = a / b;
        lemma_egcd_props(b, r);
        let (g, x1, y1) = spec_egcd(b, r);
        let x = y1;
        let y = x1 - (q as int) * y1;
        assert((a as int) == (q as int) * (b as int) + (r as int));
        assert((a as int) * x + (b as int) * y == (b as int) * x1 + (r as int) * y1)
            by (nonlinear_arith)
            requires
                (a as int) == (q as int) * (b as int) + (r as int),
                x == y1,
                y == x1 - (q as int) * y1,
        ;
        let qb = b / g;
        let qr = r / g;
        assert(b == qb * g && r == qr * g) by (nonlinear_arith)
            requires
                g >= 1,
                qb == b / g,
                qr == r / g,
                b % g == 0,
                r % g == 0,
        ;
        let qa = q * qb + qr;
        assert(a == qa * g) by (nonlinear_arith)
            requires
                (a as int) == (q as int) * (b as int) + (r as int),
                b == qb * g,
                r == qr * g,
                qa == q * qb + qr,
        ;
        lemma_mod_congruent_eq(0, a as int, qa as int, g as int);
        lemma_mod_small_int(0, g as int);
    }
}

pub proof fn lemma_egcd_divisible(a: nat, b: nat, d: nat)
    requires
        d > 0,
        a % d == 0,
        b % d == 0,
    ensures
        spec_egcd(a, b).0 % d == 0,
        spec_gcd(a, b) % d == 0,
{
    lemma_egcd_props(a, b);
    let (g, x, y) = spec_egcd(a, b);
    let qa = (a / d) as int;
    let qb = (b / d) as int;
    let di = d as int;
    assert((a as int) == qa * di && (b as int) == qb * di) by (nonlinear_arith)
        requires
            d > 0,
            qa == (a / d) as int,
            qb == (b / d) as int,
            a % d == 0,
            b % d == 0,
            di == d as int,
    ;
    let k = qa * x + qb * y;
    assert((g as int) == k * di) by (nonlinear_arith)
        requires
            (a as int) * x + (b as int) * y == (g as int),
            (a as int) == qa * di,
            (b as int) == qb * di,
            k == qa * x + qb * y,
    ;
    lemma_mod_congruent_eq(0, g as int, k, di);
    lemma_mod_small_int(0, di);
}

/// Euclid's Lemma: if prime `q` divides `a * b`, then `q` divides `a` or `q` divides `b`.
pub proof fn lemma_euclid_prime(q: nat, a: nat, b: nat)
    requires
        spec_is_prime(q),
        (a * b) % q == 0,
    ensures
        a % q == 0 || b % q == 0,
{
    if a % q != 0 {
        lemma_egcd_props(q, a);
        let (g, x, y) = spec_egcd(q, a);
        let qq = q / g;
        assert(q == qq * g) by (nonlinear_arith)
            requires
                g >= 1,
                qq == q / g,
                q % g == 0,
        ;
        assert(g <= q) by (nonlinear_arith)
            requires
                q >= 2,
                g >= 1,
                q == qq * g,
        ;
        if g == q {
            assert(a % q == 0);
        } else if g >= 2 {
            assert(2 <= g < q);
            assert(q % g != 0);
        } else {
            assert(g == 1);
            let qab = ((a * b) / q) as int;
            let qi = q as int;
            let ai = a as int;
            let bi = b as int;
            assert(ai * bi == qab * qi) by (nonlinear_arith)
                requires
                    q >= 2,
                    qab == ((a * b) / q) as int,
                    (a * b) % q == 0,
                    qi == q as int,
                    ai == a as int,
                    bi == b as int,
            ;
            let kw = x * bi + qab * y;
            assert(bi == kw * qi) by (nonlinear_arith)
                requires
                    qi * x + ai * y == 1,
                    ai * bi == qab * qi,
                    kw == x * bi + qab * y,
            ;
            lemma_mod_congruent_eq(0, bi, kw, qi);
            lemma_mod_small_int(0, qi);
        }
    }
}

/// Exact integer exponentiation `base^exp` over `nat`.
pub open spec fn spec_pow(base: nat, exp: nat) -> nat
    decreases exp,
{
    if exp == 0 {
        1
    } else {
        base * spec_pow(base, (exp - 1) as nat)
    }
}

proof fn lemma_pow_pos(base: nat, exp: nat)
    requires
        base >= 1,
    ensures
        spec_pow(base, exp) >= 1,
    decreases exp,
{
    if exp > 0 {
        lemma_pow_pos(base, (exp - 1) as nat);
        let p = spec_pow(base, (exp - 1) as nat);
        assert(base * p >= 1) by (nonlinear_arith)
            requires
                base >= 1,
                p >= 1,
        ;
    }
}

proof fn lemma_pow_one(exp: nat)
    ensures
        spec_pow(1, exp) == 1,
    decreases exp,
{
    if exp > 0 {
        lemma_pow_one((exp - 1) as nat);
    }
}

pub(crate) proof fn lemma_pow_add(base: nat, e1: nat, e2: nat)
    ensures
        spec_pow(base, e1 + e2) == spec_pow(base, e1) * spec_pow(base, e2),
    decreases e1,
{
    if e1 == 0 {
        assert(1nat * spec_pow(base, e2) == spec_pow(base, e2));
    } else {
        lemma_pow_add(base, (e1 - 1) as nat, e2);
        let p1 = spec_pow(base, (e1 - 1) as nat);
        let p2 = spec_pow(base, e2);
        assert(e1 + e2 > 0 && ((e1 + e2 - 1) as nat) == ((e1 - 1) as nat) + e2);
        assert(base * (p1 * p2) == (base * p1) * p2) by (nonlinear_arith);
    }
}

pub(crate) proof fn lemma_pow_mul(base: nat, e1: nat, e2: nat)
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
        lemma_pow_add(base, e1, e1 * e2m1);
        lemma_pow_mul(base, e1, e2m1);
    }
}

pub(crate) proof fn lemma_pow_mod_congr(b1: nat, b2: nat, exp: nat, m: nat)
    requires
        m > 0,
        b1 % m == b2 % m,
    ensures
        spec_pow(b1, exp) % m == spec_pow(b2, exp) % m,
    decreases exp,
{
    if exp > 0 {
        lemma_pow_mod_congr(b1, b2, (exp - 1) as nat, m);
        lemma_mod_mul_nat(
            b1,
            b2,
            spec_pow(b1, (exp - 1) as nat),
            spec_pow(b2, (exp - 1) as nat),
            m,
        );
    }
}

pub proof fn lemma_pow_mod_eq_pow(base: nat, exp: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_mod(base, exp, m) == spec_pow(base, exp) % m,
    decreases exp,
{
    if exp > 0 {
        let half_e = exp / 2;
        lemma_pow_mod_eq_pow(base, half_e, m);
        lemma_pow_add(base, half_e, half_e);
        let p_half = spec_pow(base, half_e);
        let half = spec_pow_mod(base, half_e, m);
        lemma_mod_idem_nat(p_half, m);
        lemma_mod_mul_nat(half, p_half, half, p_half, m);
        let sq = (half * half) % m;
        assert(sq == spec_pow(base, half_e + half_e) % m);
        if exp % 2 == 1 {
            assert(exp == 1 + (half_e + half_e));
            lemma_mod_idem_nat(spec_pow(base, half_e + half_e), m);
            lemma_mod_idem_nat(base, m);
            lemma_mod_mul_nat(sq, spec_pow(base, half_e + half_e), base % m, base, m);
            assert(spec_pow(base, half_e + half_e) * base == base * spec_pow(base, half_e + half_e))
                by (nonlinear_arith);
        } else {
            assert(exp == half_e + half_e);
        }
    }
}

/// Binomial coefficient `binom(n, k)` via Pascal's recurrence.
#[verifier::opaque]
pub open spec fn spec_binom(n: nat, k: nat) -> nat
    decreases n,
{
    if k == 0 {
        1
    } else if n == 0 {
        0
    } else {
        spec_binom((n - 1) as nat, (k - 1) as nat) + spec_binom((n - 1) as nat, k)
    }
}

proof fn lemma_binom_basic(n: nat, k: nat)
    ensures
        spec_binom(n, 0) == 1,
        spec_binom(n, n) == 1,
        k > n ==> spec_binom(n, k) == 0,
    decreases n,
{
    reveal(spec_binom);
    if n > 0 {
        lemma_binom_basic((n - 1) as nat, n);
        if k > 0 {
            lemma_binom_basic((n - 1) as nat, (k - 1) as nat);
            lemma_binom_basic((n - 1) as nat, k);
        }
    }
}

proof fn lemma_binom_absorb(n: nat, k: nat)
    requires
        1 <= k <= n,
    ensures
        k * spec_binom(n, k) == n * spec_binom((n - 1) as nat, (k - 1) as nat),
    decreases n,
{
    reveal(spec_binom);
    let nm1 = (n - 1) as nat;
    let km1 = (k - 1) as nat;
    if k == 1 {
        if n == 1 {
            lemma_binom_basic(0, 1);
            lemma_binom_basic(0, 0);
            assert(spec_binom(1, 1) == 1 && spec_binom(0, 0) == 1);
            assert(1nat * 1nat == 1nat);
        } else {
            lemma_binom_absorb(nm1, 1);
            lemma_binom_basic(nm1, 0);
            lemma_binom_basic((nm1 - 1) as nat, 0);
            let b_prev = spec_binom(nm1, 1);
            assert(spec_binom(n, 1) == 1 + b_prev);
            assert(1nat * (1 + b_prev) == n * 1nat) by (nonlinear_arith)
                requires
                    n == nm1 + 1,
                    1nat * b_prev == nm1 * 1nat,
            ;
        }
    } else if k == n {
        lemma_binom_basic(n, n);
        lemma_binom_basic(nm1, km1);
    } else {
        assert(2 <= k <= nm1);
        lemma_binom_absorb(nm1, km1);
        lemma_binom_absorb(nm1, k);
        let a = spec_binom((nm1 - 1) as nat, (km1 - 1) as nat);
        let b = spec_binom((nm1 - 1) as nat, km1);
        let c = spec_binom(nm1, km1);
        let d = spec_binom(nm1, k);
        assert(c == a + b);
        assert(spec_binom(n, k) == c + d);
        assert(k * (c + d) == n * c) by (nonlinear_arith)
            requires
                n == nm1 + 1,
                k == km1 + 1,
                km1 * c == nm1 * a,
                k * d == nm1 * b,
                c == a + b,
        ;
    }
}

proof fn lemma_prime_divides_binom(q: nat, k: nat)
    requires
        spec_is_prime(q),
        1 <= k < q,
    ensures
        spec_binom(q, k) % q == 0,
{
    lemma_binom_absorb(q, k);
    let b = spec_binom(q, k);
    let rhs_factor = spec_binom((q - 1) as nat, (k - 1) as nat);
    assert(k * b == rhs_factor * q) by (nonlinear_arith)
        requires
            k * b == q * rhs_factor,
    ;
    lemma_mod_congruent_eq(0, (k * b) as int, rhs_factor as int, q as int);
    lemma_mod_small_int(0, q as int);
    lemma_euclid_prime(q, k, b);
    lemma_mod_small_int(k as int, q as int);
}

#[verifier::opaque]
spec fn spec_binom_sum(n: nat, a: nat, m: nat) -> nat
    decreases m,
{
    if m == 0 {
        spec_binom(n, 0) * spec_pow(a, 0)
    } else {
        spec_binom_sum(n, a, (m - 1) as nat) + spec_binom(n, m) * spec_pow(a, m)
    }
}

proof fn lemma_binom_sum_pascal_step(n_prev: nat, a: nat, m: nat)
    requires
        1 <= m <= n_prev,
    ensures
        spec_binom_sum(n_prev + 1, a, m)
            == spec_binom_sum(n_prev, a, m) + a * spec_binom_sum(n_prev, a, (m - 1) as nat),
    decreases m,
{
    reveal(spec_binom);
    reveal(spec_binom_sum);
    let np1 = n_prev + 1;
    if m == 1 {
        lemma_binom_basic(np1, 0);
        lemma_binom_basic(n_prev, 0);
        let b1 = spec_binom(n_prev, 1);
        assert(spec_binom(np1, 1) == 1 + b1);
        assert(spec_pow(a, 0) == 1);
        assert(spec_pow(a, 1) == a * 1);
        assert(spec_binom_sum(np1, a, 0) == spec_binom(np1, 0) * spec_pow(a, 0)) by {
            reveal(spec_binom_sum);
        };
        assert(spec_binom_sum(n_prev, a, 0) == spec_binom(n_prev, 0) * spec_pow(a, 0)) by {
            reveal(spec_binom_sum);
        };
        assert(spec_binom(np1, 0) == 1);
        assert(spec_binom(n_prev, 0) == 1);
        assert(spec_binom_sum(np1, a, 0) == 1);
        assert(spec_binom_sum(n_prev, a, 0) == 1);
        assert(1 + (1 + b1) * (a * 1) == (1 + b1 * (a * 1)) + a * 1) by (nonlinear_arith);
    } else {
        let mm1 = (m - 1) as nat;
        lemma_binom_sum_pascal_step(n_prev, a, mm1);
        let b_mm1 = spec_binom(n_prev, mm1);
        let b_m = spec_binom(n_prev, m);
        let pm1 = spec_pow(a, mm1);
        let pm = spec_pow(a, m);
        assert(pm == a * pm1);
        assert(spec_binom(np1, m) == b_mm1 + b_m);
        let s_m_prev = spec_binom_sum(n_prev, a, mm1);
        let s_mm2_prev = spec_binom_sum(n_prev, a, (mm1 - 1) as nat);
        assert(
            (s_m_prev + a * s_mm2_prev) + (b_mm1 + b_m) * pm
                == (s_m_prev + b_m * pm) + a * (s_mm2_prev + b_mm1 * pm1)
        ) by (nonlinear_arith)
            requires
                pm == a * pm1,
        ;
    }
}

proof fn lemma_binomial_succ(n: nat, a: nat)
    ensures
        spec_pow(a + 1, n) == spec_binom_sum(n, a, n),
    decreases n,
{
    reveal(spec_binom_sum);
    if n == 0 {
        lemma_binom_basic(0, 0);
    } else if n == 1 {
        lemma_binom_basic(1, 0);
        lemma_binom_basic(1, 1);
        assert(spec_pow(a + 1, 0) == 1 && spec_pow(a, 0) == 1);
        assert(spec_pow(a + 1, 1) == (a + 1) * 1);
        assert(spec_pow(a, 1) == a * 1);
        assert(spec_binom_sum(1, a, 0) == 1);
    } else {
        let nm1 = (n - 1) as nat;
        lemma_binomial_succ(nm1, a);
        lemma_binom_sum_pascal_step(nm1, a, nm1);
        lemma_binom_basic(n, n);
        lemma_binom_basic(nm1, nm1);
        let s_prev = spec_binom_sum(nm1, a, nm1);
        let s_prev_m1 = spec_binom_sum(nm1, a, (nm1 - 1) as nat);
        let p_nm1 = spec_pow(a, nm1);
        let p_n = spec_pow(a, n);
        assert(p_n == a * p_nm1);
        assert(s_prev == s_prev_m1 + 1 * p_nm1);
        assert((s_prev + a * s_prev_m1) + 1 * p_n == (a + 1) * s_prev) by (nonlinear_arith)
            requires
                p_n == a * p_nm1,
                s_prev == s_prev_m1 + 1 * p_nm1,
        ;
    }
}

proof fn lemma_binom_sum_prime_mid(q: nat, a: nat, m: nat)
    requires
        spec_is_prime(q),
        m < q,
    ensures
        spec_binom_sum(q, a, m) % q == 1,
    decreases m,
{
    reveal(spec_binom_sum);
    if m == 0 {
        lemma_binom_basic(q, 0);
        lemma_mod_small_int(1, q as int);
    } else {
        lemma_binom_sum_prime_mid(q, a, (m - 1) as nat);
        lemma_prime_divides_binom(q, m);
        let b = spec_binom(q, m);
        let pm = spec_pow(a, m);
        lemma_mod_mul_nat(b, 0, pm, pm, q);
        assert((0nat * pm) == 0);
        lemma_mod_small_int(0, q as int);
        lemma_mod_small_int(1, q as int);
        lemma_mod_add_int(
            spec_binom_sum(q, a, (m - 1) as nat) as int,
            1,
            (b * pm) as int,
            0,
            q as int,
        );
    }
}

proof fn lemma_fermat_pow_q(q: nat, a: nat)
    requires
        spec_is_prime(q),
    ensures
        spec_pow(a, q) % q == a % q,
    decreases a,
{
    reveal(spec_binom_sum);
    if a == 0 {
        let qm1 = (q - 1) as nat;
        assert(spec_pow(0, q) == 0 * spec_pow(0, qm1));
        assert(0nat * spec_pow(0, qm1) == 0);
    } else {
        let am1 = (a - 1) as nat;
        lemma_fermat_pow_q(q, am1);
        lemma_binomial_succ(q, am1);
        lemma_binom_sum_prime_mid(q, am1, (q - 1) as nat);
        lemma_binom_basic(q, q);
        assert(a == am1 + 1);
        assert(spec_binom_sum(q, am1, q) == spec_binom_sum(q, am1, (q - 1) as nat) + 1 * spec_pow(am1, q));
        assert(1nat * spec_pow(am1, q) == spec_pow(am1, q));
        lemma_mod_small_int(1, q as int);
        lemma_mod_add_int(
            spec_binom_sum(q, am1, (q - 1) as nat) as int,
            1,
            spec_pow(am1, q) as int,
            am1 as int,
            q as int,
        );
        assert(1 + (am1 as int) == (a as int));
    }
}

/// Fermat's Little Theorem: for any prime `q` and `a % q != 0`,
/// `a^(q - 1) mod q == 1` and `(a * a^(q - 2)) mod q == 1`.
pub proof fn lemma_fermat_little(q: nat, a: nat)
    requires
        spec_is_prime(q),
        a % q != 0,
    ensures
        spec_pow_mod(a, (q - 1) as nat, q) == 1,
        (a * spec_pow_mod(a, (q - 2) as nat, q)) % q == 1,
{
    if a == 0 {
        lemma_mod_small_int(0, q as int);
    }
    assert(a >= 1);
    let qm1 = (q - 1) as nat;
    lemma_pow_pos(a, qm1);
    let p_qm1 = spec_pow(a, qm1);
    let pm1_sub: nat = (p_qm1 - 1) as nat;
    lemma_fermat_pow_q(q, a);
    assert(spec_pow(a, q) == a * p_qm1);
    assert((a as int) * (pm1_sub as int) == (spec_pow(a, q) as int) - (a as int)) by (nonlinear_arith)
        requires
            p_qm1 >= 1,
            pm1_sub == (p_qm1 - 1) as nat,
            spec_pow(a, q) == a * p_qm1,
    ;
    lemma_mod_sub_int(spec_pow(a, q) as int, a as int, a as int, a as int, q as int);
    lemma_mod_small_int(0, q as int);
    assert(((a * pm1_sub) % q) == 0);
    lemma_euclid_prime(q, a, pm1_sub);
    assert(pm1_sub % q == 0);
    lemma_mod_small_int(1, q as int);
    lemma_mod_add_int(pm1_sub as int, 0, 1, 1, q as int);
    assert(p_qm1 % q == 1);
    lemma_pow_mod_eq_pow(a, qm1, q);

    if q == 2 {
        assert(((q - 2) as nat) == 0);
        lemma_pow_mod_eq_pow(a, 0, 2);
        lemma_mod_div_decomp_int(a as int, 2);
        assert(a % 2 == 1);
        assert(a * 1 == a);
    } else {
        let qm2 = (q - 2) as nat;
        assert(qm1 == 1 + qm2);
        lemma_pow_mod_eq_pow(a, qm2, q);
        let p_qm2 = spec_pow(a, qm2);
        lemma_mod_idem_nat(p_qm2, q);
        lemma_mod_mul_nat(a, a, p_qm2 % q, p_qm2, q);
        assert(p_qm1 == a * p_qm2);
    }
}

/// Trial-division check `forall d in 2..=bound: q % d != 0` for certifying small leaf primes.
pub open spec fn spec_no_div_upto(q: nat, d: nat) -> bool
    decreases d,
{
    if d < 2 {
        true
    } else if d == 2 {
        q % 2 != 0
    } else if d == 3 {
        q % 3 != 0 && q % 2 != 0
    } else if d == 4 {
        q % 4 != 0 && q % 3 != 0 && q % 2 != 0
    } else {
        (q % d != 0)
            && (q % ((d - 1) as nat) != 0)
            && (q % ((d - 2) as nat) != 0)
            && (q % ((d - 3) as nat) != 0)
            && spec_no_div_upto(q, (d - 4) as nat)
    }
}

proof fn lemma_no_div_upto_sound(q: nat, bound: nat, d: nat)
    requires
        2 <= d <= bound,
        spec_no_div_upto(q, bound),
    ensures
        q % d != 0,
    decreases bound,
{
    if bound >= 5 && d <= bound - 4 {
        lemma_no_div_upto_sound(q, (bound - 4) as nat, d);
    }
}

pub(crate) proof fn lemma_small_prime(q: nat)
    requires
        2 <= q < 1024,
        spec_no_div_upto(q, if q <= 32 { (q - 1) as nat } else { 31 }),
    ensures
        spec_is_prime(q),
{
    assert forall|d: nat| 2 <= d < q implies #[trigger] (q % d) != 0 by {
        if q <= 32 {
            lemma_no_div_upto_sound(q, (q - 1) as nat, d);
        } else if d <= 31 {
            lemma_no_div_upto_sound(q, 31, d);
        } else if q % d == 0 {
            let e = q / d;
            assert(q == e * d) by (nonlinear_arith)
                requires
                    d >= 32,
                    e == q / d,
                    q % d == 0,
            ;
            assert(2 <= e <= 31) by (nonlinear_arith)
                requires
                    q < 1024,
                    32 <= d < q,
                    q == e * d,
            ;
            assert(q == d * e) by (nonlinear_arith)
                requires
                    q == e * d,
            ;
            lemma_mod_congruent_eq(0, q as int, d as int, e as int);
            lemma_mod_small_int(0, e as int);
            lemma_no_div_upto_sound(q, 31, e);
        }
    }
}

/// Strip up to `steps` powers of factor `f >= 2` from `m`.
pub open spec fn spec_strip_factor(m: nat, f: nat, steps: nat) -> nat
    decreases steps,
{
    if steps > 0 && f >= 2 && m > 0 && m % f == 0 {
        spec_strip_factor(m / f, f, (steps - 1) as nat)
    } else {
        m
    }
}

proof fn lemma_strip_factor_preserves_other_prime(m: nat, f: nat, steps: nat, p_div: nat)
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
            assert(p_div < f || p_div == f || p_div > f);
            if p_div > f {
                lemma_mod_small_int(f as int, p_div as int);
            }
            assert(false);
        }
        lemma_strip_factor_preserves_other_prime(mf, f, (steps - 1) as nat, p_div);
    }
}

pub open spec fn spec_pow_step1(acc: nat, b: nat, e: nat, m: nat) -> nat {
    let sq = (acc * acc) % m;
    if e % 2 == 1 { (sq * b) % m } else { sq }
}

pub open spec fn spec_pow_step2(acc: nat, b: nat, e: nat, m: nat) -> nat {
    spec_pow_step1(spec_pow_step1(acc, b, e / 2, m), b, e, m)
}

pub open spec fn spec_pow_step4(acc: nat, b: nat, e: nat, m: nat) -> nat {
    spec_pow_step2(spec_pow_step2(acc, b, e / 4, m), b, e, m)
}

pub open spec fn spec_pow_step8(acc: nat, b: nat, e: nat, m: nat) -> nat {
    spec_pow_step4(spec_pow_step4(acc, b, e / 16, m), b, e, m)
}

pub open spec fn spec_pow_step16(acc: nat, b: nat, e: nat, m: nat) -> nat {
    spec_pow_step8(spec_pow_step8(acc, b, e / 256, m), b, e, m)
}

pub open spec fn spec_pow_step32(acc: nat, b: nat, e: nat, m: nat) -> nat {
    spec_pow_step16(spec_pow_step16(acc, b, e / 65536, m), b, e, m)
}

/// 32-bit-per-frame modular exponentiation (`exp / 2^32` per recursive step, max depth 8 for
/// 256-bit exponents) so Verus `by (compute_only)` stays well below its interpreter stack limit.
pub open spec fn spec_pow_mod4(base: nat, exp: nat, m: nat) -> nat
    decreases exp,
{
    if m == 0 {
        0
    } else if exp == 0 {
        1nat % m
    } else {
        let s0 = spec_pow_mod4(base, exp / 0x1_0000_0000nat, m);
        spec_pow_step32(s0, base % m, exp, m)
    }
}

proof fn lemma_pow_step1_eq(base: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_step1(spec_pow_mod(base, e / 2, m), base % m, e, m) == spec_pow_mod(base, e, m),
{
    if e == 0 {
        lemma_mod_idem_nat(1, m);
        lemma_mod_mul_nat(1, 1nat % m, 1, 1nat % m, m);
        assert(1nat * 1nat == 1nat);
    }
}

proof fn lemma_pow_step2_eq(base: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_step2(spec_pow_mod(base, e / 4, m), base % m, e, m) == spec_pow_mod(base, e, m),
{
    assert((e / 2) / 2 == e / 4);
    lemma_pow_step1_eq(base, e / 2, m);
    lemma_pow_step1_eq(base, e, m);
}

proof fn lemma_pow_step4_eq(base: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_step4(spec_pow_mod(base, e / 16, m), base % m, e, m) == spec_pow_mod(base, e, m),
{
    assert((e / 4) / 4 == e / 16);
    lemma_pow_step2_eq(base, e / 4, m);
    lemma_pow_step2_eq(base, e, m);
}

proof fn lemma_pow_step8_eq(base: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_step8(spec_pow_mod(base, e / 256, m), base % m, e, m) == spec_pow_mod(base, e, m),
{
    assert((e / 16) / 16 == e / 256);
    lemma_pow_step4_eq(base, e / 16, m);
    lemma_pow_step4_eq(base, e, m);
}

proof fn lemma_pow_step16_eq(base: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_step16(spec_pow_mod(base, e / 65536, m), base % m, e, m)
            == spec_pow_mod(base, e, m),
{
    assert((e / 256) / 256 == e / 65536);
    lemma_pow_step8_eq(base, e / 256, m);
    lemma_pow_step8_eq(base, e, m);
}

proof fn lemma_pow_step32_eq(base: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_step32(spec_pow_mod(base, e / 0x1_0000_0000nat, m), base % m, e, m)
            == spec_pow_mod(base, e, m),
{
    assert((e / 65536) / 65536 == e / 0x1_0000_0000nat);
    lemma_pow_step16_eq(base, e / 65536, m);
    lemma_pow_step16_eq(base, e, m);
}

pub proof fn lemma_pow_mod4_eq(base: nat, exp: nat, m: nat)
    ensures
        spec_pow_mod4(base, exp, m) == spec_pow_mod(base, exp, m),
    decreases exp,
{
    if m != 0 && exp > 0 {
        lemma_pow_mod4_eq(base, exp / 0x1_0000_0000nat, m);
        lemma_pow_step32_eq(base, exp, m);
    }
}

pub open spec fn spec_gcd_s1(p: (nat, nat)) -> (nat, nat) {
    if p.1 == 0 { p } else { (p.1, p.0 % p.1) }
}

pub open spec fn spec_gcd_s2(p: (nat, nat)) -> (nat, nat) {
    spec_gcd_s1(spec_gcd_s1(p))
}

pub open spec fn spec_gcd_s4(p: (nat, nat)) -> (nat, nat) {
    spec_gcd_s2(spec_gcd_s2(p))
}

pub open spec fn spec_gcd_s8(p: (nat, nat)) -> (nat, nat) {
    spec_gcd_s4(spec_gcd_s4(p))
}

pub open spec fn spec_gcd_s16(p: (nat, nat)) -> (nat, nat) {
    spec_gcd_s8(spec_gcd_s8(p))
}

pub open spec fn spec_gcd_s32(p: (nat, nat)) -> (nat, nat) {
    spec_gcd_s16(spec_gcd_s16(p))
}

/// 33-step-per-frame Euclidean GCD (max recursive depth <= 11 for 256-bit inputs).
pub open spec fn spec_gcd2(a: nat, b: nat) -> nat
    decreases b,
{
    if b == 0 {
        a
    } else {
        let p = spec_gcd_s32((b, a % b));
        spec_gcd2(p.0, p.1)
    }
}

proof fn lemma_gcd_s1_props(p: (nat, nat))
    ensures
        spec_gcd(spec_gcd_s1(p).0, spec_gcd_s1(p).1) == spec_gcd(p.0, p.1),
        spec_gcd_s1(p).1 <= p.1,
{
}

proof fn lemma_gcd_s2_props(p: (nat, nat))
    ensures
        spec_gcd(spec_gcd_s2(p).0, spec_gcd_s2(p).1) == spec_gcd(p.0, p.1),
        spec_gcd_s2(p).1 <= p.1,
{
    lemma_gcd_s1_props(p);
    lemma_gcd_s1_props(spec_gcd_s1(p));
}

proof fn lemma_gcd_s4_props(p: (nat, nat))
    ensures
        spec_gcd(spec_gcd_s4(p).0, spec_gcd_s4(p).1) == spec_gcd(p.0, p.1),
        spec_gcd_s4(p).1 <= p.1,
{
    lemma_gcd_s2_props(p);
    lemma_gcd_s2_props(spec_gcd_s2(p));
}

proof fn lemma_gcd_s8_props(p: (nat, nat))
    ensures
        spec_gcd(spec_gcd_s8(p).0, spec_gcd_s8(p).1) == spec_gcd(p.0, p.1),
        spec_gcd_s8(p).1 <= p.1,
{
    lemma_gcd_s4_props(p);
    lemma_gcd_s4_props(spec_gcd_s4(p));
}

proof fn lemma_gcd_s16_props(p: (nat, nat))
    ensures
        spec_gcd(spec_gcd_s16(p).0, spec_gcd_s16(p).1) == spec_gcd(p.0, p.1),
        spec_gcd_s16(p).1 <= p.1,
{
    lemma_gcd_s8_props(p);
    lemma_gcd_s8_props(spec_gcd_s8(p));
}

proof fn lemma_gcd_s32_props(p: (nat, nat))
    ensures
        spec_gcd(spec_gcd_s32(p).0, spec_gcd_s32(p).1) == spec_gcd(p.0, p.1),
        spec_gcd_s32(p).1 <= p.1,
{
    lemma_gcd_s16_props(p);
    lemma_gcd_s16_props(spec_gcd_s16(p));
}

pub proof fn lemma_gcd2_eq(a: nat, b: nat)
    ensures
        spec_gcd2(a, b) == spec_gcd(a, b),
    decreases b,
{
    if b != 0 {
        let p1 = (b, a % b);
        lemma_gcd_s32_props(p1);
        let p = spec_gcd_s32(p1);
        lemma_gcd2_eq(p.0, p.1);
    }
}

/// Per-factor Lucas primality condition: `qi | (q - 1)`, `r = g^((q - 1) / qi) mod q >= 2`,
/// and `gcd(r - 1, q) == 1`.
pub open spec fn spec_lucas_factor_ok(q: nat, g: nat, qi: nat) -> bool {
    qi >= 2
        && ((q - 1) as nat) % qi == 0
        && ({
            let r = spec_pow_mod4(g, ((q - 1) as nat) / qi, q);
            r >= 2 && spec_gcd2((r - 1) as nat, q) == 1
        })
}

pub open spec fn spec_strip_opt(m: nat, qi: nat) -> nat {
    if qi == 0 {
        m
    } else {
        spec_strip_factor(m, qi, 30)
    }
}

pub open spec fn spec_lucas_opt_ok(q: nat, g: nat, qi: nat) -> bool {
    if qi == 0 {
        true
    } else {
        spec_lucas_factor_ok(q, g, qi)
    }
}

pub open spec fn spec_prime_opt(qi: nat) -> bool {
    qi == 0 || spec_is_prime(qi)
}

pub open spec fn spec_lucas_cert12_ok(
    q: nat,
    g: nat,
    f1: nat,
    f2: nat,
    f3: nat,
    f4: nat,
    f5: nat,
    f6: nat,
    f7: nat,
    f8: nat,
    f9: nat,
    f10: nat,
    f11: nat,
    f12: nat,
) -> bool {
    q >= 3
        && 1 <= g < q
        && spec_pow_mod4(g, (q - 1) as nat, q) == 1
        && spec_lucas_opt_ok(q, g, f1)
        && spec_lucas_opt_ok(q, g, f2)
        && spec_lucas_opt_ok(q, g, f3)
        && spec_lucas_opt_ok(q, g, f4)
        && spec_lucas_opt_ok(q, g, f5)
        && spec_lucas_opt_ok(q, g, f6)
        && spec_lucas_opt_ok(q, g, f7)
        && spec_lucas_opt_ok(q, g, f8)
        && spec_lucas_opt_ok(q, g, f9)
        && spec_lucas_opt_ok(q, g, f10)
        && spec_lucas_opt_ok(q, g, f11)
        && spec_lucas_opt_ok(q, g, f12)
        && {
            let m0 = (q - 1) as nat;
            let m1 = spec_strip_opt(m0, f1);
            let m2 = spec_strip_opt(m1, f2);
            let m3 = spec_strip_opt(m2, f3);
            let m4 = spec_strip_opt(m3, f4);
            let m5 = spec_strip_opt(m4, f5);
            let m6 = spec_strip_opt(m5, f6);
            let m7 = spec_strip_opt(m6, f7);
            let m8 = spec_strip_opt(m7, f8);
            let m9 = spec_strip_opt(m8, f9);
            let m10 = spec_strip_opt(m9, f10);
            let m11 = spec_strip_opt(m10, f11);
            let m12 = spec_strip_opt(m11, f12);
            m12 == 1
        }
}

proof fn lemma_lucas_order_gcd(q: nat, g: nat, d: nat)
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
    lemma_pow_mod_eq_pow(g, qm1, q);
    let p_qm1 = spec_pow(g, qm1);
    let kq = p_qm1 / q;
    let kd = q / d;
    assert(p_qm1 == kq * q + 1) by (nonlinear_arith)
        requires
            q >= 3,
            kq == p_qm1 / q,
            p_qm1 % q == 1,
    ;
    assert(q == kd * d) by (nonlinear_arith)
        requires
            d >= 2,
            kd == q / d,
            q % d == 0,
    ;
    let kqd = kq * kd;
    assert((p_qm1 as int) - 1 == (kqd as int) * (d as int)) by (nonlinear_arith)
        requires
            p_qm1 == kq * q + 1,
            q == kd * d,
            kqd == kq * kd,
    ;
    lemma_mod_congruent_eq(1, p_qm1 as int, kqd as int, d as int);
    lemma_mod_small_int(1, d as int);
    assert(p_qm1 % d == 1);

    if g % d == 0 {
        let qm2 = (q - 2) as nat;
        assert(qm1 == 1 + qm2);
        assert(p_qm1 == g * spec_pow(g, qm2));
        lemma_mod_mul_nat(g, 0, spec_pow(g, qm2), spec_pow(g, qm2), d);
        assert(0nat * spec_pow(g, qm2) == 0);
        lemma_mod_small_int(0, d as int);
        assert(false);
    }

    lemma_fermat_little(d, g);
    lemma_pow_mod_eq_pow(g, dm1, d);
    let p_dm1 = spec_pow(g, dm1);
    assert(p_dm1 % d == 1);

    lemma_egcd_props(qm1, dm1);
    let (c, x, y) = spec_egcd(qm1, dm1);
    let gc = spec_pow(g, c);
    if x >= 0 && y >= 0 {
        let nx = x as nat;
        let ny = y as nat;
        assert(qm1 * nx + dm1 * ny == c) by (nonlinear_arith)
            requires
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
                x >= 0,
                y >= 0,
                nx == x as nat,
                ny == y as nat,
        ;
        lemma_pow_add(g, qm1 * nx, dm1 * ny);
        lemma_pow_mul(g, qm1, nx);
        lemma_pow_mul(g, dm1, ny);
        lemma_pow_mod_congr(p_qm1, 1, nx, d);
        lemma_pow_mod_congr(p_dm1, 1, ny, d);
        lemma_pow_one(nx);
        lemma_pow_one(ny);
        lemma_mod_mul_nat(spec_pow(p_qm1, nx), 1, spec_pow(p_dm1, ny), 1, d);
        assert(1nat * 1nat == 1);
    } else if x >= 0 && y < 0 {
        let nx = x as nat;
        let ny = (-y) as nat;
        assert(qm1 * nx == c + dm1 * ny) by (nonlinear_arith)
            requires
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
                x >= 0,
                y < 0,
                nx == x as nat,
                ny == (-y) as nat,
        ;
        lemma_pow_mul(g, qm1, nx);
        lemma_pow_mod_congr(p_qm1, 1, nx, d);
        lemma_pow_one(nx);
        lemma_pow_add(g, c, dm1 * ny);
        lemma_pow_mul(g, dm1, ny);
        lemma_pow_mod_congr(p_dm1, 1, ny, d);
        lemma_pow_one(ny);
        lemma_mod_idem_nat(gc, d);
        lemma_mod_mul_nat(gc, gc, spec_pow(p_dm1, ny), 1, d);
        assert(gc * 1 == gc);
    } else if x < 0 && y >= 0 {
        let nx = (-x) as nat;
        let ny = y as nat;
        assert(dm1 * ny == c + qm1 * nx) by (nonlinear_arith)
            requires
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
                x < 0,
                y >= 0,
                nx == (-x) as nat,
                ny == y as nat,
        ;
        lemma_pow_mul(g, dm1, ny);
        lemma_pow_mod_congr(p_dm1, 1, ny, d);
        lemma_pow_one(ny);
        lemma_pow_add(g, c, qm1 * nx);
        lemma_pow_mul(g, qm1, nx);
        lemma_pow_mod_congr(p_qm1, 1, nx, d);
        lemma_pow_one(nx);
        lemma_mod_idem_nat(gc, d);
        lemma_mod_mul_nat(gc, gc, spec_pow(p_qm1, nx), 1, d);
        assert(gc * 1 == gc);
    } else {
        assert(false) by (nonlinear_arith)
            requires
                qm1 >= 2,
                dm1 >= 1,
                c >= 1,
                x < 0,
                y < 0,
                (qm1 as int) * x + (dm1 as int) * y == (c as int),
        ;
    }
}

proof fn lemma_lucas_factor_contradiction(q: nat, g: nat, d: nat, c: nat, u: nat, qi: nat)
    requires
        q >= 3,
        1 <= g < q,
        spec_is_prime(d),
        q % d == 0,
        c >= 1,
        (q - 1) as nat == u * c,
        u % qi == 0,
        spec_pow(g, c) % d == 1,
        spec_lucas_factor_ok(q, g, qi),
    ensures
        false,
{
    let qm1 = (q - 1) as nat;
    let uq = u / qi;
    assert(u == uq * qi) by (nonlinear_arith)
        requires
            qi >= 2,
            uq == u / qi,
            u % qi == 0,
    ;
    let exp_i = qm1 / qi;
    assert(qm1 == (c * uq) * qi) by (nonlinear_arith)
        requires
            qm1 == u * c,
            u == uq * qi,
    ;
    assert(exp_i == c * uq) by (nonlinear_arith)
        requires
            qi >= 2,
            exp_i == qm1 / qi,
            qm1 == (c * uq) * qi,
    ;
    lemma_pow_mul(g, c, uq);
    lemma_mod_small_int(1, d as int);
    lemma_pow_mod_congr(spec_pow(g, c), 1, uq, d);
    lemma_pow_one(uq);
    assert(spec_pow(g, exp_i) % d == 1);

    lemma_pow_mod4_eq(g, exp_i, q);
    let r = spec_pow_mod(g, exp_i, q);
    lemma_gcd2_eq((r - 1) as nat, q);
    lemma_pow_mod_eq_pow(g, exp_i, q);
    let p_ei = spec_pow(g, exp_i);
    let kq = p_ei / q;
    let kd = q / d;
    assert(p_ei == kq * q + r) by (nonlinear_arith)
        requires
            q >= 3,
            kq == p_ei / q,
            r == p_ei % q,
    ;
    assert(q == kd * d) by (nonlinear_arith)
        requires
            d >= 2,
            kd == q / d,
            q % d == 0,
    ;
    let kqd = kq * kd;
    assert((p_ei as int) - (r as int) == (kqd as int) * (d as int)) by (nonlinear_arith)
        requires
            p_ei == kq * q + r,
            q == kd * d,
            kqd == kq * kd,
    ;
    lemma_mod_congruent_eq(r as int, p_ei as int, kqd as int, d as int);
    assert(r % d == 1);
    let rm1 = (r - 1) as nat;
    lemma_mod_sub_int(r as int, 1, 1, 1, d as int);
    lemma_mod_small_int(0, d as int);
    assert(rm1 % d == 0);
    lemma_egcd_divisible(rm1, q, d);
    assert(spec_gcd(rm1, q) == 1);
    lemma_mod_small_int(1, d as int);
}

proof fn lemma_strip_opt_step(m: nat, qi: nat, p_div: nat)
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
        lemma_strip_factor_preserves_other_prime(m, qi, 30, p_div);
    }
}

/// Lucas / Pratt Primality Certificate Theorem (up to 12 distinct prime factors of `q - 1`).
pub proof fn lemma_lucas_prime_12(
    q: nat,
    g: nat,
    f1: nat,
    f2: nat,
    f3: nat,
    f4: nat,
    f5: nat,
    f6: nat,
    f7: nat,
    f8: nat,
    f9: nat,
    f10: nat,
    f11: nat,
    f12: nat,
)
    requires
        spec_prime_opt(f1),
        spec_prime_opt(f2),
        spec_prime_opt(f3),
        spec_prime_opt(f4),
        spec_prime_opt(f5),
        spec_prime_opt(f6),
        spec_prime_opt(f7),
        spec_prime_opt(f8),
        spec_prime_opt(f9),
        spec_prime_opt(f10),
        spec_prime_opt(f11),
        spec_prime_opt(f12),
        spec_lucas_cert12_ok(q, g, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12),
    ensures
        spec_is_prime(q),
{
    assert forall|k: nat| 2 <= k < q implies #[trigger] (q % k) != 0 by {
        if q % k == 0 {
            let d = lemma_exists_prime_divisor(k);
            let qk = q / k;
            let kd = k / d;
            assert(q == qk * k && k == kd * d) by (nonlinear_arith)
                requires
                    k >= 2,
                    d >= 2,
                    qk == q / k,
                    kd == k / d,
                    q % k == 0,
                    k % d == 0,
            ;
            let qkd = qk * kd;
            assert(q == qkd * d) by (nonlinear_arith)
                requires
                    q == qk * k,
                    k == kd * d,
                    qkd == qk * kd,
            ;
            lemma_mod_congruent_eq(0, q as int, qkd as int, d as int);
            lemma_mod_small_int(0, d as int);
            assert(q % d == 0 && d <= k < q);

            lemma_pow_mod4_eq(g, (q - 1) as nat, q);
            lemma_lucas_order_gcd(q, g, d);
            let qm1 = (q - 1) as nat;
            let dm1 = (d - 1) as nat;
            let c = spec_egcd(qm1, dm1).0;
            let u = qm1 / c;
            assert(qm1 == u * c && u >= 1) by (nonlinear_arith)
                requires
                    qm1 >= 2,
                    c >= 1,
                    u == qm1 / c,
                    qm1 % c == 0,
            ;
            if u >= 2 {
                let p_div = lemma_exists_prime_divisor(u);
                let up = u / p_div;
                assert(u == up * p_div) by (nonlinear_arith)
                    requires
                        p_div >= 2,
                        up == u / p_div,
                        u % p_div == 0,
                ;
                let qm1_q = up * c;
                assert(qm1 == qm1_q * p_div) by (nonlinear_arith)
                    requires
                        qm1 == u * c,
                        u == up * p_div,
                        qm1_q == up * c,
                ;
                lemma_mod_congruent_eq(0, qm1 as int, qm1_q as int, p_div as int);
                lemma_mod_small_int(0, p_div as int);
                assert(qm1 % p_div == 0);

                if p_div == f1 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f1);
                } else if p_div == f2 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f2);
                } else if p_div == f3 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f3);
                } else if p_div == f4 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f4);
                } else if p_div == f5 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f5);
                } else if p_div == f6 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f6);
                } else if p_div == f7 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f7);
                } else if p_div == f8 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f8);
                } else if p_div == f9 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f9);
                } else if p_div == f10 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f10);
                } else if p_div == f11 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f11);
                } else if p_div == f12 {
                    lemma_lucas_factor_contradiction(q, g, d, c, u, f12);
                } else {
                    let m0 = qm1;
                    let m1 = spec_strip_opt(m0, f1);
                    let m2 = spec_strip_opt(m1, f2);
                    let m3 = spec_strip_opt(m2, f3);
                    let m4 = spec_strip_opt(m3, f4);
                    let m5 = spec_strip_opt(m4, f5);
                    let m6 = spec_strip_opt(m5, f6);
                    let m7 = spec_strip_opt(m6, f7);
                    let m8 = spec_strip_opt(m7, f8);
                    let m9 = spec_strip_opt(m8, f9);
                    let m10 = spec_strip_opt(m9, f10);
                    let m11 = spec_strip_opt(m10, f11);
                    let m12 = spec_strip_opt(m11, f12);
                    lemma_strip_opt_step(m0, f1, p_div);
                    lemma_strip_opt_step(m1, f2, p_div);
                    lemma_strip_opt_step(m2, f3, p_div);
                    lemma_strip_opt_step(m3, f4, p_div);
                    lemma_strip_opt_step(m4, f5, p_div);
                    lemma_strip_opt_step(m5, f6, p_div);
                    lemma_strip_opt_step(m6, f7, p_div);
                    lemma_strip_opt_step(m7, f8, p_div);
                    lemma_strip_opt_step(m8, f9, p_div);
                    lemma_strip_opt_step(m9, f10, p_div);
                    lemma_strip_opt_step(m10, f11, p_div);
                    lemma_strip_opt_step(m11, f12, p_div);
                    assert(m12 == 1);
                    lemma_mod_small_int(1, p_div as int);
                    assert(false);
                }
            }
            assert(u == 1 && c == qm1);
            let dq = dm1 / c;
            assert(dm1 == dq * c && dq >= 1) by (nonlinear_arith)
                requires
                    dm1 >= 1,
                    c >= 2,
                    dq == dm1 / c,
                    dm1 % c == 0,
            ;
            assert(d == dm1 + 1 && q == c + 1);
            assert(d >= q) by (nonlinear_arith)
                requires
                    d == dm1 + 1,
                    q == c + 1,
                    dm1 == dq * c,
                    dq >= 1,
                    c >= 2,
            ;
            assert(false);
        }
    }
}



// ---------------------------------------------------------------------------
// Generic Montgomery reduction evaluation lemmas
// ---------------------------------------------------------------------------

pub(crate) proof fn lemma_cancel_r_mod(out: nat, target: nat, r: nat, rinv: nat, k: nat, m: nat)
    requires
        m > 0,
        out < m,
        target < m,
        r * rinv == k * m + 1,
        (out * r) % m == (target * r) % m,
    ensures
        out == target,
{
    let oi = out as int;
    let ti = target as int;
    let ri = r as int;
    let rinvi = rinv as int;
    let ki = k as int;
    let mi = m as int;
    let q1 = (oi * ri) / mi;
    let rem = (oi * ri) % mi;
    let q2 = (ti * ri) / mi;
    assert(oi * ri == q1 * mi + rem) by (nonlinear_arith)
        requires
            mi > 0,
            q1 == (oi * ri) / mi,
            rem == (oi * ri) % mi,
    ;
    assert(ti * ri == q2 * mi + rem) by (nonlinear_arith)
        requires
            mi > 0,
            q2 == (ti * ri) / mi,
            rem == (ti * ri) % mi,
    ;
    let dq = q1 - q2;
    assert((oi - ti) * ri == dq * mi) by (nonlinear_arith)
        requires
            oi * ri == q1 * mi + rem,
            ti * ri == q2 * mi + rem,
            dq == q1 - q2,
    ;
    let c = dq * rinvi - (oi - ti) * ki;
    assert(oi - ti == c * mi) by (nonlinear_arith)
        requires
            (oi - ti) * ri == dq * mi,
            ri * rinvi == ki * mi + 1,
            c == dq * rinvi - (oi - ti) * ki,
    ;
    assert(c == 0) by (nonlinear_arith)
        requires
            mi > 0,
            0 <= oi < mi,
            0 <= ti < mi,
            oi - ti == c * mi,
    ;
}

pub(crate) proof fn lemma_mont_to_eval(x: nat, a: nat, r2: nat, out: nat, r: nat, rinv: nat, k: nat, m: nat)
    requires
        m > 0,
        out < m,
        a == x % m,
        r2 == (r * r) % m,
        r * rinv == k * m + 1,
        (out * r) % m == (a * r2) % m,
    ensures
        out == (x * r) % m,
{
    let target: nat = (x * r) % m;
    let mi = m as int;
    let xi = x as int;
    let ai = a as int;
    let r2i = r2 as int;
    let ri = r as int;
    let ti = target as int;
    assert(0 <= ti < mi) by (nonlinear_arith)
        requires
            mi > 0,
            ti == (xi * ri) % mi,
    ;
    let qx = xi / mi;
    let qr = (ri * ri) / mi;
    let qt = (xi * ri) / mi;
    assert(xi == qx * mi + ai) by (nonlinear_arith)
        requires
            mi > 0,
            qx == xi / mi,
            ai == xi % mi,
    ;
    assert(ri * ri == qr * mi + r2i) by (nonlinear_arith)
        requires
            mi > 0,
            qr == (ri * ri) / mi,
            r2i == (ri * ri) % mi,
    ;
    assert(xi * ri == qt * mi + ti) by (nonlinear_arith)
        requires
            mi > 0,
            qt == (xi * ri) / mi,
            ti == (xi * ri) % mi,
    ;
    assert(xi * (ri * ri) == (xi * ri) * ri) by (nonlinear_arith);
    assert((xi * ri) * ri == qt * ri * mi + ti * ri) by (nonlinear_arith)
        requires
            xi * ri == qt * mi + ti,
    ;
    assert(xi * (ri * ri) == xi * qr * mi + xi * r2i) by (nonlinear_arith)
        requires
            ri * ri == qr * mi + r2i,
    ;
    assert(xi * r2i == qx * r2i * mi + ai * r2i) by (nonlinear_arith)
        requires
            xi == qx * mi + ai,
    ;
    let kw = xi * qr + qx * r2i - qt * ri;
    assert(kw * mi == xi * qr * mi + qx * r2i * mi - qt * ri * mi) by (nonlinear_arith)
        requires
            kw == xi * qr + qx * r2i - qt * ri,
    ;
    assert(ti * ri - ai * r2i == kw * mi);
    lemma_mod_congruent_eq(ai * r2i, ti * ri, kw, mi);
    lemma_cancel_r_mod(out, target, r, rinv, k, m);
}

pub(crate) proof fn lemma_mont_mixed_eval(x: nat, y: nat, am: nat, b: nat, out: nat, r: nat, rinv: nat, k: nat, m: nat)
    requires
        m > 0,
        out < m,
        am == (x * r) % m,
        b == y % m,
        r * rinv == k * m + 1,
        (out * r) % m == (am * b) % m,
    ensures
        out == (x * y) % m,
{
    let target: nat = (x * y) % m;
    let mi = m as int;
    let xi = x as int;
    let yi = y as int;
    let ami = am as int;
    let bi = b as int;
    let ri = r as int;
    let ti = target as int;
    assert(0 <= ti < mi) by (nonlinear_arith)
        requires
            mi > 0,
            ti == (xi * yi) % mi,
    ;
    let qx = (xi * ri) / mi;
    let qy = yi / mi;
    let qt = (xi * yi) / mi;
    assert(xi * ri == qx * mi + ami) by (nonlinear_arith)
        requires
            mi > 0,
            qx == (xi * ri) / mi,
            ami == (xi * ri) % mi,
    ;
    assert(yi == qy * mi + bi) by (nonlinear_arith)
        requires
            mi > 0,
            qy == yi / mi,
            bi == yi % mi,
    ;
    assert(xi * yi == qt * mi + ti) by (nonlinear_arith)
        requires
            mi > 0,
            qt == (xi * yi) / mi,
            ti == (xi * yi) % mi,
    ;
    assert((xi * ri) * yi == (xi * yi) * ri) by (nonlinear_arith);
    assert((xi * yi) * ri == qt * ri * mi + ti * ri) by (nonlinear_arith)
        requires
            xi * yi == qt * mi + ti,
    ;
    assert((xi * ri) * yi == qx * yi * mi + ami * yi) by (nonlinear_arith)
        requires
            xi * ri == qx * mi + ami,
    ;
    assert(ami * yi == ami * qy * mi + ami * bi) by (nonlinear_arith)
        requires
            yi == qy * mi + bi,
    ;
    let kw = qx * yi + ami * qy - qt * ri;
    assert(kw * mi == qx * yi * mi + ami * qy * mi - qt * ri * mi) by (nonlinear_arith)
        requires
            kw == qx * yi + ami * qy - qt * ri,
    ;
    assert(ti * ri - ami * bi == kw * mi);
    lemma_mod_congruent_eq(ami * bi, ti * ri, kw, mi);
    lemma_cancel_r_mod(out, target, r, rinv, k, m);
}

// ---------------------------------------------------------------------------
// Generic polynomial ring identities over `int`
// ---------------------------------------------------------------------------

pub proof fn lemma_ring_mul_add2(a: int, b: int, s: int)
    by (nonlinear_arith)
    ensures
        (a + b) * s == a * s + b * s,
        s * (a + b) == s * a + s * b,
        (a - b) * s == a * s - b * s,
        s * (a - b) == s * a - s * b,
{
}

pub proof fn lemma_ring_mul_add3(a: int, b: int, c: int, s: int)
    by (nonlinear_arith)
    ensures
        (a + b + c) * s == a * s + b * s + c * s,
        s * (a + b + c) == s * a + s * b + s * c,
{
}

pub proof fn lemma_ring_mul_assoc3(a: int, b: int, c: int)
    by (nonlinear_arith)
    ensures
        (a * b) * c == a * (b * c),
        a * b == b * a,
        (-a) * b == -(a * b),
        a * (-b) == -(a * b),
{
}

proof fn lemma_ring_sq_expand(x: int, y: int)
    by (nonlinear_arith)
    ensures
        (x + y) * (x + y) == x * x + x * (2 * y) + y * y,
        (-x - y) * (-x - y) == x * x + x * (2 * y) + y * y,
{
}

proof fn lemma_ring_binom_mul(x: int, a1: int, a0: int, b1: int, b0: int)
    ensures
        (x * a1 + a0) * (x * b1 + b0)
            == (x * x) * (a1 * b1) + x * (a1 * b0 + a0 * b1) + a0 * b0,
{
    lemma_ring_mul_add2(x * a1, a0, x * b1 + b0);
    lemma_ring_mul_add2(x * b1, b0, x * a1);
    lemma_ring_mul_add2(x * b1, b0, a0);
    assert((x * a1) * (x * b1) == (x * x) * (a1 * b1)) by (nonlinear_arith);
    lemma_ring_mul_assoc3(x, a1, b0);
    lemma_ring_mul_assoc3(a0, x, b1);
    lemma_ring_mul_assoc3(x, a0, b1);
    lemma_ring_mul_add2(a1 * b0, a0 * b1, x);
    lemma_ring_mul_assoc3(x, a1 * b0 + a0 * b1, 1);
}

proof fn lemma_ring_quad_lin_mul(x: int, a2: int, a1: int, a0: int, b1: int, b0: int)
    ensures
        ((x * x) * a2 + x * a1 + a0) * (x * b1 + b0)
            == (x * x * x) * (a2 * b1)
                + (x * x) * (a2 * b0 + a1 * b1)
                + x * (a1 * b0 + a0 * b1)
                + a0 * b0,
{
    let x2 = x * x;
    lemma_ring_mul_add2(x2 * a2, x * a1 + a0, x * b1 + b0);
    lemma_ring_binom_mul(x, a1, a0, b1, b0);
    lemma_ring_mul_add2(x * b1, b0, x2 * a2);
    assert((x2 * a2) * (x * b1) == (x2 * x) * (a2 * b1)) by (nonlinear_arith);
    assert(x2 * x == x * x * x) by (nonlinear_arith)
        requires
            x2 == x * x,
    ;
    lemma_ring_mul_assoc3(x2, a2, b0);
    lemma_ring_mul_add2(a2 * b0, a1 * b1, x2);
    lemma_ring_mul_assoc3(x2, a2 * b0 + a1 * b1, 1);
}

proof fn lemma_ring_lin_comb2(u: int, a1: int, a0: int, b1: int, b0: int)
    ensures
        (u * a1 + a0) + (u * b1 + b0) == u * (a1 + b1) + (a0 + b0),
        (u * a1 + a0) - (u * b1 + b0) == u * (a1 - b1) + (a0 - b0),
{
    lemma_ring_mul_add2(a1, b1, u);
}

proof fn lemma_ring_lin_scale(u: int, a1: int, a0: int, c: int)
    ensures
        c * (u * a1 + a0) == u * (c * a1) + c * a0,
        (u * a1 + a0) * c == u * (a1 * c) + a0 * c,
{
    lemma_ring_mul_add2(u * a1, a0, c);
    lemma_ring_mul_assoc3(c, u, a1);
    lemma_ring_mul_assoc3(u, c, a1);
    lemma_ring_mul_assoc3(u, a1, c);
}

pub(crate) proof fn lemma_ring_const_mul(k: int, a: int)
    by (nonlinear_arith)
    ensures
        k == 0 ==> k * a == 0 && a * k == 0,
        k == 1 ==> k * a == a && a * k == a,
        k == -1 ==> k * a == -a && a * k == -a,
        k == 2 ==> k * a == 2 * a && a * k == 2 * a,
        k == -2 ==> k * a == -2 * a && a * k == -2 * a,
        k == 4 ==> k * a == 4 * a && a * k == 4 * a,
{
}

proof fn lemma_ring_scale3(a: int, b: int, c: int)
    ensures
        (2 * a) * b == 2 * a * b,
        2 * (a * b) == 2 * a * b,
        a * (2 * b) == 2 * (a * b),
        (-2 * a) * b == -(2 * a * b),
        a * (-2 * b) == -(2 * (a * b)),
        (a * b) * c == a * (b * c),
        (a * b) * c == (a * c) * b,
        (a * b) * c == b * (a * c),
        (a * b) * c == a * b * c,
        (-a) * (-b) == a * b,
        (-a) * (b * c) == -(a * b * c),
        a * ((-b) * c) == -(a * b * c),
        (a * b) * (-c) == -(a * b * c),
        a * (b * (-c)) == -(a * b * c),
        0 * a == 0,
        a * 0 == 0,
        1 * a == a,
        a * 1 == a,
        (-1) * a == -a,
        a * (-1) == -a,
        2 * a == a * 2,
        (-2) * a == a * (-2),
{
    lemma_ring_const_mul(0, a);
    lemma_ring_const_mul(1, a);
    lemma_ring_const_mul(-1, a);
    lemma_ring_const_mul(2, a);
    lemma_ring_const_mul(-2, a);
    lemma_ring_const_mul(4, a);
    lemma_ring_const_mul(0, b);
    lemma_ring_const_mul(1, b);
    lemma_ring_const_mul(-1, b);
    lemma_ring_const_mul(2, b);
    lemma_ring_const_mul(-2, b);
    lemma_ring_mul_add2(a, a, b);
    lemma_ring_mul_add2(b, b, a);
    lemma_ring_mul_assoc3(2 * a, b, 1);
    lemma_ring_mul_assoc3(a, 2 * b, 1);
    lemma_ring_mul_assoc3(a, b, c);
    lemma_ring_mul_assoc3(b, c, 1);
    lemma_ring_mul_assoc3(a, c, b);
    lemma_ring_mul_assoc3(a, b, 1);
    lemma_ring_mul_assoc3(b, a, c);
    lemma_ring_mul_assoc3(a, -b, 1);
    lemma_ring_mul_assoc3(a, b * c, 1);
    lemma_ring_mul_assoc3(-b, c, 1);
    lemma_ring_mul_assoc3(a, -(b * c), 1);
    lemma_ring_mul_assoc3(a * b, c, 1);
    lemma_ring_mul_assoc3(b, -c, 1);
}

proof fn lemma_ring_cube1(x: int)
    ensures
        -2 * x * x * x == (x * x * x) * (-2),
        -(2 * x * x * x) == (x * x * x) * (-2),
{
    lemma_ring_const_mul(-2, x);
    lemma_ring_const_mul(-2, x * x);
    lemma_ring_const_mul(-2, x * x * x);
    lemma_ring_const_mul(2, x);
    lemma_ring_const_mul(2, x * x);
    lemma_ring_const_mul(2, x * x * x);
    lemma_ring_mul_assoc3(-2, x, x);
    lemma_ring_mul_assoc3(-2, x * x, x);
    lemma_ring_mul_assoc3(-2, x * x * x, 1);
    lemma_ring_mul_assoc3(2, x, x);
    lemma_ring_mul_assoc3(2, x * x, x);
    lemma_ring_mul_assoc3(2, x * x * x, 1);
    lemma_ring_mul_assoc3(x * x * x, 2, 1);
}

pub(crate) proof fn lemma_ring_sq2_ident(x: int, y: int)
    ensures
        (x * y) * (x * y) == (x * x) * (y * y),
        (2 * x + y) * y == (-x - y) * (-x - y) - x * x,
        x * x - y * y == (x - y) * (x + y),
{
    lemma_ring_mul_assoc3(x * y, x, y);
    lemma_ring_mul_assoc3(x, y, x);
    lemma_ring_mul_assoc3(y, x, 1);
    lemma_ring_mul_assoc3(x, x, y);
    lemma_ring_mul_assoc3(x * x, y, y);

    lemma_ring_sq_expand(x, y);
    lemma_ring_mul_add2(2 * x, y, y);
    lemma_ring_mul_assoc3(2, x, y);
    lemma_ring_mul_assoc3(2, y, x);
    lemma_ring_mul_assoc3(2 * y, x, 1);

    lemma_ring_mul_add2(x, y, x + y);
    lemma_ring_mul_add2(x, y, x);
    lemma_ring_mul_add2(x, y, y);
    lemma_ring_mul_assoc3(x, y, 1);
}

proof fn lemma_ring_l1_l2_core(l1: int, l2: int)
    ensures
        ({
            let sl = l1 + l2;
            let dl = l1 - l2;
            let dl2 = l1 * l1 - l2 * l2;
            dl2 == sl * dl
                && sl * ((-(2 * l1)) * dl2) == (2 * (sl * l1)) * (-dl2)
                && sl * (-(4 * l1 - 2 * l2)) == 2 * (-dl2) + (2 * (sl * l1)) * (-1)
                && sl * l2 + dl2 == sl * l1
                && -dl2 - 2 * sl * l2 == -(sl * sl)
                && (2 * dl2) * (-l1) == (sl * (-(2 * l1))) * dl
                && sl * sl + dl2 == -(sl * (-(2 * l1)))
                && (-dl2) * (-(sl * sl)) + (-2 * dl2) * (l1 * sl)
                    == -(sl * (-l2 * dl2)) - ((sl * sl) * l1) * dl
                && 2 * sl * l2 * dl2 == -(sl * (-l2 * dl2)) + ((sl * l2) * sl) * dl
                && 2 * l2 * dl2 == (2 * (sl * l2)) * dl
                && -(sl * (sl * sl)) + 2 * (sl * sl) * l1 == (sl * sl) * l1 - (sl * l2) * sl
                && sl * sl - dl2 == 2 * (sl * l2)
        }),
{
    let sl = l1 + l2;
    let dl = l1 - l2;
    let dl2 = l1 * l1 - l2 * l2;

    // 1. dl2 == sl * dl
    lemma_ring_sq2_ident(l1, l2);
    lemma_ring_mul_assoc3(dl, sl, 1);
    assert(dl2 == sl * dl);

    // 2. sl * ((-(2 * l1)) * dl2) == (2 * (sl * l1)) * (-dl2)
    lemma_ring_scale3(2 * l1, dl2, 1);
    lemma_ring_scale3(sl, 2 * l1, dl2);
    lemma_ring_scale3(sl, 2, l1);
    lemma_ring_mul_assoc3(sl, 2, 1);
    lemma_ring_scale3(2 * (sl * l1), dl2, 1);
    assert(sl * ((-(2 * l1)) * dl2) == (2 * (sl * l1)) * (-dl2));

    // 3. sl * (-(4 * l1 - 2 * l2)) == 2 * (-dl2) + (2 * (sl * l1)) * (-1)
    lemma_ring_mul_add2(l1, l2, -2);
    assert(-(4 * l1 - 2 * l2) == (-2) * dl - 2 * l1);
    lemma_ring_mul_add2((-2) * dl, 2 * l1, sl);
    lemma_ring_scale3(sl, -2, dl);
    lemma_ring_mul_assoc3(sl, -2, 1);
    lemma_ring_scale3(-2, sl, dl);
    lemma_ring_mul_assoc3(2, dl2, 1);
    lemma_ring_scale3(sl, 2, l1);
    lemma_ring_mul_assoc3(sl, 2, 1);
    lemma_ring_mul_assoc3(2 * (sl * l1), 1, 1);
    assert((2 * (sl * l1)) * (-1) == -(2 * (sl * l1)));
    assert(sl * (-(4 * l1 - 2 * l2)) == 2 * (-dl2) + (2 * (sl * l1)) * (-1));

    // 4. sl * l2 + dl2 == sl * l1
    lemma_ring_mul_add2(l2, dl, sl);
    assert(l2 + dl == l1);
    assert(sl * l2 + dl2 == sl * l1);

    // 5. -dl2 - 2 * sl * l2 == -(sl * sl)
    lemma_ring_mul_assoc3(sl, dl, 1);
    lemma_ring_scale3(2, sl, l2);
    lemma_ring_mul_assoc3(sl, 2, l2);
    lemma_ring_mul_add2(-dl, 2 * l2, sl);
    assert(-dl - 2 * l2 == -sl);
    lemma_ring_mul_assoc3(sl, sl, 1);
    assert(-dl2 - 2 * sl * l2 == -(sl * sl));

    // 6. (2 * dl2) * (-l1) == (sl * (-(2 * l1))) * dl
    lemma_ring_scale3(2, sl, dl);
    lemma_ring_scale3(2 * sl, dl, -l1);
    lemma_ring_scale3(2, sl, -l1);
    lemma_ring_mul_assoc3(2, sl, 1);
    lemma_ring_scale3(sl, 2, -l1);
    lemma_ring_mul_assoc3(2, l1, 1);
    assert((2 * dl2) * (-l1) == (sl * (-(2 * l1))) * dl);

    // 7. sl * sl + dl2 == -(sl * (-(2 * l1)))
    lemma_ring_mul_add2(sl, dl, sl);
    assert(sl + dl == 2 * l1);
    lemma_ring_mul_assoc3(sl, 2 * l1, 1);
    assert(sl * sl + dl2 == -(sl * (-(2 * l1))));

    // 8. (-dl2) * (-(sl * sl)) + (-2 * dl2) * (l1 * sl) == -(sl * (-l2 * dl2)) - ((sl * sl) * l1) * dl
    lemma_ring_scale3(dl2, sl * sl, 1);
    lemma_ring_mul_assoc3(dl2, sl * sl, 1);
    lemma_ring_scale3(dl2, l1 * sl, 1);
    lemma_ring_mul_assoc3(dl2, l1 * sl, 1);
    lemma_ring_scale3(l1 * sl, dl2, 1);
    lemma_ring_scale3(l1, sl, 1);
    lemma_ring_mul_add2(sl * sl, (2 * l1) * sl, dl2);
    lemma_ring_mul_add2(sl, 2 * l1, sl);
    assert(sl - 2 * l1 == -dl);
    lemma_ring_mul_assoc3(-dl, sl, 1);
    lemma_ring_mul_assoc3(sl, dl, 1);
    lemma_ring_mul_assoc3(-dl2, dl2, 1);

    lemma_ring_scale3(sl, l2, dl2);
    lemma_ring_scale3(sl * sl, l1, dl);
    lemma_ring_scale3(sl, sl, l1);
    lemma_ring_scale3(sl * l1, sl, dl);
    lemma_ring_mul_add2(sl * l2, sl * l1, dl2);
    lemma_ring_mul_add2(l2, l1, sl);
    assert(l2 - l1 == -dl);
    assert((-dl2) * (-(sl * sl)) + (-2 * dl2) * (l1 * sl) == -(sl * (-l2 * dl2)) - ((sl * sl) * l1) * dl);

    // 9. 2 * sl * l2 * dl2 == -(sl * (-l2 * dl2)) + ((sl * l2) * sl) * dl
    lemma_ring_scale3(sl * l2, sl, dl);
    lemma_ring_scale3(2, sl * l2, dl2);
    lemma_ring_scale3(2, sl, l2);
    assert(2 * sl * l2 * dl2 == -(sl * (-l2 * dl2)) + ((sl * l2) * sl) * dl);

    // 10. 2 * l2 * dl2 == (2 * (sl * l2)) * dl
    lemma_ring_scale3(2 * l2, sl, dl);
    lemma_ring_scale3(2, l2, sl);
    lemma_ring_mul_assoc3(l2, sl, 1);
    assert(2 * l2 * dl2 == (2 * (sl * l2)) * dl);

    // 11. -(sl * (sl * sl)) + 2 * (sl * sl) * l1 == (sl * sl) * l1 - (sl * l2) * sl
    lemma_ring_mul_assoc3(sl, sl * sl, 1);
    lemma_ring_scale3(2, sl * sl, l1);
    lemma_ring_mul_assoc3(sl * sl, 2, l1);
    lemma_ring_mul_add2(-sl, 2 * l1, sl * sl);
    lemma_ring_mul_assoc3(-sl + 2 * l1, sl * sl, 1);
    assert(-sl + 2 * l1 == l1 - l2);
    lemma_ring_scale3(sl, l2, sl);
    lemma_ring_mul_assoc3(l2, sl, 1);
    lemma_ring_scale3(sl, sl, l2);
    lemma_ring_mul_add2(l1, l2, sl * sl);
    lemma_ring_mul_assoc3(l1 - l2, sl * sl, 1);
    assert(-(sl * (sl * sl)) + 2 * (sl * sl) * l1 == (sl * sl) * l1 - (sl * l2) * sl);

    // 12. sl * sl - dl2 == 2 * (sl * l2)
    lemma_ring_mul_add2(sl, dl, sl);
    assert(sl - dl == 2 * l2);
    lemma_ring_scale3(sl, 2, l2);
    lemma_ring_mul_assoc3(sl, 2, 1);
    assert(sl * sl - dl2 == 2 * (sl * l2));
}

proof fn lemma_ring_gx_core(x: int, l1: int, l2: int)
    ensures
        ({
            let sl = l1 + l2;
            let dl = l1 - l2;
            let dl2 = l1 * l1 - l2 * l2;
            let dx_r = -dl2 - x;
            let a0 = -(l1 * x);
            let m0 = -(2 * l1 * x);
            let n0 = (4 * x) * l1 - (2 * x) * l2;
            let l2s = x * x;
            let r2 = dx_r * dx_r;
            let q0 = 2 * x * (sl * l1 + x);
            sl * (sl * dl2 - x * (-sl)) == (-(sl * sl)) * dx_r
                && sl * (m0 * dl2 - x * n0) - 2 * x * x * x == q0 * dx_r
                && r2 - l2s == (sl * (x - dx_r)) * dl
                && -2 * sl * l2s == (sl * (x - dx_r)) * (-x) + (x * (sl * sl)) * dl
                && 2 * sl * dx_r == -(sl * (x - dx_r)) + (-(sl * sl)) * dl
                && 2 * a0 * dx_r - 2 * l2 * l2s == q0 * dl
                && -((sl * sl) * l2s) == (x * (sl * sl)) * (-x)
                && -(2 * sl * l2 * l2s) + 2 * l2s * dx_r == q0 * (-x)
                && (sl * a0 + a0 * sl) + (-2) * l2s == -q0
                && l1 * l1 - l2 * l2 + (dx_r + x) == 0
        }),
{
    let sl = l1 + l2;
    let dl = l1 - l2;
    let dl2 = l1 * l1 - l2 * l2;
    let dx_r = -dl2 - x;
    let a0 = -(l1 * x);
    let m0 = -(2 * l1 * x);
    let n0 = (4 * x) * l1 - (2 * x) * l2;
    let l2s = x * x;
    let r2 = dx_r * dx_r;
    let q0 = 2 * x * (sl * l1 + x);

    lemma_ring_l1_l2_core(l1, l2);

    // 1. sl * (sl * dl2 - x * (-sl)) == (-(sl * sl)) * dx_r
    lemma_ring_mul_assoc3(x, sl, 1);
    assert(sl * dl2 - x * (-sl) == x * sl + sl * dl2);
    lemma_ring_lin_scale(x, sl, sl * dl2, sl);
    assert(dx_r == x * (-1) + (-dl2));
    lemma_ring_lin_scale(x, -1, -dl2, -(sl * sl));
    lemma_ring_scale3(sl * sl, 1, 1);
    lemma_ring_scale3(sl * sl, dl2, 1);
    lemma_ring_mul_assoc3(sl, sl, dl2);
    assert(sl * (sl * dl2 - x * (-sl)) == (-(sl * sl)) * dx_r);

    // 2. sl * (m0 * dl2 - x * n0) - 2 * x * x * x == q0 * dx_r
    lemma_ring_scale3(l1, x, 1);
    lemma_ring_mul_assoc3(2 * l1, x, 1);
    lemma_ring_mul_assoc3(x, 2 * l1, 1);
    assert(m0 == x * (-(2 * l1)));
    lemma_ring_mul_assoc3(x, -(2 * l1), dl2);

    lemma_ring_const_mul(4, x);
    lemma_ring_const_mul(4, l1);
    lemma_ring_const_mul(4, x * l1);
    lemma_ring_const_mul(2, x);
    lemma_ring_const_mul(2, l2);
    lemma_ring_const_mul(2, x * l2);
    lemma_ring_mul_assoc3(4, x, l1);
    lemma_ring_mul_assoc3(4, l1, x);
    lemma_ring_mul_assoc3(x, 4 * l1, 1);
    lemma_ring_mul_assoc3(2, x, l2);
    lemma_ring_mul_assoc3(2, l2, x);
    lemma_ring_mul_assoc3(x, 2 * l2, 1);
    lemma_ring_mul_add2(4 * l1, 2 * l2, x);
    assert(n0 == x * (4 * l1 - 2 * l2));
    lemma_ring_mul_assoc3(x, x, 4 * l1 - 2 * l2);
    lemma_ring_mul_assoc3(l2s, 4 * l1 - 2 * l2, 1);
    assert(m0 * dl2 - x * n0 == l2s * (-(4 * l1 - 2 * l2)) + x * ((-(2 * l1)) * dl2));
    lemma_ring_mul_add2(l2s * (-(4 * l1 - 2 * l2)), x * ((-(2 * l1)) * dl2), sl);
    lemma_ring_mul_assoc3(sl, l2s, -(4 * l1 - 2 * l2));
    lemma_ring_mul_assoc3(sl, x, (-(2 * l1)) * dl2);
    lemma_ring_scale3(sl, l2s, -(4 * l1 - 2 * l2));
    lemma_ring_scale3(sl, x, (-(2 * l1)) * dl2);
    lemma_ring_cube1(x);

    lemma_ring_const_mul(1, x);
    lemma_ring_const_mul(2, x * x);
    lemma_ring_const_mul(2, 1);
    lemma_ring_const_mul(2, sl * l1);
    lemma_ring_const_mul(2, -1);
    lemma_ring_const_mul(2, -dl2);
    lemma_ring_const_mul(-1, x);
    lemma_ring_const_mul(-1, 2 * (sl * l1));
    lemma_ring_const_mul(0, 1);
    lemma_ring_const_mul(0, sl * l1);
    lemma_ring_const_mul(0, -1);
    lemma_ring_const_mul(0, -dl2);
    assert(2 * x == x * 2 + 0);
    assert(sl * l1 + x == x * 1 + sl * l1);
    lemma_ring_binom_mul(x, 2, 0, 1, sl * l1);
    lemma_ring_scale3(sl * l1, 0, 1);
    lemma_ring_mul_assoc3(2, sl * l1, 1);
    assert(q0 == l2s * 2 + x * (2 * (sl * l1)) + 0);
    lemma_ring_quad_lin_mul(x, 2, 2 * (sl * l1), 0, -1, -dl2);
    lemma_ring_scale3(dl2, 0, 1);
    assert(sl * (m0 * dl2 - x * n0) - 2 * x * x * x == q0 * dx_r);

    // 3. r2 - l2s == (sl * (x - dx_r)) * dl
    lemma_ring_sq2_ident(dx_r, x);
    assert(dx_r - x == -(x - dx_r) && dx_r + x == -(sl * dl));
    lemma_ring_scale3(x - dx_r, sl * dl, 1);
    lemma_ring_scale3(x - dx_r, sl, dl);
    lemma_ring_mul_assoc3(x - dx_r, sl, 1);
    assert(r2 - l2s == (sl * (x - dx_r)) * dl);

    // 4. -2 * sl * l2s == (sl * (x - dx_r)) * (-x) + (x * (sl * sl)) * dl
    assert(x - dx_r == 2 * x + sl * dl);
    lemma_ring_mul_add2(2 * x, sl * dl, sl);
    lemma_ring_scale3(sl, sl, dl);
    lemma_ring_mul_add2(sl * (2 * x), (sl * sl) * dl, -x);
    lemma_ring_scale3(sl, x, x);
    lemma_ring_scale3(sl * x, x, 1);
    lemma_ring_scale3(sl, l2s, 1);
    lemma_ring_mul_assoc3(sl * (2 * x), x, 1);
    lemma_ring_scale3(x, sl * sl, dl);
    lemma_ring_mul_assoc3((sl * sl) * dl, x, 1);
    lemma_ring_mul_assoc3(x, (sl * sl) * dl, 1);
    assert(-2 * sl * l2s == (sl * (x - dx_r)) * (-x) + (x * (sl * sl)) * dl);

    // 5. 2 * sl * dx_r == -(sl * (x - dx_r)) + (-(sl * sl)) * dl
    lemma_ring_mul_assoc3(sl, x - dx_r, 1);
    lemma_ring_scale3(sl, sl, dl);
    lemma_ring_mul_assoc3(sl * sl, dl, 1);
    lemma_ring_mul_assoc3(sl, sl * dl, 1);
    lemma_ring_mul_add2(-(x - dx_r), -(sl * dl), sl);
    assert(-(x - dx_r) + (-(sl * dl)) == 2 * dx_r);
    lemma_ring_scale3(sl, dx_r, 1);
    lemma_ring_mul_assoc3(sl, dx_r, 1);
    assert(2 * sl * dx_r == -(sl * (x - dx_r)) + (-(sl * sl)) * dl);

    // 6. 2 * a0 * dx_r - 2 * l2 * l2s == q0 * dl
    lemma_ring_mul_assoc3(l1, x, 1);
    assert(a0 == (-l1) * x);
    lemma_ring_scale3(2, (-l1) * x, dx_r);
    lemma_ring_scale3(2 * x, -l1, dx_r);
    lemma_ring_scale3(2, x, (-l1) * dx_r);
    lemma_ring_scale3(-l1, x, dx_r);
    assert(2 * a0 * dx_r == (2 * x) * ((-l1) * dx_r));

    lemma_ring_scale3(2, l2, l2s);
    lemma_ring_scale3(l2, x, x);
    lemma_ring_scale3(2, x, l2 * x);
    lemma_ring_mul_assoc3(2 * x, l2 * x, 1);
    lemma_ring_mul_assoc3(-l2, x, 1);
    assert(-(2 * l2 * l2s) == (2 * x) * ((-l2) * x));

    lemma_ring_mul_add2((-l1) * dx_r, (-l2) * x, 2 * x);
    lemma_ring_mul_add2(-dl2, x, -l1);
    lemma_ring_scale3(l1, dl2, 1);
    lemma_ring_scale3(l1, x, 1);
    lemma_ring_mul_add2(l1, l2, x);
    lemma_ring_mul_assoc3(dl, x, 1);
    lemma_ring_scale3(l1, sl, dl);
    lemma_ring_mul_assoc3(l1, sl, 1);
    lemma_ring_mul_add2(sl * l1, x, dl);
    lemma_ring_scale3(2 * x, sl * l1 + x, dl);
    assert(2 * a0 * dx_r - 2 * l2 * l2s == q0 * dl);

    // 7. -((sl * sl) * l2s) == (x * (sl * sl)) * (-x)
    lemma_ring_scale3(x, sl * sl, x);
    lemma_ring_mul_assoc3(x * (sl * sl), x, 1);
    lemma_ring_scale3(sl * sl, x, x);
    lemma_ring_mul_assoc3(sl * sl, l2s, 1);
    assert(-((sl * sl) * l2s) == (x * (sl * sl)) * (-x));

    // 8. -(2 * sl * l2 * l2s) + 2 * l2s * dx_r == q0 * (-x)
    lemma_ring_scale3(2 * sl, l2, l2s);
    lemma_ring_scale3(2, sl * l2, l2s);
    lemma_ring_mul_assoc3(2, l2s, sl * l2);
    lemma_ring_scale3(2, l2s, sl * l2);
    lemma_ring_mul_assoc3(2 * l2s, sl * l2, 1);
    lemma_ring_mul_add2(-(sl * l2), dx_r, 2 * l2s);
    assert(-(sl * l2) + dx_r == -(sl * l1 + x));
    lemma_ring_mul_assoc3(2 * l2s, sl * l1 + x, 1);
    lemma_ring_scale3(2 * x, sl * l1 + x, x);
    lemma_ring_scale3(2, x, x);
    lemma_ring_mul_assoc3(q0, x, 1);
    assert(-(2 * sl * l2 * l2s) + 2 * l2s * dx_r == q0 * (-x));

    // 9. (sl * a0 + a0 * sl) + (-2) * l2s == -q0
    lemma_ring_mul_assoc3(sl, a0, 1);
    lemma_ring_scale3(sl, l1, x);
    lemma_ring_mul_assoc3(sl, l1 * x, 1);
    assert(sl * a0 + a0 * sl == -(2 * ((sl * l1) * x)));
    lemma_ring_scale3(sl * l1, x, 1);
    lemma_ring_mul_assoc3(sl * l1, x, 1);
    lemma_ring_mul_add2(sl * l1, x, 2 * x);
    lemma_ring_scale3(x, x, 1);
    assert((sl * a0 + a0 * sl) + (-2) * l2s == -q0);

    // 10. l1 * l1 - l2 * l2 + (dx_r + x) == 0
    assert(l1 * l1 - l2 * l2 + (dx_r + x) == 0);
}

proof fn lemma_ring_gx_leaves(u3: int, u4: int, l1: int, l2: int)
    ensures
        ({
            let dx_l = u3 - u4;
            let sl = l1 + l2;
            let dl = l1 - l2;
            let dl2 = l1 * l1 - l2 * l2;
            let dx_r = -dl2 - dx_l;
            let a = l2 * u3 + l1 * u4;
            let b0 = l2 * dx_r;
            let l2s = dx_l * dx_l;
            let r2 = dx_r * dx_r;
            let t1 = -dx_l;
            let t00 = -u3 * dx_r;
            let cx1 = sl * (dx_l - dx_r);
            let cx01 = dx_l * (sl * sl);
            let cx00 = sl
                * ((2 * u4 * l1 - u3 * dl) * dl2
                    - dx_l * ((3 * u3 - 4 * u4) * l1 - (3 * u3 - 2 * u4) * l2))
                - 2 * dx_l * dx_l * dx_l;
            r2 - l2s == cx1 * dl
                && -2 * sl * l2s == cx1 * t1 + cx01 * dl
                && 2 * a * r2 - 2 * b0 * l2s == cx1 * t00 + cx00 * dl
                && -((sl * sl) * l2s) == cx01 * t1
                && -(2 * sl * b0 * l2s) + 2 * (l2s * r2) == cx01 * t00 + cx00 * t1
                && a * a * r2 - b0 * b0 * l2s + (dx_r - u4 - u3) * (l2s * r2) == cx00 * t00
        }),
{
    let x = u3 - u4;
    let sl = l1 + l2;
    let dl = l1 - l2;
    let dl2 = l1 * l1 - l2 * l2;
    let dx_r = -dl2 - x;
    let a = l2 * u3 + l1 * u4;
    let b0 = l2 * dx_r;
    let l2s = x * x;
    let r2 = dx_r * dx_r;
    let lr2 = l2s * r2;
    let t1 = -x;
    let t00 = -u3 * dx_r;
    let cx1 = sl * (x - dx_r);
    let cx01 = x * (sl * sl);
    let a0 = -(l1 * x);
    let m0 = -(2 * l1 * x);
    let n0 = (4 * x) * l1 - (2 * x) * l2;
    let q0 = 2 * x * (sl * l1 + x);
    let q_x = u3 * (-(sl * sl)) + q0;

    lemma_ring_gx_core(x, l1, l2);

    // Eliminate u4 = u3 - x linearly:
    assert(u4 == u3 - x);
    lemma_ring_mul_add2(u3, x, l1);
    lemma_ring_mul_add2(l2, l1, u3);
    lemma_ring_mul_assoc3(u3, sl, 1);
    assert(a == u3 * sl + a0);

    assert(2 * u4 == 2 * u3 - 2 * x);
    lemma_ring_mul_add2(2 * u3, 2 * x, l1);
    lemma_ring_mul_assoc3(2, u3, l1);
    lemma_ring_mul_assoc3(u3, 2, l1);
    lemma_ring_mul_assoc3(2, x, l1);
    lemma_ring_mul_assoc3(x, l1, 1);
    lemma_ring_scale3(l1, x, 1);
    lemma_ring_mul_add2(2 * l1, dl, u3);
    assert(2 * u4 * l1 - u3 * dl == u3 * sl + m0);

    assert(3 * u3 - 4 * u4 == 4 * x - u3 && 3 * u3 - 2 * u4 == 2 * x + u3);
    lemma_ring_mul_add2(4 * x, u3, l1);
    lemma_ring_mul_add2(2 * x, u3, l2);
    lemma_ring_mul_add2(l1, l2, u3);
    lemma_ring_mul_assoc3(u3, sl, 1);
    assert((3 * u3 - 4 * u4) * l1 - (3 * u3 - 2 * u4) * l2 == u3 * (-sl) + n0);

    // Show cx00 == q_x * dx_r:
    lemma_ring_lin_scale(u3, sl, m0, dl2);
    lemma_ring_lin_scale(u3, -sl, n0, x);
    lemma_ring_lin_comb2(u3, sl * dl2, m0 * dl2, x * (-sl), x * n0);
    let in1 = sl * dl2 - x * (-sl);
    let in0 = m0 * dl2 - x * n0;
    lemma_ring_lin_scale(u3, in1, in0, sl);
    lemma_ring_lin_scale(u3, -(sl * sl), q0, dx_r);
    let cx00 = sl * ((2 * u4 * l1 - u3 * dl) * dl2 - x * ((3 * u3 - 4 * u4) * l1 - (3 * u3 - 2 * u4) * l2)) - 2 * x * x * x;
    assert(cx00 == q_x * dx_r);

    // Eq 3: factor dx_r
    lemma_ring_scale3(a, r2, 1);
    lemma_ring_scale3(2 * a, dx_r, dx_r);
    lemma_ring_scale3(2 * l2, dx_r, l2s);
    lemma_ring_scale3(l2, dx_r, 1);
    lemma_ring_mul_add2(2 * a * dx_r, 2 * l2 * l2s, dx_r);
    lemma_ring_lin_scale(u3, sl, a0, 2);
    lemma_ring_scale3(sl, 1, 1);
    lemma_ring_scale3(a0, 1, 1);
    lemma_ring_lin_scale(u3, 2 * sl, 2 * a0, dx_r);
    lemma_ring_scale3(sl, dx_r, 1);
    lemma_ring_scale3(a0, dx_r, 1);

    lemma_ring_mul_assoc3(cx1, -u3, dx_r);
    lemma_ring_mul_assoc3(cx1, u3, 1);
    lemma_ring_mul_assoc3(u3, cx1, 1);
    lemma_ring_scale3(q_x, dx_r, dl);
    lemma_ring_mul_add2(cx1 * (-u3), q_x * dl, dx_r);
    lemma_ring_lin_scale(u3, -(sl * sl), q0, dl);
    lemma_ring_lin_comb2(u3, -cx1, 0, (-(sl * sl)) * dl, q0 * dl);
    assert(2 * a * r2 - 2 * b0 * l2s == cx1 * t00 + cx00 * dl);

    // Eq 5: factor dx_r
    lemma_ring_scale3(2 * sl, b0, l2s);
    lemma_ring_scale3(2 * sl, l2, dx_r);
    lemma_ring_scale3(2 * sl * l2, dx_r, l2s);
    lemma_ring_mul_assoc3(-(2 * sl * l2 * l2s), dx_r, 1);
    lemma_ring_scale3(l2s, dx_r, dx_r);
    lemma_ring_scale3(l2s * dx_r, dx_r, 1);
    lemma_ring_mul_add2(-(2 * sl * l2 * l2s), 2 * l2s * dx_r, dx_r);

    lemma_ring_mul_assoc3(cx01, -u3, dx_r);
    lemma_ring_mul_assoc3(cx01, u3, 1);
    lemma_ring_mul_assoc3(u3, cx01, 1);
    lemma_ring_scale3(q_x, dx_r, t1);
    lemma_ring_mul_add2(cx01 * (-u3), q_x * t1, dx_r);
    lemma_ring_lin_scale(u3, -(sl * sl), q0, t1);
    lemma_ring_scale3(sl * sl, x, 1);
    lemma_ring_mul_assoc3(sl * sl, x, 1);
    assert((-(sl * sl)) * (-x) == cx01);
    lemma_ring_lin_comb2(u3, -cx01, 0, cx01, q0 * t1);
    lemma_ring_scale3(u3, 0, 1);
    assert(-(2 * sl * b0 * l2s) + 2 * (l2s * r2) == cx01 * t00 + cx00 * t1);

    // Eq 6: factor r2
    lemma_ring_scale3(a, a, r2);
    lemma_ring_sq2_ident(l2, dx_r);
    lemma_ring_scale3(b0, b0, l2s);
    lemma_ring_scale3(l2 * l2, r2, l2s);
    lemma_ring_mul_assoc3(dx_r - u4 - u3, l2s, r2);
    lemma_ring_mul_add2((a * a) * r2, ((l2 * l2) * l2s) * r2, 1);
    lemma_ring_mul_add2(a * a, (l2 * l2) * l2s, r2);
    lemma_ring_mul_add2(a * a - (l2 * l2) * l2s, (dx_r - u4 - u3) * l2s, r2);

    lemma_ring_binom_mul(u3, sl, a0, sl, a0);
    lemma_ring_sq2_ident(l1, x);
    lemma_ring_scale3(l1 * x, l1 * x, 1);
    assert(a0 * a0 == (l1 * l1) * l2s);
    assert(dx_r - u4 - u3 == u3 * (-2) + (dx_r + x));
    lemma_ring_const_mul(-2, u3);
    lemma_ring_const_mul(-2, l2s);
    lemma_ring_lin_scale(u3, -2, dx_r + x, l2s);
    lemma_ring_mul_add2(sl * a0 + a0 * sl, (-2) * l2s, u3);
    lemma_ring_mul_add2(l1 * l1, l2 * l2, l2s);
    lemma_ring_mul_add2(l1 * l1 - l2 * l2, dx_r + x, l2s);
    lemma_ring_scale3(l2s, 0, 1);

    lemma_ring_mul4_helpers(q_x, dx_r, -u3, dx_r);
    lemma_ring_const_mul(-1, u3);
    lemma_ring_const_mul(-1, -(sl * sl));
    lemma_ring_const_mul(-1, q0);
    lemma_ring_const_mul(0, -(sl * sl));
    lemma_ring_const_mul(0, q0);
    lemma_ring_const_mul(0, -1);
    lemma_ring_binom_mul(u3, -(sl * sl), q0, -1, 0);
    lemma_ring_scale3(sl * sl, 1, 1);
    lemma_ring_scale3(q0, 1, 1);
    assert(q_x * (-u3) == (u3 * (-1) + 0) * q_x) by {
        lemma_ring_mul_assoc3(q_x, -u3, 1);
        assert(u3 * (-1) + 0 == -u3);
    };
    lemma_ring_binom_mul(u3, -1, 0, -(sl * sl), q0);
    assert(a * a - (l2 * l2) * l2s + (dx_r - u4 - u3) * l2s == q_x * (-u3));
    assert(a * a * r2 - b0 * b0 * l2s + (dx_r - u4 - u3) * (l2s * r2) == cx00 * t00);
}

/// Curve-independent polynomial ring identity for generic Weierstrass associativity (x-coord).
#[verifier::rlimit(20)]
pub proof fn lemma_ring_assoc_generic_x(u1: int, u3: int, u4: int, w: int, l1: int, l2: int) -> (cx: int)
    ensures
        ({
            let z = l1 * l1 - u1 - u4;
            let u5 = l2 * l2 - z - u3;
            let t = (w * l1 + u1 * u4) - (w * l2 + u3 * u5);
            let dx_l = u3 - u4;
            let dy_l = w + l2 * u3 + l1 * u4;
            let dx_r = u5 - u1;
            let dy_r = -w - l2 * u5 - l1 * u1;
            let den_s = (dx_l * dx_l) * (dx_r * dx_r);
            ((dy_l * dy_l) * (dx_r * dx_r) - (u4 + u3) * den_s)
                - ((dy_r * dy_r) * (dx_l * dx_l) - (u1 + u5) * den_s)
                == cx * t
        }),
{
    let z = l1 * l1 - u1 - u4;
    let u5 = l2 * l2 - z - u3;
    let t = (w * l1 + u1 * u4) - (w * l2 + u3 * u5);
    let dx_l = u3 - u4;
    let dy_l = w + l2 * u3 + l1 * u4;
    let dx_r = u5 - u1;
    let dy_r = -w - l2 * u5 - l1 * u1;
    let sl = l1 + l2;
    let dl = l1 - l2;
    let dl2 = l1 * l1 - l2 * l2;
    let cx = sl
        * (w * (dx_l - dx_r) + u1 * dx_l * sl + (2 * u4 * l1 - u3 * dl) * dl2
            - dx_l * ((3 * u3 - 4 * u4) * l1 - (3 * u3 - 2 * u4) * l2))
        - 2 * dx_l * dx_l * dx_l;

    let a = l2 * u3 + l1 * u4;
    let b0 = l2 * dx_r;
    let b = u1 * sl + b0;
    let l2s = dx_l * dx_l;
    let r2 = dx_r * dx_r;
    let lr2 = l2s * r2;
    let t1 = -dx_l;
    let t00 = -u3 * dx_r;
    let t0 = u1 * t1 + t00;
    let cx1 = sl * (dx_l - dx_r);
    let cx01 = dx_l * (sl * sl);
    let cx00 = sl
        * ((2 * u4 * l1 - u3 * dl) * dl2
            - dx_l * ((3 * u3 - 4 * u4) * l1 - (3 * u3 - 2 * u4) * l2))
        - 2 * dx_l * dx_l * dx_l;
    let cx0 = u1 * cx01 + cx00;

    assert(dx_r == -dl2 - dx_l && u5 == u1 + dx_r);
    lemma_ring_mul_add2(u1, dx_r, l2);
    lemma_ring_mul_add2(l2, l1, u1);
    lemma_ring_mul_assoc3(u1, sl, 1);
    assert(dy_l == w + a && dy_r == -w - b);

    lemma_ring_mul_add2(l1, l2, w);
    lemma_ring_mul_add2(u1, dx_r, u3);
    assert(u1 * u4 - (u3 * u1 + u3 * dx_r) == u1 * (-(u3 - u4)) + (-u3 * dx_r))
        by (nonlinear_arith);
    assert(t == w * dl + t0);

    assert(sl * (u1 * dx_l * sl) == u1 * (dx_l * (sl * sl))) by (nonlinear_arith);
    lemma_ring_mul_assoc3(sl, w, dx_l - dx_r);
    lemma_ring_mul_assoc3(w, sl, dx_l - dx_r);
    lemma_ring_mul_add3(
        w * (dx_l - dx_r),
        u1 * dx_l * sl,
        (2 * u4 * l1 - u3 * dl) * dl2 - dx_l * ((3 * u3 - 4 * u4) * l1 - (3 * u3 - 2 * u4) * l2),
        sl,
    );
    assert(cx == w * cx1 + cx0);

    // Expand LHS_x and RHS_x in w:
    lemma_ring_sq_expand(w, a);
    lemma_ring_sq_expand(w, b);
    lemma_ring_mul_add3(w * w, w * (2 * a), a * a, r2);
    lemma_ring_mul_add3(w * w, w * (2 * b), b * b, l2s);
    lemma_ring_mul_assoc3(w, 2 * a, r2);
    lemma_ring_mul_assoc3(w, 2 * b, l2s);
    lemma_ring_mul_add2(r2, l2s, w * w);
    lemma_ring_mul_add2((2 * a) * r2, (2 * b) * l2s, w);
    assert((2 * a) * r2 == 2 * a * r2) by (nonlinear_arith);
    assert((2 * b) * l2s == 2 * b * l2s) by (nonlinear_arith);
    lemma_ring_mul_add2(u1 + u5, u4 + u3, lr2);
    lemma_ring_binom_mul(w, cx1, cx0, dl, t0);

    // Peel u1 from w^1 and w^0:
    lemma_ring_gx_leaves(u3, u4, l1, l2);

    // w^1: 2 * a * r2 - 2 * b * l2s == cx1 * t0 + cx0 * dl
    assert(2 * (u1 * sl + b0) * l2s == u1 * (2 * sl * l2s) + 2 * b0 * l2s) by (nonlinear_arith);
    lemma_ring_mul_add2(u1 * t1, t00, cx1);
    lemma_ring_mul_add2(u1 * cx01, cx00, dl);
    lemma_ring_mul_assoc3(cx1, u1, t1);
    lemma_ring_mul_assoc3(u1, cx1, t1);
    lemma_ring_mul_assoc3(u1, cx01, dl);
    lemma_ring_mul_add2(cx1 * t1, cx01 * dl, u1);
    lemma_ring_mul_assoc3(u1, cx1 * t1 + cx01 * dl, 1);
    assert(u1 * (-2 * sl * l2s) == -(u1 * (2 * sl * l2s))) by (nonlinear_arith);
    assert(2 * a * r2 - 2 * b * l2s == cx1 * t0 + cx0 * dl);

    // w^0: a * a * r2 - b * b * l2s + ((u1 + u5) - (u4 + u3)) * lr2 == cx0 * t0
    lemma_ring_binom_mul(u1, sl, b0, sl, b0);
    lemma_ring_mul_add3((u1 * u1) * (sl * sl), u1 * (sl * b0 + b0 * sl), b0 * b0, l2s);
    lemma_ring_mul_assoc3(u1 * u1, sl * sl, l2s);
    lemma_ring_mul_assoc3(u1, sl * b0 + b0 * sl, l2s);
    assert((sl * b0 + b0 * sl) * l2s == 2 * sl * b0 * l2s) by (nonlinear_arith);
    assert((u1 + u5) - (u4 + u3) == 2 * u1 + (dx_r - u4 - u3));
    lemma_ring_mul_add2(2 * u1, dx_r - u4 - u3, lr2);
    assert((2 * u1) * lr2 == u1 * (2 * lr2)) by (nonlinear_arith);
    lemma_ring_mul_add2(-(2 * sl * b0 * l2s), 2 * lr2, u1);
    lemma_ring_mul_assoc3(u1, -(2 * sl * b0 * l2s) + 2 * lr2, 1);
    assert(u1 * (-(2 * sl * b0 * l2s)) == -(u1 * (2 * sl * b0 * l2s))) by (nonlinear_arith);
    assert((u1 * u1) * (-((sl * sl) * l2s)) == -((u1 * u1) * ((sl * sl) * l2s))) by (nonlinear_arith);
    lemma_ring_binom_mul(u1, cx01, cx00, t1, t00);
    assert((a * a) * r2 == a * a * r2) by (nonlinear_arith);
    assert((b0 * b0) * l2s == b0 * b0 * l2s) by (nonlinear_arith);
    assert((b * b) * l2s == b * b * l2s) by (nonlinear_arith);
    assert(a * a * r2 - b * b * l2s + ((u1 + u5) - (u4 + u3)) * lr2 == cx0 * t0);

    cx
}

proof fn lemma_ring_gy_core(x: int, l1: int, l2: int)
    ensures
        ({
            let sl = l1 + l2;
            let dl = l1 - l2;
            let dl2 = l1 * l1 - l2 * l2;
            let dx_r = -dl2 - x;
            let a0 = -(l1 * x);
            let m0 = -(2 * l1 * x);
            let l2s = x * x;
            let cy1_0_0 = sl * (-l2 * dl2 + m0) - l2s;
            let al_1 = l2s - (sl * a0 + a0 * sl);
            let q_r = -(sl * sl + x);
            dl2 == sl * dl
                && dx_r * dx_r - 2 * sl * (l2 * dx_r) == dx_r * q_r
                && -((2 * x + dx_r) * sl) == sl * (-x) + (sl * sl) * dl
                && (-x) * sl + (-dx_r) * (2 * sl) == sl * (-dx_r) + (sl * sl) * dl
                && (-(x + 2 * dx_r)) * a0 + l2 * l2s == (sl * m0 - l2s) * dl
                && x * (-(sl * sl)) == (sl * sl) * (-x)
                && x * (-(2 * (sl * sl))) + (-2 * dx_r) * (sl * sl)
                    == (sl * sl) * (-dx_r) + (sl * sl) * (-x) + ((sl * sl) * sl) * dl
                && dx_r * q_r - 2 * a0 * sl + 2 * dx_r * (l1 * sl)
                    == -cy1_0_0 - ((sl * sl) * l1) * dl
                && dx_r * (-(sl * sl)) == -((sl * sl) * dx_r)
                && (-2 * x * l2) * sl + (al_1 - 2 * sl * (l2 * dx_r))
                    == -cy1_0_0 + ((sl * l2) * sl) * dl
                && (-2 * x * l2) * a0 - 2 * a0 * (l2 * dx_r) == ((sl * l2) * m0) * dl
                && (x * sl) * (-(sl * sl)) == ((sl * sl) * sl) * (-x)
                && (x * a0) * (-(sl * sl)) == ((sl * sl) * a0) * (-x)
                && sl * (-(sl * sl)) == -((sl * sl) * sl)
                && (x * sl) * q_r + sl * al_1 == -((sl * sl) * a0) + ((sl * l2) * sl) * (-x)
                && a0 * q_r + (l1 * x) * dx_r == -((sl * l2) * m0)
                && al_1 - l2s == -(sl * m0)
        }),
{
    let sl = l1 + l2;
    let dl = l1 - l2;
    let dl2 = l1 * l1 - l2 * l2;
    let dx_r = -dl2 - x;
    let a0 = -(l1 * x);
    let m0 = -(2 * l1 * x);
    let l2s = x * x;
    let cy1_0_0 = sl * (-l2 * dl2 + m0) - l2s;
    let al_1 = l2s - (sl * a0 + a0 * sl);
    let q_r = -(sl * sl + x);

    lemma_ring_l1_l2_core(l1, l2);

    // Useful m0 / a0 identities:
    lemma_ring_scale3(l1, x, 1);
    assert(m0 == 2 * a0);
    lemma_ring_mul_assoc3(2 * l1, x, 1);
    lemma_ring_mul_assoc3(x, 2 * l1, 1);
    assert(m0 == x * (-(2 * l1)));
    lemma_ring_mul_assoc3(l1, x, 1);
    lemma_ring_mul_assoc3(x, l1, 1);
    assert(a0 == x * (-l1));

    // 17 first (used below): al_1 - l2s == -(sl * m0)
    lemma_ring_mul_assoc3(sl, a0, 1);
    lemma_ring_scale3(sl, a0, 1);
    assert(sl * a0 + a0 * sl == sl * m0);
    assert(al_1 - l2s == -(sl * m0));
    assert(al_1 == l2s - sl * m0);

    // 1. dl2 == sl * dl (from lemma_ring_l1_l2_core)

    // 2. dx_r * dx_r - 2 * sl * (l2 * dx_r) == dx_r * q_r
    lemma_ring_scale3(2 * sl, l2, dx_r);
    lemma_ring_mul_assoc3(2 * sl * l2, dx_r, 1);
    lemma_ring_mul_add2(dx_r, 2 * sl * l2, dx_r);
    lemma_ring_mul_assoc3(dx_r, dx_r - 2 * sl * l2, 1);
    assert(dx_r - 2 * sl * l2 == q_r);
    assert(dx_r * dx_r - 2 * sl * (l2 * dx_r) == dx_r * q_r);

    // 3. -((2 * x + dx_r) * sl) == sl * (-x) + (sl * sl) * dl
    lemma_ring_mul_assoc3(2 * x + dx_r, sl, 1);
    assert(-(2 * x + dx_r) == (-x) + sl * dl);
    lemma_ring_mul_add2(-x, sl * dl, sl);
    lemma_ring_scale3(sl, sl, dl);
    assert(-((2 * x + dx_r) * sl) == sl * (-x) + (sl * sl) * dl);

    // 4. (-x) * sl + (-dx_r) * (2 * sl) == sl * (-dx_r) + (sl * sl) * dl
    lemma_ring_mul_assoc3(-x, sl, 1);
    lemma_ring_scale3(-dx_r, 2, sl);
    lemma_ring_mul_assoc3((-dx_r) * 2, sl, 1);
    lemma_ring_mul_add2(-x, (-dx_r) * 2, sl);
    assert(-x + (-dx_r) * 2 == (-dx_r) + sl * dl);
    lemma_ring_mul_add2(-dx_r, sl * dl, sl);
    assert((-x) * sl + (-dx_r) * (2 * sl) == sl * (-dx_r) + (sl * sl) * dl);

    // 5. (-(x + 2 * dx_r)) * a0 + l2 * l2s == (sl * m0 - l2s) * dl
    assert(-(x + 2 * dx_r) == x * 1 + 2 * dl2);
    assert(a0 == x * (-l1) + 0);
    lemma_ring_binom_mul(x, 1, 2 * dl2, -l1, 0);
    lemma_ring_scale3(2 * dl2, 0, 1);
    lemma_ring_mul_assoc3(l2, l2s, 1);
    lemma_ring_mul_add2(-l1, l2, l2s);
    assert(-l1 + l2 == -dl);
    lemma_ring_scale3(sl, x, -(2 * l1));
    lemma_ring_mul_assoc3(x, sl * (-(2 * l1)), 1);
    assert(sl * m0 - l2s == l2s * (-1) + x * (sl * (-(2 * l1))));
    lemma_ring_mul_add2(l2s * (-1), x * (sl * (-(2 * l1))), dl);
    lemma_ring_mul_assoc3(l2s, -1, dl);
    lemma_ring_mul_assoc3(x, sl * (-(2 * l1)), dl);
    assert((-(x + 2 * dx_r)) * a0 + l2 * l2s == (sl * m0 - l2s) * dl);

    // 6. x * (-(sl * sl)) == (sl * sl) * (-x)
    lemma_ring_mul_assoc3(x, sl * sl, 1);
    assert(x * (-(sl * sl)) == (sl * sl) * (-x));

    // 7. x * (-(2 * (sl * sl))) + (-2 * dx_r) * (sl * sl) == (sl * sl) * (-dx_r) + (sl * sl) * (-x) + ((sl * sl) * sl) * dl
    lemma_ring_mul_assoc3(x, 2, sl * sl);
    lemma_ring_mul_assoc3(x, 2 * (sl * sl), 1);
    lemma_ring_mul_assoc3(-(x * 2), sl * sl, 1);
    lemma_ring_mul_assoc3(-2 * dx_r, sl * sl, 1);
    lemma_ring_mul_add2(-(x * 2), -2 * dx_r, sl * sl);
    assert(-(x * 2) + (-2 * dx_r) == (-dx_r) + (-x) + sl * dl);
    lemma_ring_mul_add3(-dx_r, -x, sl * dl, sl * sl);
    lemma_ring_scale3(sl * sl, sl, dl);
    assert(x * (-(2 * (sl * sl))) + (-2 * dx_r) * (sl * sl) == (sl * sl) * (-dx_r) + (sl * sl) * (-x) + ((sl * sl) * sl) * dl);

    // 8. dx_r * q_r - 2 * a0 * sl + 2 * dx_r * (l1 * sl) == -cy1_0_0 - ((sl * sl) * l1) * dl
    lemma_ring_const_mul(-1, x);
    lemma_ring_const_mul(-1, -1);
    lemma_ring_const_mul(-1, -(sl * sl));
    lemma_ring_const_mul(-1, -dl2);
    lemma_ring_const_mul(1, l2s);
    assert(dx_r == x * (-1) + (-dl2) && q_r == x * (-1) + (-(sl * sl)));
    lemma_ring_binom_mul(x, -1, -dl2, -1, -(sl * sl));
    lemma_ring_scale3(1, sl * sl, 1);
    lemma_ring_scale3(dl2, 1, 1);
    lemma_ring_scale3(a0, sl, 1);
    lemma_ring_scale3(x, l1, sl);
    lemma_ring_scale3(2, x * (-l1), sl);
    lemma_ring_scale3(2 * x, l1, sl);
    lemma_ring_mul_assoc3(2 * x, l1 * sl, 1);
    assert(-(2 * a0 * sl) == (2 * x) * (l1 * sl));
    lemma_ring_mul_add2(2 * x, 2 * dx_r, l1 * sl);
    assert(2 * x + 2 * dx_r == -2 * dl2);
    lemma_ring_mul_add2(-l2 * dl2, m0, sl);
    lemma_ring_scale3(sl, x, -(2 * l1));
    assert(-cy1_0_0 == l2s - x * (sl * (-(2 * l1))) - sl * (-l2 * dl2));
    lemma_ring_mul_assoc3(x, -(sl * (-(2 * l1))), 1);
    assert(dx_r * q_r - 2 * a0 * sl + 2 * dx_r * (l1 * sl) == -cy1_0_0 - ((sl * sl) * l1) * dl);

    // 9. dx_r * (-(sl * sl)) == -((sl * sl) * dx_r)
    lemma_ring_mul_assoc3(dx_r, sl * sl, 1);
    assert(dx_r * (-(sl * sl)) == -((sl * sl) * dx_r));

    // 10. (-2 * x * l2) * sl + (al_1 - 2 * sl * (l2 * dx_r)) == -cy1_0_0 + ((sl * l2) * sl) * dl
    lemma_ring_scale3(-2 * x, l2, sl);
    lemma_ring_scale3(-2, x, l2 * sl);
    lemma_ring_mul_assoc3(l2, sl, 1);
    lemma_ring_scale3(-2, sl * l2, x);
    lemma_ring_scale3(2 * sl, l2, dx_r);
    lemma_ring_scale3(-2, sl * l2, dx_r);
    lemma_ring_mul_assoc3(2, (sl * l2) * dx_r, 1);
    lemma_ring_mul_assoc3(2 * sl, l2, 1);
    assert((-2 * x * l2) * sl == (-2 * (sl * l2)) * x);
    assert(-(2 * sl * (l2 * dx_r)) == (-2 * (sl * l2)) * dx_r);
    lemma_ring_mul_add2(x, dx_r, -2 * (sl * l2));
    lemma_ring_scale3(2 * (sl * l2), dl2, 1);
    lemma_ring_scale3(sl, l2, dl2);
    lemma_ring_scale3(2, sl * l2, dl2);
    lemma_ring_scale3(2 * sl, l2, dl2);
    assert((-2 * (sl * l2)) * (x + dx_r) == 2 * sl * l2 * dl2);
    assert((-2 * x * l2) * sl + (al_1 - 2 * sl * (l2 * dx_r)) == -cy1_0_0 + ((sl * l2) * sl) * dl);

    // 11. (-2 * x * l2) * a0 - 2 * a0 * (l2 * dx_r) == ((sl * l2) * m0) * dl
    lemma_ring_mul_assoc3(-2 * x * l2, a0, 1);
    lemma_ring_scale3(2, a0, l2 * dx_r);
    lemma_ring_mul_assoc3(a0, 2, l2 * dx_r);
    lemma_ring_mul_assoc3(a0, 2 * (l2 * dx_r), 1);
    lemma_ring_mul_add2(-2 * x * l2, 2 * (l2 * dx_r), a0);
    lemma_ring_scale3(-2, x, l2);
    lemma_ring_scale3(2, l2, x);
    lemma_ring_mul_assoc3(2, l2, dx_r);
    lemma_ring_mul_add2(-x, dx_r, 2 * l2);
    assert(-2 * x * l2 - 2 * (l2 * dx_r) == (2 * l2) * (-x - dx_r));
    assert(-x - dx_r == dl2);
    lemma_ring_scale3(sl * l2, 2, a0);
    lemma_ring_scale3((sl * l2) * 2, a0, dl);
    lemma_ring_mul_assoc3(sl * l2, 2, 1);
    lemma_ring_mul_assoc3(a0, (2 * (sl * l2)) * dl, 1);
    assert((-2 * x * l2) * a0 - 2 * a0 * (l2 * dx_r) == ((sl * l2) * m0) * dl);

    // 12, 13, 14:
    lemma_ring_scale3(x, sl, sl * sl);
    lemma_ring_mul_assoc3(x * sl, sl * sl, 1);
    lemma_ring_mul_assoc3((sl * sl) * sl, x, 1);
    lemma_ring_mul_assoc3(sl, sl * sl, 1);
    assert((x * sl) * (-(sl * sl)) == ((sl * sl) * sl) * (-x));

    lemma_ring_scale3(x, a0, sl * sl);
    lemma_ring_mul_assoc3(x * a0, sl * sl, 1);
    lemma_ring_mul_assoc3((sl * sl) * a0, x, 1);
    lemma_ring_mul_assoc3(a0, sl * sl, 1);
    assert((x * a0) * (-(sl * sl)) == ((sl * sl) * a0) * (-x));
    assert(sl * (-(sl * sl)) == -((sl * sl) * sl));

    // 15. (x * sl) * q_r + sl * al_1 == -((sl * sl) * a0) + ((sl * l2) * sl) * (-x)
    assert(q_r == -(sl * sl) - x);
    lemma_ring_mul_add2(-(sl * sl), x, x * sl);
    lemma_ring_scale3(x, sl, x);
    lemma_ring_mul_assoc3(sl, l2s, 1);
    lemma_ring_mul_add2(l2s, sl * m0, sl);
    lemma_ring_scale3(sl, sl, m0);
    lemma_ring_scale3(sl * sl, x, 2 * l1);
    lemma_ring_scale3(x, sl * sl, 2 * l1);
    lemma_ring_scale3(sl * sl, l1, 1);
    lemma_ring_mul_assoc3(x, 2 * (sl * sl) * l1, 1);
    assert(-((sl * sl) * m0) == x * (2 * (sl * sl) * l1));
    lemma_ring_scale3(x, sl, sl * sl);
    lemma_ring_mul_assoc3(x, sl * (sl * sl), 1);
    lemma_ring_mul_add2(-(sl * (sl * sl)), 2 * (sl * sl) * l1, x);
    lemma_ring_scale3(sl * sl, x, l1);
    lemma_ring_scale3(x, sl * sl, l1);
    lemma_ring_mul_assoc3(x, (sl * sl) * l1, 1);
    assert(-((sl * sl) * a0) == x * ((sl * sl) * l1));
    lemma_ring_mul_assoc3((sl * l2) * sl, x, 1);
    lemma_ring_mul_assoc3(x, (sl * l2) * sl, 1);
    lemma_ring_mul_add2((sl * sl) * l1, (sl * l2) * sl, x);
    assert((x * sl) * q_r + sl * al_1 == -((sl * sl) * a0) + ((sl * l2) * sl) * (-x));

    // 16. a0 * q_r + (l1 * x) * dx_r == -((sl * l2) * m0)
    lemma_ring_mul_assoc3(l1 * x, q_r, 1);
    lemma_ring_mul_add2(-q_r, dx_r, l1 * x);
    assert(-q_r + dx_r == sl * sl - dl2);
    lemma_ring_scale3(sl * l2, 2, l1 * x);
    lemma_ring_mul_assoc3(sl * l2, 2 * l1 * x, 1);
    lemma_ring_scale3(l1, x, 1);
    lemma_ring_mul_assoc3(2, sl * l2, 1);
    lemma_ring_mul_assoc3(l1 * x, 2 * (sl * l2), 1);
    assert(a0 * q_r + (l1 * x) * dx_r == -((sl * l2) * m0));
}

proof fn lemma_ring_gy_leaves(u3: int, u4: int, l1: int, l2: int)
    ensures
        ({
            let dx_l = u3 - u4;
            let sl = l1 + l2;
            let dl = l1 - l2;
            let dl2 = l1 * l1 - l2 * l2;
            let dx_r = -dl2 - dx_l;
            let a = l2 * u3 + l1 * u4;
            let b0 = l2 * dx_r;
            let l2s = dx_l * dx_l;
            let r2 = dx_r * dx_r;
            let lr2 = l2s * r2;
            let t1 = -dx_l;
            let t00 = -u3 * dx_r;
            let cy1_1 = sl * sl;
            let cy1_0 = sl * (-l2 * dl2 + 2 * u4 * l1 - u3 * dl) - l2s;
            let cy0_1 = (sl * sl) * a;
            let cy0_0 = sl * l2 * (u3 * dl - 2 * u4 * l1) * (dl2 + dx_l);
            let ar2 = -(sl * sl);
            let ar1 = r2 - 2 * sl * b0;
            let ar0 = l2 * l2 * r2 - b0 * b0;
            let al_val = (u3 + l1 * l1) * l2s - a * a;
            (-dx_l) + (-dx_r) == sl * dl
                && -((2 * dx_l + dx_r) * sl) == sl * t1 + cy1_1 * dl
                && (-dx_l * (a + 2 * b0) - dx_r * (b0 + 2 * a)) == sl * t00 + cy1_0 * dl
                && dx_l * ar2 == cy1_1 * t1
                && (dx_l * (ar1 - 2 * a * sl) - 2 * dx_r * a * sl) == cy1_1 * t00 + cy1_0 * t1 + cy0_1 * dl
                && (dx_l * (ar0 - 2 * a * b0) + dx_r * (al_val - 2 * a * b0)) == cy1_0 * t00 + cy0_0 * dl
                && (dx_l * a) * ar2 == cy0_1 * t1
                && ((dx_l * a) * ar1 + dx_r * sl * al_val + l1 * lr2) == cy0_1 * t00 + cy0_0 * t1
                && ((dx_l * a) * ar0 + dx_r * b0 * al_val - l2 * u3 * lr2) == cy0_0 * t00
        }),
{
    let x = u3 - u4;
    let sl = l1 + l2;
    let dl = l1 - l2;
    let dl2 = l1 * l1 - l2 * l2;
    let dx_r = -dl2 - x;
    let a = l2 * u3 + l1 * u4;
    let b0 = l2 * dx_r;
    let l2s = x * x;
    let r2 = dx_r * dx_r;
    let lr2 = l2s * r2;
    let t1 = -x;
    let t00 = -u3 * dx_r;
    let a0 = -(l1 * x);
    let m0 = -(2 * l1 * x);
    let cy1_1 = sl * sl;
    let cy1_0_0 = sl * (-l2 * dl2 + m0) - l2s;
    let cy1_0 = sl * (-l2 * dl2 + 2 * u4 * l1 - u3 * dl) - l2s;
    let cy0_1 = (sl * sl) * a;
    let cy0_0 = sl * l2 * (u3 * dl - 2 * u4 * l1) * (dl2 + x);
    let ar2 = -(sl * sl);
    let q_r = -(sl * sl + x);
    let ar1 = r2 - 2 * sl * b0;
    let ar0 = l2 * l2 * r2 - b0 * b0;
    let al_1 = l2s - (sl * a0 + a0 * sl);
    let q_l = u3 * (-(sl * sl)) + al_1;
    let al_val = (u3 + l1 * l1) * l2s - a * a;

    lemma_ring_gy_core(x, l1, l2);

    // Eliminate u4 = u3 - x linearly:
    assert(u4 == u3 - x);
    lemma_ring_mul_add2(u3, x, l1);
    lemma_ring_mul_add2(l2, l1, u3);
    lemma_ring_mul_assoc3(u3, sl, 1);
    assert(a == u3 * sl + a0);

    assert(2 * u4 == 2 * u3 - 2 * x);
    lemma_ring_mul_add2(2 * u3, 2 * x, l1);
    lemma_ring_mul_assoc3(2, u3, l1);
    lemma_ring_mul_assoc3(u3, 2, l1);
    lemma_ring_mul_assoc3(2, x, l1);
    lemma_ring_mul_assoc3(x, l1, 1);
    lemma_ring_scale3(l1, x, 1);
    lemma_ring_mul_add2(2 * l1, dl, u3);
    let m_u = u3 * sl + m0;
    assert(2 * u4 * l1 - u3 * dl == m_u);
    assert(u3 * dl - 2 * u4 * l1 == -m_u);
    assert(dl2 + x == -dx_r);

    // Express cy1_0, cy0_1, cy0_0, ar0, al_val:
    assert(-l2 * dl2 + 2 * u4 * l1 - u3 * dl == u3 * sl + (-l2 * dl2 + m0));
    lemma_ring_lin_scale(u3, sl, -l2 * dl2 + m0, sl);
    assert(cy1_0 == u3 * cy1_1 + cy1_0_0);

    lemma_ring_lin_scale(u3, sl, a0, cy1_1);
    assert(cy0_1 == u3 * (cy1_1 * sl) + cy1_1 * a0);

    let sl2 = sl * l2;
    lemma_ring_mul_assoc3(sl2, m_u, 1);
    lemma_ring_scale3(sl2 * m_u, dx_r, 1);
    assert(cy0_0 == (sl2 * m_u) * dx_r);
    lemma_ring_lin_scale(u3, sl, m0, sl2);
    assert(sl2 * m_u == u3 * (sl2 * sl) + sl2 * m0);

    lemma_ring_sq2_ident(l2, dx_r);
    lemma_ring_scale3(l2, l2, r2);
    assert(ar0 == 0);

    lemma_ring_mul_add2(u3, l1 * l1, l2s);
    lemma_ring_binom_mul(u3, sl, a0, sl, a0);
    lemma_ring_sq2_ident(l1, x);
    lemma_ring_scale3(l1 * x, l1 * x, 1);
    assert(a0 * a0 == (l1 * l1) * l2s);
    lemma_ring_mul_assoc3(u3, l2s, 1);
    lemma_ring_mul_add2(l2s, sl * a0 + a0 * sl, u3);
    lemma_ring_mul_assoc3(u3 * u3, cy1_1, 1);
    assert(al_val == (u3 * u3) * ar2 + u3 * al_1);
    lemma_ring_lin_scale(u3, ar2, al_1, u3);
    lemma_ring_mul_assoc3(u3, u3, ar2);
    assert(al_val == u3 * q_l);

    // Eq 1 & Eq 2 & Eq 4:
    assert((-x) + (-dx_r) == sl * dl);
    assert(-((2 * x + dx_r) * sl) == sl * t1 + cy1_1 * dl);
    assert(x * ar2 == cy1_1 * t1);

    // Eq 3: (-x * (a + 2 * b0) - dx_r * (b0 + 2 * a)) == sl * t00 + cy1_0 * dl
    lemma_ring_mul_assoc3(dx_r, b0 + 2 * a, 1);
    assert(-x * (a + 2 * b0) - dx_r * (b0 + 2 * a) == (-x) * (a + 2 * b0) + (-dx_r) * (b0 + 2 * a));
    lemma_ring_lin_scale(u3, sl, a0 + 2 * b0, -x);
    lemma_ring_lin_scale(u3, sl, a0, 2);
    lemma_ring_scale3(sl, 1, 1);
    lemma_ring_scale3(a0, 1, 1);
    lemma_ring_lin_scale(u3, 2 * sl, b0 + 2 * a0, -dx_r);
    lemma_ring_lin_comb2(u3, (-x) * sl, (-x) * (a0 + 2 * b0), (-dx_r) * (2 * sl), (-dx_r) * (b0 + 2 * a0));

    lemma_ring_mul_add2(a0, 2 * b0, -x);
    lemma_ring_mul_add2(b0, 2 * a0, -dx_r);
    lemma_ring_scale3(dx_r, a0, 1);
    lemma_ring_mul_assoc3(-dx_r, 2, a0);
    assert((-dx_r) * (2 * a0) == (-2 * dx_r) * a0) by {
        lemma_ring_mul_assoc3(dx_r, 2, 1);
        lemma_ring_scale3(dx_r, 1, 1);
    };
    lemma_ring_mul_add2(-x, -2 * dx_r, a0);
    assert(-x + (-2 * dx_r) == -(x + 2 * dx_r));

    lemma_ring_scale3(x, b0, 1);
    lemma_ring_mul_assoc3(-x, 2, b0);
    assert((-x) * (2 * b0) == (-2 * x) * b0) by {
        lemma_ring_mul_assoc3(x, 2, 1);
        lemma_ring_scale3(x, 1, 1);
    };
    lemma_ring_mul_add2(-2 * x, -dx_r, b0);
    assert(-2 * x + (-dx_r) == -(2 * x + dx_r));
    lemma_ring_scale3(2 * x + dx_r, l2, dx_r);
    lemma_ring_mul_assoc3(l2, (2 * x + dx_r) * dx_r, 1);
    lemma_ring_sq2_ident(x, dx_r);
    assert(-x - dx_r == dl2);
    lemma_ring_mul_add2(dl2 * dl2, l2s, -l2);
    lemma_ring_mul_assoc3(l2, dl2 * dl2, 1);
    lemma_ring_mul_assoc3(l2, l2s, 1);
    assert((-(2 * x + dx_r)) * b0 == -(l2 * (dl2 * dl2)) + l2 * l2s);

    assert(cy1_0_0 == sl * (-l2 * dl2) + (sl * m0 - l2s)) by {
        lemma_ring_mul_add2(-l2 * dl2, m0, sl);
    };
    lemma_ring_mul_add2(sl * (-l2 * dl2), sl * m0 - l2s, dl);
    lemma_ring_scale3(sl, -l2 * dl2, dl);
    lemma_ring_scale3(-l2, dl2, dl2);
    lemma_ring_mul_assoc3(l2, dl2 * dl2, 1);
    assert((sl * (-l2 * dl2)) * dl == -(l2 * (dl2 * dl2)));

    lemma_ring_scale3(sl, u3, dx_r);
    lemma_ring_scale3(u3, sl, dx_r);
    lemma_ring_mul_assoc3(sl, -u3, dx_r);
    lemma_ring_mul_assoc3(sl, u3, 1);
    lemma_ring_mul_assoc3(u3, sl, dx_r);
    lemma_ring_mul_assoc3(sl, dx_r, 1);
    assert(sl * t00 == u3 * (sl * (-dx_r)));
    lemma_ring_lin_scale(u3, cy1_1, cy1_0_0, dl);
    lemma_ring_lin_comb2(u3, sl * (-dx_r), 0, cy1_1 * dl, cy1_0_0 * dl);
    assert((-x * (a + 2 * b0) - dx_r * (b0 + 2 * a)) == sl * t00 + cy1_0 * dl);

    // Eq 5: (x * (ar1 - 2 * a * sl) - 2 * dx_r * a * sl) == cy1_1 * t00 + cy1_0 * t1 + cy0_1 * dl
    lemma_ring_lin_scale(u3, 2 * sl, 2 * a0, sl);
    lemma_ring_scale3(sl, sl, 1);
    lemma_ring_scale3(a0, sl, 1);
    assert(2 * a * sl == u3 * (2 * cy1_1) + 2 * a0 * sl);
    lemma_ring_mul_assoc3(u3, 2 * cy1_1, 1);
    assert(ar1 - 2 * a * sl == u3 * (-(2 * cy1_1)) + (ar1 - 2 * a0 * sl));
    lemma_ring_lin_scale(u3, -(2 * cy1_1), ar1 - 2 * a0 * sl, x);
    lemma_ring_lin_scale(u3, cy1_1, a0 * sl, -2 * dx_r);
    lemma_ring_mul_assoc3(2 * dx_r, a, sl);
    lemma_ring_mul_assoc3(2 * dx_r, a * sl, 1);
    lemma_ring_scale3(dx_r, a * sl, 1);
    lemma_ring_scale3(dx_r, a, sl);
    lemma_ring_lin_scale(u3, sl, a0, sl);
    assert(-(2 * dx_r * a * sl) == (-2 * dx_r) * (u3 * cy1_1 + a0 * sl));
    lemma_ring_lin_comb2(u3, x * (-(2 * cy1_1)), x * (ar1 - 2 * a0 * sl), (-2 * dx_r) * cy1_1, (-2 * dx_r) * (a0 * sl));

    lemma_ring_scale3(l1, x, sl);
    lemma_ring_mul_assoc3(l1 * x, sl, 1);
    lemma_ring_scale3(-2 * dx_r, x, l1 * sl);
    lemma_ring_scale3(dx_r, x, l1 * sl);
    lemma_ring_scale3(dx_r, l1 * sl, 1);
    assert((-2 * dx_r) * (a0 * sl) == x * (2 * dx_r * (l1 * sl))) by {
        lemma_ring_mul_assoc3(-2 * dx_r, -(l1 * x * sl), 1);
        lemma_ring_scale3(2 * dx_r, l1 * x * sl, 1);
        lemma_ring_scale3(l1, x, 1);
        lemma_ring_mul_assoc3(2 * dx_r, x, l1 * sl);
        lemma_ring_mul_assoc3(x, 2 * dx_r, l1 * sl);
    };
    lemma_ring_mul_add2(ar1 - 2 * a0 * sl, 2 * dx_r * (l1 * sl), x);

    lemma_ring_scale3(cy1_1, u3, dx_r);
    lemma_ring_scale3(u3, cy1_1, dx_r);
    lemma_ring_mul_assoc3(cy1_1, -u3, dx_r);
    lemma_ring_mul_assoc3(cy1_1, u3, 1);
    lemma_ring_mul_assoc3(u3, cy1_1, dx_r);
    lemma_ring_mul_assoc3(cy1_1, dx_r, 1);
    assert(cy1_1 * t00 == u3 * (cy1_1 * (-dx_r)));
    lemma_ring_lin_scale(u3, cy1_1, cy1_0_0, t1);
    lemma_ring_lin_scale(u3, cy1_1 * sl, cy1_1 * a0, dl);
    lemma_ring_lin_comb2(u3, cy1_1 * (-dx_r), 0, cy1_1 * t1, cy1_0_0 * t1);
    lemma_ring_lin_comb2(u3, cy1_1 * (-dx_r) + cy1_1 * t1, cy1_0_0 * t1, (cy1_1 * sl) * dl, (cy1_1 * a0) * dl);
    lemma_ring_mul_assoc3(cy1_0_0, x, 1);
    lemma_ring_mul_assoc3(x, cy1_0_0, 1);
    assert(cy1_0_0 * (-x) == x * (-cy1_0_0));
    lemma_ring_scale3(cy1_1, l1, x);
    lemma_ring_mul_assoc3(cy1_1, a0, dl);
    lemma_ring_scale3(cy1_1 * l1, x, dl);
    lemma_ring_mul_assoc3(x, (cy1_1 * l1) * dl, 1);
    assert((cy1_1 * a0) * dl == x * (-((cy1_1 * l1) * dl))) by {
        lemma_ring_mul_assoc3(cy1_1, l1 * x, 1);
        lemma_ring_mul_assoc3((cy1_1 * l1) * x, dl, 1);
    };
    lemma_ring_mul_add2(-cy1_0_0, (cy1_1 * l1) * dl, x);
    assert((x * (ar1 - 2 * a * sl) - 2 * dx_r * a * sl) == cy1_1 * t00 + cy1_0 * t1 + cy0_1 * dl);

    // Eq 6: factor dx_r
    assert(ar0 - 2 * a * b0 == -(2 * a * b0));
    assert(x * (-(2 * a * b0)) == ((-2 * x * l2) * a) * dx_r) by {
        lemma_ring_mul_assoc3(2 * a, l2, dx_r);
        lemma_ring_scale3(a, l2, 1);
        lemma_ring_mul_assoc3(x, ((2 * a) * l2) * dx_r, 1);
        lemma_ring_mul_assoc3(x, (2 * a) * l2, dx_r);
        lemma_ring_scale3(x, a * l2, 1);
        lemma_ring_scale3(x, a, l2);
        lemma_ring_scale3(x * l2, a, 1);
        lemma_ring_scale3(x, l2, 1);
        lemma_ring_mul_assoc3((-2 * x * l2) * a, dx_r, 1);
        lemma_ring_mul_assoc3(2 * ((x * l2) * a), dx_r, 1);
    };
    lemma_ring_mul_assoc3(dx_r, al_val - 2 * a * b0, 1);
    lemma_ring_mul_add2((-2 * x * l2) * a, al_val - 2 * a * b0, dx_r);

    lemma_ring_lin_scale(u3, sl, a0, -2 * x * l2);
    lemma_ring_lin_scale(u3, 2 * sl, 2 * a0, b0);
    lemma_ring_scale3(a, b0, 1);
    lemma_ring_scale3(sl, b0, 1);
    lemma_ring_scale3(a0, b0, 1);
    lemma_ring_mul_add2(al_1, 2 * sl * b0, u3);
    assert(al_val - 2 * a * b0 == (u3 * u3) * ar2 + u3 * (al_1 - 2 * sl * b0) + (-2 * a0 * b0));
    lemma_ring_lin_comb2(u3, (-2 * x * l2) * sl, (-2 * x * l2) * a0, al_1 - 2 * sl * b0, -2 * a0 * b0);

    lemma_ring_mul_assoc3(cy1_0, -u3, dx_r);
    lemma_ring_scale3(sl2 * m_u, dx_r, dl);
    lemma_ring_mul_add2(cy1_0 * (-u3), (sl2 * m_u) * dl, dx_r);
    lemma_ring_const_mul(-1, u3);
    lemma_ring_const_mul(-1, cy1_1);
    lemma_ring_const_mul(-1, cy1_0_0);
    lemma_ring_const_mul(0, cy1_1);
    lemma_ring_const_mul(0, cy1_0_0);
    lemma_ring_const_mul(0, u3);
    assert(cy1_0 * (-u3) == (u3 * (-1) + 0) * cy1_0) by {
        lemma_ring_mul_assoc3(cy1_0, -u3, 1);
    };
    lemma_ring_binom_mul(u3, -1, 0, cy1_1, cy1_0_0);
    lemma_ring_scale3(cy1_1, 1, 1);
    lemma_ring_scale3(cy1_0_0, 1, 1);
    lemma_ring_lin_scale(u3, sl2 * sl, sl2 * m0, dl);
    lemma_ring_lin_comb2(u3, -cy1_0_0, 0, (sl2 * sl) * dl, (sl2 * m0) * dl);
    assert((x * (ar0 - 2 * a * b0) + dx_r * (al_val - 2 * a * b0)) == cy1_0 * t00 + cy0_0 * dl);

    // Eq 7: (x * a) * ar2 == cy0_1 * t1
    lemma_ring_lin_scale(u3, sl, a0, x);
    lemma_ring_lin_scale(u3, x * sl, x * a0, ar2);
    lemma_ring_lin_scale(u3, cy1_1 * sl, cy1_1 * a0, t1);
    assert((x * a) * ar2 == cy0_1 * t1);

    // Eq 8: factor dx_r
    lemma_ring_scale3(x * a, dx_r, q_r);
    lemma_ring_scale3(dx_r, sl, al_val);
    lemma_ring_mul_assoc3(dx_r, sl * al_val, 1);
    lemma_ring_scale3(l1, l2s, r2);
    lemma_ring_scale3(l1 * l2s, dx_r, dx_r);
    lemma_ring_mul_add3((x * a) * q_r, sl * al_val, (l1 * l2s) * dx_r, dx_r);

    lemma_ring_lin_scale(u3, x * sl, x * a0, q_r);
    lemma_ring_mul_add2((u3 * u3) * ar2, u3 * al_1, sl);
    lemma_ring_mul_assoc3(sl, u3 * u3, ar2);
    lemma_ring_mul_assoc3(u3 * u3, sl, ar2);
    lemma_ring_mul_assoc3(sl, u3, al_1);
    lemma_ring_mul_assoc3(u3, sl, al_1);
    lemma_ring_lin_comb2(u3, (x * sl) * q_r, (x * a0) * q_r, sl * al_1, (l1 * l2s) * dx_r);

    lemma_ring_mul_assoc3(cy0_1, -u3, dx_r);
    lemma_ring_scale3(sl2 * m_u, dx_r, t1);
    lemma_ring_mul_add2(cy0_1 * (-u3), (sl2 * m_u) * t1, dx_r);
    assert(cy0_1 * (-u3) == (u3 * (-1) + 0) * cy0_1) by {
        lemma_ring_mul_assoc3(cy0_1, -u3, 1);
    };
    lemma_ring_binom_mul(u3, -1, 0, cy1_1 * sl, cy1_1 * a0);
    lemma_ring_scale3(cy1_1 * sl, 1, 1);
    lemma_ring_scale3(cy1_1 * a0, 1, 1);
    lemma_ring_lin_scale(u3, sl2 * sl, sl2 * m0, t1);
    lemma_ring_lin_comb2(u3, -(cy1_1 * a0), 0, (sl2 * sl) * t1, (sl2 * m0) * t1);

    lemma_ring_mul_assoc3(x, a0, q_r);
    lemma_ring_scale3(l1, x, x);
    lemma_ring_mul_assoc3(x, l1 * x, dx_r);
    lemma_ring_mul_add2(a0 * q_r, (l1 * x) * dx_r, x);
    lemma_ring_mul_assoc3(sl2 * m0, x, 1);
    lemma_ring_mul_assoc3(x, sl2 * m0, 1);
    assert((x * a0) * q_r + (l1 * l2s) * dx_r == (sl2 * m0) * t1);
    assert(((x * a) * ar1 + dx_r * sl * al_val + l1 * lr2) == cy0_1 * t00 + cy0_0 * t1);

    // Eq 9: factor l2 * u3 * r2
    lemma_ring_scale3(x * a, 0, 1);
    let ku = l2 * u3 * r2;
    lemma_ring_scale3(l2, u3, r2);
    assert(dx_r * b0 * al_val == q_l * ku) by {
        lemma_ring_scale3(dx_r, l2, dx_r);
        lemma_ring_mul_assoc3(dx_r, l2, dx_r);
        assert(dx_r * b0 == l2 * r2);
        lemma_ring_mul_assoc3(u3, q_l, 1);
        lemma_ring_mul4_helpers(q_l, u3, dx_r, b0);
        lemma_ring_mul_assoc3(dx_r * b0, al_val, 1);
        lemma_ring_scale3(u3, l2, r2);
        lemma_ring_mul_assoc3(l2, u3, r2);
    };
    assert(l2 * u3 * lr2 == l2s * ku) by {
        lemma_ring_scale3(l2 * u3, l2s, r2);
        lemma_ring_mul_assoc3(l2s, ku, 1);
    };
    lemma_ring_mul_add2(q_l, l2s, ku);

    lemma_ring_mul4_helpers(sl2 * m_u, dx_r, -u3, dx_r);
    assert(cy0_0 * t00 == (-(sl * m_u)) * ku) by {
        lemma_ring_scale3(sl, l2, m_u);
        lemma_ring_scale3(sl * m_u, l2, u3);
        lemma_ring_mul_assoc3((sl * m_u) * (l2 * u3), r2, 1);
        lemma_ring_mul_assoc3(sl * m_u, l2 * u3, r2);
        lemma_ring_mul_assoc3(sl * m_u, ku, 1);
    };
    lemma_ring_lin_scale(u3, sl, m0, -sl);
    assert((-sl) * sl == ar2 && (-sl) * m0 == -(sl * m0)) by {
        lemma_ring_mul_assoc3(sl, sl, 1);
        lemma_ring_mul_assoc3(sl, m0, 1);
    };
    assert(-(sl * m_u) == (-sl) * m_u) by {
        lemma_ring_mul_assoc3(sl, m_u, 1);
    };
    assert(q_l - l2s == -(sl * m_u));
    assert(((x * a) * ar0 + dx_r * b0 * al_val - l2 * u3 * lr2) == cy0_0 * t00);
}

/// Curve-independent polynomial ring identity for generic Weierstrass associativity (y-coord).
#[verifier::rlimit(30)]
pub proof fn lemma_ring_assoc_generic_y(u1: int, u3: int, u4: int, w: int, l1: int, l2: int) -> (cy: int)
    ensures
        ({
            let z = l1 * l1 - u1 - u4;
            let u5 = l2 * l2 - z - u3;
            let t = (w * l1 + u1 * u4) - (w * l2 + u3 * u5);
            let dx_l = u3 - u4;
            let dy_l = w + l2 * u3 + l1 * u4;
            let dx_r = u5 - u1;
            let dy_r = -w - l2 * u5 - l1 * u1;
            let den_s = (dx_l * dx_l) * (dx_r * dx_r);
            dy_l * dx_l * ((u1 + l2 * l2) * (dx_r * dx_r) - dy_r * dy_r)
                - dy_r * dx_r * ((u3 + l1 * l1) * (dx_l * dx_l) - dy_l * dy_l)
                + (l1 * u1 - l2 * u3) * den_s
                == cy * t
        }),
{
    let z = l1 * l1 - u1 - u4;
    let u5 = l2 * l2 - z - u3;
    let t = (w * l1 + u1 * u4) - (w * l2 + u3 * u5);
    let dx_l = u3 - u4;
    let dy_l = w + l2 * u3 + l1 * u4;
    let dx_r = u5 - u1;
    let dy_r = -w - l2 * u5 - l1 * u1;
    let sl = l1 + l2;
    let dl = l1 - l2;
    let dl2 = l1 * l1 - l2 * l2;
    let cy = sl
        * (w * (w - l2 * dl2 + 2 * u4 * l1 - u3 * dl + u1 * sl)
            + l2 * (u3 * dl - 2 * u4 * l1) * (dl2 + dx_l)
            + u1 * sl * (u4 * l1 + u3 * l2))
        - w * dx_l * dx_l;

    let a = l2 * u3 + l1 * u4;
    let b0 = l2 * dx_r;
    let b = u1 * sl + b0;
    let l2s = dx_l * dx_l;
    let r2 = dx_r * dx_r;
    let lr2 = l2s * r2;
    let t1 = -dx_l;
    let t00 = -u3 * dx_r;
    let t0 = u1 * t1 + t00;

    assert(dx_r == -dl2 - dx_l && u5 == u1 + dx_r);
    lemma_ring_mul_add2(u1, dx_r, l2);
    lemma_ring_mul_add2(l2, l1, u1);
    lemma_ring_mul_assoc3(u1, sl, 1);
    assert(dy_l == w + a && dy_r == -w - b);

    lemma_ring_mul_add2(l1, l2, w);
    lemma_ring_mul_add2(u1, dx_r, u3);
    assert(u1 * u4 - (u3 * u1 + u3 * dx_r) == u1 * (-(u3 - u4)) + (-u3 * dx_r))
        by (nonlinear_arith);
    assert(t == w * dl + t0);

    let cy1_1 = sl * sl;
    let cy1_0 = sl * (-l2 * dl2 + 2 * u4 * l1 - u3 * dl) - l2s;
    let cy1 = u1 * cy1_1 + cy1_0;
    let cy0_1 = (sl * sl) * a;
    let cy0_0 = sl * l2 * (u3 * dl - 2 * u4 * l1) * (dl2 + dx_l);
    let cy0 = u1 * cy0_1 + cy0_0;

    let w_inner0 = -l2 * dl2 + 2 * u4 * l1 - u3 * dl;
    let w_inner = w_inner0 + u1 * sl;
    lemma_ring_mul_assoc3(l2, dl2, 1);
    assert(w - l2 * dl2 + 2 * u4 * l1 - u3 * dl + u1 * sl == w + w_inner);
    let cy0_mid = u3 * dl - 2 * u4 * l1;
    let cy0_end = dl2 + dx_l;
    lemma_ring_mul_add2(w, w_inner, w);
    lemma_ring_mul_add3(w * (w + w_inner), l2 * cy0_mid * cy0_end, u1 * sl * (u4 * l1 + u3 * l2), sl);
    lemma_ring_mul_add2(w * w, w * w_inner, sl);
    assert(sl * (w * w) == (w * w) * sl) by (nonlinear_arith);
    lemma_ring_mul_assoc3(w, dx_l, dx_l);
    assert(sl * (w * w_inner) - w * l2s == w * (sl * w_inner - l2s)) by (nonlinear_arith);
    lemma_ring_mul_add2(w_inner0, u1 * sl, sl);
    assert(sl * (u1 * sl) == u1 * (sl * sl)) by (nonlinear_arith);
    assert(sl * w_inner - l2s == cy1);
    assert(u4 * l1 + u3 * l2 == a);
    assert(sl * (u1 * sl * a) == u1 * ((sl * sl) * a)) by (nonlinear_arith);
    assert(sl * (l2 * cy0_mid * cy0_end) == sl * l2 * cy0_mid * cy0_end) by (nonlinear_arith);
    assert(cy == (w * w) * sl + w * cy1 + cy0);

    // Expand LHS_y and RHS_y in w:
    let ar_val = (u1 + l2 * l2) * r2 - b * b;
    let al_val = (u3 + l1 * l1) * l2s - a * a;
    lemma_ring_sq_expand(w, b);
    lemma_ring_sq_expand(w, a);
    assert((-1) * (w * w) == -(w * w)) by (nonlinear_arith);
    assert((w * w) * (-1) == -(w * w)) by (nonlinear_arith);
    assert(w * (-2 * b) == -(w * (2 * b))) by (nonlinear_arith);
    assert(w * (-2 * a) == -(w * (2 * a))) by (nonlinear_arith);
    assert((u1 + l2 * l2) * r2 - dy_r * dy_r == (w * w) * (-1) + w * (-2 * b) + ar_val);
    assert((u3 + l1 * l1) * l2s - dy_l * dy_l == (w * w) * (-1) + w * (-2 * a) + al_val);
    lemma_ring_mul_add2(w, a, dx_l);
    assert(-((-w - b) * dx_r) == w * dx_r + b * dx_r) by (nonlinear_arith);
    let qr_poly = (w * w) * (-1) + w * (-2 * b) + ar_val;
    let ql_poly = (w * w) * (-1) + w * (-2 * a) + al_val;
    lemma_ring_mul_assoc3(ql_poly, dy_r, dx_r);
    assert(-(dy_r * dx_r * ql_poly) == (-(dy_r * dx_r)) * ql_poly) by (nonlinear_arith);

    lemma_ring_mul_assoc3(w * dx_l + a * dx_l, qr_poly, 1);
    lemma_ring_mul_assoc3(w * dx_r + b * dx_r, ql_poly, 1);
    lemma_ring_quad_lin_mul(w, -1, -2 * b, ar_val, dx_l, a * dx_l);
    lemma_ring_quad_lin_mul(w, -1, -2 * a, al_val, dx_r, b * dx_r);
    lemma_ring_quad_lin_mul(w, sl, cy1, cy0, dl, t0);

    // Combine w^3, w^2, w^1, w^0 of term1 + term2:
    let w3 = w * w * w;
    let w2 = w * w;
    lemma_ring_gy_leaves(u3, u4, l1, l2);
    lemma_ring_mul_add2((-1) * dx_l, (-1) * dx_r, w3);
    lemma_ring_mul_assoc3(w3, (-1) * dx_l + (-1) * dx_r, 1);
    assert((-1) * dx_l == -dx_l && (-1) * dx_r == -dx_r);

    let c2_l = (-1) * (a * dx_l) + (-2 * b) * dx_l;
    let c2_r = (-1) * (b * dx_r) + (-2 * a) * dx_r;
    lemma_ring_mul_add2(c2_l, c2_r, w2);
    lemma_ring_mul_assoc3(w2, c2_l + c2_r, 1);

    let c1_l = (-2 * b) * (a * dx_l) + ar_val * dx_l;
    let c1_r = (-2 * a) * (b * dx_r) + al_val * dx_r;
    lemma_ring_mul_add2(c1_l, c1_r, w);
    lemma_ring_mul_assoc3(w, c1_l + c1_r, 1);

    // Prove w^2 coeff equality: c2_l + c2_r == sl * t0 + cy1 * dl
    assert((-2 * (u1 * sl + b0)) * dx_l == u1 * (-2 * dx_l * sl) + (-2 * b0) * dx_l)
        by (nonlinear_arith);
    assert((-1) * (a * dx_l) + (-2 * b0) * dx_l == -dx_l * (a + 2 * b0)) by (nonlinear_arith);
    assert((-1) * ((u1 * sl + b0) * dx_r) == u1 * (-dx_r * sl) + (-b0) * dx_r)
        by (nonlinear_arith);
    assert((-b0) * dx_r + (-2 * a) * dx_r == -dx_r * (b0 + 2 * a)) by (nonlinear_arith);
    assert(u1 * (-2 * dx_l * sl) + u1 * (-dx_r * sl) == u1 * (-((2 * dx_l + dx_r) * sl)))
        by (nonlinear_arith);
    lemma_ring_mul_assoc3(dx_r, b0 + 2 * a, 1);
    assert(c2_l + c2_r == u1 * (-((2 * dx_l + dx_r) * sl)) + (-dx_l * (a + 2 * b0) - dx_r * (b0 + 2 * a)));
    lemma_ring_mul_add2(u1 * t1, t00, sl);
    lemma_ring_mul_add2(u1 * cy1_1, cy1_0, dl);
    assert(sl * (u1 * t1) + (u1 * cy1_1) * dl == u1 * (sl * t1 + cy1_1 * dl)) by (nonlinear_arith);
    assert(c2_l + c2_r == sl * t0 + cy1 * dl);

    // Express ar_val as quadratic in u1:
    let ar2 = -(sl * sl);
    let ar1 = r2 - 2 * sl * b0;
    let ar0 = l2 * l2 * r2 - b0 * b0;
    lemma_ring_binom_mul(u1, sl, b0, sl, b0);
    lemma_ring_mul_add2(u1, l2 * l2, r2);
    assert(-((u1 * u1) * (sl * sl)) == (u1 * u1) * (-(sl * sl))) by (nonlinear_arith);
    assert(u1 * r2 - u1 * (sl * b0 + b0 * sl) == u1 * (r2 - 2 * sl * b0)) by (nonlinear_arith);
    assert((l2 * l2) * r2 == l2 * l2 * r2) by (nonlinear_arith);
    assert(ar_val == (u1 * u1) * ar2 + u1 * ar1 + ar0);

    // Prove w^1 coeff equality: c1_l + c1_r == cy1 * t0 + cy0 * dl
    let u1_2 = u1 * u1;
    lemma_ring_mul_add3(u1_2 * ar2, u1 * ar1, ar0, dx_l);
    assert((u1_2 * ar2) * dx_l == u1_2 * (dx_l * ar2)) by (nonlinear_arith);
    assert((u1 * ar1) * dx_l == u1 * (dx_l * ar1)) by (nonlinear_arith);
    assert(ar0 * dx_l == dx_l * ar0) by (nonlinear_arith);
    let adxl = a * dx_l;
    let adxr = a * dx_r;
    assert((-2 * (u1 * sl + b0)) * adxl == u1 * (-2 * sl * adxl) + (-2 * b0 * adxl))
        by (nonlinear_arith);
    assert((-2 * a) * ((u1 * sl + b0) * dx_r) == u1 * (-2 * dx_r * a * sl) + dx_r * (-2 * a * b0))
        by (nonlinear_arith);
    assert(-2 * sl * (a * dx_l) == dx_l * (-(2 * a * sl))) by (nonlinear_arith);
    assert(-2 * b0 * (a * dx_l) == dx_l * (-(2 * a * b0))) by (nonlinear_arith);
    assert(-2 * a * b0 == -(2 * a * b0)) by (nonlinear_arith);
    assert(-2 * a * sl == -(2 * a * sl)) by (nonlinear_arith);
    assert(-2 * dx_r * a * sl == -(2 * dx_r * a * sl)) by (nonlinear_arith);
    lemma_ring_mul_assoc3(al_val, dx_r, 1);
    lemma_ring_mul_add2(ar1, -(2 * a * sl), dx_l);
    lemma_ring_mul_add2(dx_l * ar1, dx_l * (-(2 * a * sl)), u1);
    lemma_ring_mul_assoc3(u1, dx_l * (ar1 - 2 * a * sl), 1);
    lemma_ring_mul_add2(ar0, -(2 * a * b0), dx_l);
    lemma_ring_mul_add2(al_val, -(2 * a * b0), dx_r);
    lemma_ring_mul_add2(dx_l * (ar1 - 2 * a * sl), -(2 * dx_r * a * sl), u1);
    lemma_ring_mul_assoc3(u1, dx_l * (ar1 - 2 * a * sl) - 2 * dx_r * a * sl, 1);
    lemma_ring_binom_mul(u1, cy1_1, cy1_0, t1, t00);
    lemma_ring_mul_add2(u1 * cy0_1, cy0_0, dl);
    lemma_ring_mul_assoc3(u1, cy0_1, dl);
    lemma_ring_mul_add2(cy1_1 * t00 + cy1_0 * t1, cy0_1 * dl, u1);
    lemma_ring_mul_assoc3(u1, cy1_1 * t00 + cy1_0 * t1 + cy0_1 * dl, 1);
    assert(c1_l + c1_r == cy1 * t0 + cy0 * dl);

    // Prove w^0 coeff equality: ar_val * (a * dx_l) + al_val * (b * dx_r) + (l1 * u1 - l2 * u3) * lr2 == cy0 * t0
    let dxla = dx_l * a;
    lemma_ring_mul_assoc3(a, dx_l, 1);
    lemma_ring_mul_add3(u1_2 * ar2, u1 * ar1, ar0, dxla);
    assert((u1_2 * ar2) * dxla == u1_2 * (dxla * ar2)) by (nonlinear_arith);
    assert((u1 * ar1) * dxla == u1 * (dxla * ar1)) by (nonlinear_arith);
    assert(ar0 * dxla == dxla * ar0) by (nonlinear_arith);
    assert(al_val * (b * dx_r) == b * (dx_r * al_val)) by (nonlinear_arith);
    let dxral = dx_r * al_val;
    assert((u1 * sl + b0) * dxral == u1 * (sl * dxral) + b0 * dxral) by (nonlinear_arith);
    assert(sl * (dx_r * al_val) == dx_r * sl * al_val) by (nonlinear_arith);
    assert(b0 * (dx_r * al_val) == dx_r * b0 * al_val) by (nonlinear_arith);
    lemma_ring_mul_add2(l1 * u1, l2 * u3, lr2);
    assert((l1 * u1) * lr2 == u1 * (l1 * lr2)) by (nonlinear_arith);
    assert((l2 * u3) * lr2 == l2 * u3 * lr2) by (nonlinear_arith);
    lemma_ring_mul_add3(dxla * ar1, dx_r * sl * al_val, l1 * lr2, u1);
    lemma_ring_mul_assoc3(u1, dxla * ar1 + dx_r * sl * al_val + l1 * lr2, 1);
    lemma_ring_binom_mul(u1, cy0_1, cy0_0, t1, t00);
    assert(ar_val * (a * dx_l) + al_val * (b * dx_r) + (l1 * u1 - l2 * u3) * lr2 == cy0 * t0);

    cy
}

/// Curve-independent polynomial ring identity for degenerate `(A + B) + (A + B)` when `y2 != 0`.
#[verifier::rlimit(30)]
pub proof fn lemma_ring_assoc_abab_nonzero(u1: int, u4: int, l1: int, l2: int)
    ensures
        ({
            let z = l1 * l1 - u1 - u4;
            let w_s = -(l1 + l2) * u4;
            let t_s = w_s * l1 + u1 * u4;
            let num_s1 = t_s + 2 * z * u4 + 3 * u4 * u4;
            let den_s1 = -2 * l1 * u4 - w_s;
            let u5 = l2 * l2 - l1 * l1 + u1;
            let dx_r = l2 * l2 - l1 * l1;
            let dy_r = -w_s - l2 * u5 - l1 * u1;
            let den_s = (den_s1 * den_s1) * (dx_r * dx_r);
            ((num_s1 * num_s1) * (dx_r * dx_r) - (2 * u4) * den_s)
                == ((dy_r * dy_r) * (den_s1 * den_s1) - (u1 + u5) * den_s)
                && 2 * num_s1 * den_s1 * ((u4 + u1 + u5 + z) * (dx_r * dx_r) - dy_r * dy_r)
                    - 2 * dy_r * dx_r * ((u1 + 2 * u4 + z) * (den_s1 * den_s1) - num_s1 * num_s1)
                    + (2 * w_s + 2 * l1 * (u4 + u1)) * den_s
                    == 0
        }),
{
    let z = l1 * l1 - u1 - u4;
    let w_s = -(l1 + l2) * u4;
    let t_s = w_s * l1 + u1 * u4;
    let num_s1 = t_s + 2 * z * u4 + 3 * u4 * u4;
    let den_s1 = -2 * l1 * u4 - w_s;
    let u5 = l2 * l2 - l1 * l1 + u1;
    let dx_r = l2 * l2 - l1 * l1;
    let dy_r = -w_s - l2 * u5 - l1 * u1;
    let den_s = (den_s1 * den_s1) * (dx_r * dx_r);

    let s1 = l1 * l1;
    let s2 = l2 * l2;
    let sl = l1 + l2;
    let dl = l2 - l1;
    let p0 = l1 * l1 - l1 * l2;
    let q = p0 - u1 + u4;
    let d2 = dl * dl;
    let r = q - d2;

    assert(-2 * l1 * u4 - (-(l1 + l2) * u4) == (l2 - l1) * u4) by (nonlinear_arith);
    assert(den_s1 == dl * u4);

    assert(2 * (s1 - u1 - u4) * u4 == 2 * s1 * u4 + 2 * (-u1 - u4) * u4) by (nonlinear_arith);
    assert((-(l1 + l2) * u4) * l1 + 2 * (l1 * l1) * u4 == (l1 * l1 - l1 * l2) * u4)
        by (nonlinear_arith);
    assert(p0 * u4 + u1 * u4 + 2 * (-u1 - u4) * u4 + 3 * u4 * u4 == (p0 - u1 + u4) * u4)
        by (nonlinear_arith);
    assert(num_s1 == q * u4);

    assert(l2 * l2 - l1 * l1 == (l2 - l1) * (l1 + l2)) by (nonlinear_arith);
    assert(dx_r == dl * sl);

    assert(-((-sl) * u4) == sl * u4) by (nonlinear_arith);
    lemma_ring_mul_assoc3(l2, u5, 1);
    assert((-l2) * (dx_r + u1) - l1 * u1 == -(l1 + l2) * u1 - l2 * dx_r) by (nonlinear_arith);
    assert(l2 * (dl * sl) == sl * (l2 * dl)) by (nonlinear_arith);
    let l2dl = l2 * dl;
    assert(sl * u4 + ((-sl) * u1 - sl * l2dl) == sl * (-l2dl - u1 + u4)) by (nonlinear_arith);
    assert((l1 * l1 - l1 * l2) - (l2 - l1) * (l2 - l1) == -(l2 * (l2 - l1)))
        by (nonlinear_arith);
    assert(dy_r == sl * r);

    // Eq 1: factor out m = u4_2 * (d2 * sl2)
    let u4_2 = u4 * u4;
    let sl2 = sl * sl;
    let qq = q * q;
    let rr = r * r;
    let d2_sl2 = d2 * sl2;
    let m = u4_2 * d2_sl2;
    assert((dl * u4) * (dl * u4) == (dl * dl) * (u4 * u4)) by (nonlinear_arith);
    assert((q * u4) * (q * u4) == (q * q) * (u4 * u4)) by (nonlinear_arith);
    assert((dl * sl) * (dl * sl) == (dl * dl) * (sl * sl)) by (nonlinear_arith);
    assert((sl * r) * (sl * r) == (sl * sl) * (r * r)) by (nonlinear_arith);
    assert((qq * u4_2) * d2_sl2 == qq * (u4_2 * d2_sl2)) by (nonlinear_arith);
    assert((d2 * u4_2) * d2_sl2 == d2 * (u4_2 * d2_sl2)) by (nonlinear_arith);
    assert((2 * u4) * (d2 * m) == (2 * u4 * d2) * m) by (nonlinear_arith);
    assert((sl2 * rr) * (d2 * u4_2) == rr * (u4_2 * (d2 * sl2))) by (nonlinear_arith);
    let u15 = u1 + u5;
    assert(u15 * (d2 * m) == (u15 * d2) * m) by (nonlinear_arith);
    lemma_ring_mul_add2(qq, 2 * u4 * d2, m);
    lemma_ring_mul_add2(rr, u15 * d2, m);
    assert(q * q - (q - d2) * (q - d2) == (2 * q - d2) * d2) by (nonlinear_arith);
    assert(2 * (l1 * l1 - l1 * l2) - (l2 - l1) * (l2 - l1) + (l2 * l2 - l1 * l1) == 0)
        by (nonlinear_arith);
    assert((2 * q - d2) + u15 == 2 * u4);
    lemma_ring_mul_add2(2 * q - d2, u15, d2);
    assert((2 * u4) * d2 == 2 * u4 * d2) by (nonlinear_arith);
    assert(qq - 2 * u4 * d2 == rr - u15 * d2);

    // Eq 2: factor out k2 = (2 * dl) * (u4_2 * sl2)
    let su1 = s2 + u1;
    let su4 = s1 + u4;
    assert(u4 + u1 + u5 + z == su1 && u1 + 2 * u4 + z == su4);
    assert(2 * ((-(l1 + l2)) * u4) + 2 * l1 * (u4 + u1) == 2 * (l1 * u1 - l2 * u4))
        by (nonlinear_arith);
    let lu = l1 * u1 - l2 * u4;
    let a1 = su1 * d2 - rr;
    let a2 = su4 * d2 - qq;
    assert(su1 * (d2 * sl2) - sl2 * rr == sl2 * (su1 * d2 - rr)) by (nonlinear_arith);
    assert(su4 * (d2 * u4_2) - qq * u4_2 == u4_2 * (su4 * d2 - qq)) by (nonlinear_arith);

    let tdl = 2 * dl;
    let us = u4_2 * sl2;
    let k2 = tdl * us;
    assert(2 * (q * u4) * (dl * u4) == q * ((2 * dl) * (u4 * u4))) by (nonlinear_arith);
    let m0 = tdl * u4_2;
    assert((q * m0) * (sl2 * a1) == (q * a1) * (m0 * sl2)) by (nonlinear_arith);
    assert((tdl * u4_2) * sl2 == tdl * (u4_2 * sl2)) by (nonlinear_arith);

    assert(2 * (sl * r) * (dl * sl) == r * ((2 * dl) * (sl * sl))) by (nonlinear_arith);
    let n0 = tdl * sl2;
    assert((r * n0) * (u4_2 * a2) == (r * a2) * (n0 * u4_2)) by (nonlinear_arith);
    assert((tdl * sl2) * u4_2 == tdl * (u4_2 * sl2)) by (nonlinear_arith);

    assert((d2 * u4_2) * (d2 * sl2) == (d2 * d2) * (u4_2 * sl2)) by (nonlinear_arith);
    assert((2 * lu) * ((d2 * (dl * dl)) * us) == ((lu * dl) * d2) * ((2 * dl) * us))
        by (nonlinear_arith);
    lemma_ring_mul_add2(q * a1, r * a2, k2);
    lemma_ring_mul_add2(q * a1 - r * a2, (lu * dl) * d2, k2);

    // Show q * a1 - r * a2 + (lu * dl) * d2 == 0 by factoring d2:
    lemma_ring_mul_add2(su1 * d2, rr, q);
    lemma_ring_mul_add2(su4 * d2, qq, r);
    lemma_ring_mul_assoc3(q, su1, d2);
    lemma_ring_mul_assoc3(r, su4, d2);
    lemma_ring_mul_add2(q * su1, r * su4, d2);
    lemma_ring_mul_assoc3(q, rr, 1);
    assert((-q) * (r * r) + r * (q * q) == (q * r) * (q - r)) by (nonlinear_arith);
    assert((q * (su1 * d2) - q * rr) - (r * (su4 * d2) - r * qq)
        == (q * su1 - r * su4) * d2 + ((-q) * rr + r * qq));
    lemma_ring_mul_add2(q * su1 - r * su4, q * r, d2);
    lemma_ring_mul_add2(q * su1 - r * su4 + q * r, lu * dl, d2);

    // Show q * su1 - r * su4 + q * r + lu * dl == 0 via d = u4 - u1:
    let d = u4 - u1;
    let r0 = -l2dl;
    assert(q == p0 + d && r == r0 + d);
    lemma_ring_mul_add2(p0, d, s2 + u1);
    lemma_ring_mul_add2(s2, u1, p0);
    lemma_ring_mul_add2(s2, u1, d);
    lemma_ring_mul_add2(r0, d, s1 + u4);
    lemma_ring_mul_add2(s1, u4, r0);
    lemma_ring_mul_add2(s1, u4, d);
    lemma_ring_mul_add2(p0, d, r0 + d);
    lemma_ring_mul_add2(r0, d, p0);
    lemma_ring_mul_add2(r0, d, d);
    assert((u4 - u1) * u1 - (u4 - u1) * u4 + (u4 - u1) * (u4 - u1) == 0) by (nonlinear_arith);
    assert((l1 * u1 - l2 * u4) * dl == (l1 * dl) * u1 - (l2 * dl) * u4) by (nonlinear_arith);
    let k_lin = p0 + r0 + s2 - s1;
    lemma_ring_mul_add2(p0, r0, d);
    lemma_ring_mul_add2(s2, s1, d);
    assert(d * s2 - d * s1 == (s2 - s1) * d) by (nonlinear_arith);
    lemma_ring_mul_add2(p0 + r0, s2 - s1, d);
    lemma_ring_mul_add2(u4, u1, k_lin);
    assert(k_lin * d == k_lin * u4 - k_lin * u1);
    assert((l1 * l1 - l1 * l2) * (l2 * l2) - (-(l2 * (l2 - l1))) * (l1 * l1)
        + (l1 * l1 - l1 * l2) * (-(l2 * (l2 - l1))) == 0) by (nonlinear_arith);
    assert((l1 * l1 - l1 * l2) - ((l1 * l1 - l1 * l2) + (-(l2 * (l2 - l1))) + l2 * l2 - l1 * l1)
        + l1 * (l2 - l1) == 0) by (nonlinear_arith);
    assert(-(-(l2 * (l2 - l1))) + ((l1 * l1 - l1 * l2) + (-(l2 * (l2 - l1))) + l2 * l2 - l1 * l1)
        - l2 * (l2 - l1) == 0) by (nonlinear_arith);
    assert(p0 * u1 - k_lin * u1 + (l1 * dl) * u1 == (p0 - k_lin + l1 * dl) * u1)
        by (nonlinear_arith);
    assert(-(r0 * u4) + k_lin * u4 - (l2 * dl) * u4 == (-r0 + k_lin - l2 * dl) * u4)
        by (nonlinear_arith);
    assert(0 * u1 == 0 && 0 * u4 == 0 && 0 * d2 == 0 && 0 * k2 == 0);
}

pub(crate) proof fn lemma_ring_mul4_helpers(a: int, b: int, c: int, d: int)
    ensures
        (a * b) * (c * d) == (a * d) * (b * c),
        (a * b) * (c * d) == a * (b * (c * d)),
        (a * b) * (c * d) == a * (d * (c * b)),
        (a * b) * (c * d) == c * (b * (a * d)),
        (a * b) * (c * d) == (a * c) * (b * d),
        (a * b) * (a * b) == (a * a) * (b * b),
{
    lemma_ring_mul_assoc3(a, b, c * d);
    lemma_ring_mul_assoc3(b, c, d);
    lemma_ring_scale3(b, c, d);
    lemma_ring_mul_assoc3(a, c, b * d);
    lemma_ring_scale3(a, c, b * d);

    lemma_ring_mul_assoc3(c, d, 1);
    lemma_ring_mul_assoc3(b, d, c);
    lemma_ring_scale3(b, d, c);
    lemma_ring_mul_assoc3(a, d, b * c);
    lemma_ring_scale3(a, d, b * c);
    lemma_ring_mul_assoc3(b, c, 1);

    lemma_ring_mul_assoc3(a * d, b, c);
    lemma_ring_mul_assoc3((a * d) * b, c, 1);
    lemma_ring_mul_assoc3(a * d, b, 1);

    lemma_ring_sq2_ident(a, b);
}

pub proof fn lemma_ring_3x2_shift(a: int, b: int)
    ensures
        3 * a * a + (2 * (3 * a)) * (b - a) + 3 * ((b - a) * (b - a)) == 3 * b * b,
        (b - a) * (b + a) == b * b - a * a,
{
    assert(3 * a * a + (2 * (3 * a)) * (b - a) + 3 * ((b - a) * (b - a)) == 3 * b * b)
        by (nonlinear_arith);
    assert((b - a) * (b + a) == b * b - a * a) by (nonlinear_arith);
}

proof fn lemma_ring_y2z_leaves(s: int, u1: int, u4: int)
    ensures
        u1 * u4 + 2 * (s - u1 - u4) * u4 + 3 * u4 * u4 == u4 * (2 * s - u1 + u4),
        u1 * u4 + 2 * (s - u1 - u4) * u1 + 3 * u1 * u1 == u1 * (2 * s + u1 - u4),
        (2 * s - u1 + u4) * (2 * s - u1 + u4) - 2 * u4 * (4 * s)
            == (2 * s + u1 - u4) * (2 * s + u1 - u4) - 2 * u1 * (4 * s),
        (-(2 * s - u1 + u4))
            * ((s + u1) * (4 * s) - (2 * s + u1 - u4) * (2 * s + u1 - u4))
            - (2 * s + u1 - u4)
                * ((s + u4) * (4 * s) - (2 * s - u1 + u4) * (2 * s - u1 + u4))
            + (u4 + u1) * (8 * (s * s))
            == 0,
{
    let d = u1 - u4;
    let qc = 2 * s - u1 + u4;
    let qa = 2 * s + u1 - u4;
    let fs = 4 * s;

    // 1. u1 * u4 + 2 * (s - u1 - u4) * u4 + 3 * u4 * u4 == u4 * qc
    lemma_ring_mul_add3(u1, 2 * (s - u1 - u4), 3 * u4, u4);
    assert(u1 + 2 * (s - u1 - u4) + 3 * u4 == qc);
    lemma_ring_mul_assoc3(qc, u4, 1);
    assert(u1 * u4 + 2 * (s - u1 - u4) * u4 + 3 * u4 * u4 == u4 * qc);

    // 2. u1 * u4 + 2 * (s - u1 - u4) * u1 + 3 * u1 * u1 == u1 * qa
    lemma_ring_mul_assoc3(u1, u4, 1);
    lemma_ring_mul_add3(u4, 2 * (s - u1 - u4), 3 * u1, u1);
    assert(u4 + 2 * (s - u1 - u4) + 3 * u1 == qa);
    lemma_ring_mul_assoc3(qa, u1, 1);
    assert(u1 * u4 + 2 * (s - u1 - u4) * u1 + 3 * u1 * u1 == u1 * qa);

    // 3. qc * qc - 2 * u4 * fs == qa * qa - 2 * u1 * fs
    lemma_ring_sq2_ident(qc, qa);
    assert(qc - qa == 2 * u4 - 2 * u1 && qc + qa == fs);
    lemma_ring_mul_add2(2 * u4, 2 * u1, fs);
    assert(qc * qc - 2 * u4 * fs == qa * qa - 2 * u1 * fs);

    // 4. (-qc) * ((s + u1) * fs - qa * qa) - qa * ((s + u4) * fs - qc * qc) + (u4 + u1) * (8 * (s * s)) == 0
    lemma_ring_mul_add2((s + u1) * fs, qa * qa, -qc);
    lemma_ring_mul_add2((s + u4) * fs, qc * qc, qa);
    lemma_ring_mul_assoc3(qc, qa * qa, 1);

    lemma_ring_mul_assoc3(qc, qa, qa);
    lemma_ring_mul_assoc3(qa, qc, qc);
    lemma_ring_mul_assoc3(qa, qc, 1);
    lemma_ring_mul_add2(qa, qc, qc * qa);
    lemma_ring_mul_assoc3(qa + qc, qc * qa, 1);
    assert(qa + qc == fs);
    assert(qc * (qa * qa) + qa * (qc * qc) == (qc * qa) * fs);

    assert(qc == 2 * s - d && qa == 2 * s + d);
    lemma_ring_sq2_ident(2 * s, d);
    lemma_ring_mul_add2(s, s, 2 * s);
    lemma_ring_scale3(s, s, 1);
    assert((2 * s) * (2 * s) == 4 * (s * s));
    assert(qc * qa == 4 * (s * s) - d * d);

    lemma_ring_mul_assoc3(-qc, s + u1, fs);
    lemma_ring_mul_assoc3(qa, s + u4, fs);
    lemma_ring_mul_add2((-qc) * (s + u1), qa * (s + u4), fs);
    assert(-qc == d - 2 * s);
    lemma_ring_mul_add2(d, 2 * s, s + u1);
    lemma_ring_mul_add2(2 * s, d, s + u4);
    lemma_ring_mul_add2(s + u1, s + u4, d);
    assert((s + u1) - (s + u4) == d);
    lemma_ring_mul_add2(s + u1, s + u4, 2 * s);
    assert((s + u1) + (s + u4) == 2 * s + (u4 + u1));
    lemma_ring_mul_add2(2 * s, u4 + u1, 2 * s);
    assert((-qc) * (s + u1) - qa * (s + u4) == -(4 * (s * s) - d * d) - (2 * s) * (u4 + u1));

    lemma_ring_mul_add2(-(4 * (s * s) - d * d), (2 * s) * (u4 + u1), fs);
    lemma_ring_mul_assoc3(4 * (s * s) - d * d, fs, 1);
    lemma_ring_mul_assoc3(2 * s, u4 + u1, 1);
    lemma_ring_mul_assoc3(u4 + u1, 2 * s, fs);
    lemma_ring_mul_add2(s, s, fs);
    lemma_ring_mul_assoc3(s, fs, 1);
    lemma_ring_mul_add2(2 * s, 2 * s, s);
    assert((2 * s) * fs == 8 * (s * s));
    assert((-(2 * s - u1 + u4))
        * ((s + u1) * (4 * s) - (2 * s + u1 - u4) * (2 * s + u1 - u4))
        - (2 * s + u1 - u4)
            * ((s + u4) * (4 * s) - (2 * s - u1 + u4) * (2 * s - u1 + u4))
        + (u4 + u1) * (8 * (s * s))
        == 0);
}

proof fn lemma_ring_y2z_scale(l1: int, u1: int, u4: int, s: int, ss: int, uu: int, qc: int, qa: int)
    ensures
        (-2 * l1 * u4) * (-2 * l1 * u4) == (4 * (l1 * l1)) * (u4 * u4),
        (2 * l1 * u1) * (2 * l1 * u1) == (4 * (l1 * l1)) * (u1 * u1),
        (4 * s) * (4 * s) == 16 * (s * s),
        (u4 * qc) * (-2 * l1 * u4) == (-qc) * ((2 * l1) * (u4 * u4)),
        (u1 * qa) * (2 * l1 * u1) == qa * ((2 * l1) * (u1 * u1)),
        (l1 * (u4 + u1)) * ((16 * ss) * uu) == ((u4 + u1) * (8 * ss)) * ((2 * l1) * uu),
{
    lemma_ring_sq2_ident(-2 * l1, u4);
    lemma_ring_scale3(2 * l1, 2 * l1, 1);
    lemma_ring_mul_add2(l1, l1, 2 * l1);
    lemma_ring_scale3(l1, l1, 1);
    assert((2 * l1) * (2 * l1) == 4 * (l1 * l1));
    lemma_ring_sq2_ident(2 * l1, u1);

    lemma_ring_mul_add2(s, s, 2 * s);
    lemma_ring_scale3(s, s, 1);
    lemma_ring_mul_add2(2 * s, 2 * s, 2 * s);
    lemma_ring_mul_add2(2 * s, 2 * s, 4 * s);
    lemma_ring_mul_assoc3(2 * s, 4 * s, 1);
    assert((4 * s) * (4 * s) == 16 * (s * s));

    lemma_ring_scale3(2 * l1, u4, 1);
    lemma_ring_mul_assoc3(u4 * qc, (2 * l1) * u4, 1);
    lemma_ring_mul4_helpers(u4, qc, 2 * l1, u4);
    lemma_ring_mul_assoc3(qc * (2 * l1), u4 * u4, 1);
    lemma_ring_mul_assoc3(qc, 2 * l1, u4 * u4);
    lemma_ring_mul_assoc3(-qc, (2 * l1) * (u4 * u4), 1);
    lemma_ring_mul_assoc3(qc, (2 * l1) * (u4 * u4), 1);

    lemma_ring_mul4_helpers(u1, qa, 2 * l1, u1);
    lemma_ring_mul_assoc3(qa, 2 * l1, u1 * u1);
    lemma_ring_mul_assoc3(qa * (2 * l1), u1 * u1, 1);
    lemma_ring_mul_assoc3(u1 * u1, qa * (2 * l1), 1);

    lemma_ring_scale3(8 * ss, uu, 1);
    lemma_ring_scale3(l1 * (u4 + u1), (8 * ss) * uu, 1);
    lemma_ring_scale3(l1, u4 + u1, 1);
    lemma_ring_mul4_helpers(2 * l1, u4 + u1, 8 * ss, uu);
    lemma_ring_mul_assoc3((2 * l1) * uu, (u4 + u1) * (8 * ss), 1);
}

/// Curve-independent polynomial ring identity for degenerate `(A + B) + (A + B)` when `y2 == 0`.
#[verifier::rlimit(25)]
pub proof fn lemma_ring_assoc_abab_y2_zero(u1: int, u4: int, l1: int)
    ensures
        ({
            let z = l1 * l1 - u1 - u4;
            let num_c = u1 * u4 + 2 * z * u4 + 3 * u4 * u4;
            let den_c = -2 * l1 * u4;
            let num_a = u1 * u4 + 2 * z * u1 + 3 * u1 * u1;
            let den_a = 2 * l1 * u1;
            let den_s = (den_c * den_c) * (den_a * den_a);
            ((num_c * num_c) * (den_a * den_a) - (2 * u4) * den_s)
                == ((num_a * num_a) * (den_c * den_c) - (2 * u1) * den_s)
                && num_c * den_c * ((u4 + 2 * u1 + z) * (den_a * den_a) - num_a * num_a)
                    - num_a * den_a * ((u1 + 2 * u4 + z) * (den_c * den_c) - num_c * num_c)
                    + l1 * (u4 + u1) * den_s
                    == 0
        }),
{
    let z = l1 * l1 - u1 - u4;
    let num_c = u1 * u4 + 2 * z * u4 + 3 * u4 * u4;
    let den_c = -2 * l1 * u4;
    let num_a = u1 * u4 + 2 * z * u1 + 3 * u1 * u1;
    let den_a = 2 * l1 * u1;
    let s = l1 * l1;
    let ss = s * s;
    let qc = 2 * s - u1 + u4;
    let qa = 2 * s + u1 - u4;
    let fs = 4 * s;
    let u4_2 = u4 * u4;
    let u1_2 = u1 * u1;
    let uu = u4_2 * u1_2;

    lemma_ring_y2z_leaves(s, u1, u4);
    lemma_ring_y2z_scale(l1, u1, u4, s, ss, uu, qc, qa);

    let m = u4_2 * (fs * u1_2);
    lemma_ring_mul4_helpers(qc, u4, qc, u4);
    lemma_ring_mul_assoc3(u4, qc, 1);
    lemma_ring_mul4_helpers(qa, u1, qa, u1);
    lemma_ring_mul_assoc3(u1, qa, 1);
    let qcc = qc * qc;
    let qaa = qa * qa;
    lemma_ring_mul_assoc3(qcc, u4_2, fs * u1_2);
    lemma_ring_mul_assoc3(fs, u4_2, fs * u1_2);
    lemma_ring_mul_assoc3(2 * u4, fs, m);
    lemma_ring_mul_assoc3(2, u4, fs);
    lemma_ring_mul4_helpers(qaa, u1_2, fs, u4_2);
    lemma_ring_mul_assoc3(fs, u1_2, 1);
    lemma_ring_mul_assoc3(2 * u1, fs, m);
    lemma_ring_mul_assoc3(2, u1, fs);
    lemma_ring_mul_add2(qcc, 2 * u4 * fs, m);
    lemma_ring_mul_add2(qaa, 2 * u1 * fs, m);

    let su1 = s + u1;
    let su4 = s + u4;
    assert(u4 + 2 * u1 + z == su1 && u1 + 2 * u4 + z == su4);
    let b1 = su1 * fs - qaa;
    let b2 = su4 * fs - qcc;
    lemma_ring_mul_assoc3(su1, fs, u1_2);
    lemma_ring_mul_add2(su1 * fs, qaa, u1_2);
    lemma_ring_mul_assoc3(b1, u1_2, 1);
    lemma_ring_mul_assoc3(su4, fs, u4_2);
    lemma_ring_mul_add2(su4 * fs, qcc, u4_2);
    lemma_ring_mul_assoc3(b2, u4_2, 1);

    let tl = 2 * l1;
    let k = tl * uu;
    let mc = tl * u4_2;
    lemma_ring_mul4_helpers(-qc, mc, u1_2, b1);
    lemma_ring_mul_assoc3(mc, u1_2, 1);
    lemma_ring_mul_assoc3(tl, u4_2, u1_2);

    let ma = tl * u1_2;
    lemma_ring_mul4_helpers(qa, ma, u4_2, b2);
    lemma_ring_mul_assoc3(ma, u4_2, 1);
    lemma_ring_mul_assoc3(tl, u1_2, u4_2);
    lemma_ring_mul_assoc3(u1_2, u4_2, 1);

    lemma_ring_mul4_helpers(fs, u4_2, fs, u1_2);
    lemma_ring_mul_add2((-qc) * b1, qa * b2, k);
    lemma_ring_mul_add2((-qc) * b1 - qa * b2, (u4 + u1) * (8 * ss), k);
    assert(0 * k == 0);
}

pub proof fn lemma_ring_zero_mul(x: int)
    by (nonlinear_arith)
    ensures
        0 * x == 0,
        x * 0 == 0,
{
}

} // verus!
