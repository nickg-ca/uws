//! P-256 Montgomery homomorphism helpers and `p256_fp_inv_mont64` functional proof.

use vstd::prelude::*;

use super::arith32::*;
use super::arith64::*;
#[cfg(verus_only)]
use super::number_theory::*;
#[cfg(verus_only)]
use crate::math::*;

verus! {

// ---------------------------------------------------------------------------
// Montgomery Homomorphism Helpers & `p256_fp_inv_mont64` Functional Proof
// ---------------------------------------------------------------------------

pub(crate) proof fn lemma_fp_mont_hom_roundtrip(x: nat, am: nat)
    ensures
        spec_fp_from_mont(am) < spec_p256_p(),
        spec_fp_from_mont(am % spec_p256_p()) == spec_fp_from_mont(am),
        (spec_fp_from_mont(am) * pow_256()) % spec_p256_p() == am % spec_p256_p(),
        spec_fp_from_mont((x * pow_256()) % spec_p256_p()) == x % spec_p256_p(),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let r = pow_256();
    let (rinv, k) = lemma_p256_fp_rinv();
    lemma_mod_idem_nat(am * rinv, p);
    lemma_mod_idem_nat(am, p);
    lemma_mod_mul_nat(am % p, am, rinv, rinv, p);

    assert(((r * rinv) as int) - 1 == (k as int) * (p as int)) by (nonlinear_arith)
        requires
            r * rinv == k * p + 1,
    ;
    lemma_mod_congruent_eq(1, (r * rinv) as int, k as int, p as int);
    lemma_mod_small_int(1, p as int);
    assert((r * rinv) % p == 1);

    let dec = spec_fp_from_mont(am);
    lemma_mod_mul_nat(dec, am * rinv, r, r, p);
    assert((am * rinv) * r == am * (r * rinv)) by (nonlinear_arith);
    lemma_mod_mul_nat(am, am, r * rinv, 1, p);
    assert(am * 1 == am);

    let xm = (x * r) % p;
    lemma_mod_mul_nat(xm, x * r, rinv, rinv, p);
    assert((x * r) * rinv == x * (r * rinv)) by (nonlinear_arith);
    lemma_mod_mul_nat(x, x, r * rinv, 1, p);
    assert(x * 1 == x);
}

pub(crate) proof fn lemma_fp_mont_hom_add(am: nat, bm: nat)
    ensures
        spec_fp_from_mont((am + bm) % spec_p256_p()) < spec_p256_p(),
        spec_fp_from_mont((am + bm) % spec_p256_p())
            == (spec_fp_from_mont(am) + spec_fp_from_mont(bm)) % spec_p256_p(),
        (spec_fp_from_mont((am + bm) % spec_p256_p()) as int) % (spec_p256_p() as int)
            == ((spec_fp_from_mont(am) as int) + (spec_fp_from_mont(bm) as int))
                % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let rinv = spec_fp_rinv();
    lemma_fp_mont_hom_roundtrip(0, (am + bm) % p);
    lemma_mod_idem_nat(am + bm, p);
    lemma_mod_mul_nat((am + bm) % p, am + bm, rinv, rinv, p);
    assert((am + bm) * rinv == am * rinv + bm * rinv) by (nonlinear_arith);
    lemma_mod_idem_nat(am * rinv, p);
    lemma_mod_idem_nat(bm * rinv, p);
    lemma_mod_add_int(
        (am * rinv) as int,
        spec_fp_from_mont(am) as int,
        (bm * rinv) as int,
        spec_fp_from_mont(bm) as int,
        pi,
    );
    let s = spec_fp_from_mont((am + bm) % p);
    lemma_mod_small_int(s as int, pi);
}

pub(crate) proof fn lemma_fp_mont_hom_sub(am: nat, bm: nat, diff_m: nat)
    requires
        am < spec_p256_p(),
        bm < spec_p256_p(),
        diff_m < spec_p256_p(),
        (diff_m + bm) % spec_p256_p() == am,
    ensures
        spec_fp_from_mont(diff_m) < spec_p256_p(),
        spec_fp_from_mont(diff_m)
            == ((spec_fp_from_mont(am) + spec_p256_p() - spec_fp_from_mont(bm)) as nat)
                % spec_p256_p(),
        (spec_fp_from_mont(diff_m) as int) % (spec_p256_p() as int)
            == ((spec_fp_from_mont(am) as int) - (spec_fp_from_mont(bm) as int))
                % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(am as int, pi);
    lemma_fp_mont_hom_add(diff_m, bm);
    lemma_fp_mont_hom_roundtrip(0, am);
    lemma_fp_mont_hom_roundtrip(0, bm);
    lemma_fp_mont_hom_roundtrip(0, diff_m);
    let da = spec_fp_from_mont(am);
    let db = spec_fp_from_mont(bm);
    let dd = spec_fp_from_mont(diff_m);
    assert((dd + db) % p == da);
    lemma_mod_sub_int((dd + db) as int, da as int, db as int, db as int, pi);
    lemma_mod_small_int(dd as int, pi);
    lemma_mod_congruent_eq(da as int - db as int, da as int + pi - (db as int), 1, pi);
}

pub(crate) proof fn lemma_fp_mont_hom_mul(am: nat, bm: nat, out: nat)
    requires
        out < spec_p256_p(),
        (out * pow_256()) % spec_p256_p() == (am * bm) % spec_p256_p(),
    ensures
        spec_fp_from_mont(out) < spec_p256_p(),
        out == (((spec_fp_from_mont(am) * spec_fp_from_mont(bm)) % spec_p256_p()) * pow_256())
            % spec_p256_p(),
        spec_fp_from_mont(out) == (spec_fp_from_mont(am) * spec_fp_from_mont(bm)) % spec_p256_p(),
        (spec_fp_from_mont(out) as int) % (spec_p256_p() as int)
            == ((spec_fp_from_mont(am) as int) * (spec_fp_from_mont(bm) as int))
                % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let r = pow_256();
    let (rinv, k) = lemma_p256_fp_rinv();
    lemma_fp_mont_hom_roundtrip(0, am);
    lemma_fp_mont_hom_roundtrip(0, bm);
    lemma_fp_mont_hom_roundtrip(0, out);
    let xa = spec_fp_from_mont(am);
    let xb = spec_fp_from_mont(bm);
    lemma_mod_idem_nat(am, p);
    lemma_mod_idem_nat(bm, p);
    lemma_mod_mul_nat(am, am % p, bm, bm % p, p);
    lemma_mont_domain_mul_eval(xa, xb, am % p, bm % p, out, r, rinv, k, p);
    lemma_fp_mont_hom_roundtrip((xa * xb) % p, out);
    lemma_mod_idem_nat(xa * xb, p);
    let vout = spec_fp_from_mont(out);
    lemma_mod_small_int(vout as int, pi);
}

pub(crate) proof fn lemma_fp_mont_hom_eq(am: nat, bm: nat)
    requires
        am < spec_p256_p(),
        bm < spec_p256_p(),
    ensures
        (am == bm) <==> (spec_fp_from_mont(am) == spec_fp_from_mont(bm)),
        (am == 0) <==> (spec_fp_from_mont(am) == 0),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    lemma_fp_mont_hom_roundtrip(0, am);
    lemma_fp_mont_hom_roundtrip(0, bm);
    lemma_fp_mont_hom_roundtrip(0, 0);
    lemma_mod_small_int(am as int, p as int);
    lemma_mod_small_int(bm as int, p as int);
    lemma_mod_small_int(0, p as int);
}

/// Canonical field inverse `a^(p - 2) mod p` over NIST P-256 `F_p` (`0 -> 0`).
pub open spec fn spec_fp_inv(a: nat) -> nat {
    spec_pow_mod(a % spec_p256_p(), (spec_p256_p() - 2) as nat, spec_p256_p())
}

/// Machine-checked field inversion theorem over `F_p` (via Fermat's Little Theorem on prime `p`).
pub proof fn lemma_fp_inv_props(a: nat)
    ensures
        spec_fp_inv(a) < spec_p256_p(),
        spec_fp_inv(a % spec_p256_p()) == spec_fp_inv(a),
        a % spec_p256_p() == 0 ==> spec_fp_inv(a) == 0,
        spec_fp_inv(0) == 0,
        a % spec_p256_p() != 0 ==> (a * spec_fp_inv(a)) % spec_p256_p() == 1,
        a % spec_p256_p() != 0 ==> (spec_fp_inv(a) * a) % spec_p256_p() == 1,
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pm2 = (p - 2) as nat;
    let r = a % p;
    lemma_mod_idem_nat(a, p);
    lemma_pow_mod_bound(r, pm2, p);
    lemma_mod_small_int(0, p as int);
    assert(0nat % p == 0);
    lemma_pow_mod_eq_pow(0, pm2, p);
    let pm3 = (p - 3) as nat;
    assert(pm2 == 1 + pm3);
    assert(spec_pow(0, pm2) == 0 * spec_pow(0, pm3));
    assert(0nat * spec_pow(0, pm3) == 0);

    if r != 0 {
        lemma_p256_p_is_prime();
        assert(r % p != 0);
        lemma_fermat_little(p, r);
        let inv = spec_fp_inv(a);
        lemma_mod_idem_nat(inv, p);
        lemma_mod_mul_nat(a, r, inv, inv, p);
        assert(inv * a == a * inv) by (nonlinear_arith);
    }
}

proof fn lemma_fp_mont_pow_mul(x: nat, e1: nat, e2: nat, m1: nat, m2: nat, out: nat)
    requires
        out < spec_p256_p(),
        m1 == ((spec_pow(x, e1) % spec_p256_p()) * pow_256()) % spec_p256_p(),
        m2 == ((spec_pow(x, e2) % spec_p256_p()) * pow_256()) % spec_p256_p(),
        (out * pow_256()) % spec_p256_p() == (m1 * m2) % spec_p256_p(),
    ensures
        out == ((spec_pow(x, e1 + e2) % spec_p256_p()) * pow_256()) % spec_p256_p(),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let r = pow_256();
    let (rinv, k) = lemma_p256_fp_rinv();
    let p1 = spec_pow(x, e1);
    let p2 = spec_pow(x, e2);
    lemma_mont_domain_mul_eval(p1 % p, p2 % p, m1, m2, out, r, rinv, k, p);
    lemma_mod_idem_nat(p1, p);
    lemma_mod_idem_nat(p2, p);
    lemma_mod_mul_nat(p1 % p, p1, p2 % p, p2, p);
    lemma_pow_add(x, e1, e2);
}

#[inline(always)]
fn fp_mont_sqr_n64(x: &U256x64, count: usize) -> (out: U256x64)
    requires
        spec_u64x4_val(x) < spec_p256_p(),
    ensures
        spec_u64x4_val(&out) < spec_p256_p(),
        ({
            let vx = (spec_u64x4_val(x) * spec_fp_rinv()) % spec_p256_p();
            spec_u64x4_val(&out)
                == (spec_pow_mod(vx, spec_pow(2, count as nat), spec_p256_p()) * pow_256())
                    % spec_p256_p()
        }),
{
    let mut cur = *x;
    let ghost vx = (spec_u64x4_val(x) * spec_fp_rinv()) % spec_p256_p();
    proof {
        lemma_p256_constants64_facts();
        lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(x));
        lemma_mod_small_int(spec_u64x4_val(x) as int, spec_p256_p() as int);
        lemma_mod_small_int(vx as int, spec_p256_p() as int);
        assert(spec_pow(2, 0) == 1 && spec_pow(vx, 0) == 1);
        assert(spec_pow(vx, 1) == vx * 1 && vx * 1 == vx);
        lemma_pow_mod_eq_pow(vx, 1, spec_p256_p());
    }
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            vx == (spec_u64x4_val(x) * spec_fp_rinv()) % spec_p256_p(),
            spec_u64x4_val(&cur) < spec_p256_p(),
            spec_u64x4_val(&cur)
                == ((spec_pow(vx, spec_pow(2, i as nat)) % spec_p256_p()) * pow_256())
                    % spec_p256_p(),
        decreases count - i,
    {
        let ghost prev_m = spec_u64x4_val(&cur);
        let ghost ei = spec_pow(2, i as nat);
        let next = p256_fp_mont_mul64(&cur, &cur);
        cur = next;
        proof {
            lemma_fp_mont_pow_mul(vx, ei, ei, prev_m, prev_m, spec_u64x4_val(&cur));
            assert(spec_pow(2, (i + 1) as nat) == 2 * ei);
            assert(ei + ei == 2 * ei);
        }
        i += 1;
    }
    proof {
        lemma_pow_mod_eq_pow(vx, spec_pow(2, count as nat), spec_p256_p());
    }
    cur
}

proof fn lemma_fp_mont_pow_sqr_n(x: nat, e: nat, count: nat, m_in: nat, m_out: nat)
    requires
        m_in == ((spec_pow(x, e) % spec_p256_p()) * pow_256()) % spec_p256_p(),
        m_out
            == (spec_pow_mod(
                (m_in * spec_fp_rinv()) % spec_p256_p(),
                spec_pow(2, count),
                spec_p256_p(),
            ) * pow_256()) % spec_p256_p(),
    ensures
        m_out == ((spec_pow(x, e * spec_pow(2, count)) % spec_p256_p()) * pow_256()) % spec_p256_p(),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let p2c = spec_pow(2, count);
    let pe = spec_pow(x, e);
    lemma_fp_mont_hom_roundtrip(pe % p, m_in);
    lemma_mod_idem_nat(pe, p);
    let vin = (m_in * spec_fp_rinv()) % p;
    assert(vin == pe % p);
    lemma_pow_mod_eq_pow(vin, p2c, p);
    lemma_pow_mod_congr(vin, pe, p2c, p);
    lemma_pow_mul(x, e, p2c);
}

#[verifier::rlimit(30)]
#[inline(always)]
fn fp_inv_low32_mont64(x1: &U256x64) -> (out: (U256x64, U256x64))
    requires
        spec_u64x4_val(x1) < spec_p256_p(),
    ensures
        spec_u64x4_val(&out.0) < spec_p256_p(),
        spec_u64x4_val(&out.1) < spec_p256_p(),
        ({
            let x = (spec_u64x4_val(x1) * spec_fp_rinv()) % spec_p256_p();
            spec_u64x4_val(&out.0)
                == ((spec_pow(x, 0x3fff_ffffnat) % spec_p256_p()) * pow_256()) % spec_p256_p()
                && spec_u64x4_val(&out.1)
                    == ((spec_pow(x, 0xffff_ffffnat) % spec_p256_p()) * pow_256()) % spec_p256_p()
        }),
{
    let t1 = p256_fp_mont_mul64(x1, x1);
    let x2 = p256_fp_mont_mul64(&t1, x1);
    let t2 = p256_fp_mont_mul64(&x2, &x2);
    let x3 = p256_fp_mont_mul64(&t2, x1);
    let t3 = fp_mont_sqr_n64(&x3, 3);
    let x6 = p256_fp_mont_mul64(&t3, &x3);
    let t6 = fp_mont_sqr_n64(&x6, 6);
    let x12 = p256_fp_mont_mul64(&t6, &x6);
    let t12 = fp_mont_sqr_n64(&x12, 3);
    let x15 = p256_fp_mont_mul64(&t12, &x3);
    let t15 = fp_mont_sqr_n64(&x15, 15);
    let x30 = p256_fp_mont_mul64(&t15, &x15);
    let t30 = fp_mont_sqr_n64(&x30, 2);
    let x32 = p256_fp_mont_mul64(&t30, &x2);
    proof {
        let p = spec_p256_p();
        let x = (spec_u64x4_val(x1) * spec_fp_rinv()) % p;
        lemma_p256_constants64_facts();
        lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(x1));
        lemma_mod_small_int(spec_u64x4_val(x1) as int, p as int);
        lemma_mod_small_int(x as int, p as int);
        assert(spec_pow(x, 0) == 1);
        assert(spec_pow(x, 1) == x * 1 && x * 1 == x);
        assert(spec_u64x4_val(x1) == ((spec_pow(x, 1) % p) * pow_256()) % p);
        assert(
            spec_pow(2, 2) == 4nat
                && spec_pow(2, 3) == 8nat
                && spec_pow(2, 6) == 64nat
                && spec_pow(2, 15) == 32768nat
        ) by (compute_only);
        lemma_fp_mont_pow_mul(x, 1, 1, spec_u64x4_val(x1), spec_u64x4_val(x1), spec_u64x4_val(&t1));
        lemma_fp_mont_pow_mul(x, 2, 1, spec_u64x4_val(&t1), spec_u64x4_val(x1), spec_u64x4_val(&x2));
        lemma_fp_mont_pow_mul(x, 3, 3, spec_u64x4_val(&x2), spec_u64x4_val(&x2), spec_u64x4_val(&t2));
        lemma_fp_mont_pow_mul(x, 6, 1, spec_u64x4_val(&t2), spec_u64x4_val(x1), spec_u64x4_val(&x3));
        lemma_fp_mont_pow_sqr_n(x, 7, 3, spec_u64x4_val(&x3), spec_u64x4_val(&t3));
        lemma_fp_mont_pow_mul(x, 56, 7, spec_u64x4_val(&t3), spec_u64x4_val(&x3), spec_u64x4_val(&x6));
        lemma_fp_mont_pow_sqr_n(x, 63, 6, spec_u64x4_val(&x6), spec_u64x4_val(&t6));
        lemma_fp_mont_pow_mul(x, 4032, 63, spec_u64x4_val(&t6), spec_u64x4_val(&x6), spec_u64x4_val(&x12));
        lemma_fp_mont_pow_sqr_n(x, 4095, 3, spec_u64x4_val(&x12), spec_u64x4_val(&t12));
        lemma_fp_mont_pow_mul(x, 32760, 7, spec_u64x4_val(&t12), spec_u64x4_val(&x3), spec_u64x4_val(&x15));
        lemma_fp_mont_pow_sqr_n(x, 32767, 15, spec_u64x4_val(&x15), spec_u64x4_val(&t15));
        lemma_fp_mont_pow_mul(x, 1073709056, 32767, spec_u64x4_val(&t15), spec_u64x4_val(&x15), spec_u64x4_val(&x30));
        lemma_fp_mont_pow_sqr_n(x, 0x3fff_ffffnat, 2, spec_u64x4_val(&x30), spec_u64x4_val(&t30));
        lemma_fp_mont_pow_mul(x, 0xffff_fffcnat, 3, spec_u64x4_val(&t30), spec_u64x4_val(&x2), spec_u64x4_val(&x32));
    }
    (x30, x32)
}

/// Constant-time addition-chain Fermat inversion `(base^(p - 2) * R) mod p` over `F_p`
/// (`p - 2 = 2^256 - 2^224 + 2^192 + 2^96 - 3`: 255 squarings + 12 multiplications).
#[verifier::rlimit(30)]
#[inline(never)]
/// @ct_contract(id = P256FpInvMont64, pub_alt(base_mont), pub_alt_m2_pub, secret(base_mont), exit_pub(sret), nonvol = m3_secret_param)
pub fn p256_fp_inv_mont64(base_mont: &U256x64) -> (res_mont: U256x64)
    ensures
        spec_u64x4_val(&res_mont) < spec_p256_p(),
        ({
            let x = (spec_u64x4_val(base_mont) * spec_fp_rinv()) % spec_p256_p();
            spec_u64x4_val(&res_mont) == (spec_fp_inv(x) * pow_256()) % spec_p256_p()
        }),
        spec_fp_from_mont(spec_u64x4_val(&res_mont))
            == spec_fp_inv(spec_fp_from_mont(spec_u64x4_val(base_mont))),
{
    let p64 = p256_p64();
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(base_mont);
    }
    let x1 = u64x4_reduce_once(base_mont, &p64);
    let (x30, x32) = fp_inv_low32_mont64(&x1);

    let s1 = fp_mont_sqr_n64(&x32, 32);
    let a1 = p256_fp_mont_mul64(&s1, &x1);
    let s2 = fp_mont_sqr_n64(&a1, 128);
    let a2 = p256_fp_mont_mul64(&s2, &x32);
    let s3 = fp_mont_sqr_n64(&a2, 32);
    let a3 = p256_fp_mont_mul64(&s3, &x32);
    let s4 = fp_mont_sqr_n64(&a3, 30);
    let a4 = p256_fp_mont_mul64(&s4, &x30);
    let s5 = fp_mont_sqr_n64(&a4, 2);
    let res_mont = p256_fp_mont_mul64(&s5, &x1);
    proof {
        let p = spec_p256_p();
        let x = (spec_u64x4_val(base_mont) * spec_fp_rinv()) % p;
        lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(base_mont));
        assert((spec_u64x4_val(&x1) * spec_fp_rinv()) % p == x);
        lemma_mod_small_int(spec_u64x4_val(&x1) as int, p as int);
        lemma_mod_small_int(x as int, p as int);
        assert(spec_pow(x, 0) == 1);
        assert(spec_pow(x, 1) == x * 1 && x * 1 == x);
        assert(spec_u64x4_val(&x1) == ((spec_pow(x, 1) % p) * pow_256()) % p);

        assert(spec_pow(2, 128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat) by {
            assert(spec_pow(2, 32) == 0x1_0000_0000nat) by (compute_only);
            assert(
                spec_pow(0x1_0000_0000nat, 4)
                    == 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
            ) by (compute_only);
            lemma_pow_mul(2, 32, 4);
            assert(32nat * 4nat == 128nat);
        };
        assert(
            spec_pow(2, 2) == 4nat
                && spec_pow(2, 30) == 0x4000_0000nat
                && spec_pow(2, 32) == 0x1_0000_0000nat
                && 0xffff_ffffnat * 0x1_0000_0000nat == 0xffff_ffff_0000_0000nat
                && 0xffff_ffff_0000_0000nat + 1nat == 0xffff_ffff_0000_0001nat
                && 0xffff_ffff_0000_0001nat * 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
                    == 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_0000_0000nat
                && 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_0000_0000nat
                    + 0xffff_ffffnat
                    == 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffffnat
                && 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffffnat
                    * 0x1_0000_0000nat
                    == 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_0000_0000nat
                && 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_0000_0000nat
                    + 0xffff_ffffnat
                    == 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_ffff_ffffnat
                && 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_ffff_ffffnat
                    * 0x4000_0000nat
                    == 0x3fff_ffff_c000_0000_4000_0000_0000_0000_0000_0000_3fff_ffff_ffff_ffff_c000_0000nat
                && 0x3fff_ffff_c000_0000_4000_0000_0000_0000_0000_0000_3fff_ffff_ffff_ffff_c000_0000nat
                    + 0x3fff_ffffnat
                    == 0x3fff_ffff_c000_0000_4000_0000_0000_0000_0000_0000_3fff_ffff_ffff_ffff_ffff_ffffnat
                && 0x3fff_ffff_c000_0000_4000_0000_0000_0000_0000_0000_3fff_ffff_ffff_ffff_ffff_ffffnat
                    * 4nat
                    == 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_ffff_ffff_ffff_fffcnat
                && 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_ffff_ffff_ffff_fffcnat
                    + 1nat == (spec_p256_p() - 2) as nat
        ) by (compute_only);

        let e_x30: nat = 0x3fff_ffffnat;
        let e_x32: nat = 0xffff_ffffnat;
        lemma_fp_mont_pow_sqr_n(x, e_x32, 32, spec_u64x4_val(&x32), spec_u64x4_val(&s1));
        let e_s1: nat = 0xffff_ffff_0000_0000nat;
        lemma_fp_mont_pow_mul(x, e_s1, 1, spec_u64x4_val(&s1), spec_u64x4_val(&x1), spec_u64x4_val(&a1));
        let e_a1: nat = 0xffff_ffff_0000_0001nat;
        lemma_fp_mont_pow_sqr_n(x, e_a1, 128, spec_u64x4_val(&a1), spec_u64x4_val(&s2));
        let e_s2: nat = 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_0000_0000nat;
        lemma_fp_mont_pow_mul(x, e_s2, e_x32, spec_u64x4_val(&s2), spec_u64x4_val(&x32), spec_u64x4_val(&a2));
        let e_a2: nat = 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffffnat;
        lemma_fp_mont_pow_sqr_n(x, e_a2, 32, spec_u64x4_val(&a2), spec_u64x4_val(&s3));
        let e_s3: nat = 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_0000_0000nat;
        lemma_fp_mont_pow_mul(x, e_s3, e_x32, spec_u64x4_val(&s3), spec_u64x4_val(&x32), spec_u64x4_val(&a3));
        let e_a3: nat = 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_ffff_ffffnat;
        lemma_fp_mont_pow_sqr_n(x, e_a3, 30, spec_u64x4_val(&a3), spec_u64x4_val(&s4));
        let e_s4: nat = 0x3fff_ffff_c000_0000_4000_0000_0000_0000_0000_0000_3fff_ffff_ffff_ffff_c000_0000nat;
        lemma_fp_mont_pow_mul(x, e_s4, e_x30, spec_u64x4_val(&s4), spec_u64x4_val(&x30), spec_u64x4_val(&a4));
        let e_a4: nat = 0x3fff_ffff_c000_0000_4000_0000_0000_0000_0000_0000_3fff_ffff_ffff_ffff_ffff_ffffnat;
        lemma_fp_mont_pow_sqr_n(x, e_a4, 2, spec_u64x4_val(&a4), spec_u64x4_val(&s5));
        let e_s5: nat = 0xffff_ffff_0000_0001_0000_0000_0000_0000_0000_0000_ffff_ffff_ffff_ffff_ffff_fffcnat;
        lemma_fp_mont_pow_mul(x, e_s5, 1, spec_u64x4_val(&s5), spec_u64x4_val(&x1), spec_u64x4_val(&res_mont));
        assert(e_s5 + 1 == (spec_p256_p() - 2) as nat);
        lemma_pow_mod_eq_pow(x, (p - 2) as nat, p);
        assert(spec_fp_inv(x) == spec_pow(x, (p - 2) as nat) % p);
        lemma_fp_mont_hom_roundtrip(spec_fp_inv(x), spec_u64x4_val(&res_mont));
        lemma_fp_inv_props(x);
        lemma_mod_small_int(spec_fp_inv(x) as int, p as int);
    }
    res_mont
}

/// Montgomery-domain modular exponentiation `(base^exp * R) mod p` for public exponent `exp`.
/// Fast-paths `exp == p - 2` via `p256_fp_inv_mont64` and executes on 4x64-bit limbs.
#[inline(never)]
pub fn p256_fp_pow_mod_mont(base_mont: &U256, exp: &U256) -> (res_mont: U256)
    ensures
        spec_u256_val(base_mont) < spec_p256_p() ==> spec_u256_val(&res_mont) < spec_p256_p(),
{
    let bm64 = u256_to_u64x4(base_mont);
    let pm2 = p256_p_minus_2();
    if u256_eq(exp, &pm2) {
        let out64 = p256_fp_inv_mont64(&bm64);
        return u64x4_to_u256(&out64);
    }
    let p64 = p256_p64();
    let mut res = p256_r_mod_p64();
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&bm64);
    }
    let bm_red = u64x4_reduce_once(&bm64, &p64);
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_u64x4_val(&bm_red) < spec_p256_p(),
            spec_u64x4_val(&res) < spec_p256_p(),
        decreases 256 - i,
    {
        let bit_pos = 255 - i;
        let word_idx = bit_pos / 32;
        let bit_shift = (bit_pos % 32) as u32;
        let ew: u32 = exp[word_idx];
        let bit_u32: u32 = (ew >> bit_shift) & 1;
        let sq = p256_fp_mont_mul64(&res, &res);
        res = sq;
        if bit_u32 != 0 {
            res = p256_fp_mont_mul64(&res, &bm_red);
        }
        i += 1;
    }
    u64x4_to_u256(&res)
}

pub(crate) proof fn lemma_pow_mod_bound(base: nat, exp: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_pow_mod(base, exp, m) < m,
    decreases exp,
{
    if exp == 0 {
        assert(1nat % m < m) by (nonlinear_arith)
            requires
                m > 0,
        ;
    } else {
        lemma_pow_mod_bound(base, exp / 2, m);
        let half = spec_pow_mod(base, exp / 2, m);
        let sq = (half * half) % m;
        assert(sq < m) by (nonlinear_arith)
            requires
                m > 0,
                sq == (half * half) % m,
        ;
        if exp % 2 == 1 {
            let prod = (sq * (base % m)) % m;
            assert(prod < m) by (nonlinear_arith)
                requires
                    m > 0,
                    prod == (sq * (base % m)) % m,
            ;
        }
    }
}

/// Fast constant-time scalar modular exponentiation `base^exp mod n` for public exponent `exp` (`n - 2`),
/// executing entirely in 4x64-bit Montgomery domain (`F_n`) and proving exact equivalence to `spec_pow_mod`.
#[inline(never)]
pub fn p256_fn_pow_mod(base: &U256, exp: &U256) -> (res: U256)
    ensures
        spec_u256_val(&res) < spec_p256_n(),
        spec_u256_val(base) < 2 * spec_p256_n()
            ==> spec_u256_val(&res)
                == spec_pow_mod(spec_u256_val(base), spec_u256_val(exp), spec_p256_n()),
{
    let base64 = u256_to_u64x4(base);
    let base_m = p256_fn_to_mont64(&base64);
    let mut res_m = p256_r_mod_n64();
    proof {
        lemma_p256_constants64_facts();
        lemma_mod_small_int(1, spec_p256_n() as int);
        assert(1nat * pow_256() == pow_256());
    }
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_u64x4_val(&base_m) < spec_p256_n(),
            spec_u64x4_val(&res_m) < spec_p256_n(),
            spec_u256_val(base) < 2 * spec_p256_n() ==> (
                spec_u64x4_val(&base_m) == (spec_u256_val(base) * pow_256()) % spec_p256_n()
                && spec_u64x4_val(&res_m)
                    == (spec_pow_mod(
                        spec_u256_val(base),
                        spec_u256_top_bits(exp@, i as nat),
                        spec_p256_n(),
                    ) * pow_256()) % spec_p256_n()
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
        let ghost prev_m = spec_u64x4_val(&res_m);
        let sq_next = p256_fn_mont_mul64(&res_m, &res_m);
        res_m = sq_next;
        let ghost sq_m = spec_u64x4_val(&res_m);
        if bit_u32 != 0 {
            let mul_next = p256_fn_mont_mul64(&res_m, &base_m);
            res_m = mul_next;
        }
        proof {
            if spec_u256_val(base) < 2 * spec_p256_n() {
                let nv = spec_p256_n();
                let bv = spec_u256_val(base);
                let r = pow_256();
                let (rinv, k) = lemma_p256_fn_rinv();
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
                let half = spec_pow_mod(bv, top_i, nv);
                let sq = (half * half) % nv;
                lemma_mont_domain_mul_eval(half, half, prev_m, prev_m, sq_m, r, rinv, k, nv);
                if top_next == 0 {
                    assert(top_i == 0 && b_n == 0);
                    lemma_mod_small_int(1, nv as int);
                    assert(half == 1);
                    assert(half * half == 1) by (nonlinear_arith)
                        requires
                            half == 1,
                    ;
                    assert(sq == 1);
                    assert(spec_pow_mod(bv, top_next, nv) == 1);
                } else if bit_u32 != 0 {
                    assert(b_n == 1);
                    lemma_mont_domain_mul_eval(
                        sq,
                        bv,
                        sq_m,
                        spec_u64x4_val(&base_m),
                        spec_u64x4_val(&res_m),
                        r,
                        rinv,
                        k,
                        nv,
                    );
                    let qb = (bv / nv) as int;
                    let rb = (bv % nv) as int;
                    let sq_i = sq as int;
                    let bv_i = bv as int;
                    let nv_i = nv as int;
                    assert(bv_i == qb * nv_i + rb) by (nonlinear_arith)
                        requires
                            nv_i > 0,
                            qb == bv_i / nv_i,
                            rb == bv_i % nv_i,
                    ;
                    assert(sq_i * bv_i - sq_i * rb == (sq_i * qb) * nv_i) by (nonlinear_arith)
                        requires
                            bv_i == qb * nv_i + rb,
                    ;
                    lemma_mod_congruent_eq(sq_i * rb, sq_i * bv_i, sq_i * qb, nv_i);
                    assert((sq * (bv % nv)) % nv == (sq * bv) % nv);
                    assert(spec_pow_mod(bv, top_next, nv) == (sq * bv) % nv);
                } else {
                    assert(b_n == 0);
                    assert(spec_pow_mod(bv, top_next, nv) == sq);
                }
            }
        }
        i += 1;
    }
    let res64 = p256_fn_from_mont64(&res_m);
    let res = u64x4_to_u256(&res64);
    proof {
        lemma_top_bits_256_eq_val(exp);
        if spec_u256_val(base) < 2 * spec_p256_n() {
            let nv = spec_p256_n();
            let target = spec_pow_mod(spec_u256_val(base), spec_u256_val(exp), nv);
            lemma_pow_mod_bound(spec_u256_val(base), spec_u256_val(exp), nv);
            let (rinv, k) = lemma_p256_fn_rinv();
            lemma_mod_small_int(spec_u64x4_val(&res_m) as int, nv as int);
            lemma_cancel_r_mod(spec_u256_val(&res), target, pow_256(), rinv, k, nv);
        }
    }
    res
}


} // verus!
