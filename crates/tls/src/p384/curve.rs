use crate::p384::arith::{
    U384x64, p384_fp_inv_mont64, p384_fp_mont_mul64, p384_one64, p384_p64, p384_r_mod_p64,
    p384_zero64, u384x64_add_mod, u384x64_cmov_inline, u384x64_is_zero_ct, u384x64_sub_mod,
    zeroize_u384x64,
};
use vstd::prelude::*;

verus! {

#[cfg(verus_only)]
use crate::p384::arith::{
    lemma_p384_constants64_facts, pow_64, pow_128, pow_192, pow_256, pow_320, pow_384,
    spec_p384_fp_from_mont, spec_u384x64_val,
};
#[cfg(verus_only)]
use crate::p384::{
    lemma_p384_basepoint_on_curve, lemma_p384_fp_inv_mul, lemma_p384_jac_add_affine,
    lemma_p384_jac_add_on_curve, lemma_p384_jac_double_affine, lemma_p384_jac_double_on_curve,
    lemma_p384_jac_to_affine_wf, lemma_p384_scalar_mul_add, lemma_p384_scalar_mul_wf,
    spec_on_p384_jacobian_vals, spec_p384_add_affine, spec_p384_affine_wf, spec_p384_fp_inv,
    spec_p384_g, spec_p384_gx, spec_p384_gy, spec_p384_jac_add, spec_p384_jac_double,
    spec_p384_jac_to_affine, spec_p384_p, spec_p384_rinv_mod_p, spec_p384_scalar_mul,
    spec_p384_unmont, P384Affine, P384JacSpec,
};

#[derive(Clone, Copy)]
pub struct P384Point64 {
    pub x: U384x64,
    pub y: U384x64,
    pub z: U384x64,
}

pub open spec fn spec_p384_jac_point_from_mont(pt: &P384Point64) -> P384JacSpec {
    P384JacSpec {
        x: spec_p384_fp_from_mont(spec_u384x64_val(&pt.x)),
        y: spec_p384_fp_from_mont(spec_u384x64_val(&pt.y)),
        z: spec_p384_fp_from_mont(spec_u384x64_val(&pt.z)),
    }
}

pub open spec fn spec_p384_point64_wf(pt: &P384Point64) -> bool {
    spec_u384x64_val(&pt.x) < spec_p384_p()
        && spec_u384x64_val(&pt.y) < spec_p384_p()
        && spec_u384x64_val(&pt.z) < spec_p384_p()
}

/// Constant-time zeroization of a Jacobian `P384Point64`.
#[inline(never)]
pub fn zeroize_p384_point64(pt: &mut P384Point64)
    ensures
        forall|i: int| 0 <= i < 6 ==> final(pt).x@[i] == 0u64,
        forall|i: int| 0 <= i < 6 ==> final(pt).y@[i] == 0u64,
        forall|i: int| 0 <= i < 6 ==> final(pt).z@[i] == 0u64,
{
    zeroize_u384x64(&mut pt.x);
    zeroize_u384x64(&mut pt.y);
    zeroize_u384x64(&mut pt.z);
}

#[inline(always)]
pub fn p384_point64_cmov(a: &P384Point64, b: &P384Point64, choice: u64) -> (out: P384Point64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> (out.x@ == a.x@ && out.y@ == a.y@ && out.z@ == a.z@),
        choice == 1 ==> (out.x@ == b.x@ && out.y@ == b.y@ && out.z@ == b.z@),
        choice == 0 ==> spec_p384_jac_point_from_mont(&out) == spec_p384_jac_point_from_mont(a),
        choice == 1 ==> spec_p384_jac_point_from_mont(&out) == spec_p384_jac_point_from_mont(b),
{
    let x = u384x64_cmov_inline(&a.x, &b.x, choice);
    let y = u384x64_cmov_inline(&a.y, &b.y, choice);
    let z = u384x64_cmov_inline(&a.z, &b.z, choice);
    P384Point64 { x, y, z }
}

// ---------------------------------------------------------------------------
// Field Arithmetic Helpers (Montgomery & Integer Equivalence)
// ---------------------------------------------------------------------------

proof fn lemma_from_mont_lt_p(xm: nat)
    ensures
        spec_p384_fp_from_mont(xm) < spec_p384_p(),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants64_facts();
    vstd::arithmetic::div_mod::lemma_mod_bound(
        (xm * spec_p384_rinv_mod_p()) as int,
        spec_p384_p() as int,
    );
}

proof fn lemma_from_mont_add(a: nat, b: nat, sum: nat)
    requires
        a < spec_p384_p(),
        b < spec_p384_p(),
        sum == (a + b) % spec_p384_p(),
    ensures
        spec_p384_fp_from_mont(sum)
            == (spec_p384_fp_from_mont(a) + spec_p384_fp_from_mont(b)) % spec_p384_p(),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let rinv = spec_p384_rinv_mod_p();
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((a + b) as int, rinv as int, pi);
    assert((a + b) * rinv == a * rinv + b * rinv) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_add_mod_noop((a * rinv) as int, (b * rinv) as int, pi);
}

proof fn lemma_from_mont_sub(a: nat, b: nat, diff: nat)
    requires
        a < spec_p384_p(),
        b < spec_p384_p(),
        diff == (((a + spec_p384_p()) - b) as nat) % spec_p384_p(),
    ensures
        spec_p384_fp_from_mont(diff)
            == ((spec_p384_fp_from_mont(a) as int - spec_p384_fp_from_mont(b) as int) % (spec_p384_p() as int)) as nat,
{
    reveal(spec_p384_unmont);
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let rinv = spec_p384_rinv_mod_p();
    let ri = rinv as int;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        ((a + p) - b) as int,
        ri,
        pi,
    );
    assert((((a as int + pi) - (b as int)) * ri) == (a as int - b as int) * ri + ri * pi)
        by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        rinv as int,
        ((a as int - b as int) * ri),
        pi,
    );
    assert((a as int - b as int) * ri == (a as int) * ri - (b as int) * ri) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop((a as int) * ri, (b as int) * ri, pi);
}

proof fn lemma_from_mont_zero_iff(xm: nat)
    requires
        xm < spec_p384_p(),
    ensures
        (spec_p384_fp_from_mont(xm) == 0) <==> (xm == 0),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let r = pow_384();
    let rinv = spec_p384_rinv_mod_p();
    if spec_p384_fp_from_mont(xm) == 0 {
        let a: int = (xm * rinv) as int;
        let ri: int = r as int;
        assert(a % pi == 0);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(a, ri, pi);
        assert((a % pi) * ri == 0) by (nonlinear_arith)
            requires a % pi == 0;
        assert((a * ri) % pi == 0);
        assert(a * ri == (xm as int) * (ri * (rinv as int))) by (nonlinear_arith)
            requires a == (xm * rinv) as int;
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(xm as int, ri * (rinv as int), pi);
        assert((ri * (rinv as int)) % pi == 1);
        assert(((xm as int) * 1) % pi == 0);
        vstd::arithmetic::div_mod::lemma_small_mod(xm, p);
    } else if xm == 0 {
        assert(0nat * rinv == 0nat);
        vstd::arithmetic::div_mod::lemma_small_mod(0, p);
    }
}

proof fn lemma_from_mont_eq_iff(a: nat, b: nat)
    requires
        a < spec_p384_p(),
        b < spec_p384_p(),
    ensures
        (spec_p384_fp_from_mont(a) == spec_p384_fp_from_mont(b)) <==> (a == b),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let r = pow_384();
    let rinv = spec_p384_rinv_mod_p();
    if spec_p384_fp_from_mont(a) == spec_p384_fp_from_mont(b) {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((a * rinv) as int, r as int, pi);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((b * rinv) as int, r as int, pi);
        assert((a * rinv) * r == a * (r * rinv)) by (nonlinear_arith);
        assert((b * rinv) * r == b * (r * rinv)) by (nonlinear_arith);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(a as int, (r * rinv) as int, pi);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(b as int, (r * rinv) as int, pi);
        vstd::arithmetic::div_mod::lemma_small_mod(a, p);
        vstd::arithmetic::div_mod::lemma_small_mod(b, p);
    }
}

proof fn lemma_r_mod_p_from_mont()
    ensures
        spec_p384_fp_from_mont(pow_384() % spec_p384_p()) == 1,
{
    reveal(spec_p384_unmont);
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        pow_384() as int,
        spec_p384_rinv_mod_p() as int,
        p as int,
    );
}

#[inline(always)]
fn fp_add_mont(a: &U384x64, b: &U384x64, p64: &U384x64) -> (out: U384x64)
    requires
        spec_u384x64_val(p64) == spec_p384_p(),
        spec_u384x64_val(a) < spec_p384_p(),
        spec_u384x64_val(b) < spec_p384_p(),
    ensures
        spec_u384x64_val(&out) < spec_p384_p(),
        spec_p384_fp_from_mont(spec_u384x64_val(&out))
            == (spec_p384_fp_from_mont(spec_u384x64_val(a))
                + spec_p384_fp_from_mont(spec_u384x64_val(b))) % spec_p384_p(),
{
    let out = u384x64_add_mod(a, b, p64);
    proof {
        lemma_from_mont_add(spec_u384x64_val(a), spec_u384x64_val(b), spec_u384x64_val(&out));
    }
    out
}

#[inline(always)]
fn fp_sub_mont(a: &U384x64, b: &U384x64, p64: &U384x64) -> (out: U384x64)
    requires
        spec_u384x64_val(p64) == spec_p384_p(),
        spec_u384x64_val(a) < spec_p384_p(),
        spec_u384x64_val(b) < spec_p384_p(),
    ensures
        spec_u384x64_val(&out) < spec_p384_p(),
        spec_p384_fp_from_mont(spec_u384x64_val(&out))
            == ((spec_p384_fp_from_mont(spec_u384x64_val(a)) as int
                - spec_p384_fp_from_mont(spec_u384x64_val(b)) as int) % (spec_p384_p() as int)) as nat,
{
    let out = u384x64_sub_mod(a, b, p64);
    proof {
        lemma_from_mont_sub(spec_u384x64_val(a), spec_u384x64_val(b), spec_u384x64_val(&out));
    }
    out
}

// ---------------------------------------------------------------------------
// Point Doubling & Mixed Addition (Montgomery Jacobian, Constant-Time)
// ---------------------------------------------------------------------------

proof fn lemma_jac_double_formula_bridge(
    x1: int,
    y1: int,
    z1: int,
    z1_sq: int,
    xmz: int,
    xpz: int,
    prod: int,
    m2: int,
    m: int,
    y1_sq: int,
    xy2: int,
    s2: int,
    s: int,
    msq: int,
    two_s: int,
    x3: int,
    smx: int,
    msmx: int,
    y4: int,
    y4_2: int,
    y4_4: int,
    y4_8: int,
    y3: int,
    yz: int,
    z3: int,
    pi: int,
)
    requires
        pi > 3,
        0 <= x1 < pi && 0 <= y1 < pi && 0 <= z1 < pi,
        z1_sq == (z1 * z1) % pi,
        xmz == (x1 - z1_sq) % pi,
        xpz == (x1 + z1_sq) % pi,
        prod == (xmz * xpz) % pi,
        m2 == (prod + prod) % pi,
        m == (m2 + prod) % pi,
        y1_sq == (y1 * y1) % pi,
        xy2 == (x1 * y1_sq) % pi,
        s2 == (xy2 + xy2) % pi,
        s == (s2 + s2) % pi,
        msq == (m * m) % pi,
        two_s == (s + s) % pi,
        x3 == (msq - two_s) % pi,
        smx == (s - x3) % pi,
        msmx == (m * smx) % pi,
        y4 == (y1_sq * y1_sq) % pi,
        y4_2 == (y4 + y4) % pi,
        y4_4 == (y4_2 + y4_2) % pi,
        y4_8 == (y4_4 + y4_4) % pi,
        y3 == (msmx - y4_8) % pi,
        yz == (y1 * z1) % pi,
        z3 == (yz + yz) % pi,
    ensures
        ({
            let m_spec = 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
            let s_spec = 4 * x1 * y1 * y1;
            let x3_spec = (m_spec * m_spec - 2 * s_spec) % pi;
            let y3_spec = (m_spec * (s_spec - x3_spec) - 8 * y1 * y1 * y1 * y1) % pi;
            let z3_spec = (2 * y1 * z1) % pi;
            x3 == x3_spec && y3 == y3_spec && z3 == z3_spec
        }),
{
    let m_spec = 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
    let s_spec = 4 * x1 * y1 * y1;
    // m == m_spec % pi
    vstd::arithmetic::div_mod::lemma_small_mod(x1 as nat, pi as nat);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(x1, z1 * z1, pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x1, z1 * z1, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(x1 - z1 * z1, x1 + z1 * z1, pi);
    let p_spec = (x1 - z1 * z1) * (x1 + z1 * z1);
    assert(prod == p_spec % pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(p_spec, p_spec, pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(p_spec + p_spec, p_spec, pi);
    assert(p_spec + p_spec + p_spec == m_spec) by (nonlinear_arith)
        requires
            p_spec == (x1 - z1 * z1) * (x1 + z1 * z1),
            m_spec == 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
    assert(m == m_spec % pi);

    // s == s_spec % pi
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(x1, y1 * y1, pi);
    assert(x1 * (y1 * y1) == x1 * y1 * y1) by (nonlinear_arith);
    let xy_spec = x1 * y1 * y1;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(xy_spec, xy_spec, pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(xy_spec + xy_spec, xy_spec + xy_spec, pi);
    assert((xy_spec + xy_spec) + (xy_spec + xy_spec) == s_spec) by (nonlinear_arith)
        requires xy_spec == x1 * y1 * y1, s_spec == 4 * x1 * y1 * y1;
    assert(s == s_spec % pi);

    // x3 == (m_spec^2 - 2*s_spec) % pi
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(m_spec, m_spec, pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(s_spec, s_spec, pi);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(m_spec * m_spec, 2 * s_spec, pi);

    // y4_8 == (8 * y1^4) % pi
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(y1 * y1, y1 * y1, pi);
    assert((y1 * y1) * (y1 * y1) == y1 * y1 * y1 * y1) by (nonlinear_arith);
    let y4_spec = y1 * y1 * y1 * y1;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(y4_spec, y4_spec, pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(2 * y4_spec, 2 * y4_spec, pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(4 * y4_spec, 4 * y4_spec, pi);
    assert(y4_8 == (8 * y4_spec) % pi);

    // y3 == (m_spec * (s_spec - x3) - 8 * y1^4) % pi
    assert(0 <= x3 < pi);
    vstd::arithmetic::div_mod::lemma_small_mod(x3 as nat, pi as nat);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(s_spec, x3, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(m_spec, s_spec - x3, pi);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(m_spec * (s_spec - x3), 8 * y4_spec, pi);

    // z3 == (2 * y1 * z1) % pi
    vstd::arithmetic::div_mod::lemma_add_mod_noop(y1 * z1, y1 * z1, pi);
    assert((y1 * z1) + (y1 * z1) == 2 * y1 * z1) by (nonlinear_arith);
    assert(8 * y4_spec == 8 * y1 * y1 * y1 * y1) by (nonlinear_arith)
        requires y4_spec == y1 * y1 * y1 * y1;
    let x3_spec = (m_spec * m_spec - 2 * s_spec) % pi;
    assert(x3 == x3_spec);
    assert(m_spec * (s_spec - x3) == m_spec * (s_spec - x3_spec));
    assert(z3 == (2 * y1 * z1) % pi);
}

/// Constant-time Jacobian point doubling in Montgomery representation.
#[verifier::rlimit(25)]
#[inline(never)]
pub fn p384_point_double_mont64(pt: &P384Point64) -> (out: P384Point64)
    requires
        spec_p384_point64_wf(pt),
    ensures
        spec_p384_point64_wf(&out),
        spec_p384_jac_point_from_mont(&out)
            == spec_p384_jac_double(spec_p384_jac_point_from_mont(pt)),
{
    let p64 = p384_p64();
    let r_p = p384_r_mod_p64();
    let zero = p384_zero64();

    let z1_sq = p384_fp_mont_mul64(&pt.z, &pt.z);
    let xmz = fp_sub_mont(&pt.x, &z1_sq, &p64);
    let xpz = fp_add_mont(&pt.x, &z1_sq, &p64);
    let prod = p384_fp_mont_mul64(&xmz, &xpz);
    let m2 = fp_add_mont(&prod, &prod, &p64);
    let m = fp_add_mont(&m2, &prod, &p64);

    let y1_sq = p384_fp_mont_mul64(&pt.y, &pt.y);
    let xy2 = p384_fp_mont_mul64(&pt.x, &y1_sq);
    let s2 = fp_add_mont(&xy2, &xy2, &p64);
    let s = fp_add_mont(&s2, &s2, &p64);

    let msq = p384_fp_mont_mul64(&m, &m);
    let two_s = fp_add_mont(&s, &s, &p64);
    let x3 = fp_sub_mont(&msq, &two_s, &p64);

    let smx = fp_sub_mont(&s, &x3, &p64);
    let msmx = p384_fp_mont_mul64(&m, &smx);
    let y4 = p384_fp_mont_mul64(&y1_sq, &y1_sq);
    let y4_2 = fp_add_mont(&y4, &y4, &p64);
    let y4_4 = fp_add_mont(&y4_2, &y4_2, &p64);
    let y4_8 = fp_add_mont(&y4_4, &y4_4, &p64);
    let y3 = fp_sub_mont(&msmx, &y4_8, &p64);

    let yz = p384_fp_mont_mul64(&pt.y, &pt.z);
    let z3 = fp_add_mont(&yz, &yz, &p64);

    let generic = P384Point64 { x: x3, y: y3, z: z3 };
    let inf = P384Point64 { x: r_p, y: r_p, z: zero };

    let z_zero = u384x64_is_zero_ct(&pt.z);
    let y_zero = u384x64_is_zero_ct(&pt.y);
    let is_inf = z_zero | y_zero;
    assert(is_inf <= 1u64 && ((is_inf == 1u64) <==> (z_zero == 1u64 || y_zero == 1u64)))
        by (bit_vector)
        requires
            z_zero <= 1u64,
            y_zero <= 1u64,
            is_inf == (z_zero | y_zero),
    ;
    let out = p384_point64_cmov(&generic, &inf, is_inf);

    proof {
        reveal(spec_p384_jac_double);
        lemma_p384_constants64_facts();
        let p = spec_p384_p();
        let pi = p as int;
        let pt_fm = spec_p384_jac_point_from_mont(pt);
        lemma_from_mont_lt_p(spec_u384x64_val(&pt.x));
        lemma_from_mont_lt_p(spec_u384x64_val(&pt.y));
        lemma_from_mont_lt_p(spec_u384x64_val(&pt.z));
        vstd::arithmetic::div_mod::lemma_small_mod(pt_fm.x, p);
        vstd::arithmetic::div_mod::lemma_small_mod(pt_fm.y, p);
        vstd::arithmetic::div_mod::lemma_small_mod(pt_fm.z, p);
        lemma_from_mont_zero_iff(spec_u384x64_val(&pt.z));
        lemma_from_mont_zero_iff(spec_u384x64_val(&pt.y));
        if is_inf == 1u64 {
            lemma_r_mod_p_from_mont();
            lemma_from_mont_zero_iff(0);
        } else {
            lemma_jac_double_formula_bridge(
                pt_fm.x as int,
                pt_fm.y as int,
                pt_fm.z as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&z1_sq)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&xmz)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&xpz)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&prod)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&m2)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&m)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&y1_sq)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&xy2)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&s2)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&s)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&msq)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&two_s)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&x3)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&smx)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&msmx)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&y4)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&y4_2)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&y4_4)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&y4_8)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&y3)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&yz)) as int,
                spec_p384_fp_from_mont(spec_u384x64_val(&z3)) as int,
                pi,
            );
        }
    }
    out
}

proof fn lemma_jac_mixed_add_formula_bridge(
    x1: int,
    y1: int,
    z1: int,
    x2: int,
    y2: int,
    z1_sq: int,
    u2: int,
    z1_cu: int,
    s2: int,
    h: int,
    r: int,
    h2: int,
    h3: int,
    v: int,
    r2: int,
    r2mh3: int,
    two_v: int,
    x3: int,
    vmx3: int,
    rvmx3: int,
    y1h3: int,
    y3: int,
    z3: int,
    pi: int,
)
    requires
        pi > 3,
        0 <= x1 < pi && 0 <= y1 < pi && 0 <= z1 < pi,
        0 <= x2 < pi && 0 <= y2 < pi,
        z1_sq == (z1 * z1) % pi,
        u2 == (x2 * z1_sq) % pi,
        z1_cu == (z1_sq * z1) % pi,
        s2 == (y2 * z1_cu) % pi,
        h == (u2 - x1) % pi,
        r == (s2 - y1) % pi,
        h2 == (h * h) % pi,
        h3 == (h * h2) % pi,
        v == (x1 * h2) % pi,
        r2 == (r * r) % pi,
        r2mh3 == (r2 - h3) % pi,
        two_v == (v + v) % pi,
        x3 == (r2mh3 - two_v) % pi,
        vmx3 == (v - x3) % pi,
        rvmx3 == (r * vmx3) % pi,
        y1h3 == (y1 * h3) % pi,
        y3 == (rvmx3 - y1h3) % pi,
        z3 == (z1 * h) % pi,
    ensures
        ({
            let u1_s = x1 % pi;
            let u2_s = (x2 * z1 * z1) % pi;
            let s1_s = y1 % pi;
            let s2_s = (y2 * z1 * z1 * z1) % pi;
            let h_s = u2_s - u1_s;
            let r_s = s2_s - s1_s;
            let v_s = u1_s * h_s * h_s;
            let x3_s = (r_s * r_s - h_s * h_s * h_s - 2 * v_s) % pi;
            let y3_s = (r_s * (v_s - x3_s) - s1_s * h_s * h_s * h_s) % pi;
            let z3_s = (z1 * h_s) % pi;
            u2 == u2_s
                && s2 == s2_s
                && x3 == x3_s
                && y3 == y3_s
                && z3 == z3_s
        }),
{
    let u1_s = x1 % pi;
    let u2_s = (x2 * z1 * z1) % pi;
    let s1_s = y1 % pi;
    let s2_s = (y2 * z1 * z1 * z1) % pi;
    vstd::arithmetic::div_mod::lemma_small_mod(x1 as nat, pi as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(y1 as nat, pi as nat);

    // u2 == u2_s
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(x2, z1 * z1, pi);
    assert(x2 * (z1 * z1) == x2 * z1 * z1) by (nonlinear_arith);

    // s2 == s2_s
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(z1 * z1, z1, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(y2, (z1 * z1) * z1, pi);
    assert(y2 * ((z1 * z1) * z1) == y2 * z1 * z1 * z1) by (nonlinear_arith);

    let h_s = u2_s - u1_s;
    let r_s = s2_s - s1_s;
    assert(h == h_s % pi);
    assert(r == r_s % pi);

    // h2, h3, v
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(h_s, h_s, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(h_s, h_s * h_s, pi);
    assert(h_s * (h_s * h_s) == h_s * h_s * h_s) by (nonlinear_arith);
    let h3_s = h_s * h_s * h_s;
    assert(h3 == h3_s % pi);

    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(u1_s, h_s * h_s, pi);
    assert(u1_s * (h_s * h_s) == u1_s * h_s * h_s) by (nonlinear_arith);
    let v_s = u1_s * h_s * h_s;
    assert(v == v_s % pi);

    // x3 == (r_s^2 - h3_s - 2*v_s) % pi
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(r_s, r_s, pi);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(r_s * r_s, h3_s, pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(v_s, v_s, pi);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(r_s * r_s - h3_s, 2 * v_s, pi);
    assert(r_s * r_s - h3_s - 2 * v_s == r_s * r_s - h_s * h_s * h_s - 2 * v_s);

    // y3
    assert(0 <= x3 < pi);
    vstd::arithmetic::div_mod::lemma_small_mod(x3 as nat, pi as nat);    vstd::arithmetic::div_mod::lemma_sub_mod_noop(v_s, x3, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(r_s, v_s - x3, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(s1_s, h3_s, pi);
    assert(s1_s * h3_s == s1_s * h_s * h_s * h_s) by (nonlinear_arith)
        requires h3_s == h_s * h_s * h_s;
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(r_s * (v_s - x3), s1_s * h3_s, pi);

    // z3
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(z1, h_s, pi);
    assert(u2 == u2_s);
    assert(s2 == s2_s);
    let x3_s = (r_s * r_s - h_s * h_s * h_s - 2 * v_s) % pi;
    assert(x3 == x3_s);
    let y3_s = (r_s * (v_s - x3_s) - s1_s * h_s * h_s * h_s) % pi;
    assert(y3 == y3_s);
    assert(z3 == (z1 * h_s) % pi);
}

/// Constant-time mixed Jacobian + affine point addition in Montgomery representation.
/// Proves exact equivalence with `spec_p384_jac_add` for all cases (`q_is_inf == 1`, `p1.z == 0`,
/// `p1 == q`, `p1 == -q`, and generic addition) via constant-time selects.
#[verifier::rlimit(35)]
#[inline(never)]
pub fn p384_point_add_mixed_mont64(
    p1: &P384Point64,
    q_x: &U384x64,
    q_y: &U384x64,
    q_is_inf: u64,
) -> (out: P384Point64)
    requires
        spec_p384_point64_wf(p1),
        spec_u384x64_val(q_x) < spec_p384_p(),
        spec_u384x64_val(q_y) < spec_p384_p(),
        q_is_inf <= 1,
    ensures
        spec_p384_point64_wf(&out),
        spec_p384_jac_point_from_mont(&out) == spec_p384_jac_add(
            spec_p384_jac_point_from_mont(p1),
            P384JacSpec {
                x: spec_p384_fp_from_mont(spec_u384x64_val(q_x)),
                y: spec_p384_fp_from_mont(spec_u384x64_val(q_y)),
                z: if q_is_inf == 1 { 0 } else { 1 },
            },
        ),
{
    let p64 = p384_p64();
    let r_p = p384_r_mod_p64();
    let zero = p384_zero64();

    let z1_sq = p384_fp_mont_mul64(&p1.z, &p1.z);
    let u2 = p384_fp_mont_mul64(q_x, &z1_sq);
    let z1_cu = p384_fp_mont_mul64(&z1_sq, &p1.z);
    let s2 = p384_fp_mont_mul64(q_y, &z1_cu);

    let h = fp_sub_mont(&u2, &p1.x, &p64);
    let r = fp_sub_mont(&s2, &p1.y, &p64);

    let h2 = p384_fp_mont_mul64(&h, &h);
    let h3 = p384_fp_mont_mul64(&h, &h2);
    let v = p384_fp_mont_mul64(&p1.x, &h2);

    let r2 = p384_fp_mont_mul64(&r, &r);
    let r2mh3 = fp_sub_mont(&r2, &h3, &p64);
    let two_v = fp_add_mont(&v, &v, &p64);
    let x3 = fp_sub_mont(&r2mh3, &two_v, &p64);

    let vmx3 = fp_sub_mont(&v, &x3, &p64);
    let rvmx3 = p384_fp_mont_mul64(&r, &vmx3);
    let y1h3 = p384_fp_mont_mul64(&p1.y, &h3);
    let y3 = fp_sub_mont(&rvmx3, &y1h3, &p64);
    let z3 = p384_fp_mont_mul64(&p1.z, &h);

    let generic = P384Point64 { x: x3, y: y3, z: z3 };
    let dbl = p384_point_double_mont64(p1);
    let inf = P384Point64 { x: r_p, y: r_p, z: zero };
    let q_pt = P384Point64 { x: *q_x, y: *q_y, z: r_p };
    let q_inf_pt = P384Point64 { x: *q_x, y: *q_y, z: zero };

    let h_zero = u384x64_is_zero_ct(&h);
    let r_zero = u384x64_is_zero_ct(&r);
    let z1_zero = u384x64_is_zero_ct(&p1.z);

    // When u1 == u2 (h == 0): choose dbl if s1 == s2 (r == 0) else inf
    let same_pt_res = p384_point64_cmov(&inf, &dbl, r_zero);
    let step1 = p384_point64_cmov(&generic, &same_pt_res, h_zero);
    // When z1 == 0: choose q_inf_pt if q_is_inf == 1 else q_pt
    let z1_zero_res = p384_point64_cmov(&q_pt, &q_inf_pt, q_is_inf);
    // When q_is_inf == 1 (and z1 != 0): choose p1
    let q_inf_res = p384_point64_cmov(&step1, p1, q_is_inf);
    let out = p384_point64_cmov(&q_inf_res, &z1_zero_res, z1_zero);

    proof {
        reveal(spec_p384_jac_add);
        lemma_p384_constants64_facts();
        lemma_r_mod_p_from_mont();
        lemma_from_mont_zero_iff(0);
        let p = spec_p384_p();
        let pi = p as int;
        let p1_fm = spec_p384_jac_point_from_mont(p1);
        let qx_fm = spec_p384_fp_from_mont(spec_u384x64_val(q_x));
        let qy_fm = spec_p384_fp_from_mont(spec_u384x64_val(q_y));
        lemma_from_mont_lt_p(spec_u384x64_val(q_x));
        lemma_from_mont_lt_p(spec_u384x64_val(q_y));
        lemma_from_mont_lt_p(spec_u384x64_val(&p1.x));
        lemma_from_mont_lt_p(spec_u384x64_val(&p1.y));
        lemma_from_mont_lt_p(spec_u384x64_val(&p1.z));
        vstd::arithmetic::div_mod::lemma_small_mod(p1_fm.x, p);
        vstd::arithmetic::div_mod::lemma_small_mod(p1_fm.y, p);
        vstd::arithmetic::div_mod::lemma_small_mod(p1_fm.z, p);
        vstd::arithmetic::div_mod::lemma_small_mod(qx_fm, p);
        vstd::arithmetic::div_mod::lemma_small_mod(qy_fm, p);
        lemma_from_mont_zero_iff(spec_u384x64_val(&p1.z));
        lemma_from_mont_zero_iff(spec_u384x64_val(&h));
        lemma_from_mont_zero_iff(spec_u384x64_val(&r));
        lemma_jac_mixed_add_formula_bridge(
            p1_fm.x as int,
            p1_fm.y as int,
            p1_fm.z as int,
            qx_fm as int,
            qy_fm as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&z1_sq)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&u2)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&z1_cu)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&s2)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&h)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&r)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&h2)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&h3)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&v)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&r2)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&r2mh3)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&two_v)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&x3)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&vmx3)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&rvmx3)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&y1h3)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&y3)) as int,
            spec_p384_fp_from_mont(spec_u384x64_val(&z3)) as int,
            pi,
        );
        let u1_s = (p1_fm.x % p) as int;
        let u2_s = ((qx_fm * p1_fm.z * p1_fm.z) % p) as int;
        let s1_s = (p1_fm.y % p) as int;
        let s2_s = ((qy_fm * p1_fm.z * p1_fm.z * p1_fm.z) % p) as int;
        assert(0 <= u1_s < pi && 0 <= u2_s < pi && 0 <= s1_s < pi && 0 <= s2_s < pi);
        assert((u2_s - u1_s) % pi == 0 <==> u1_s == u2_s) by (nonlinear_arith)
            requires 0 <= u1_s < pi && 0 <= u2_s < pi && pi > 3;
        assert((s2_s - s1_s) % pi == 0 <==> s1_s == s2_s) by (nonlinear_arith)
            requires 0 <= s1_s < pi && 0 <= s2_s < pi && pi > 3;
        let hfm = spec_p384_fp_from_mont(spec_u384x64_val(&h));
        let rfm = spec_p384_fp_from_mont(spec_u384x64_val(&r));
        assert(u1_s == p1_fm.x as int);
        assert((z1_zero == 1) <==> (p1_fm.z == 0));
        assert((h_zero == 1) <==> (u1_s == u2_s));
        assert((r_zero == 1) <==> (s1_s == s2_s));
        assert(spec_p384_fp_from_mont(spec_u384x64_val(&r_p)) == 1);
        assert(spec_p384_fp_from_mont(spec_u384x64_val(&zero)) == 0);
        let z2v: nat = if q_is_inf == 1 { 0 } else { 1 };
        vstd::arithmetic::div_mod::lemma_small_mod(1, p);
        vstd::arithmetic::div_mod::lemma_small_mod(0, p);
        assert(p1_fm.z % p == p1_fm.z);
        assert(p1_fm.x % p == p1_fm.x);
        assert(p1_fm.y % p == p1_fm.y);
        let q_jac = P384JacSpec { x: qx_fm, y: qy_fm, z: z2v };
        let res = spec_p384_jac_add(p1_fm, q_jac);
        let ofm = spec_p384_jac_point_from_mont(&out);
        if z1_zero == 1 {
            assert(ofm == spec_p384_jac_point_from_mont(&z1_zero_res));
            if q_is_inf == 1 {
                assert(ofm == q_jac);
            } else {
                assert(ofm == q_jac);
            }
            assert(res == q_jac);
        } else if q_is_inf == 1 {
            assert(ofm == spec_p384_jac_point_from_mont(&q_inf_res));
            assert(ofm == p1_fm);
            assert(res == p1_fm);
        } else if h_zero == 1 {
            assert(ofm == spec_p384_jac_point_from_mont(&step1));
            if r_zero == 1 {
                assert(ofm == spec_p384_jac_point_from_mont(&dbl));
                assert(ofm == spec_p384_jac_double(p1_fm));
                assert(res == spec_p384_jac_double(p1_fm));
            } else {
                assert(ofm == (P384JacSpec { x: 1, y: 1, z: 0 }));
                assert(res == (P384JacSpec { x: 1, y: 1, z: 0 }));
            }
        } else {
            assert(ofm == spec_p384_jac_point_from_mont(&generic));
            let gfm = spec_p384_jac_point_from_mont(&generic);
            assert(gfm.x == (spec_p384_fp_from_mont(spec_u384x64_val(&x3))));
            assert(qx_fm % p == qx_fm);
            assert(qy_fm % p == qy_fm);
            assert(z2v % p == 1);
            assert(((p1_fm.x % p) as int * 1 * 1) % pi == u1_s) by (nonlinear_arith)
                requires u1_s == (p1_fm.x % p) as int, 0 <= u1_s < pi;
            assert(((p1_fm.y % p) as int * 1 * 1 * 1) % pi == s1_s) by (nonlinear_arith)
                requires s1_s == (p1_fm.y % p) as int, 0 <= s1_s < pi;
            assert((((qx_fm % p) as int) * ((p1_fm.z % p) as int) * ((p1_fm.z % p) as int)) % pi == u2_s);
            assert((((qy_fm % p) as int) * ((p1_fm.z % p) as int) * ((p1_fm.z % p) as int) * ((p1_fm.z % p) as int)) % pi == s2_s);
            assert(((p1_fm.z % p) as int * 1 * (u2_s - u1_s)) == (p1_fm.z % p) as int * (u2_s - u1_s))
                by (nonlinear_arith);
            assert(res.x == gfm.x);
            assert(res.y == gfm.y);
            assert(res.z == gfm.z);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Precomputed 4-bit Basepoint Window Table [1..15]G in Montgomery Form
// ---------------------------------------------------------------------------

spec fn spec_u64x6_lit(l0: nat, l1: nat, l2: nat, l3: nat, l4: nat, l5: nat) -> nat {
    l0 + l1 * pow_64() + l2 * pow_128() + l3 * pow_192() + l4 * pow_256() + l5 * pow_320()
}

#[inline(always)]
fn p384_g_win_entry(idx: usize) -> (out: (U384x64, U384x64))
    requires
        idx < 15,
    ensures
        spec_u384x64_val(&out.0) < spec_p384_p(),
        spec_u384x64_val(&out.1) < spec_p384_p(),
        spec_p384_fp_from_mont(spec_u384x64_val(&out.0)) == spec_p384_g_win_aff((idx + 1) as nat).0,
        spec_p384_fp_from_mont(spec_u384x64_val(&out.1)) == spec_p384_g_win_aff((idx + 1) as nat).1,
{
    let out = match idx {
        0 => (
            [0x3dd0756649c0b528u64, 0x20e378e2a0d6ce38u64, 0x879c3afc541b4d6eu64, 0x6454868459a30effu64, 0x812ff723614ede2bu64, 0x4d3aadc2299e1513u64],
            [0x23043dad4b03a4feu64, 0xa1bfa8bf7bb4a9acu64, 0x8bade7562e83b050u64, 0xc6c3521968f4ffd9u64, 0xdd8002263969a840u64, 0x2b78abc25a15c5e9u64],
        ),
        1 => (
            [0xc8229e55783dde91u64, 0x8e6c8f2e022b53f0u64, 0x3504e6f0ff9d48a1u64, 0xda821495f0687f50u64, 0x9c90a4fd2de4b506u64, 0xdb93b776427460c3u64],
            [0x42ea84633140bfdau64, 0xe8e8e4a8c2aaccd8u64, 0x15e4f18bdc588258u64, 0x09f1fe415172bad9u64, 0x070d430900b0e684u64, 0xe34947f7123df0c2u64],
        ),
        2 => (
            [0x05e4dbe6c1dc4073u64, 0xc54ea9fff04f779cu64, 0x6b2034e9a170ccf0u64, 0x3a48d732d51c6c3eu64, 0xe36f7e2d263aa470u64, 0xd283fe68e7c1c3acu64],
            [0x7e284821c04ee157u64, 0x92d789a77ae0e36du64, 0x132663c04ef67446u64, 0x68012d5ad2e1d0b4u64, 0xf6db68b15102b339u64, 0x465465fc983292afu64],
        ),
        3 => (
            [0x0aae8477ebb68f2cu64, 0x30594ccbee0421e3u64, 0x2e4f153b0aecac46u64, 0x078358d4736400adu64, 0xfb40f647d685d979u64, 0xcfeee6dd34179228u64],
            [0x54f3e8e79b3a03b2u64, 0xe74bb7f17bfec97eu64, 0x8e3e61a34c542ad1u64, 0x147162d30418c693u64, 0xe607b9e33820017du64, 0x50946875303df319u64],
        ),
        4 => (
            [0xbb595eba68f1f0dfu64, 0xc185c0cbcc873466u64, 0x7f1eb1b5293c703bu64, 0x60db2cf5aacc05e6u64, 0xc676b987e2e8e4c6u64, 0xe1bb26b11d178ffbu64],
            [0x2b694ba07073fa21u64, 0x22c16e2e72f34566u64, 0x80b61b3101c35b99u64, 0x4b237faf982c0411u64, 0xe6c5944024de236du64, 0x4db1c9d6e209e4a3u64],
        ),
        5 => (
            [0x7eb5c9317d56dad8u64, 0xcb2454b339d3413au64, 0xec52930f580d57f2u64, 0x2a33f6661bdf6015u64, 0x4f0f6a962b02d33bu64, 0xc482e189f0430c40u64],
            [0x3f62b16ea7b08203u64, 0x739ac69d5b3d4dceu64, 0x8bd4bffcb79e33b0u64, 0x93c9e5f61b546f05u64, 0x586d8ededf21559au64, 0xc9962152af2a9ebau64],
        ),
        6 => (
            [0xdf13b9d17d69222bu64, 0x4ce6415f874774b1u64, 0x731edcf8211faa95u64, 0x5f4215d1659753edu64, 0xf893db589db2df55u64, 0x932c9f811c89025bu64],
            [0x0996b2207706a61eu64, 0x135349d5a8641c79u64, 0x65aad76f50130844u64, 0x0ff37c0401fff780u64, 0xf57f238e693b0706u64, 0xd90a16b6af6c9b3eu64],
        ),
        7 => (
            [0x23f60a05dd9bcbbau64, 0x9e336de5ae9b587au64, 0x1c5c2e7193d7e30fu64, 0x1d9aebd64f3ddb37u64, 0x1c7b5fe116b66423u64, 0x5db4f184349cd9b1u64],
            [0x0d2cfe83e6655a44u64, 0x836dbb36b7e55e87u64, 0x701754bf7d8686e4u64, 0xe9923263a42dbba2u64, 0x7008d943c48ecf0eu64, 0x3c0c6dd70d27ef61u64],
        ),
        8 => (
            [0x2f5d200e2353b92fu64, 0xe35d87293fd7e4f9u64, 0x26094833a96d745du64, 0xdc351dc13cbfff3fu64, 0x26d464c6dad54d6au64, 0x5cab1d1d53636c6au64],
            [0xf2813072b18ec0b0u64, 0x3777e270d742aa2fu64, 0x27f061c7033ca7c2u64, 0xa6ecaccc68ead0d8u64, 0x7d9429f4ee69a754u64, 0xe770633431e8f5c6u64],
        ),
        9 => (
            [0x845539d3c8d99c02u64, 0x2a15a9a6e58d6787u64, 0xe9f6368eab225fa3u64, 0x54a612d7eb32cabeu64, 0xc2f646025c4845ecu64, 0xa91a5280db1c212eu64],
            [0xbb971f78e67b5fceu64, 0x03a530eb13b9e85cu64, 0x592ac0ba794eabfdu64, 0x81961b8ccfd7fd1du64, 0x3e03370a47a9b8aau64, 0x6eb995bec80174e8u64],
        ),
        10 => (
            [0xc7708b19b68b8c7du64, 0x4532077c44377abau64, 0x0dcc67706cdad64fu64, 0x01b8bf56147b6602u64, 0xf8d89885f0561d79u64, 0x9c19e9fc7ba9c437u64],
            [0x764eb146bdc4ba25u64, 0x604fe46bac144b83u64, 0x3ce813298a77e780u64, 0x2e070f36fe9e682eu64, 0x41821d0c3a53287au64, 0x9aa62f9f3533f918u64],
        ),
        11 => (
            [0x3db8477270313de0u64, 0xd4258cc55d970420u64, 0x03aced26c8edfee1u64, 0xf67eb42235d77d83u64, 0x523c40dbcf9ab45cu64, 0x627b415f9c35b26du64],
            [0xfacc45e48be55ed8u64, 0x80d60af627aa651au64, 0x8c79848fd0e102acu64, 0x40c64a4e66bed5afu64, 0x0329eab1f7942f0eu64, 0x0c6e430ef9c4af3du64],
        ),
        12 => (
            [0x9b7aeb7e75ccbdfbu64, 0xb25e28c5f6749a95u64, 0x8a7a8e4633b7d4aeu64, 0xdb5203a8d9c1bd56u64, 0xd2657265ed22df97u64, 0xb51c56e18cf23c94u64],
            [0xf4d394596c3d812du64, 0xd8e88f1a87cae0c2u64, 0x789a2a48cf4d0fe3u64, 0xb7feac2dfec38d60u64, 0x81fdbd1c3b490ec3u64, 0x4617adb7cc6979e1u64],
        ),
        13 => (
            [0x5865e5018f75244cu64, 0xd02225fb01ec909fu64, 0xca6b1af8b1f85c2au64, 0x44ce05ff88957166u64, 0x8058994c5710c0c9u64, 0x46d227c432f6b1bau64],
            [0xbe4b4a9003cb68e5u64, 0x540b8b82730a99d1u64, 0x1ecc8585e11dbbbfu64, 0x72445345d9c3b691u64, 0x647d24db13690a74u64, 0x4429839ddefbadf5u64],
        ),
        _ => (
            [0x446ad8884709f4a9u64, 0x2b7210e2ec3dabd8u64, 0x83ccf19550e07b34u64, 0x59500917789b3075u64, 0x0fc01fd4eb085993u64, 0xfb62d26f4903026bu64],
            [0x2309cc9d6fe989bbu64, 0x61609cbd144bd586u64, 0x4b23d3a0de06610cu64, 0xdddc2866d898f470u64, 0x8733fc41400c5797u64, 0x5a68c6fed0bc2716u64],
        ),
    };
    proof {
        lemma_p384_g_win_entry_check(idx as nat, spec_u384x64_val(&out.0), spec_u384x64_val(&out.1));
    }
    out
}

pub open spec fn spec_p384_g_win_aff(d: nat) -> (nat, nat) {
    if d == 1 {
        (0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7nat, 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5fnat)
    } else if d == 2 {
        (0x08d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61nat, 0x8e80f1fa5b1b3cedb7bfe8dffd6dba74b275d875bc6cc43e904e505f256ab4255ffd43e94d39e22d61501e700a940e80nat)
    } else if d == 3 {
        (0x077a41d4606ffa1464793c7e5fdc7d98cb9d3910202dcd06bea4f240d3566da6b408bbae5026580d02d7e5c70500c831nat, 0xc995f7ca0b0c42837d0bbe9602a9fc998520b41c85115aa5f7684c0edc111eacc24abd6be4b5d298b65f28600a2f1df1nat)
    } else if d == 4 {
        (0x138251cd52ac9298c1c8aad977321deb97e709bd0b4ca0aca55dc8ad51dcfc9d1589a1597e3a5120e1efd631c63e1835nat, 0xcacae29869a62e1631e8a28181ab56616dc45d918abc09f3ab0e63cf792aa4dced7387be37bba569549f1c02b270ed67nat)
    } else if d == 5 {
        (0x11de24a2c251c777573cac5ea025e467f208e51dbff98fc54f6661cbe56583b037882f4a1ca297e60abcdbc3836d84bcnat, 0x8fa696c77440f92d0f5837e90a00e7c5284b447754d5dee88c986533b6901aeb3177686d0ae8fb33184414abe6c1713anat)
    } else if d == 6 {
        (0x627be1acd064d2b2226fe0d26f2d15d3c33ebcbb7f0f5da51cbd41f26257383021317d7202ff30e50937f0854e35c5dfnat, 0x09766a4cb3f8b1c21be6dda6c14f1575b2c95352644f774c99864f613715441604c45b8d84e165311733a408d3f0f934nat)
    } else if d == 7 {
        (0x283c1d7365ce4788f29f8ebf234edffead6fe997fbea5ffa2d58cc9dfa7b1c508b05526f55b9ebb2040f05b48fb6d0e1nat, 0x9475c99061e41b88ba52efdb8c1690471a61d867ed799729d9c92cd01dbd225630d84ede32a78f9e64664cdac512ef8cnat)
    } else if d == 8 {
        (0x1692778ea596e0be75114297a6fa383445bf227fbe58190a900c3c73256f11fb5a3258d6f403d5ece6e9b269d822c87dnat, 0xdcd2365700d4106a835388ba3db8fd0e22554adc6d521cd4bd1c30c2ec0eec196bade1e9cdd1708d6f6abfa4022b0ad2nat)
    } else if d == 9 {
        (0x8f0a39a4049bcb3ef1bf29b8b025b78f2216f7291e6fd3bac6cb1ee285fb6e21c388528bfee2b9535c55e4461079118bnat, 0x62c77e1438b601d6452c4a5322c3a9799a9b3d7ca3c400c6b7678854aed9b3029e743efedfd51b68262da4f9ac664af8nat)
    } else if d == 10 {
        (0xa669c5563bd67eec678d29d6ef4fde864f372d90b79b9e88931d5c29291238cced8e85ab507bf91aa9cb2d13186658fbnat, 0xa988b72ae7c1279f22d9083db5f0ecddf70119550c183c31c502df78c3b705a8296d8195248288d997784f6ab73a21ddnat)
    } else if d == 11 {
        (0x099056e27da7b998da1eeec2904816c57fe935ed5837c37456c9fd14892d3f8c4749b66e3afb81d626356f3b55b4ddd8nat, 0x2e4c0c234e30ab96688505544ac5e0396fc4eed8dfc363fd43ff93f41b52a3255466d51263aaff357d5dba8138c5e0bbnat)
    } else if d == 12 {
        (0x952a7a349bd49289ab3ac421dcf683d08c2ed5e41f6d0e21648af2691a481406da4a5e22da817cb466da2ea77d2a7022nat, 0xa0320faf84b5bc0563052deae6f66f2e09fb8036ce18a0ebb9028b096196b50d031aa64589743e229ef6bacce21bd16enat)
    } else if d == 13 {
        (0xa567ba97b67aea5bafdaf5002ffcc6ab9632bff9f01f873f6267bcd1f0f11c139ee5f441abd99f1baaf1ca1e3b5cbce7nat, 0xde1b38b3989f3318644e4147af164ecc5185595046932ec086329be057857d66776bcb8272218a7d6423a12736f429ccnat)
    } else if d == 14 {
        (0xe8c8f94d44fbc2396bbeac481b89d2b0877b1dffd23e7dc95de541eb651cca2c41aba24dbc02de6637209accf0f59ea0nat, 0x891ae44356fc8ae0932bcbf6de52c8a933b86191e7728d79c8319413a09d0f48fc468ba05509de22d7ee5c9e1b67b888nat)
    } else {
        (0xb3d13fc8b32b01058cc15c11d813525522a94156fff01c205b21f9f7da7c4e9ca849557a10b6383b4b88701a9606860bnat, 0x152919e7df9162a61b049b2536164b1beebac4a11d749af484d1114373dfbfd9838d24f8b284af50985d588d33f7bd62nat)
    }
}

pub open spec fn spec_p384_g_win_slope(d: nat) -> nat {
    if d == 2 {
        0x398e9bb647af27db82eb6364cba7d64252ab4c5d3bfcb59ef3c1276583b9a0aea40fa5894752d433118ffc8f4795bddfnat
    } else if d == 3 {
        0x2e3054142a14b8ca18c4162930d0cff587f46ef6a015ad40eaf9fd529e5dfacab873a2a104335fc5e9a443da964d50fdnat
    } else if d == 4 {
        0x8d3c99181be2a47a0e811a62a655988e35b92ffd4a96e12e3810779591d8b1c41159a581ddb4c7a56459e902128ec1d9nat
    } else if d == 5 {
        0x4c268a6515440b4be30e6bf299196e80fef6d2dee4546b04f912fc62bdd34baf8ffccff14595db2210572ab83d0b6e50nat
    } else if d == 6 {
        0x142406e2c1d6295f5e9b0e4567be7e9863a1ac0957b822fa08f4b6b9dfdd6e3aa07f47ff72a95ac34cd6e7a0409a3b0cnat
    } else if d == 7 {
        0xc3969267718bfc4db53b3e925c1fe4480f4022362153decdfcf90cbdfe0e7d9c31abea45d3b9fb440a7f424e9f4e806dnat
    } else if d == 8 {
        0xb697553d5b849e32b1a8d7d3d5eca2ec956370f239b03afa1beb8f4533053031e3277c7512a3ebeea8bb2b4dc37cfd1fnat
    } else if d == 9 {
        0xd7752e550d66d65e95d6dcdaf37330b48bac7a232a61c3730791f36cdd83d50af7ec833af11d079a31e081e7c5516b23nat
    } else if d == 10 {
        0x6557343c70e5668524d36d466f695735b81784d2d5cb6c7d5d3ade1261562a156778bb59a33c086a68b1d0de28dd5b61nat
    } else if d == 11 {
        0x845634c0dfc9b713c49d0d64fa4da039a6174ef3080c77e702b3c79edd7ed9af81e84cc5e01629ecbc3f0b2c4c5beb92nat
    } else if d == 12 {
        0xdc68266ba8658878313c3e2b2748614a388c360a9aaf4ed956ed1d255bd5e3d2045724a546373e57191222126754bef4nat
    } else if d == 13 {
        0x8637ef3395f98250736b8b941813ed2ad2bce2392fc1ae73316648fde4c8d9f62f87abdd6b6e791b75929e7b394b53c5nat
    } else if d == 14 {
        0x544ec95bdecf91d737832b46ce834ad4fa786601d2d48f77d7f13f8f19cbede3cf8201325a63f6a04064666a9b8fe0ecnat
    } else {
        0xb9f9670d4ec75ea26375a6cd9292bd2dd7588dbe07ebbe4ebe55c21fd4cadb21557280c9298db2186d43660fad1d517dnat
    }
}

proof fn lemma_aff_double_slope_cert(x1: nat, y1: nat, lam_c: nat, x3: nat, y3: nat)
    requires
        x1 < spec_p384_p() && y1 < spec_p384_p() && lam_c < spec_p384_p(),
        (2 * y1) % spec_p384_p() > 0,
        (lam_c * ((2 * y1) % spec_p384_p())) % spec_p384_p()
            == (3 * x1 * x1 + ((spec_p384_p() - 3) as nat)) % spec_p384_p(),
        x3 == ((lam_c * lam_c + 2 * spec_p384_p() - 2 * x1) as nat) % spec_p384_p(),
        y3 == ((lam_c * ((x1 + spec_p384_p() - x3) as nat) + spec_p384_p() - y1) as nat) % spec_p384_p(),
    ensures
        spec_p384_add_affine(
            P384Affine::Finite { x: x1, y: y1 },
            P384Affine::Finite { x: x1, y: y1 },
        ) == (P384Affine::Finite { x: x3, y: y3 }),
{
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let den = (2 * y1) % p;
    let num = (3 * x1 * x1 + ((p - 3) as nat)) % p;
    let inv = spec_p384_fp_inv(den);
    lemma_p384_fp_inv_mul(den);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(lam_c as int, (den * inv) as int, pi);
    assert(lam_c * (den * inv) == (lam_c * den) * inv) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((lam_c * den) as int, inv as int, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((3 * x1 * x1 + ((p - 3) as nat)) as int, inv as int, pi);
    vstd::arithmetic::div_mod::lemma_small_mod(lam_c, p);
    assert((y1 + y1) % p == den);
}

proof fn lemma_aff_distinct_slope_cert(
    x1: nat,
    y1: nat,
    x2: nat,
    y2: nat,
    lam_c: nat,
    x3: nat,
    y3: nat,
)
    requires
        x1 < spec_p384_p() && y1 < spec_p384_p(),
        x2 < spec_p384_p() && y2 < spec_p384_p(),
        lam_c < spec_p384_p(),
        x1 != x2,
        ((x2 + spec_p384_p() - x1) as nat) % spec_p384_p() > 0,
        (lam_c * (((x2 + spec_p384_p() - x1) as nat) % spec_p384_p())) % spec_p384_p()
            == ((y2 + spec_p384_p() - y1) as nat) % spec_p384_p(),
        x3 == ((lam_c * lam_c + 2 * spec_p384_p() - x1 - x2) as nat) % spec_p384_p(),
        y3 == ((lam_c * ((x1 + spec_p384_p() - x3) as nat) + spec_p384_p() - y1) as nat) % spec_p384_p(),
    ensures
        spec_p384_add_affine(
            P384Affine::Finite { x: x1, y: y1 },
            P384Affine::Finite { x: x2, y: y2 },
        ) == (P384Affine::Finite { x: x3, y: y3 }),
{
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let den = ((x2 + p - x1) as nat) % p;
    let inv = spec_p384_fp_inv(den);
    lemma_p384_fp_inv_mul(den);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(lam_c as int, (den * inv) as int, pi);
    assert(lam_c * (den * inv) == (lam_c * den) * inv) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((lam_c * den) as int, inv as int, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(((y2 + p - y1) as nat) as int, inv as int, pi);
    vstd::arithmetic::div_mod::lemma_small_mod(lam_c, p);
}

spec fn spec_win_distinct_ok(d: nat) -> bool {
    &&& 3 <= d <= 15
    &&& spec_p384_g_win_aff(d).0 < spec_p384_p()
    &&& spec_p384_g_win_aff(d).1 < spec_p384_p()
    &&& spec_p384_g_win_slope(d) < spec_p384_p()
    &&& spec_p384_g_win_aff(1).0 != spec_p384_g_win_aff((d - 1) as nat).0
    &&& ((spec_p384_g_win_aff((d - 1) as nat).0 + spec_p384_p() - spec_p384_g_win_aff(1).0) as nat) % spec_p384_p() > 0
    &&& (spec_p384_g_win_slope(d) * (((spec_p384_g_win_aff((d - 1) as nat).0 + spec_p384_p() - spec_p384_g_win_aff(1).0) as nat) % spec_p384_p())) % spec_p384_p()
        == ((spec_p384_g_win_aff((d - 1) as nat).1 + spec_p384_p() - spec_p384_g_win_aff(1).1) as nat) % spec_p384_p()
    &&& spec_p384_g_win_aff(d).0 == ((spec_p384_g_win_slope(d) * spec_p384_g_win_slope(d) + 2 * spec_p384_p() - spec_p384_g_win_aff(1).0 - spec_p384_g_win_aff((d - 1) as nat).0) as nat) % spec_p384_p()
    &&& spec_p384_g_win_aff(d).1 == ((spec_p384_g_win_slope(d) * ((spec_p384_g_win_aff(1).0 + spec_p384_p() - spec_p384_g_win_aff(d).0) as nat) + spec_p384_p() - spec_p384_g_win_aff(1).1) as nat) % spec_p384_p()
}

proof fn lemma_p384_g_win_aff_eq_scalar_mul(d: nat)
    requires
        1 <= d <= 15,
    ensures
        ({
            let (wx, wy) = spec_p384_g_win_aff(d);
            wx < spec_p384_p()
                && wy < spec_p384_p()
                && spec_p384_scalar_mul(d, spec_p384_g()) == (P384Affine::Finite { x: wx, y: wy })
        }),
    decreases d,
{
    let p = spec_p384_p();
    let (gx, gy) = spec_p384_g_win_aff(1);
    assert(spec_p384_g_win_aff(1).0 == spec_p384_gx()
        && spec_p384_g_win_aff(1).1 == spec_p384_gy()
        && spec_p384_g_win_aff(1).0 < spec_p384_p()
        && spec_p384_g_win_aff(1).1 < spec_p384_p()) by (compute_only);
    if d == 1 {
        assert(spec_p384_scalar_mul(1, spec_p384_g())
            == spec_p384_add_affine(spec_p384_g(), P384Affine::Infinity));
    } else if d == 2 {
        lemma_p384_g_win_aff_eq_scalar_mul(1);
        let (x2, y2) = spec_p384_g_win_aff(2);
        let l2 = spec_p384_g_win_slope(2);
        assert(
            spec_p384_g_win_aff(2).0 < spec_p384_p()
                && spec_p384_g_win_aff(2).1 < spec_p384_p()
                && spec_p384_g_win_slope(2) < spec_p384_p()
                && (2 * spec_p384_g_win_aff(1).1) % spec_p384_p() > 0
                && (spec_p384_g_win_slope(2) * ((2 * spec_p384_g_win_aff(1).1) % spec_p384_p())) % spec_p384_p()
                    == (3 * spec_p384_g_win_aff(1).0 * spec_p384_g_win_aff(1).0 + ((spec_p384_p() - 3) as nat)) % spec_p384_p()
                && spec_p384_g_win_aff(2).0 == ((spec_p384_g_win_slope(2) * spec_p384_g_win_slope(2) + 2 * spec_p384_p() - 2 * spec_p384_g_win_aff(1).0) as nat) % spec_p384_p()
                && spec_p384_g_win_aff(2).1 == ((spec_p384_g_win_slope(2) * ((spec_p384_g_win_aff(1).0 + spec_p384_p() - spec_p384_g_win_aff(2).0) as nat) + spec_p384_p() - spec_p384_g_win_aff(1).1) as nat) % spec_p384_p()
        ) by (compute_only);
        lemma_aff_double_slope_cert(gx, gy, l2, x2, y2);
    } else {
        lemma_p384_g_win_aff_eq_scalar_mul((d - 1) as nat);
        let (xp, yp) = spec_p384_g_win_aff((d - 1) as nat);
        let (xd, yd) = spec_p384_g_win_aff(d);
        let ld = spec_p384_g_win_slope(d);
        if d == 3 {
            assert(spec_win_distinct_ok(3)) by (compute_only);
        } else if d == 4 {
            assert(spec_win_distinct_ok(4)) by (compute_only);
        } else if d == 5 {
            assert(spec_win_distinct_ok(5)) by (compute_only);
        } else if d == 6 {
            assert(spec_win_distinct_ok(6)) by (compute_only);
        } else if d == 7 {
            assert(spec_win_distinct_ok(7)) by (compute_only);
        } else if d == 8 {
            assert(spec_win_distinct_ok(8)) by (compute_only);
        } else if d == 9 {
            assert(spec_win_distinct_ok(9)) by (compute_only);
        } else if d == 10 {
            assert(spec_win_distinct_ok(10)) by (compute_only);
        } else if d == 11 {
            assert(spec_win_distinct_ok(11)) by (compute_only);
        } else if d == 12 {
            assert(spec_win_distinct_ok(12)) by (compute_only);
        } else if d == 13 {
            assert(spec_win_distinct_ok(13)) by (compute_only);
        } else if d == 14 {
            assert(spec_win_distinct_ok(14)) by (compute_only);
        } else {
            assert(spec_win_distinct_ok(15)) by (compute_only);
        }
        lemma_aff_distinct_slope_cert(gx, gy, xp, yp, ld, xd, yd);
    }
}

proof fn lemma_p384_g_win_entry_check(idx: nat, xm: nat, ym: nat)
    requires
        idx < 15,
        ({
            if idx == 0 {
                xm == spec_u64x6_lit(0x3dd0756649c0b528nat, 0x20e378e2a0d6ce38nat, 0x879c3afc541b4d6enat, 0x6454868459a30effnat, 0x812ff723614ede2bnat, 0x4d3aadc2299e1513nat)
                && ym == spec_u64x6_lit(0x23043dad4b03a4fenat, 0xa1bfa8bf7bb4a9acnat, 0x8bade7562e83b050nat, 0xc6c3521968f4ffd9nat, 0xdd8002263969a840nat, 0x2b78abc25a15c5e9nat)
            } else if idx == 1 {
                xm == spec_u64x6_lit(0xc8229e55783dde91nat, 0x8e6c8f2e022b53f0nat, 0x3504e6f0ff9d48a1nat, 0xda821495f0687f50nat, 0x9c90a4fd2de4b506nat, 0xdb93b776427460c3nat)
                && ym == spec_u64x6_lit(0x42ea84633140bfdanat, 0xe8e8e4a8c2aaccd8nat, 0x15e4f18bdc588258nat, 0x09f1fe415172bad9nat, 0x070d430900b0e684nat, 0xe34947f7123df0c2nat)
            } else if idx == 2 {
                xm == spec_u64x6_lit(0x05e4dbe6c1dc4073nat, 0xc54ea9fff04f779cnat, 0x6b2034e9a170ccf0nat, 0x3a48d732d51c6c3enat, 0xe36f7e2d263aa470nat, 0xd283fe68e7c1c3acnat)
                && ym == spec_u64x6_lit(0x7e284821c04ee157nat, 0x92d789a77ae0e36dnat, 0x132663c04ef67446nat, 0x68012d5ad2e1d0b4nat, 0xf6db68b15102b339nat, 0x465465fc983292afnat)
            } else if idx == 3 {
                xm == spec_u64x6_lit(0x0aae8477ebb68f2cnat, 0x30594ccbee0421e3nat, 0x2e4f153b0aecac46nat, 0x078358d4736400adnat, 0xfb40f647d685d979nat, 0xcfeee6dd34179228nat)
                && ym == spec_u64x6_lit(0x54f3e8e79b3a03b2nat, 0xe74bb7f17bfec97enat, 0x8e3e61a34c542ad1nat, 0x147162d30418c693nat, 0xe607b9e33820017dnat, 0x50946875303df319nat)
            } else if idx == 4 {
                xm == spec_u64x6_lit(0xbb595eba68f1f0dfnat, 0xc185c0cbcc873466nat, 0x7f1eb1b5293c703bnat, 0x60db2cf5aacc05e6nat, 0xc676b987e2e8e4c6nat, 0xe1bb26b11d178ffbnat)
                && ym == spec_u64x6_lit(0x2b694ba07073fa21nat, 0x22c16e2e72f34566nat, 0x80b61b3101c35b99nat, 0x4b237faf982c0411nat, 0xe6c5944024de236dnat, 0x4db1c9d6e209e4a3nat)
            } else if idx == 5 {
                xm == spec_u64x6_lit(0x7eb5c9317d56dad8nat, 0xcb2454b339d3413anat, 0xec52930f580d57f2nat, 0x2a33f6661bdf6015nat, 0x4f0f6a962b02d33bnat, 0xc482e189f0430c40nat)
                && ym == spec_u64x6_lit(0x3f62b16ea7b08203nat, 0x739ac69d5b3d4dcenat, 0x8bd4bffcb79e33b0nat, 0x93c9e5f61b546f05nat, 0x586d8ededf21559anat, 0xc9962152af2a9ebanat)
            } else if idx == 6 {
                xm == spec_u64x6_lit(0xdf13b9d17d69222bnat, 0x4ce6415f874774b1nat, 0x731edcf8211faa95nat, 0x5f4215d1659753ednat, 0xf893db589db2df55nat, 0x932c9f811c89025bnat)
                && ym == spec_u64x6_lit(0x0996b2207706a61enat, 0x135349d5a8641c79nat, 0x65aad76f50130844nat, 0x0ff37c0401fff780nat, 0xf57f238e693b0706nat, 0xd90a16b6af6c9b3enat)
            } else if idx == 7 {
                xm == spec_u64x6_lit(0x23f60a05dd9bcbbanat, 0x9e336de5ae9b587anat, 0x1c5c2e7193d7e30fnat, 0x1d9aebd64f3ddb37nat, 0x1c7b5fe116b66423nat, 0x5db4f184349cd9b1nat)
                && ym == spec_u64x6_lit(0x0d2cfe83e6655a44nat, 0x836dbb36b7e55e87nat, 0x701754bf7d8686e4nat, 0xe9923263a42dbba2nat, 0x7008d943c48ecf0enat, 0x3c0c6dd70d27ef61nat)
            } else if idx == 8 {
                xm == spec_u64x6_lit(0x2f5d200e2353b92fnat, 0xe35d87293fd7e4f9nat, 0x26094833a96d745dnat, 0xdc351dc13cbfff3fnat, 0x26d464c6dad54d6anat, 0x5cab1d1d53636c6anat)
                && ym == spec_u64x6_lit(0xf2813072b18ec0b0nat, 0x3777e270d742aa2fnat, 0x27f061c7033ca7c2nat, 0xa6ecaccc68ead0d8nat, 0x7d9429f4ee69a754nat, 0xe770633431e8f5c6nat)
            } else if idx == 9 {
                xm == spec_u64x6_lit(0x845539d3c8d99c02nat, 0x2a15a9a6e58d6787nat, 0xe9f6368eab225fa3nat, 0x54a612d7eb32cabenat, 0xc2f646025c4845ecnat, 0xa91a5280db1c212enat)
                && ym == spec_u64x6_lit(0xbb971f78e67b5fcenat, 0x03a530eb13b9e85cnat, 0x592ac0ba794eabfdnat, 0x81961b8ccfd7fd1dnat, 0x3e03370a47a9b8aanat, 0x6eb995bec80174e8nat)
            } else if idx == 10 {
                xm == spec_u64x6_lit(0xc7708b19b68b8c7dnat, 0x4532077c44377abanat, 0x0dcc67706cdad64fnat, 0x01b8bf56147b6602nat, 0xf8d89885f0561d79nat, 0x9c19e9fc7ba9c437nat)
                && ym == spec_u64x6_lit(0x764eb146bdc4ba25nat, 0x604fe46bac144b83nat, 0x3ce813298a77e780nat, 0x2e070f36fe9e682enat, 0x41821d0c3a53287anat, 0x9aa62f9f3533f918nat)
            } else if idx == 11 {
                xm == spec_u64x6_lit(0x3db8477270313de0nat, 0xd4258cc55d970420nat, 0x03aced26c8edfee1nat, 0xf67eb42235d77d83nat, 0x523c40dbcf9ab45cnat, 0x627b415f9c35b26dnat)
                && ym == spec_u64x6_lit(0xfacc45e48be55ed8nat, 0x80d60af627aa651anat, 0x8c79848fd0e102acnat, 0x40c64a4e66bed5afnat, 0x0329eab1f7942f0enat, 0x0c6e430ef9c4af3dnat)
            } else if idx == 12 {
                xm == spec_u64x6_lit(0x9b7aeb7e75ccbdfbnat, 0xb25e28c5f6749a95nat, 0x8a7a8e4633b7d4aenat, 0xdb5203a8d9c1bd56nat, 0xd2657265ed22df97nat, 0xb51c56e18cf23c94nat)
                && ym == spec_u64x6_lit(0xf4d394596c3d812dnat, 0xd8e88f1a87cae0c2nat, 0x789a2a48cf4d0fe3nat, 0xb7feac2dfec38d60nat, 0x81fdbd1c3b490ec3nat, 0x4617adb7cc6979e1nat)
            } else if idx == 13 {
                xm == spec_u64x6_lit(0x5865e5018f75244cnat, 0xd02225fb01ec909fnat, 0xca6b1af8b1f85c2anat, 0x44ce05ff88957166nat, 0x8058994c5710c0c9nat, 0x46d227c432f6b1banat)
                && ym == spec_u64x6_lit(0xbe4b4a9003cb68e5nat, 0x540b8b82730a99d1nat, 0x1ecc8585e11dbbbfnat, 0x72445345d9c3b691nat, 0x647d24db13690a74nat, 0x4429839ddefbadf5nat)
            } else {
                xm == spec_u64x6_lit(0x446ad8884709f4a9nat, 0x2b7210e2ec3dabd8nat, 0x83ccf19550e07b34nat, 0x59500917789b3075nat, 0x0fc01fd4eb085993nat, 0xfb62d26f4903026bnat)
                && ym == spec_u64x6_lit(0x2309cc9d6fe989bbnat, 0x61609cbd144bd586nat, 0x4b23d3a0de06610cnat, 0xdddc2866d898f470nat, 0x8733fc41400c5797nat, 0x5a68c6fed0bc2716nat)
            }
        }),
    ensures
        xm < spec_p384_p(),
        ym < spec_p384_p(),
        spec_p384_fp_from_mont(xm) == spec_p384_g_win_aff(idx + 1).0,
        spec_p384_fp_from_mont(ym) == spec_p384_g_win_aff(idx + 1).1,
{
    reveal(spec_p384_unmont);
    if idx == 0 {
        assert(
            spec_u64x6_lit(0x3dd0756649c0b528nat, 0x20e378e2a0d6ce38nat, 0x879c3afc541b4d6enat, 0x6454868459a30effnat, 0x812ff723614ede2bnat, 0x4d3aadc2299e1513nat) < spec_p384_p()
            && (spec_u64x6_lit(0x3dd0756649c0b528nat, 0x20e378e2a0d6ce38nat, 0x879c3afc541b4d6enat, 0x6454868459a30effnat, 0x812ff723614ede2bnat, 0x4d3aadc2299e1513nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(1).0
            && spec_u64x6_lit(0x23043dad4b03a4fenat, 0xa1bfa8bf7bb4a9acnat, 0x8bade7562e83b050nat, 0xc6c3521968f4ffd9nat, 0xdd8002263969a840nat, 0x2b78abc25a15c5e9nat) < spec_p384_p()
            && (spec_u64x6_lit(0x23043dad4b03a4fenat, 0xa1bfa8bf7bb4a9acnat, 0x8bade7562e83b050nat, 0xc6c3521968f4ffd9nat, 0xdd8002263969a840nat, 0x2b78abc25a15c5e9nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(1).1
        ) by (compute_only);
    } else if idx == 1 {
        assert(
            spec_u64x6_lit(0xc8229e55783dde91nat, 0x8e6c8f2e022b53f0nat, 0x3504e6f0ff9d48a1nat, 0xda821495f0687f50nat, 0x9c90a4fd2de4b506nat, 0xdb93b776427460c3nat) < spec_p384_p()
            && (spec_u64x6_lit(0xc8229e55783dde91nat, 0x8e6c8f2e022b53f0nat, 0x3504e6f0ff9d48a1nat, 0xda821495f0687f50nat, 0x9c90a4fd2de4b506nat, 0xdb93b776427460c3nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(2).0
            && spec_u64x6_lit(0x42ea84633140bfdanat, 0xe8e8e4a8c2aaccd8nat, 0x15e4f18bdc588258nat, 0x09f1fe415172bad9nat, 0x070d430900b0e684nat, 0xe34947f7123df0c2nat) < spec_p384_p()
            && (spec_u64x6_lit(0x42ea84633140bfdanat, 0xe8e8e4a8c2aaccd8nat, 0x15e4f18bdc588258nat, 0x09f1fe415172bad9nat, 0x070d430900b0e684nat, 0xe34947f7123df0c2nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(2).1
        ) by (compute_only);
    } else if idx == 2 {
        assert(
            spec_u64x6_lit(0x05e4dbe6c1dc4073nat, 0xc54ea9fff04f779cnat, 0x6b2034e9a170ccf0nat, 0x3a48d732d51c6c3enat, 0xe36f7e2d263aa470nat, 0xd283fe68e7c1c3acnat) < spec_p384_p()
            && (spec_u64x6_lit(0x05e4dbe6c1dc4073nat, 0xc54ea9fff04f779cnat, 0x6b2034e9a170ccf0nat, 0x3a48d732d51c6c3enat, 0xe36f7e2d263aa470nat, 0xd283fe68e7c1c3acnat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(3).0
            && spec_u64x6_lit(0x7e284821c04ee157nat, 0x92d789a77ae0e36dnat, 0x132663c04ef67446nat, 0x68012d5ad2e1d0b4nat, 0xf6db68b15102b339nat, 0x465465fc983292afnat) < spec_p384_p()
            && (spec_u64x6_lit(0x7e284821c04ee157nat, 0x92d789a77ae0e36dnat, 0x132663c04ef67446nat, 0x68012d5ad2e1d0b4nat, 0xf6db68b15102b339nat, 0x465465fc983292afnat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(3).1
        ) by (compute_only);
    } else if idx == 3 {
        assert(
            spec_u64x6_lit(0x0aae8477ebb68f2cnat, 0x30594ccbee0421e3nat, 0x2e4f153b0aecac46nat, 0x078358d4736400adnat, 0xfb40f647d685d979nat, 0xcfeee6dd34179228nat) < spec_p384_p()
            && (spec_u64x6_lit(0x0aae8477ebb68f2cnat, 0x30594ccbee0421e3nat, 0x2e4f153b0aecac46nat, 0x078358d4736400adnat, 0xfb40f647d685d979nat, 0xcfeee6dd34179228nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(4).0
            && spec_u64x6_lit(0x54f3e8e79b3a03b2nat, 0xe74bb7f17bfec97enat, 0x8e3e61a34c542ad1nat, 0x147162d30418c693nat, 0xe607b9e33820017dnat, 0x50946875303df319nat) < spec_p384_p()
            && (spec_u64x6_lit(0x54f3e8e79b3a03b2nat, 0xe74bb7f17bfec97enat, 0x8e3e61a34c542ad1nat, 0x147162d30418c693nat, 0xe607b9e33820017dnat, 0x50946875303df319nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(4).1
        ) by (compute_only);
    } else if idx == 4 {
        assert(
            spec_u64x6_lit(0xbb595eba68f1f0dfnat, 0xc185c0cbcc873466nat, 0x7f1eb1b5293c703bnat, 0x60db2cf5aacc05e6nat, 0xc676b987e2e8e4c6nat, 0xe1bb26b11d178ffbnat) < spec_p384_p()
            && (spec_u64x6_lit(0xbb595eba68f1f0dfnat, 0xc185c0cbcc873466nat, 0x7f1eb1b5293c703bnat, 0x60db2cf5aacc05e6nat, 0xc676b987e2e8e4c6nat, 0xe1bb26b11d178ffbnat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(5).0
            && spec_u64x6_lit(0x2b694ba07073fa21nat, 0x22c16e2e72f34566nat, 0x80b61b3101c35b99nat, 0x4b237faf982c0411nat, 0xe6c5944024de236dnat, 0x4db1c9d6e209e4a3nat) < spec_p384_p()
            && (spec_u64x6_lit(0x2b694ba07073fa21nat, 0x22c16e2e72f34566nat, 0x80b61b3101c35b99nat, 0x4b237faf982c0411nat, 0xe6c5944024de236dnat, 0x4db1c9d6e209e4a3nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(5).1
        ) by (compute_only);
    } else if idx == 5 {
        assert(
            spec_u64x6_lit(0x7eb5c9317d56dad8nat, 0xcb2454b339d3413anat, 0xec52930f580d57f2nat, 0x2a33f6661bdf6015nat, 0x4f0f6a962b02d33bnat, 0xc482e189f0430c40nat) < spec_p384_p()
            && (spec_u64x6_lit(0x7eb5c9317d56dad8nat, 0xcb2454b339d3413anat, 0xec52930f580d57f2nat, 0x2a33f6661bdf6015nat, 0x4f0f6a962b02d33bnat, 0xc482e189f0430c40nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(6).0
            && spec_u64x6_lit(0x3f62b16ea7b08203nat, 0x739ac69d5b3d4dcenat, 0x8bd4bffcb79e33b0nat, 0x93c9e5f61b546f05nat, 0x586d8ededf21559anat, 0xc9962152af2a9ebanat) < spec_p384_p()
            && (spec_u64x6_lit(0x3f62b16ea7b08203nat, 0x739ac69d5b3d4dcenat, 0x8bd4bffcb79e33b0nat, 0x93c9e5f61b546f05nat, 0x586d8ededf21559anat, 0xc9962152af2a9ebanat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(6).1
        ) by (compute_only);
    } else if idx == 6 {
        assert(
            spec_u64x6_lit(0xdf13b9d17d69222bnat, 0x4ce6415f874774b1nat, 0x731edcf8211faa95nat, 0x5f4215d1659753ednat, 0xf893db589db2df55nat, 0x932c9f811c89025bnat) < spec_p384_p()
            && (spec_u64x6_lit(0xdf13b9d17d69222bnat, 0x4ce6415f874774b1nat, 0x731edcf8211faa95nat, 0x5f4215d1659753ednat, 0xf893db589db2df55nat, 0x932c9f811c89025bnat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(7).0
            && spec_u64x6_lit(0x0996b2207706a61enat, 0x135349d5a8641c79nat, 0x65aad76f50130844nat, 0x0ff37c0401fff780nat, 0xf57f238e693b0706nat, 0xd90a16b6af6c9b3enat) < spec_p384_p()
            && (spec_u64x6_lit(0x0996b2207706a61enat, 0x135349d5a8641c79nat, 0x65aad76f50130844nat, 0x0ff37c0401fff780nat, 0xf57f238e693b0706nat, 0xd90a16b6af6c9b3enat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(7).1
        ) by (compute_only);
    } else if idx == 7 {
        assert(
            spec_u64x6_lit(0x23f60a05dd9bcbbanat, 0x9e336de5ae9b587anat, 0x1c5c2e7193d7e30fnat, 0x1d9aebd64f3ddb37nat, 0x1c7b5fe116b66423nat, 0x5db4f184349cd9b1nat) < spec_p384_p()
            && (spec_u64x6_lit(0x23f60a05dd9bcbbanat, 0x9e336de5ae9b587anat, 0x1c5c2e7193d7e30fnat, 0x1d9aebd64f3ddb37nat, 0x1c7b5fe116b66423nat, 0x5db4f184349cd9b1nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(8).0
            && spec_u64x6_lit(0x0d2cfe83e6655a44nat, 0x836dbb36b7e55e87nat, 0x701754bf7d8686e4nat, 0xe9923263a42dbba2nat, 0x7008d943c48ecf0enat, 0x3c0c6dd70d27ef61nat) < spec_p384_p()
            && (spec_u64x6_lit(0x0d2cfe83e6655a44nat, 0x836dbb36b7e55e87nat, 0x701754bf7d8686e4nat, 0xe9923263a42dbba2nat, 0x7008d943c48ecf0enat, 0x3c0c6dd70d27ef61nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(8).1
        ) by (compute_only);
    } else if idx == 8 {
        assert(
            spec_u64x6_lit(0x2f5d200e2353b92fnat, 0xe35d87293fd7e4f9nat, 0x26094833a96d745dnat, 0xdc351dc13cbfff3fnat, 0x26d464c6dad54d6anat, 0x5cab1d1d53636c6anat) < spec_p384_p()
            && (spec_u64x6_lit(0x2f5d200e2353b92fnat, 0xe35d87293fd7e4f9nat, 0x26094833a96d745dnat, 0xdc351dc13cbfff3fnat, 0x26d464c6dad54d6anat, 0x5cab1d1d53636c6anat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(9).0
            && spec_u64x6_lit(0xf2813072b18ec0b0nat, 0x3777e270d742aa2fnat, 0x27f061c7033ca7c2nat, 0xa6ecaccc68ead0d8nat, 0x7d9429f4ee69a754nat, 0xe770633431e8f5c6nat) < spec_p384_p()
            && (spec_u64x6_lit(0xf2813072b18ec0b0nat, 0x3777e270d742aa2fnat, 0x27f061c7033ca7c2nat, 0xa6ecaccc68ead0d8nat, 0x7d9429f4ee69a754nat, 0xe770633431e8f5c6nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(9).1
        ) by (compute_only);
    } else if idx == 9 {
        assert(
            spec_u64x6_lit(0x845539d3c8d99c02nat, 0x2a15a9a6e58d6787nat, 0xe9f6368eab225fa3nat, 0x54a612d7eb32cabenat, 0xc2f646025c4845ecnat, 0xa91a5280db1c212enat) < spec_p384_p()
            && (spec_u64x6_lit(0x845539d3c8d99c02nat, 0x2a15a9a6e58d6787nat, 0xe9f6368eab225fa3nat, 0x54a612d7eb32cabenat, 0xc2f646025c4845ecnat, 0xa91a5280db1c212enat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(10).0
            && spec_u64x6_lit(0xbb971f78e67b5fcenat, 0x03a530eb13b9e85cnat, 0x592ac0ba794eabfdnat, 0x81961b8ccfd7fd1dnat, 0x3e03370a47a9b8aanat, 0x6eb995bec80174e8nat) < spec_p384_p()
            && (spec_u64x6_lit(0xbb971f78e67b5fcenat, 0x03a530eb13b9e85cnat, 0x592ac0ba794eabfdnat, 0x81961b8ccfd7fd1dnat, 0x3e03370a47a9b8aanat, 0x6eb995bec80174e8nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(10).1
        ) by (compute_only);
    } else if idx == 10 {
        assert(
            spec_u64x6_lit(0xc7708b19b68b8c7dnat, 0x4532077c44377abanat, 0x0dcc67706cdad64fnat, 0x01b8bf56147b6602nat, 0xf8d89885f0561d79nat, 0x9c19e9fc7ba9c437nat) < spec_p384_p()
            && (spec_u64x6_lit(0xc7708b19b68b8c7dnat, 0x4532077c44377abanat, 0x0dcc67706cdad64fnat, 0x01b8bf56147b6602nat, 0xf8d89885f0561d79nat, 0x9c19e9fc7ba9c437nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(11).0
            && spec_u64x6_lit(0x764eb146bdc4ba25nat, 0x604fe46bac144b83nat, 0x3ce813298a77e780nat, 0x2e070f36fe9e682enat, 0x41821d0c3a53287anat, 0x9aa62f9f3533f918nat) < spec_p384_p()
            && (spec_u64x6_lit(0x764eb146bdc4ba25nat, 0x604fe46bac144b83nat, 0x3ce813298a77e780nat, 0x2e070f36fe9e682enat, 0x41821d0c3a53287anat, 0x9aa62f9f3533f918nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(11).1
        ) by (compute_only);
    } else if idx == 11 {
        assert(
            spec_u64x6_lit(0x3db8477270313de0nat, 0xd4258cc55d970420nat, 0x03aced26c8edfee1nat, 0xf67eb42235d77d83nat, 0x523c40dbcf9ab45cnat, 0x627b415f9c35b26dnat) < spec_p384_p()
            && (spec_u64x6_lit(0x3db8477270313de0nat, 0xd4258cc55d970420nat, 0x03aced26c8edfee1nat, 0xf67eb42235d77d83nat, 0x523c40dbcf9ab45cnat, 0x627b415f9c35b26dnat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(12).0
            && spec_u64x6_lit(0xfacc45e48be55ed8nat, 0x80d60af627aa651anat, 0x8c79848fd0e102acnat, 0x40c64a4e66bed5afnat, 0x0329eab1f7942f0enat, 0x0c6e430ef9c4af3dnat) < spec_p384_p()
            && (spec_u64x6_lit(0xfacc45e48be55ed8nat, 0x80d60af627aa651anat, 0x8c79848fd0e102acnat, 0x40c64a4e66bed5afnat, 0x0329eab1f7942f0enat, 0x0c6e430ef9c4af3dnat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(12).1
        ) by (compute_only);
    } else if idx == 12 {
        assert(
            spec_u64x6_lit(0x9b7aeb7e75ccbdfbnat, 0xb25e28c5f6749a95nat, 0x8a7a8e4633b7d4aenat, 0xdb5203a8d9c1bd56nat, 0xd2657265ed22df97nat, 0xb51c56e18cf23c94nat) < spec_p384_p()
            && (spec_u64x6_lit(0x9b7aeb7e75ccbdfbnat, 0xb25e28c5f6749a95nat, 0x8a7a8e4633b7d4aenat, 0xdb5203a8d9c1bd56nat, 0xd2657265ed22df97nat, 0xb51c56e18cf23c94nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(13).0
            && spec_u64x6_lit(0xf4d394596c3d812dnat, 0xd8e88f1a87cae0c2nat, 0x789a2a48cf4d0fe3nat, 0xb7feac2dfec38d60nat, 0x81fdbd1c3b490ec3nat, 0x4617adb7cc6979e1nat) < spec_p384_p()
            && (spec_u64x6_lit(0xf4d394596c3d812dnat, 0xd8e88f1a87cae0c2nat, 0x789a2a48cf4d0fe3nat, 0xb7feac2dfec38d60nat, 0x81fdbd1c3b490ec3nat, 0x4617adb7cc6979e1nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(13).1
        ) by (compute_only);
    } else if idx == 13 {
        assert(
            spec_u64x6_lit(0x5865e5018f75244cnat, 0xd02225fb01ec909fnat, 0xca6b1af8b1f85c2anat, 0x44ce05ff88957166nat, 0x8058994c5710c0c9nat, 0x46d227c432f6b1banat) < spec_p384_p()
            && (spec_u64x6_lit(0x5865e5018f75244cnat, 0xd02225fb01ec909fnat, 0xca6b1af8b1f85c2anat, 0x44ce05ff88957166nat, 0x8058994c5710c0c9nat, 0x46d227c432f6b1banat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(14).0
            && spec_u64x6_lit(0xbe4b4a9003cb68e5nat, 0x540b8b82730a99d1nat, 0x1ecc8585e11dbbbfnat, 0x72445345d9c3b691nat, 0x647d24db13690a74nat, 0x4429839ddefbadf5nat) < spec_p384_p()
            && (spec_u64x6_lit(0xbe4b4a9003cb68e5nat, 0x540b8b82730a99d1nat, 0x1ecc8585e11dbbbfnat, 0x72445345d9c3b691nat, 0x647d24db13690a74nat, 0x4429839ddefbadf5nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(14).1
        ) by (compute_only);
    } else {
        assert(
            spec_u64x6_lit(0x446ad8884709f4a9nat, 0x2b7210e2ec3dabd8nat, 0x83ccf19550e07b34nat, 0x59500917789b3075nat, 0x0fc01fd4eb085993nat, 0xfb62d26f4903026bnat) < spec_p384_p()
            && (spec_u64x6_lit(0x446ad8884709f4a9nat, 0x2b7210e2ec3dabd8nat, 0x83ccf19550e07b34nat, 0x59500917789b3075nat, 0x0fc01fd4eb085993nat, 0xfb62d26f4903026bnat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(15).0
            && spec_u64x6_lit(0x2309cc9d6fe989bbnat, 0x61609cbd144bd586nat, 0x4b23d3a0de06610cnat, 0xdddc2866d898f470nat, 0x8733fc41400c5797nat, 0x5a68c6fed0bc2716nat) < spec_p384_p()
            && (spec_u64x6_lit(0x2309cc9d6fe989bbnat, 0x61609cbd144bd586nat, 0x4b23d3a0de06610cnat, 0xdddc2866d898f470nat, 0x8733fc41400c5797nat, 0x5a68c6fed0bc2716nat) * spec_p384_rinv_mod_p()) % spec_p384_p() == spec_p384_g_win_aff(15).1
        ) by (compute_only);
    }
}

#[inline(never)]
fn p384_select_base_win_ct(digit: u64) -> (out: (U384x64, U384x64, u64))
    requires
        digit < 16,
    ensures
        out.2 <= 1,
        (out.2 == 1) <==> (digit == 0),
        spec_u384x64_val(&out.0) < spec_p384_p(),
        spec_u384x64_val(&out.1) < spec_p384_p(),
        digit > 0 ==> (
            spec_p384_scalar_mul(digit as nat, spec_p384_g()) == (P384Affine::Finite {
                x: spec_p384_fp_from_mont(spec_u384x64_val(&out.0)),
                y: spec_p384_fp_from_mont(spec_u384x64_val(&out.1)),
            })
        ),
{
    let r_p = p384_r_mod_p64();
    proof {
        lemma_p384_constants64_facts();
    }
    let mut acc_x = r_p;
    let mut acc_y = r_p;
    let mut idx: usize = 0;
    while idx < 15
        invariant
            0 <= idx <= 15,
            digit < 16,
            spec_u384x64_val(&acc_x) < spec_p384_p(),
            spec_u384x64_val(&acc_y) < spec_p384_p(),
            (1 <= digit && digit <= idx) ==> (
                spec_p384_scalar_mul(digit as nat, spec_p384_g()) == (P384Affine::Finite {
                    x: spec_p384_fp_from_mont(spec_u384x64_val(&acc_x)),
                    y: spec_p384_fp_from_mont(spec_u384x64_val(&acc_y)),
                })
            ),
        decreases 15 - idx,
    {
        let (ex, ey) = p384_g_win_entry(idx);
        let target: u64 = (idx + 1) as u64;
        let diff: u64 = digit ^ target;
        let eq_nz = crate::p384::arith::ct_nonzero_u64(diff);
        let eq: u64 = 1u64 - eq_nz;
        assert((eq == 1u64) <==> (digit == target)) by (bit_vector)
            requires
                eq <= 1u64,
                (eq == 1u64) <==> (diff == 0u64),
                diff == (digit ^ target),
        ;
        acc_x = u384x64_cmov_inline(&acc_x, &ex, eq);
        acc_y = u384x64_cmov_inline(&acc_y, &ey, eq);
        proof {
            if digit == target {
                lemma_p384_g_win_aff_eq_scalar_mul(target as nat);
            }
        }
        idx += 1;
    }
    let is_inf_nz = crate::p384::arith::ct_nonzero_u64(digit);
    let is_inf: u64 = 1u64 - is_inf_nz;
    (acc_x, acc_y, is_inf)
}

proof fn lemma_msb_prefix_4bits(a: Seq<u64>, w: nat, digit: u64)
    requires
        a.len() == 6,
        w < 96,
        ({
            let bit_pos: nat = (380 - 4 * w) as nat;
            let limb = a[(bit_pos / 64) as int];
            let shift = (bit_pos % 64) as u64;
            digit == ((limb >> shift) & 0xfu64)
        }),
    ensures
        crate::p384::arith::spec_u384x64_msb_prefix(a, 4 * w + 4)
            == 16 * crate::p384::arith::spec_u384x64_msb_prefix(a, 4 * w) + (digit as nat),
{
    let bit_pos: nat = (380 - 4 * w) as nat;
    let limb = a[(bit_pos / 64) as int];
    let shift = (bit_pos % 64) as u64;
    assert((bit_pos % 64) <= 60) by (nonlinear_arith)
        requires bit_pos == 380 - 4 * w, w < 96;
    assert(
        ((bit_pos + 3) / 64 == bit_pos / 64 && (bit_pos + 3) % 64 == shift + 3)
            && ((bit_pos + 2) / 64 == bit_pos / 64 && (bit_pos + 2) % 64 == shift + 2)
            && ((bit_pos + 1) / 64 == bit_pos / 64 && (bit_pos + 1) % 64 == shift + 1)
    ) by (nonlinear_arith)
        requires shift == (bit_pos % 64) as u64, shift <= 60u64;
    let b3_u64 = (limb >> (shift + 3u64)) & 1u64;
    let b2_u64 = (limb >> (shift + 2u64)) & 1u64;
    let b1_u64 = (limb >> (shift + 1u64)) & 1u64;
    let b0_u64 = (limb >> shift) & 1u64;
    assert(digit == 8u64 * b3_u64 + 4u64 * b2_u64 + 2u64 * b1_u64 + b0_u64) by (bit_vector)
        requires
            digit == ((limb >> shift) & 0xfu64),
            shift <= 60u64,
            b3_u64 == ((limb >> (shift + 3u64)) & 1u64),
            b2_u64 == ((limb >> (shift + 2u64)) & 1u64),
            b1_u64 == ((limb >> (shift + 1u64)) & 1u64),
            b0_u64 == ((limb >> shift) & 1u64);
    let b3 = b3_u64 as nat;
    let b2 = b2_u64 as nat;
    let b1 = b1_u64 as nat;
    let b0 = b0_u64 as nat;
    assert((digit as nat) == 8 * b3 + 4 * b2 + 2 * b1 + b0);
    assert(crate::p384::arith::spec_u384x64_bit(a, bit_pos + 3) == b3);
    assert(crate::p384::arith::spec_u384x64_bit(a, bit_pos + 2) == b2);
    assert(crate::p384::arith::spec_u384x64_bit(a, bit_pos + 1) == b1);
    assert(crate::p384::arith::spec_u384x64_bit(a, bit_pos) == b0);
    assert((384 - (4 * w + 1)) as nat == bit_pos + 3);
    assert((384 - (4 * w + 2)) as nat == bit_pos + 2);
    assert((384 - (4 * w + 3)) as nat == bit_pos + 1);
    assert((384 - (4 * w + 4)) as nat == bit_pos);
    assert(crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w + 1) as nat)
        == crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w) as nat) * 2 + b3);
    assert(crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w + 2) as nat)
        == crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w + 1) as nat) * 2 + b2);
    assert(crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w + 3) as nat)
        == crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w + 2) as nat) * 2 + b1);
    assert(crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w + 4) as nat)
        == crate::p384::arith::spec_u384x64_msb_prefix(a, (4 * w + 3) as nat) * 2 + b0);
}

proof fn lemma_jac_to_affine_mont_bridge(
    acc_x_fm: nat,
    acc_y_fm: nat,
    acc_z_fm: nat,
    z_inv_fm: nat,
    zi2_fm: nat,
    zi3_fm: nat,
    xm_fm: nat,
    ym_fm: nat,
    x_out: nat,
    y_out: nat,
    x_m_raw: nat,
    y_m_raw: nat,
)
    requires
        spec_p384_p() > 3,
        acc_x_fm < spec_p384_p() && acc_y_fm < spec_p384_p() && acc_z_fm < spec_p384_p(),
        acc_z_fm != 0,
        z_inv_fm == spec_p384_fp_inv(acc_z_fm),
        zi2_fm == (z_inv_fm * z_inv_fm) % spec_p384_p(),
        zi3_fm == (zi2_fm * z_inv_fm) % spec_p384_p(),
        xm_fm == (acc_x_fm * zi2_fm) % spec_p384_p(),
        ym_fm == (acc_y_fm * zi3_fm) % spec_p384_p(),
        x_out < spec_p384_p() && y_out < spec_p384_p(),
        (x_out * pow_384()) % spec_p384_p() == (x_m_raw * 1) % spec_p384_p(),
        (y_out * pow_384()) % spec_p384_p() == (y_m_raw * 1) % spec_p384_p(),
        xm_fm == spec_p384_fp_from_mont(x_m_raw),
        ym_fm == spec_p384_fp_from_mont(y_m_raw),
    ensures
        spec_p384_jac_to_affine(P384JacSpec { x: acc_x_fm, y: acc_y_fm, z: acc_z_fm })
            == (P384Affine::Finite { x: x_out, y: y_out }),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let r = pow_384();
    let rinv = spec_p384_rinv_mod_p();
    vstd::arithmetic::div_mod::lemma_small_mod(acc_z_fm, p);
    vstd::arithmetic::div_mod::lemma_small_mod(acc_x_fm, p);
    vstd::arithmetic::div_mod::lemma_small_mod(acc_y_fm, p);
    vstd::arithmetic::div_mod::lemma_small_mod(x_out, p);
    vstd::arithmetic::div_mod::lemma_small_mod(y_out, p);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((x_out * r) as int, rinv as int, pi);
    assert((x_out * r) * rinv == x_out * (r * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(x_out as int, (r * rinv) as int, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(x_m_raw as int, rinv as int, pi);
    assert(x_out == xm_fm);

    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((y_out * r) as int, rinv as int, pi);
    assert((y_out * r) * rinv == y_out * (r * rinv)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(y_out as int, (r * rinv) as int, pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(y_m_raw as int, rinv as int, pi);
    assert(y_out == ym_fm);
}

/// Local helpers for the Jacobian <-> affine bridge (z = 1 and z = 0 points).
proof fn lemma_jac_vals_inf(x: nat, y: nat)
    ensures
        spec_on_p384_jacobian_vals(x, y, 0),
{
    reveal(spec_on_p384_jacobian_vals);
}

pub proof fn lemma_jac_z1_to_affine_local(x: nat, y: nat)
    requires
        super::verify_arith::spec_on_p384_affine(x, y),
    ensures
        spec_on_p384_jacobian_vals(x, y, 1),
        spec_p384_jac_to_affine(P384JacSpec { x, y, z: 1 }) == (P384Affine::Finite { x, y }),
{
    super::verify_curve::lemma_on_p384_affine_to_jacobian(x, y);
    lemma_p384_constants64_facts();
    let p = spec_p384_p();
    vstd::arithmetic::div_mod::lemma_small_mod(1, p);
    vstd::arithmetic::div_mod::lemma_small_mod(x, p);
    vstd::arithmetic::div_mod::lemma_small_mod(y, p);
    lemma_p384_fp_inv_mul(1);
    let zi = spec_p384_fp_inv(1);
    assert(zi < p);
    assert((1 * zi) % p == 1);
    vstd::arithmetic::div_mod::lemma_small_mod(zi, p);
    assert(zi == 1);
    assert((zi * zi) % p == 1) by (nonlinear_arith)
        requires zi == 1nat, p > 3;
    assert(((zi * zi) % p * zi) % p == 1) by (nonlinear_arith)
        requires zi == 1nat, p > 3, (zi * zi) % p == 1nat;
}

/// Constant-time fixed-base scalar multiplication `[k]G` returning affine `(x, y, is_inf)`.
#[verifier::rlimit(200)]
#[inline(never)]
pub fn p384_point_base_scalar_mul_affine(k: &U384x64) -> (out: (U384x64, U384x64, u64))
    ensures
        out.2 <= 1,
        spec_u384x64_val(&out.0) < spec_p384_p(),
        spec_u384x64_val(&out.1) < spec_p384_p(),
        (out.2 == 1) <==> (spec_p384_scalar_mul(spec_u384x64_val(k), spec_p384_g()) == P384Affine::Infinity),
        out.2 == 0 ==> (
            spec_p384_scalar_mul(spec_u384x64_val(k), spec_p384_g())
                == (P384Affine::Finite {
                    x: spec_u384x64_val(&out.0),
                    y: spec_u384x64_val(&out.1),
                })
        ),
{
    let r_p = p384_r_mod_p64();
    let zero = p384_zero64();
    let mut acc = P384Point64 { x: r_p, y: r_p, z: zero };
    proof {
        lemma_p384_constants64_facts();
        lemma_r_mod_p_from_mont();
        lemma_from_mont_zero_iff(0);
        lemma_p384_basepoint_on_curve();
        assert(spec_u384x64_val(&acc.z) == 0);
        assert(spec_p384_jac_point_from_mont(&acc).z == 0);
        lemma_jac_vals_inf(
            spec_p384_jac_point_from_mont(&acc).x,
            spec_p384_jac_point_from_mont(&acc).y,
        );
        assert(spec_on_p384_jacobian_vals(
            spec_p384_jac_point_from_mont(&acc).x,
            spec_p384_jac_point_from_mont(&acc).y,
            spec_p384_jac_point_from_mont(&acc).z,
        ));
        lemma_p384_jac_to_affine_wf(spec_p384_jac_point_from_mont(&acc));
        assert(crate::p384::arith::spec_u384x64_msb_prefix(k@, 0) == 0);
    }

    let mut w: usize = 0;
    while w < 96
        invariant
            0 <= w <= 96,
            spec_p384_point64_wf(&acc),
            spec_on_p384_jacobian_vals(
                spec_p384_jac_point_from_mont(&acc).x,
                spec_p384_jac_point_from_mont(&acc).y,
                spec_p384_jac_point_from_mont(&acc).z,
            ),
            spec_p384_jac_to_affine(spec_p384_jac_point_from_mont(&acc))
                == spec_p384_scalar_mul(
                    crate::p384::arith::spec_u384x64_msb_prefix(k@, (4 * w) as nat),
                    spec_p384_g(),
                ),
        decreases 96 - w,
    {
        let ghost acc_prev = spec_p384_jac_point_from_mont(&acc);
        let ghost e_prev = crate::p384::arith::spec_u384x64_msb_prefix(k@, (4 * w) as nat);
        let d1 = p384_point_double_mont64(&acc);
        let d2 = p384_point_double_mont64(&d1);
        let d3 = p384_point_double_mont64(&d2);
        let d4 = p384_point_double_mont64(&d3);
        acc = d4;

        let nib_idx: usize = 95 - w;
        let limb = k[nib_idx / 16];
        let shift = ((nib_idx % 16) * 4) as u64;
        proof {
            let bit_pos = 380 - 4 * w;
            assert(nib_idx / 16 == bit_pos / 64 && (nib_idx % 16) * 4 == bit_pos % 64);
        }
        let digit = (limb >> shift) & 0xfu64;
        assert(digit < 16u64) by (bit_vector)
            requires digit == ((limb >> shift) & 0xfu64);

        let (mut qx, mut qy, q_is_inf) = p384_select_base_win_ct(digit);
        let ghost q_jac = P384JacSpec {
            x: spec_p384_fp_from_mont(spec_u384x64_val(&qx)),
            y: spec_p384_fp_from_mont(spec_u384x64_val(&qy)),
            z: if q_is_inf == 1 { 0 } else { 1 },
        };
        let ghost acc_after_dbl = spec_p384_jac_point_from_mont(&acc);
        acc = p384_point_add_mixed_mont64(&acc, &qx, &qy, q_is_inf);
        zeroize_u384x64(&mut qx);
        zeroize_u384x64(&mut qy);

        proof {
            lemma_p384_constants64_facts();
            lemma_p384_basepoint_on_curve();
            let g = spec_p384_g();
            let d1_fm = spec_p384_jac_point_from_mont(&d1);
            let d2_fm = spec_p384_jac_point_from_mont(&d2);
            let d3_fm = spec_p384_jac_point_from_mont(&d3);
            lemma_p384_jac_double_on_curve(acc_prev);
            lemma_p384_jac_double_on_curve(d1_fm);
            lemma_p384_jac_double_on_curve(d2_fm);
            lemma_p384_jac_double_on_curve(d3_fm);
            lemma_p384_jac_double_affine(acc_prev);
            lemma_p384_jac_double_affine(d1_fm);
            lemma_p384_jac_double_affine(d2_fm);
            lemma_p384_jac_double_affine(d3_fm);
            lemma_p384_scalar_mul_add(e_prev, e_prev, g);
            lemma_p384_scalar_mul_add(2 * e_prev, 2 * e_prev, g);
            lemma_p384_scalar_mul_add(4 * e_prev, 4 * e_prev, g);
            lemma_p384_scalar_mul_add(8 * e_prev, 8 * e_prev, g);
            if digit > 0 {
                lemma_p384_scalar_mul_wf(digit as nat, g);
                lemma_p384_scalar_mul_wf((16 * e_prev) as nat, g);
                assert(q_is_inf == 0);
                assert(q_jac.z == 1);
                lemma_jac_z1_to_affine_local(q_jac.x, q_jac.y);
                lemma_p384_scalar_mul_add(digit as nat, 16 * e_prev, g);
                super::verify_group::lemma_p384_add_comm(
                    spec_p384_scalar_mul(16 * e_prev, g),
                    spec_p384_scalar_mul(digit as nat, g),
                );
            } else {
                assert(q_is_inf == 1);
                lemma_jac_vals_inf(q_jac.x, q_jac.y);
            }
            lemma_p384_jac_add_on_curve(acc_after_dbl, q_jac);
            lemma_p384_jac_add_affine(acc_after_dbl, q_jac);
            lemma_msb_prefix_4bits(k@, w as nat, digit);
            let pref_new = crate::p384::arith::spec_u384x64_msb_prefix(k@, (4 * w + 4) as nat);
            assert(pref_new == 16 * e_prev + (digit as nat));
            assert(spec_p384_jac_to_affine(d1_fm) == spec_p384_scalar_mul(2 * e_prev, g)) by {
                assert(e_prev + e_prev == 2 * e_prev);
            }
            assert(spec_p384_jac_to_affine(d2_fm) == spec_p384_scalar_mul(4 * e_prev, g)) by {
                assert(2 * e_prev + 2 * e_prev == 4 * e_prev);
            }
            assert(spec_p384_jac_to_affine(d3_fm) == spec_p384_scalar_mul(8 * e_prev, g)) by {
                assert(4 * e_prev + 4 * e_prev == 8 * e_prev);
            }
            assert(spec_p384_jac_to_affine(acc_after_dbl) == spec_p384_scalar_mul(16 * e_prev, g)) by {
                assert(8 * e_prev + 8 * e_prev == 16 * e_prev);
            }
            let q_aff = spec_p384_jac_to_affine(q_jac);
            if digit > 0 {
                assert(q_aff == spec_p384_scalar_mul(digit as nat, g));
                assert(spec_p384_scalar_mul(pref_new, g)
                    == spec_p384_add_affine(spec_p384_scalar_mul(16 * e_prev, g), q_aff)) by {
                    assert(pref_new == (digit as nat) + 16 * e_prev);
                }
            } else {
                assert(q_jac.z == 0);
                vstd::arithmetic::div_mod::lemma_small_mod(0, spec_p384_p());
                assert(q_jac.z % spec_p384_p() == 0);
                assert(q_aff == P384Affine::Infinity);
                assert(pref_new == 16 * e_prev);
            }
            assert(spec_p384_jac_to_affine(spec_p384_jac_add(acc_after_dbl, q_jac))
                == spec_p384_add_affine(spec_p384_jac_to_affine(acc_after_dbl), q_aff));
        }
        w += 1;
    }

    let is_inf = u384x64_is_zero_ct(&acc.z);
    let mut z_inv = p384_fp_inv_mont64(&acc.z);
    let mut z_inv2 = p384_fp_mont_mul64(&z_inv, &z_inv);
    let mut z_inv3 = p384_fp_mont_mul64(&z_inv2, &z_inv);
    let mut x_m = p384_fp_mont_mul64(&acc.x, &z_inv2);
    let mut y_m = p384_fp_mont_mul64(&acc.y, &z_inv3);
    let mut one = p384_one64();
    let x = p384_fp_mont_mul64(&x_m, &one);
    let y = p384_fp_mont_mul64(&y_m, &one);

    proof {
        crate::p384::arith::lemma_u384x64_msb_prefix_full(k);
        lemma_from_mont_zero_iff(spec_u384x64_val(&acc.z));
        let acc_fm = spec_p384_jac_point_from_mont(&acc);
        lemma_from_mont_lt_p(spec_u384x64_val(&acc.x));
        lemma_from_mont_lt_p(spec_u384x64_val(&acc.y));
        lemma_from_mont_lt_p(spec_u384x64_val(&acc.z));
        if is_inf == 0 {
            lemma_jac_to_affine_mont_bridge(
                acc_fm.x,
                acc_fm.y,
                acc_fm.z,
                spec_p384_fp_from_mont(spec_u384x64_val(&z_inv)),
                spec_p384_fp_from_mont(spec_u384x64_val(&z_inv2)),
                spec_p384_fp_from_mont(spec_u384x64_val(&z_inv3)),
                spec_p384_fp_from_mont(spec_u384x64_val(&x_m)),
                spec_p384_fp_from_mont(spec_u384x64_val(&y_m)),
                spec_u384x64_val(&x),
                spec_u384x64_val(&y),
                spec_u384x64_val(&x_m),
                spec_u384x64_val(&y_m),
            );
        } else {
            vstd::arithmetic::div_mod::lemma_small_mod(acc_fm.z, spec_p384_p());
        }
    }

    zeroize_p384_point64(&mut acc);
    zeroize_u384x64(&mut z_inv);
    zeroize_u384x64(&mut z_inv2);
    zeroize_u384x64(&mut z_inv3);
    zeroize_u384x64(&mut x_m);
    zeroize_u384x64(&mut y_m);
    zeroize_u384x64(&mut one);
    (x, y, is_inf)
}

} // verus!
