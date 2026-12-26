//! P-256 generator prime order proof and ECDSA SHA-256 signature verification.

use vstd::prelude::*;

use super::arith32::*;
use super::arith64::*;
use super::curve::*;
use super::group_law::*;
use super::inv::*;
#[cfg(verus_only)]
use super::number_theory::*;
use super::scalar_mul::*;
#[cfg(verus_only)]
use crate::math::*;

verus! {

// ---------------------------------------------------------------------------
// Generator Prime Order `[n]G == Infinity` & Non-Zero Scalar `[k]G != Infinity`
// ---------------------------------------------------------------------------

spec fn spec_gx_const() -> nat {
    0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296nat
}

spec fn spec_gy_const() -> nat {
    0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5nat
}

/// Pure modular Jacobian point doubling step (`(X, Y, Z) mod p` -> `(ok, (X3, Y3, Z3))`)
/// using zero `spec_fp_inv` operations.
#[verifier::opaque]
spec fn spec_jac_dbl_step(pt: (nat, nat, nat)) -> (bool, (nat, nat, nat)) {
    let (x, y, z) = pt;
    let p = spec_p256_p();
    if x >= p || y == 0 || y >= p || z == 0 || z >= p {
        (false, (0, 0, 0))
    } else {
        let vm = (3 * x * x + ((p - 3) as nat) * z * z * z * z) % p;
        let vs = (4 * x * y * y) % p;
        let vx3 = ((vm * vm + 2 * p - 2 * vs) as nat) % p;
        let vey4 = (8 * y * y * y * y) % p;
        let vy3 = ((vm * ((vs + p - vx3) as nat) + p - vey4) as nat) % p;
        let vz3 = (2 * y * z) % p;
        (true, (vx3, vy3, vz3))
    }
}

/// Pure modular Jacobian mixed addition `+ G` (`Z_2 = 1`) using zero `spec_fp_inv` operations.
#[verifier::opaque]
spec fn spec_jac_add_g_step(pt: (nat, nat, nat)) -> (bool, (nat, nat, nat)) {
    let (x1, y1, z1) = pt;
    let p = spec_p256_p();
    let gx = spec_gx_const();
    let gy = spec_gy_const();
    if x1 >= p || y1 >= p || z1 == 0 || z1 >= p {
        (false, (0, 0, 0))
    } else {
        let z1_sq = (z1 * z1) % p;
        let z1_cu = (z1 * z1_sq) % p;
        let vu1 = x1;
        let vu2 = (gx * z1_sq) % p;
        let vs1 = y1;
        let vs2 = (gy * z1_cu) % p;
        if vu1 == vu2 {
            (false, (0, 0, 0))
        } else {
            let vh = ((vu2 + p - vu1) as nat) % p;
            let vr = ((vs2 + p - vs1) as nat) % p;
            let vhh = (vh * vh) % p;
            let vhhh = (vh * vhh) % p;
            let vx3 = ((vr * vr + (1 + 2 * vu1) * p - vhhh - 2 * vu1 * vhh) as nat) % p;
            let vy3 = ((vr * ((vu1 * vhh + p - vx3) as nat) + ((vs1 * p - vs1 * vhhh) as nat)) as nat) % p;
            let vz3 = (z1 * vh) % p;
            (true, (vx3, vy3, vz3))
        }
    }
}

/// MSB-to-LSB `nbits`-step binary double-and-add on pure modular Jacobian coordinates.
#[verifier::opaque]
spec fn spec_jac_bits_run(pt: (nat, nat, nat), bits: nat, nbits: nat) -> (bool, (nat, nat, nat))
    decreases nbits,
{
    if nbits == 0 {
        (true, pt)
    } else {
        let (ok0, mid) = spec_jac_bits_run(pt, bits / 2, (nbits - 1) as nat);
        if !ok0 {
            (false, (0, 0, 0))
        } else {
            let (ok1, dbl) = spec_jac_dbl_step(mid);
            if !ok1 {
                (false, (0, 0, 0))
            } else if bits % 2 == 1 {
                spec_jac_add_g_step(dbl)
            } else {
                (true, dbl)
            }
        }
    }
}

/// Matching MSB-to-LSB `nbits`-step scalar accumulator `m * 2^nbits + (bits mod 2^nbits)`.
#[verifier::opaque]
spec fn spec_scalar_bits_run(m: nat, bits: nat, nbits: nat) -> nat
    decreases nbits,
{
    if nbits == 0 {
        m
    } else {
        let prev = spec_scalar_bits_run(m, bits / 2, (nbits - 1) as nat);
        if bits % 2 == 1 {
            2 * prev + 1
        } else {
            2 * prev
        }
    }
}

proof fn lemma_dbl_vy3_diff(vmi: int, vs_sub_vx3: int, vey4i: int, pi: int)
    ensures
        (vmi * (vs_sub_vx3 + pi) + pi - vey4i) - (vmi * vs_sub_vx3 - vey4i) == (vmi + 1) * pi,
{
    assert((vmi * (vs_sub_vx3 + pi) + pi - vey4i) - (vmi * vs_sub_vx3 - vey4i) == (vmi + 1) * pi)
        by (nonlinear_arith);
}

proof fn lemma_add_vx3_nonneg(vu1: nat, vhh: nat, vhhh: nat, p: nat)
    requires
        vhh < p,
        vhhh < p,
    ensures
        vhhh + 2 * vu1 * vhh < (1 + 2 * vu1) * p,
{
    assert(vhhh + 2 * vu1 * vhh < (1 + 2 * vu1) * p) by (nonlinear_arith)
        requires
            vhh < p,
            vhhh < p,
    ;
}

proof fn lemma_add_vy3_sub_nonneg(vs1: nat, vhhh: nat, p: nat)
    requires
        vhhh < p,
    ensures
        vs1 * vhhh <= vs1 * p,
{
    assert(vs1 * vhhh <= vs1 * p) by (nonlinear_arith)
        requires
            vhhh < p,
    ;
}

proof fn lemma_add_vy3_diff(vri: int, d_x: int, vs1i: int, pi: int)
    ensures
        (vri * (d_x + pi) + vs1i * pi) - (vri * d_x) == (vri + vs1i) * pi,
{
    assert((vri * (d_x + pi) + vs1i * pi) - (vri * d_x) == (vri + vs1i) * pi)
        by (nonlinear_arith);
}

proof fn lemma_nat_mul_comm(a: nat, b: nat)
    ensures
        a * b == b * a,
{
    assert(a * b == b * a) by (nonlinear_arith);
}

proof fn lemma_spec_jac_dbl_step_sound(pt: (nat, nat, nat))
    requires
        spec_jac_vals_on_p256(pt.0, pt.1, pt.2),
        pt.2 != 0,
        spec_jac_dbl_step(pt).0,
    ensures
        ({
            let out = spec_jac_dbl_step(pt).1;
            spec_jac_vals_on_p256(out.0, out.1, out.2)
                && out.2 != 0
                && spec_jac_vals_to_affine(out.0, out.1, out.2)
                    == spec_p256_add_affine(
                        spec_jac_vals_to_affine(pt.0, pt.1, pt.2),
                        spec_jac_vals_to_affine(pt.0, pt.1, pt.2),
                    )
        }),
{
    reveal(spec_jac_dbl_step);
    lemma_p256_constants64_facts();
    let (x, y, z) = pt;
    let p = spec_p256_p();
    let pi = p as int;
    let vm = (3 * x * x + ((p - 3) as nat) * z * z * z * z) % p;
    let vs = (4 * x * y * y) % p;
    let vx3 = ((vm * vm + 2 * p - 2 * vs) as nat) % p;
    let vey4 = (8 * y * y * y * y) % p;
    let vy3 = ((vm * ((vs + p - vx3) as nat) + p - vey4) as nat) % p;
    let vz3 = (2 * y * z) % p;

    lemma_mod_div_decomp_int((3 * x * x + ((p - 3) as nat) * z * z * z * z) as int, pi);
    lemma_mod_div_decomp_int((4 * x * y * y) as int, pi);
    lemma_mod_div_decomp_int(((vm * vm + 2 * p - 2 * vs) as nat) as int, pi);
    lemma_mod_div_decomp_int((8 * y * y * y * y) as int, pi);
    lemma_mod_div_decomp_int(((vm * ((vs + p - vx3) as nat) + p - vey4) as nat) as int, pi);
    lemma_mod_div_decomp_int((2 * y * z) as int, pi);

    lemma_mod_small_int(vm as int, pi);
    lemma_mod_small_int(vs as int, pi);
    lemma_mod_small_int(vx3 as int, pi);
    lemma_mod_small_int(vey4 as int, pi);
    lemma_mod_small_int(vy3 as int, pi);
    lemma_mod_small_int(vz3 as int, pi);

    let vmi = vm as int;
    let vsi = vs as int;
    let vx3i = vx3 as int;
    let vey4i = vey4 as int;

    assert(2 * vs < 2 * p);
    assert(((vm * vm + 2 * p - 2 * vs) as nat) as int == vmi * vmi + 2 * pi - 2 * vsi);
    lemma_mod_congruent_eq(vmi * vmi - 2 * vsi, vmi * vmi + 2 * pi - 2 * vsi, 2, pi);

    assert(((vs + p - vx3) as nat) as int == (vsi - vx3i) + pi);
    assert(
        ((vm * ((vs + p - vx3) as nat) + p - vey4) as nat) as int
            == vmi * ((vsi - vx3i) + pi) + pi - vey4i
    );
    lemma_dbl_vy3_diff(vmi, vsi - vx3i, vey4i, pi);
    lemma_mod_congruent_eq(
        vmi * (vsi - vx3i) - vey4i,
        vmi * ((vsi - vx3i) + pi) + pi - vey4i,
        vmi + 1,
        pi,
    );

    lemma_jacobian_double_generic(x, y, z, vm, vs, vx3, vey4, vy3, vz3);
}

proof fn lemma_spec_jac_add_g_step_sound(pt: (nat, nat, nat))
    requires
        spec_jac_vals_on_p256(pt.0, pt.1, pt.2),
        pt.2 != 0,
        spec_jac_add_g_step(pt).0,
    ensures
        ({
            let out = spec_jac_add_g_step(pt).1;
            spec_jac_vals_on_p256(out.0, out.1, out.2)
                && out.2 != 0
                && spec_jac_vals_to_affine(out.0, out.1, out.2)
                    == spec_p256_add_affine(
                        spec_jac_vals_to_affine(pt.0, pt.1, pt.2),
                        spec_p256_g(),
                    )
        }),
{
    reveal(spec_jac_add_g_step);
    lemma_p256_constants64_facts();
    assert(spec_p256_gx() == spec_gx_const() && spec_p256_gy() == spec_gy_const())
        by (compute_only);
    lemma_p256_g_wf();
    let (x1, y1, z1) = pt;
    let p = spec_p256_p();
    let pi = p as int;
    let gx = spec_gx_const();
    let gy = spec_gy_const();
    lemma_jac_vals_z1(gx, gy);

    let z1_sq = (z1 * z1) % p;
    let z1_cu = (z1 * z1_sq) % p;
    let vu1 = x1;
    let vu2 = (gx * z1_sq) % p;
    let vs1 = y1;
    let vs2 = (gy * z1_cu) % p;
    let vh = ((vu2 + p - vu1) as nat) % p;
    let vr = ((vs2 + p - vs1) as nat) % p;
    let vhh = (vh * vh) % p;
    let vhhh = (vh * vhh) % p;
    let vx3 = ((vr * vr + (1 + 2 * vu1) * p - vhhh - 2 * vu1 * vhh) as nat) % p;
    let vy3 = ((vr * ((vu1 * vhh + p - vx3) as nat) + ((vs1 * p - vs1 * vhhh) as nat)) as nat) % p;
    let vz3 = (z1 * vh) % p;

    lemma_mod_div_decomp_int((gx * z1_sq) as int, pi);
    lemma_mod_div_decomp_int((gy * z1_cu) as int, pi);
    lemma_mod_div_decomp_int(((vu2 + p - vu1) as nat) as int, pi);
    lemma_mod_div_decomp_int(((vs2 + p - vs1) as nat) as int, pi);
    lemma_mod_div_decomp_int((vh * vh) as int, pi);
    lemma_mod_div_decomp_int((vh * vhh) as int, pi);
    lemma_mod_div_decomp_int(
        ((vr * vr + (1 + 2 * vu1) * p - vhhh - 2 * vu1 * vhh) as nat) as int,
        pi,
    );
    lemma_mod_div_decomp_int(
        ((vr * ((vu1 * vhh + p - vx3) as nat) + ((vs1 * p - vs1 * vhhh) as nat)) as nat) as int,
        pi,
    );
    lemma_mod_div_decomp_int((z1 * vh) as int, pi);

    lemma_mod_small_int(1, pi);
    lemma_mod_small_int(x1 as int, pi);
    lemma_mod_small_int(y1 as int, pi);
    lemma_mod_small_int(z1 as int, pi);
    lemma_mod_small_int(vx3 as int, pi);
    lemma_mod_small_int(vy3 as int, pi);
    assert(1nat * 1nat == 1nat);
    assert(x1 * 1 == x1 && y1 * 1 == y1 && z1 * 1 == z1);

    let vu1i = vu1 as int;
    let vs1i = vs1 as int;
    let vri = vr as int;
    let vhhi = vhh as int;
    let vhhhi = vhhh as int;
    let vx3i = vx3 as int;

    lemma_add_vx3_nonneg(vu1, vhh, vhhh, p);
    assert(
        ((vr * vr + (1 + 2 * vu1) * p - vhhh - 2 * vu1 * vhh) as nat) as int
            == vri * vri + (1 + 2 * vu1i) * pi - vhhhi - 2 * vu1i * vhhi
    );
    lemma_mod_congruent_eq(
        vri * vri - vhhhi - 2 * vu1i * vhhi,
        vri * vri + (1 + 2 * vu1i) * pi - vhhhi - 2 * vu1i * vhhi,
        1 + 2 * vu1i,
        pi,
    );

    lemma_add_vy3_sub_nonneg(vs1, vhhh, p);
    assert(((vu1 * vhh + p - vx3) as nat) as int == (vu1i * vhhi - vx3i) + pi);
    assert(((vs1 * p - vs1 * vhhh) as nat) as int == vs1i * pi - vs1i * vhhhi);
    assert(
        ((vr * ((vu1 * vhh + p - vx3) as nat) + ((vs1 * p - vs1 * vhhh) as nat)) as nat) as int
            == (vri * ((vu1i * vhhi - vx3i) + pi) + vs1i * pi) - vs1i * vhhhi
    );
    lemma_add_vy3_diff(vri, vu1i * vhhi - vx3i, vs1i, pi);
    lemma_mod_congruent_eq(
        vri * (vu1i * vhhi - vx3i) - vs1i * vhhhi,
        (vri * ((vu1i * vhhi - vx3i) + pi) + vs1i * pi) - vs1i * vhhhi,
        vri + vs1i,
        pi,
    );

    lemma_jacobian_add_distinct(
        x1, y1, z1, gx, gy, 1, vu1, vu2, vs1, vs2, vh, vr, vhh, vhhh, vx3, vy3, vz3,
    );
}

proof fn lemma_spec_jac_bits_run_sound(pt: (nat, nat, nat), m: nat, bits: nat, nbits: nat)
    requires
        spec_jac_vals_on_p256(pt.0, pt.1, pt.2),
        pt.2 != 0,
        spec_jac_vals_to_affine(pt.0, pt.1, pt.2) == spec_p256_scalar_mul(m, spec_p256_g()),
        spec_jac_bits_run(pt, bits, nbits).0,
    ensures
        ({
            let out = spec_jac_bits_run(pt, bits, nbits).1;
            spec_jac_vals_on_p256(out.0, out.1, out.2)
                && out.2 != 0
                && spec_jac_vals_to_affine(out.0, out.1, out.2)
                    == spec_p256_scalar_mul(spec_scalar_bits_run(m, bits, nbits), spec_p256_g())
        }),
    decreases nbits,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    lemma_p256_g_wf();
    let g = spec_p256_g();
    if nbits > 0 {
        let nm1 = (nbits - 1) as nat;
        lemma_spec_jac_bits_run_sound(pt, m, bits / 2, nm1);
        let mid = spec_jac_bits_run(pt, bits / 2, nm1).1;
        let prev = spec_scalar_bits_run(m, bits / 2, nm1);
        lemma_spec_jac_dbl_step_sound(mid);
        lemma_p256_scalar_mul_double(prev, g);
        let dbl = spec_jac_dbl_step(mid).1;
        if bits % 2 == 1 {
            lemma_spec_jac_add_g_step_sound(dbl);
            lemma_p256_scalar_mul_succ_right(2 * prev, g);
        }
    }
}

spec fn spec_g_order_cp0() -> (nat, nat, nat) {
    (spec_gx_const(), spec_gy_const(), 1nat)
}

spec fn spec_g_order_cp1() -> (nat, nat, nat) {
    (
        0xba79977a82bd2b7ca116ad59a4640d6aba046b03ece53d92ae77378f4536b7acnat,
        0x968f1536dc24044b7de2bc00678d37a0de13ae9f5f5f5e238d011d322e8d1067nat,
        0x089a2c90a67818f2606f729ba23bb9d216eb7405f2777792095e0dce881a654fnat,
    )
}

spec fn spec_g_order_cp2() -> (nat, nat, nat) {
    (
        0xbeb7907f5a4469fe20af2dcd8ae6faf3dd81e7c2c0859b55f045352431f64606nat,
        0x8659b86291d273517f788beb97411434e80ab1ce9203ece271fb4934a3587b93nat,
        0x1554de595b05f7b60188fa90aee8f3d2475aef78d623b1c5641e8c2c82639915nat,
    )
}

spec fn spec_g_order_cp3() -> (nat, nat, nat) {
    (
        0xd5282804a454ba129b7ae7a87cc93a69edafe790997b223237be7823f14a30e0nat,
        0x2a28c09db82aadc15a00bf9fc3dba5a4f2670b773472ea05d8c75211b4168d70nat,
        0xd75e60764bf47ed7294aeeb8f535cc4cc1bbf36138546006112b17a7ef2e0decnat,
    )
}

spec fn spec_g_order_cp4() -> (nat, nat, nat) {
    (
        0xe478279d9e3a72d1dc79e1b1db2c2ce2ad18fea937d6eee6069785c8ed4b7b81nat,
        0x7ba6b6efe7dc6129112f87cd7e07805186a51297b4d51ca5343a3ff4f84685banat,
        0xb12186b79607b54b71d8ff619c99bca0ced706b1719c1336b069745633e1537dnat,
    )
}

spec fn spec_g_order_cp5() -> (nat, nat, nat) {
    (
        0xef695c1664d2937e5df97d60c5d483b2123ed81a80bccaa0f4210f9c53d889b5nat,
        0x2b6af73d38f2f4b19b104bb4564473c38d4b82a71bcac28c8f05fd1d0805e761nat,
        0xb51cef3661f3e0288e32eefb637c3110187fc6703e9bc290bb39a236ef6a1230nat,
    )
}

spec fn spec_g_order_cp6() -> (nat, nat, nat) {
    (
        0x9fa916eee0cd9b1ff494941fca59819323affbd8edfda7e0bfcf5eb8ad07ba7cnat,
        0x9b4744f3ff0897d76db1e55b878fe3615b2ff099fe57a8dc902c3656a08de4b7nat,
        0x1a5c473149e737fbd54d8c80cc0e9c0be236e8ae5f56b2b6d216bede465b3af3nat,
    )
}

spec fn spec_g_order_cp7() -> (nat, nat, nat) {
    (
        0xd7449d3717e21bded885f344b7b160342c3fb15535f5620e369f5c9ecb5eabe2nat,
        0xd444ca2c483d9f592d54694a5dcf7ad25848c6a51cd84ae9a6e3621059217b09nat,
        0xdcf4a0a912644853fc46e0aca51c9578e7f18ca474689ebc94391ea6f4a42e85nat,
    )
}

spec fn spec_g_order_cp8() -> (nat, nat, nat) {
    (
        0x45318b1a864a922062c539fa26eaaf4f4cfb387b5dcad47ecd4315b77ba92dffnat,
        0x2ffac199942c77c21d1ce70d9b770adad1aebc11c4495667eb7ff3b9295eee4cnat,
        0xba53691477f7ce7abcaea93b68b911436bfaecb1b29425ecbe031e316bf77d4anat,
    )
}

proof fn lemma_p256_g_order_chunk1()
    ensures
        spec_jac_bits_run(spec_g_order_cp0(), 0x7fff_ffffnat, 31) == (true, spec_g_order_cp1()),
        spec_scalar_bits_run(1nat, 0x7fff_ffffnat, 31) == 0xffff_ffffnat,
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp0(), 0x7fff_ffffnat, 31) == (true, spec_g_order_cp1())
            && spec_scalar_bits_run(1nat, 0x7fff_ffffnat, 31) == 0xffff_ffffnat
    ) by (compute_only);
}

proof fn lemma_p256_g_order_chunk2()
    ensures
        spec_jac_bits_run(spec_g_order_cp1(), 0x0000_0000nat, 32) == (true, spec_g_order_cp2()),
        spec_scalar_bits_run(0xffff_ffffnat, 0x0000_0000nat, 32) == 0xffff_ffff_0000_0000nat,
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp1(), 0x0000_0000nat, 32) == (true, spec_g_order_cp2())
            && spec_scalar_bits_run(0xffff_ffffnat, 0x0000_0000nat, 32)
                == 0xffff_ffff_0000_0000nat
    ) by (compute_only);
}

proof fn lemma_p256_g_order_chunk3()
    ensures
        spec_jac_bits_run(spec_g_order_cp2(), 0xffff_ffffnat, 32) == (true, spec_g_order_cp3()),
        spec_scalar_bits_run(0xffff_ffff_0000_0000nat, 0xffff_ffffnat, 32)
            == 0xffff_ffff_0000_0000_ffff_ffffnat,
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp2(), 0xffff_ffffnat, 32) == (true, spec_g_order_cp3())
            && spec_scalar_bits_run(0xffff_ffff_0000_0000nat, 0xffff_ffffnat, 32)
                == 0xffff_ffff_0000_0000_ffff_ffffnat
    ) by (compute_only);
}

proof fn lemma_p256_g_order_chunk4()
    ensures
        spec_jac_bits_run(spec_g_order_cp3(), 0xffff_ffffnat, 32) == (true, spec_g_order_cp4()),
        spec_scalar_bits_run(0xffff_ffff_0000_0000_ffff_ffffnat, 0xffff_ffffnat, 32)
            == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffffnat,
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp3(), 0xffff_ffffnat, 32) == (true, spec_g_order_cp4())
            && spec_scalar_bits_run(0xffff_ffff_0000_0000_ffff_ffffnat, 0xffff_ffffnat, 32)
                == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffffnat
    ) by (compute_only);
}

proof fn lemma_p256_g_order_chunk5()
    ensures
        spec_jac_bits_run(spec_g_order_cp4(), 0xbce6_faadnat, 32) == (true, spec_g_order_cp5()),
        spec_scalar_bits_run(
            0xffff_ffff_0000_0000_ffff_ffff_ffff_ffffnat,
            0xbce6_faadnat,
            32,
        ) == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faadnat,
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp4(), 0xbce6_faadnat, 32) == (true, spec_g_order_cp5())
            && spec_scalar_bits_run(
                0xffff_ffff_0000_0000_ffff_ffff_ffff_ffffnat,
                0xbce6_faadnat,
                32,
            ) == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faadnat
    ) by (compute_only);
}

proof fn lemma_p256_g_order_chunk6()
    ensures
        spec_jac_bits_run(spec_g_order_cp5(), 0xa717_9e84nat, 32) == (true, spec_g_order_cp6()),
        spec_scalar_bits_run(
            0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faadnat,
            0xa717_9e84nat,
            32,
        ) == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84nat,
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp5(), 0xa717_9e84nat, 32) == (true, spec_g_order_cp6())
            && spec_scalar_bits_run(
                0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faadnat,
                0xa717_9e84nat,
                32,
            ) == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84nat
    ) by (compute_only);
}

proof fn lemma_p256_g_order_chunk7()
    ensures
        spec_jac_bits_run(spec_g_order_cp6(), 0xf3b9_cac2nat, 32) == (true, spec_g_order_cp7()),
        spec_scalar_bits_run(
            0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84nat,
            0xf3b9_cac2nat,
            32,
        ) == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84_f3b9_cac2nat,
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp6(), 0xf3b9_cac2nat, 32) == (true, spec_g_order_cp7())
            && spec_scalar_bits_run(
                0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84nat,
                0xf3b9_cac2nat,
                32,
            ) == 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84_f3b9_cac2nat
    ) by (compute_only);
}

proof fn lemma_p256_g_order_chunk8()
    ensures
        spec_jac_bits_run(spec_g_order_cp7(), 0x7e31_92a8nat, 31).0,
        spec_jac_dbl_step(spec_jac_bits_run(spec_g_order_cp7(), 0x7e31_92a8nat, 31).1)
            == (true, spec_g_order_cp8()),
        2 * spec_scalar_bits_run(
            0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84_f3b9_cac2nat,
            0x7e31_92a8nat,
            31,
        ) + 1 == spec_p256_n(),
{
    reveal(spec_jac_dbl_step);
    reveal(spec_jac_add_g_step);
    reveal(spec_jac_bits_run);
    reveal(spec_scalar_bits_run);
    assert(
        spec_jac_bits_run(spec_g_order_cp7(), 0x7e31_92a8nat, 31).0
            && spec_jac_dbl_step(spec_jac_bits_run(spec_g_order_cp7(), 0x7e31_92a8nat, 31).1)
                == (true, spec_g_order_cp8())
            && 2 * spec_scalar_bits_run(
                0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84_f3b9_cac2nat,
                0x7e31_92a8nat,
                31,
            ) + 1 == spec_p256_n()
    ) by (compute_only);
}

proof fn lemma_p256_g_order_final_opposite()
    ensures
        ({
            let (x1, y1, z1) = spec_g_order_cp8();
            let x2 = spec_gx_const();
            let y2 = spec_gy_const();
            let p = spec_p256_p();
            let vu1 = (x1 * ((1nat * 1nat) % p)) % p;
            let vu2 = (x2 * ((z1 * z1) % p)) % p;
            let vs1 = (y1 * ((1nat * ((1nat * 1nat) % p)) % p)) % p;
            let vs2 = (y2 * ((z1 * ((z1 * z1) % p)) % p)) % p;
            vu1 < p && vu2 < p && vs1 < p && vs2 < p && vu1 == vu2 && vs1 != vs2
        }),
{
    assert({
        let (x1, y1, z1) = spec_g_order_cp8();
        let x2 = spec_gx_const();
        let y2 = spec_gy_const();
        let p = spec_p256_p();
        let vu1 = (x1 * ((1nat * 1nat) % p)) % p;
        let vu2 = (x2 * ((z1 * z1) % p)) % p;
        let vs1 = (y1 * ((1nat * ((1nat * 1nat) % p)) % p)) % p;
        let vs2 = (y2 * ((z1 * ((z1 * z1) % p)) % p)) % p;
        vu1 < p && vu2 < p && vs1 < p && vs2 < p && vu1 == vu2 && vs1 != vs2
    }) by (compute_only);
}

/// Exact generator prime order on NIST P-256: `[n]G == Infinity`.
pub proof fn lemma_p256_g_order_n()
    ensures
        spec_p256_scalar_mul(spec_p256_n(), spec_p256_g()) == P256Affine::Infinity,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    assert(spec_p256_gx() == spec_gx_const() && spec_p256_gy() == spec_gy_const())
        by (compute_only);
    lemma_p256_g_wf();
    let g = spec_p256_g();
    let gx = spec_gx_const();
    let gy = spec_gy_const();
    lemma_jac_vals_z1(gx, gy);
    lemma_p256_scalar_mul_one(g);

    let cp0 = spec_g_order_cp0();
    assert(spec_jac_vals_on_p256(cp0.0, cp0.1, cp0.2) && cp0.2 != 0);
    assert(spec_jac_vals_to_affine(cp0.0, cp0.1, cp0.2) == spec_p256_scalar_mul(1nat, g));

    let s1: nat = 0xffff_ffffnat;
    lemma_p256_g_order_chunk1();
    lemma_spec_jac_bits_run_sound(cp0, 1nat, 0x7fff_ffffnat, 31);

    let s2: nat = 0xffff_ffff_0000_0000nat;
    lemma_p256_g_order_chunk2();
    lemma_spec_jac_bits_run_sound(spec_g_order_cp1(), s1, 0x0000_0000nat, 32);

    let s3: nat = 0xffff_ffff_0000_0000_ffff_ffffnat;
    lemma_p256_g_order_chunk3();
    lemma_spec_jac_bits_run_sound(spec_g_order_cp2(), s2, 0xffff_ffffnat, 32);

    let s4: nat = 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffffnat;
    lemma_p256_g_order_chunk4();
    lemma_spec_jac_bits_run_sound(spec_g_order_cp3(), s3, 0xffff_ffffnat, 32);

    let s5: nat = 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faadnat;
    lemma_p256_g_order_chunk5();
    lemma_spec_jac_bits_run_sound(spec_g_order_cp4(), s4, 0xbce6_faadnat, 32);

    let s6: nat = 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84nat;
    lemma_p256_g_order_chunk6();
    lemma_spec_jac_bits_run_sound(spec_g_order_cp5(), s5, 0xa717_9e84nat, 32);

    let s7: nat = 0xffff_ffff_0000_0000_ffff_ffff_ffff_ffff_bce6_faad_a717_9e84_f3b9_cac2nat;
    lemma_p256_g_order_chunk7();
    lemma_spec_jac_bits_run_sound(spec_g_order_cp6(), s6, 0xf3b9_cac2nat, 32);

    lemma_p256_g_order_chunk8();
    lemma_spec_jac_bits_run_sound(spec_g_order_cp7(), s7, 0x7e31_92a8nat, 31);
    let h8 = spec_jac_bits_run(spec_g_order_cp7(), 0x7e31_92a8nat, 31).1;
    let s8_pre = spec_scalar_bits_run(s7, 0x7e31_92a8nat, 31);
    lemma_spec_jac_dbl_step_sound(h8);
    lemma_p256_scalar_mul_double(s8_pre, g);

    let cp8 = spec_g_order_cp8();
    assert(spec_jac_vals_on_p256(cp8.0, cp8.1, cp8.2) && cp8.2 != 0);
    assert(spec_jac_vals_to_affine(cp8.0, cp8.1, cp8.2) == spec_p256_scalar_mul(2 * s8_pre, g));

    lemma_p256_g_order_final_opposite();
    let p = spec_p256_p();
    let vu1 = (cp8.0 * ((1nat * 1nat) % p)) % p;
    let vu2 = (gx * ((cp8.2 * cp8.2) % p)) % p;
    let vs1 = (cp8.1 * ((1nat * ((1nat * 1nat) % p)) % p)) % p;
    let vs2 = (gy * ((cp8.2 * ((cp8.2 * cp8.2) % p)) % p)) % p;
    lemma_jacobian_add_u_s_iff(cp8.0, cp8.1, cp8.2, gx, gy, 1nat, vu1, vu2, vs1, vs2);
    assert(spec_p256_add_affine(spec_p256_scalar_mul(2 * s8_pre, g), g) == P256Affine::Infinity);
    lemma_p256_scalar_mul_succ_right(2 * s8_pre, g);
    assert(2 * s8_pre + 1 == spec_p256_n());
}

/// Scalar multiplication of `G` depends only on the scalar modulo prime order `n`: `[m]G == [m % n]G`.
pub proof fn lemma_p256_g_mul_mod_n(m: nat)
    ensures
        spec_p256_scalar_mul(m, spec_p256_g())
            == spec_p256_scalar_mul(m % spec_p256_n(), spec_p256_g()),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_constants_facts();
    lemma_p256_g_wf();
    let n = spec_p256_n();
    let g = spec_p256_g();
    lemma_div_mod_eq_nat(m, n);
    let q = m / n;
    let r = m % n;
    lemma_p256_scalar_mul_add(q * n, r, g);
    lemma_p256_scalar_mul_mul(q, n, g);
    lemma_p256_g_order_n();
    lemma_p256_scalar_mul_infinity(q);
    lemma_p256_add_identity(spec_p256_scalar_mul(r, g));
}

/// Any non-zero scalar `1 <= k < n` maps `G` to a finite curve point (`[k]G != Infinity`).
pub proof fn lemma_p256_g_scalar_nonzero_not_inf(k: nat)
    requires
        1 <= k < spec_p256_n(),
    ensures
        spec_p256_scalar_mul(k, spec_p256_g()) != P256Affine::Infinity,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_constants_facts();
    lemma_p256_g_wf();
    let n = spec_p256_n();
    let g = spec_p256_g();
    if spec_p256_scalar_mul(k, g) == P256Affine::Infinity {
        let w = spec_fn_inv(k);
        lemma_mod_small_int(k as int, n as int);
        lemma_fn_inv_props(k);
        lemma_nat_mul_comm(w, k);
        assert((w * k) % n == 1);
        lemma_p256_scalar_mul_mul(w, k, g);
        lemma_p256_scalar_mul_infinity(w);
        lemma_p256_g_mul_mod_n(w * k);
        lemma_p256_scalar_mul_one(g);
        assert(g == P256Affine::Infinity);
        assert(false);
    }
}

proof fn lemma_p256_n_bounds()
    ensures
        pow_256() < 2 * spec_p256_n(),
        spec_p256_p() < 2 * spec_p256_n(),
{
    assert(pow_256() < 2 * spec_p256_n() && spec_p256_p() < 2 * spec_p256_n()) by (compute_only);
}

proof fn lemma_mod_add_nat(a1: nat, a2: nat, b1: nat, b2: nat, m: nat)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 + b1) % m == (a2 + b2) % m,
{
    lemma_mod_add_int(a1 as int, a2 as int, b1 as int, b2 as int, m as int);
}

proof fn lemma_ecdsa_sign_congruence(
    m: nat,
    k_val: nat,
    k_inv_val: nat,
    z_val: nat,
    r_val: nat,
    d_val: nat,
    rd_val: nat,
    z_plus_rd_val: nat,
    s_val: nat,
)
    requires
        m > 1,
        (k_val * k_inv_val) % m == 1,
        rd_val == (r_val * d_val) % m,
        z_plus_rd_val == (z_val + rd_val) % m,
        s_val == (k_inv_val * z_plus_rd_val) % m,
    ensures
        z_plus_rd_val == (z_val + r_val * d_val) % m,
        (k_val * s_val) % m == (z_val + r_val * d_val) % m,
{
    lemma_mod_idem_nat(r_val * d_val, m);
    lemma_mod_add_nat(z_val, z_val, rd_val, r_val * d_val, m);
    lemma_mod_idem_nat(z_val + r_val * d_val, m);
    lemma_mod_idem_nat(k_inv_val * z_plus_rd_val, m);
    lemma_mod_mul_nat(k_val, k_val, s_val, k_inv_val * z_plus_rd_val, m);
    assert(k_val * (k_inv_val * z_plus_rd_val) == (k_val * k_inv_val) * z_plus_rd_val)
        by (nonlinear_arith);
    lemma_mod_small_int(1, m as int);
    lemma_mod_mul_nat(k_val * k_inv_val, 1, z_plus_rd_val, z_plus_rd_val, m);
    assert(1nat * z_plus_rd_val == z_plus_rd_val);
}

proof fn lemma_u256_point_z1_on_curve(pt: &P256Point)
    requires
        spec_u256_val(&pt.z) == 1,
        spec_on_p256_affine(spec_u256_val(&pt.x), spec_u256_val(&pt.y)),
    ensures
        spec_jacobian_wf(pt),
        spec_on_p256_jacobian(pt),
        spec_jac_to_affine(pt)
            == (P256Affine::Finite {
                x: spec_u256_val(&pt.x),
                y: spec_u256_val(&pt.y),
            }),
{
    lemma_p256_constants_facts();
    let p = spec_p256_p();
    let x = spec_u256_val(&pt.x);
    let y = spec_u256_val(&pt.y);
    lemma_mod_small_int(x as int, p as int);
    lemma_mod_small_int(y as int, p as int);
    lemma_mod_small_int(1, p as int);
    lemma_jac_vals_z1(x, y);
}

/// Verify a raw ECDSA P-256 signature `(r_bytes, s_bytes)` over `msg_hash` (`SHA-256` digest)
/// against an uncompressed 65-byte SEC1 public key `0x04 || Q_x || Q_y`, including
/// FIPS 186-5 / SEC1 §4.1.4 on-curve validation of `Q`.
#[inline(never)]
fn p256_point_from_affine_or_inf(is_inf: bool, x: &U256, y: &U256) -> (pt: P256Point)
    requires
        !is_inf ==> (
            spec_u256_val(x) < spec_p256_p()
            && spec_u256_val(y) < spec_p256_p()
            && spec_on_p256_affine(spec_u256_val(x), spec_u256_val(y))
        ),
    ensures
        spec_on_p256_jacobian(&pt),
        is_inf ==> spec_jac_to_affine(&pt) == P256Affine::Infinity,
        !is_inf ==> spec_jac_to_affine(&pt) == (P256Affine::Finite {
            x: spec_u256_val(x),
            y: spec_u256_val(y),
        }),
{
    if is_inf {
        point_infinity()
    } else {
        let pt = P256Point {
            x: *x,
            y: *y,
            z: u256_one(),
        };
        proof {
            lemma_u256_point_z1_on_curve(&pt);
        }
        pt
    }
}

#[verifier::rlimit(25)]
/// Canonical FIPS 186-5 / SEC1 §4.1.4 ECDSA P-256 signature verification predicate.
pub open spec fn spec_ecdsa_p256_verify(
    pub_key: Seq<u8>,
    msg_hash_val: nat,
    r: nat,
    s: nat,
) -> bool {
    if pub_key.len() != 65 || pub_key[0] != 0x04 {
        false
    } else {
        let qx = spec_be_bytes_prefix(pub_key.subrange(1, 33), 32);
        let qy = spec_be_bytes_prefix(pub_key.subrange(33, 65), 32);
        let n = spec_p256_n();
        if !spec_on_p256_affine(qx, qy) || r == 0 || r >= n || s == 0 || s >= n {
            false
        } else {
            let z = msg_hash_val % n;
            let w = spec_fn_inv(s);
            let u1 = (z * w) % n;
            let u2 = (r * w) % n;
            let p1 = spec_p256_scalar_mul(u1, spec_p256_g());
            let p2 = spec_p256_scalar_mul(u2, P256Affine::Finite { x: qx, y: qy });
            let c = spec_p256_add_affine(p1, p2);
            match c {
                P256Affine::Infinity => false,
                P256Affine::Finite { x, .. } => (x % n) == r,
            }
        }
    }
}

#[verifier::rlimit(25)]
/// @ct_contract(id = P256EcdsaVerifyRaw, ret = bool)
pub fn p256_ecdsa_verify_raw(
    pub_uncompressed: &[u8; 65],
    msg_hash: &[u8; 32],
    r_bytes: &[u8; 32],
    s_bytes: &[u8; 32],
) -> (ok: bool)
    ensures
        ok <==> spec_ecdsa_p256_verify(
            pub_uncompressed@,
            spec_be32_val(msg_hash),
            spec_be32_val(r_bytes),
            spec_be32_val(s_bytes),
        ),
        ok ==> (
            pub_uncompressed@[0] == 0x04
            && 1 <= spec_be32_val(r_bytes) < spec_p256_n()
            && 1 <= spec_be32_val(s_bytes) < spec_p256_n()
            && spec_on_p256_affine(
                spec_be_bytes_prefix(pub_uncompressed@.subrange(1, 33), 32),
                spec_be_bytes_prefix(pub_uncompressed@.subrange(33, 65), 32),
            )
        ),
{
    if pub_uncompressed[0] != 0x04 {
        return false;
    }
    let mut qx_bytes = [0u8; 32];
    let mut qy_bytes = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i ==> #[trigger] qx_bytes@[k] == pub_uncompressed@[1 + k],
            forall|k: int| 0 <= k < i ==> #[trigger] qy_bytes@[k] == pub_uncompressed@[33 + k],
        decreases 32 - i,
    {
        qx_bytes[i] = pub_uncompressed[1 + i];
        qy_bytes[i] = pub_uncompressed[33 + i];
        i += 1;
    }

    let n = p256_n();
    let nm2 = p256_n_minus_2();
    proof {
        lemma_p256_constants_facts();
        lemma_p256_n_bounds();
    }
    let r = u256_from_be_bytes(r_bytes);
    let s = u256_from_be_bytes(s_bytes);
    if u256_is_zero(&r) || u256_is_zero(&s) {
        return false;
    }
    let (_, r_borrow) = u256_sub_raw(&r, &n);
    let (_, s_borrow) = u256_sub_raw(&s, &n);
    if r_borrow == 0 || s_borrow == 0 {
        return false;
    }
    proof {
        lemma_u256_val_bound(&r);
        lemma_u256_val_bound(&s);
        assert(1 <= spec_u256_val(&r) < spec_p256_n());
        assert(1 <= spec_u256_val(&s) < spec_p256_n());
    }

    let qx = u256_from_be_bytes(&qx_bytes);
    let qy = u256_from_be_bytes(&qy_bytes);
    proof {
        lemma_be_bytes_frame(qx_bytes@, pub_uncompressed@.subrange(1, 33), 32);
        lemma_be_bytes_frame(qy_bytes@, pub_uncompressed@.subrange(33, 65), 32);
    }
    if !p256_is_on_curve_affine(&qx, &qy) {
        return false;
    }

    let z_be = u256_from_be_bytes(msg_hash);
    proof {
        lemma_u256_val_bound(&z_be);
    }
    let z = u256_reduce_once(&z_be, &n);
    let w = p256_fn_pow_mod(&s, &nm2);
    let u1 = p256_fn_mul_mod(&z, &w);
    let u2 = p256_fn_mul_mod(&r, &w);
    proof {
        lemma_mod_small_int(spec_u256_val(&s) as int, spec_p256_n() as int);
        assert(spec_u256_val(&w) == spec_fn_inv(spec_u256_val(&s)));
    }

    let q = P256Point {
        x: qx,
        y: qy,
        z: u256_one(),
    };
    proof {
        lemma_u256_point_z1_on_curve(&q);
    }
    let p1 = if u256_is_zero(&u1) {
        proof {
            assert(spec_p256_scalar_mul(0, spec_p256_g()) == P256Affine::Infinity);
        }
        p256_point_from_affine_or_inf(true, &u1, &u1)
    } else {
        let (p1x, p1y) = point_base_scalar_mul_affine(&u1);
        let p1_inf = u256_is_zero(&p1x) && u256_is_zero(&p1y);
        p256_point_from_affine_or_inf(p1_inf, &p1x, &p1y)
    };
    let p2 = if u256_is_zero(&u2) {
        proof {
            assert(spec_p256_scalar_mul(0, spec_jac_to_affine(&q)) == P256Affine::Infinity);
        }
        p256_point_from_affine_or_inf(true, &u2, &u2)
    } else {
        let (p2x, p2y) = point_scalar_mul_affine(&q, &u2);
        let p2_inf = u256_is_zero(&p2x) && u256_is_zero(&p2y);
        p256_point_from_affine_or_inf(p2_inf, &p2x, &p2y)
    };
    let sum_pt = point_add(&p1, &p2);
    if u256_is_zero(&sum_pt.z) {
        proof {
            lemma_mod_small_int(0, spec_p256_p() as int);
            assert(spec_jac_to_affine(&sum_pt) == P256Affine::Infinity);
        }
        return false;
    }
    proof {
        lemma_mod_small_int(spec_u256_val(&sum_pt.z) as int, spec_p256_p() as int);
        assert(spec_jac_to_affine(&sum_pt) != P256Affine::Infinity);
    }
    let (vx, _vy) = point_to_affine(&sum_pt);
    let v = u256_reduce_once(&vx, &n);
    u256_eq(&v, &r)
}

/// Decode a strict minimal DER ASN.1 `INTEGER` (up to 32 magnitude bytes) at `buf[pos..]`
/// into a 32-byte big-endian sequence and the position immediately following it.
pub open spec fn spec_decode_der_int32(buf: Seq<u8>, pos: nat) -> Option<(Seq<u8>, nat)> {
    if pos + 3 > buf.len() || buf[pos as int] != 0x02u8 {
        None
    } else {
        let ilen = buf[(pos + 1) as int] as nat;
        let body_start = pos + 2;
        if ilen == 0 || ilen > 33 || body_start + ilen > buf.len() {
            None
        } else if (buf[body_start as int] & 0x80u8) != 0u8 {
            None
        } else if buf[body_start as int] == 0x00u8 {
            if ilen < 2 || (buf[(body_start + 1) as int] & 0x80u8) == 0u8 {
                None
            } else {
                let val_len = (ilen - 1) as nat;
                let pad = (32 - val_len) as nat;
                let out_seq = Seq::new(pad, |_j: int| 0u8)
                    + buf.subrange((body_start + 1) as int, (body_start + ilen) as int);
                Some((out_seq, body_start + ilen))
            }
        } else if ilen > 32 {
            None
        } else {
            let val_len = ilen;
            let pad = (32 - val_len) as nat;
            let out_seq = Seq::new(pad, |_j: int| 0u8)
                + buf.subrange(body_start as int, (body_start + ilen) as int);
            Some((out_seq, body_start + ilen))
        }
    }
}

/// Decode an ASN.1 DER positive `INTEGER` at `buf[pos..]` into a 32-byte big-endian scalar.
/// Returns `Some((scalar_32, next_pos))`.
pub fn decode_der_integer_32(buf: &[u8], pos: usize) -> (res: Option<([u8; 32], usize)>)
    requires
        pos <= buf@.len(),
    ensures
        res matches Some((_, next)) ==> pos < next && next <= buf@.len(),
        res.is_some() <==> spec_decode_der_int32(buf@, pos as nat).is_some(),
        res matches Some((arr, next)) ==>
            spec_decode_der_int32(buf@, pos as nat) == Some((arr@, next as nat)),
{
    let total = buf.len();
    if pos > total || total - pos < 3 {
        return None;
    }
    if buf[pos] != 0x02 {
        return None;
    }
    let ilen = buf[pos + 1] as usize;
    let body_start = pos + 2;
    if ilen == 0 || ilen > total - body_start {
        return None;
    }
    let next_pos = body_start + ilen;
    // ITU-T X.690 §8.3.2 / §8.3.3 canonical positive DER INTEGER:
    // reject negative integers (`MSB == 1`) and non-minimal leading `0x00` bytes.
    if (buf[body_start] & 0x80) != 0 {
        return None;
    }
    let (val_start, val_len) = if buf[body_start] == 0x00 {
        if ilen < 2 || (buf[body_start + 1] & 0x80) == 0 {
            return None;
        }
        if ilen > 33 {
            return None;
        }
        (body_start + 1, ilen - 1)
    } else {
        if ilen > 32 {
            return None;
        }
        (body_start, ilen)
    };
    let mut out = [0u8; 32];
    let pad = 32 - val_len;
    // Iterate downward (`rem` -> `0`) so LLVM emits a `dec`/`cmp` loop instead of
    // strength-reducing `pad + i` into `neg(val_len)` + `inc; jne`.
    let mut rem: usize = val_len;
    while rem > 0
        invariant
            0 <= rem <= val_len,
            val_len <= 32,
            pad == 32 - val_len,
            val_start + val_len <= total,
            total == buf@.len(),
            forall|j: int| 0 <= j < pad ==> #[trigger] out@[j] == 0u8,
            forall|idx: int|
                pad + rem <= idx < 32
                    ==> #[trigger] out@[idx] == buf@[(val_start as int) + (idx - (pad as int))],
        decreases rem,
    {
        rem -= 1;
        out[pad + rem] = buf[val_start + rem];
    }
    proof {
        let expected = Seq::new(pad as nat, |_j: int| 0u8)
            + buf@.subrange(val_start as int, (val_start + val_len) as int);
        assert(out@ =~= expected);
    }
    Some((out, next_pos))
}

pub open spec fn spec_ecdsa_p256_verify_der(
    pub_key: Seq<u8>,
    msg_hash: Seq<u8>,
    sig_der: Seq<u8>,
) -> bool {
    if sig_der.len() < 8 || sig_der.len() > 72 || sig_der[0] != 0x30u8 {
        false
    } else if 2 + (sig_der[1] as nat) != sig_der.len() {
        false
    } else {
        match spec_decode_der_int32(sig_der, 2) {
            None => false,
            Some((r_seq, pos1)) => match spec_decode_der_int32(sig_der, pos1) {
                None => false,
                Some((s_seq, pos2)) =>
                    pos2 == sig_der.len()
                    && spec_ecdsa_p256_verify(
                        pub_key,
                        spec_be_bytes_prefix(msg_hash, 32),
                        spec_be_bytes_prefix(r_seq, 32),
                        spec_be_bytes_prefix(s_seq, 32),
                    ),
            },
        }
    }
}

/// Verify an ASN.1 DER-encoded ECDSA P-256 signature `sig_der` over `msg_hash` (`SHA-256` digest)
/// against an uncompressed 65-byte SEC1 public key `0x04 || Q_x || Q_y`.
#[inline(never)]
pub fn p256_ecdsa_verify_der(
    pub_uncompressed: &[u8; 65],
    msg_hash: &[u8; 32],
    sig_der: &[u8],
) -> (ok: bool)
    ensures
        ok <==> spec_ecdsa_p256_verify_der(pub_uncompressed@, msg_hash@, sig_der@),
        ok ==> exists|r_val: nat, s_val: nat|
            #[trigger] spec_ecdsa_p256_verify(
                pub_uncompressed@,
                spec_be32_val(msg_hash),
                r_val,
                s_val,
            ),
{
    if sig_der.len() < 8 || sig_der.len() > 72 {
        return false;
    }
    if sig_der[0] != 0x30 {
        return false;
    }
    let seq_len = sig_der[1] as usize;
    if 2 + seq_len != sig_der.len() {
        return false;
    }
    let (r_bytes, pos1) = match decode_der_integer_32(sig_der, 2) {
        Some(p) => p,
        None => return false,
    };
    let (s_bytes, pos2) = match decode_der_integer_32(sig_der, pos1) {
        Some(p) => p,
        None => return false,
    };
    if pos2 != sig_der.len() {
        return false;
    }
    p256_ecdsa_verify_raw(pub_uncompressed, msg_hash, &r_bytes, &s_bytes)
}


} // verus!
