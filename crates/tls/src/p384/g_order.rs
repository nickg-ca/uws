//! Prime order of the P-384 generator (`[n]G = infinity`) and ECDSA scalar-recovery algebra.
//!
//! `[n]G` is computed by a checkpointed MSB-first double-and-add of `n - 1` over the existing
//! `x509` Jacobian specs; each 32-bit chunk is checked by `compute_only`, and each step is
//! proved sound against affine addition by the existing `x509` lemmas.
use vstd::prelude::*;

verus! {

#[cfg(verus_only)]
use crate::p384::{
    lemma_p384_add_comm, lemma_p384_add_identity, lemma_p384_basepoint_on_curve,
    lemma_p384_fn_inv_mul, lemma_p384_jac_add_affine, lemma_p384_jac_add_on_curve,
    lemma_p384_jac_double_affine, lemma_p384_jac_double_on_curve, lemma_p384_scalar_mul_add,
    spec_on_p384_affine, spec_on_p384_jacobian_vals, spec_p384_add_affine, spec_p384_affine_wf,
    spec_p384_fn_inv, spec_p384_g, spec_p384_gx, spec_p384_gy, spec_p384_jac_add,
    spec_p384_jac_double, spec_p384_jac_to_affine, spec_p384_n, spec_p384_scalar_mul,
    P384Affine, P384JacSpec,
};
#[cfg(verus_only)]
use crate::p384::curve::lemma_jac_z1_to_affine_local;

spec fn spec_gx_c() -> nat {
    0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7nat
}

spec fn spec_gy_c() -> nat {
    0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5fnat
}

spec fn spec_gj() -> P384JacSpec {
    P384JacSpec { x: spec_gx_c(), y: spec_gy_c(), z: 1 }
}

/// MSB-to-LSB `nbits`-step binary double-and-add on Jacobian specs (`+ G` on set bits).
#[verifier::opaque]
spec fn spec_bits_run(pt: P384JacSpec, bits: nat, nbits: nat) -> P384JacSpec
    decreases nbits,
{
    if nbits == 0 {
        pt
    } else {
        let mid = spec_bits_run(pt, bits / 2, (nbits - 1) as nat);
        let dbl = spec_p384_jac_double(mid);
        if bits % 2 == 1 {
            spec_p384_jac_add(dbl, spec_gj())
        } else {
            dbl
        }
    }
}

/// Matching scalar accumulator `m * 2^nbits + (bits mod 2^nbits)`.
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

proof fn lemma_g_consts()
    ensures
        spec_p384_gx() == spec_gx_c(),
        spec_p384_gy() == spec_gy_c(),
{
    assert(spec_p384_gx() == spec_gx_c() && spec_p384_gy() == spec_gy_c()) by (compute_only);
}

proof fn lemma_gj_facts()
    ensures
        spec_on_p384_jacobian_vals(spec_gj().x, spec_gj().y, spec_gj().z),
        spec_p384_jac_to_affine(spec_gj()) == spec_p384_g(),
        spec_p384_affine_wf(spec_p384_g()),
{
    lemma_g_consts();
    lemma_p384_basepoint_on_curve();
    assert(spec_on_p384_affine(spec_gx_c(), spec_gy_c()));
    lemma_jac_z1_to_affine_local(spec_gx_c(), spec_gy_c());
    assert(spec_p384_g() == (P384Affine::Finite { x: spec_gx_c(), y: spec_gy_c() }));
}

proof fn lemma_scalar_mul_one(pt: P384Affine)
    ensures
        spec_p384_scalar_mul(1, pt) == pt,
{
    assert(spec_p384_scalar_mul(0, pt) == P384Affine::Infinity);
    lemma_p384_add_identity(P384Affine::Infinity);
    lemma_p384_add_identity(pt);
    assert(spec_p384_scalar_mul(1, pt) == spec_p384_add_affine(pt, spec_p384_scalar_mul(0, pt)));
}

proof fn lemma_bits_run_sound(pt: P384JacSpec, m: nat, bits: nat, nbits: nat)
    requires
        spec_on_p384_jacobian_vals(pt.x, pt.y, pt.z),
        spec_p384_jac_to_affine(pt) == spec_p384_scalar_mul(m, spec_p384_g()),
    ensures
        ({
            let out = spec_bits_run(pt, bits, nbits);
            spec_on_p384_jacobian_vals(out.x, out.y, out.z)
                && spec_p384_jac_to_affine(out)
                    == spec_p384_scalar_mul(spec_scalar_bits_run(m, bits, nbits), spec_p384_g())
        }),
    decreases nbits,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    lemma_gj_facts();
    let g = spec_p384_g();
    if nbits > 0 {
        let nm1 = (nbits - 1) as nat;
        lemma_bits_run_sound(pt, m, bits / 2, nm1);
        let mid = spec_bits_run(pt, bits / 2, nm1);
        let prev = spec_scalar_bits_run(m, bits / 2, nm1);
        lemma_p384_jac_double_on_curve(mid);
        lemma_p384_jac_double_affine(mid);
        lemma_p384_scalar_mul_add(prev, prev, g);
        assert(prev + prev == 2 * prev);
        let dbl = spec_p384_jac_double(mid);
        if bits % 2 == 1 {
            lemma_p384_jac_add_on_curve(dbl, spec_gj());
            lemma_p384_jac_add_affine(dbl, spec_gj());
            lemma_p384_scalar_mul_add(2 * prev, 1, g);
            lemma_scalar_mul_one(g);
        }
    }
}

spec fn spec_cp1() -> P384JacSpec {
    P384JacSpec { x: 0xa774959f714873eec41c4863f2781daf2ed5ddca88932be68765357506bc3bda01fd16b8dbfc85b27e8bf2622091d15dnat, y: 0x3bff85097e4f62c093529a9e20d717629895538c5f7c330852657e5852da4e314fae0ee4257aa0297b9190161802aca2nat, z: 0xe0069e885ab3cc7ad3fa0e5fe5c7b9b96357ed93dd4c111ad9cc798c6127a4bb35a5c0d0ed2806d8dd9dd5f4175aa7fenat }
}

spec fn spec_cp2() -> P384JacSpec {
    P384JacSpec { x: 0xd4a0c64db31da3fca2a56b51f745710982a156d74f2735f51f679d7302be9b07c5d8ddb2eb20e90984644c2d3f4f528anat, y: 0x0978c411a671f0512f1cbb2a203236b9fa895e508aafdb90300251d2ddedba0979f3db0076664928b55bcd1cf673b6cbnat, z: 0xbd70d5a6444a38fcf372d2752798d5ffe43106776a4f76854e7a63554c16cb02a7afe633a864420bb7362097032d4ca2nat }
}

spec fn spec_cp3() -> P384JacSpec {
    P384JacSpec { x: 0xda9639c101929924dffcbde187222b55357b39890be0d4a380bd613484c51fd1d535e42ce8c7275f1db9f5f3b2bd36a9nat, y: 0x167e4967185c6e008f68aa1f4ca4a93b11a01c6e01e060a09b446401b962d178e12b9904fbe34f86a93e46d4aff3128cnat, z: 0x7d0844c505b6ad7d805c6d41894874cce815601a9dfcefecf378c1c8bd88d9372130e8d6555b17727206ce6a08ae56c5nat }
}

spec fn spec_cp4() -> P384JacSpec {
    P384JacSpec { x: 0xb42e49bb1b16f3ca69f1366506d617ca00161c3edc75988267fca6a3af76b3623dab487585140b6ceaae4fe13471c89fnat, y: 0x9ac3748b58d6316121e5c5a399d754b5c04ea702bab06c95ac5d0f0bd41277a4f182d18a0eead3647d34ae4477b0d643nat, z: 0x2cbe972e7ce17271f7cdf2a85591fe8b42e3e8576fcbefedbf1408f8f7f1ae2186c306490fd1ae9326b90eacdbcd4331nat }
}

spec fn spec_cp5() -> P384JacSpec {
    P384JacSpec { x: 0x75eee81115bc400d6c341f6d06301742ba6e378921a234ffd9678b6f2d8b165a39488ae6735a448b5f5040b4c3900025nat, y: 0x2d4c9b82312bdf3750fffa05352470791a33f34e6e79135430b0c345bf7840c78b27d5492e94203b34c0b87316411511nat, z: 0xd69cdf8c2260e6f34cf92801fee0f1e4bc4587244d1401205b37e48fc2e6602cf8f7f58d21b1198c9515ac78e273c97cnat }
}

spec fn spec_cp6() -> P384JacSpec {
    P384JacSpec { x: 0x8a6d6b06034420f6b291ebfaf5a269a3fe705e32091774f8a1bb21f56135534eb6db2823114272749d203684a149dd1bnat, y: 0xf5412a1b405b8aa274a13073d649426f3266e1b61c058af8d978ef6cd992f05259f037e2edb739b34cf818d756efe39bnat, z: 0xa43185b12dbd93d1fa0f28b3325eccc28bdc38cc052d60a14afcdb9262e6177ec4eb19fa2fb20b3152072edf40ffccdbnat }
}

spec fn spec_cp7() -> P384JacSpec {
    P384JacSpec { x: 0xaf5695d664410850aef0f52f5f6ecb11324e841576192a91e0e2b4ad2f6a3a68c71168b0dd70d0a17b5fb1e631f1361fnat, y: 0xbeacbdfce5c41cef09467353e7e7672e2df8fe0b4cd7b6de09e2b608d0afb55a1d75596f76c847124400f80c3c268014nat, z: 0xa332c62f26d042d5ae7023b74cb244e679671ce612a396ae978b0c677779ae758f4eae71e5b739f628ec2d78bc9c31c6nat }
}

spec fn spec_cp8() -> P384JacSpec {
    P384JacSpec { x: 0x2ee06b64aa975a8c92cb4778daef99c8cfaa3f929e4d485bd520db8d0c53d535de3d59d74b9a03de55a3cf19f3d882c2nat, y: 0x271bc99a7a1820b1a74e2aa7f45fe74f212fb35518a86df1f52616b3d481514eec39e0357eed44187b5bc019e009634cnat, z: 0x374787bf52fce988780b196a786cf4f68ed1399dd90fefe78a4d6718eaca6c7c6ea5661b18fe5700be8592540a2c59dfnat }
}

spec fn spec_cp9() -> P384JacSpec {
    P384JacSpec { x: 0x53cc32226d1207a9bde74ab393e6698040b5ec96fbcd2e5aeb66e7af1e11f5e6c3f09e9aa99bbb9032ec82bca261914anat, y: 0xa6af14f42ce93ad928e167189922e4144316a911a694154c334b9d20d62013d0a92b162f3d1a885af5d5c7ef6a1fa7e2nat, z: 0xdddaa1242afcd7304b0a302ad0243e3978550e4bf46042f8f78a574557bd37b8885958d05c8a17f67ac9ea90ec8bebadnat }
}

spec fn spec_cp10() -> P384JacSpec {
    P384JacSpec { x: 0xe26b2495fa93206680cb847024fee956101b7ce89ce2c35cca323340ce5d34e6bf477296c5278aeaab235225c45b8dc8nat, y: 0x29c34b1bd5e78caae3f24145b6f64c116e8c5a26bb8090d385d2925aa81da6fe247ad73c203b41ae811cd72ad6a3ab8anat, z: 0x118cef26a7778213c47ba8c10296761152f46167e1ef2df202274ddaaecb697da4618f7a85837631ec04d47543c4aaf2nat }
}

spec fn spec_cp11() -> P384JacSpec {
    P384JacSpec { x: 0x451353996a80ca5480f65637e7233793e525fabe95497ab96f78d04e35468250344f3ea7e86b86425e74981384786803nat, y: 0x2593e806e7359d1d61992c48aa95b047b0bd6840adf61d19cc87c6e14cc5c6248bf0c12cbabf4ac7a671a105190e151bnat, z: 0xca4d6c29ea6360ac604924a19cefdda021939504ff94d7deea6aa266bf4d9c52e361e347790ea220110b9eb54f80e3efnat }
}

spec fn spec_cp12() -> P384JacSpec {
    P384JacSpec { x: 0xa6b01361909b56eb8f0fb8d44ad3a042af90f5b8727f2c64e691b66e422db42d4275c6e05ae93a8b19ac5457295859eenat, y: 0x119088c4598d2c8194b144a44be5c45c8bb6aa717aa82bdf3fd87d679afa206dcbf9bd9d44511f463150fd1214918c04nat, z: 0xc4ed670a6fdb0fcf861ead39d9afae7a517159ede039cde82938e800711e6e822515bb8fa20d3798ca9aeb6f60f9dfaenat }
}

spec fn spec_cp0() -> P384JacSpec {
    spec_gj()
}

proof fn lemma_chunk1()
    ensures
        spec_bits_run(spec_cp0(), 0x7fffffffnat, 31) == spec_cp1(),
        spec_scalar_bits_run(0x1nat, 0x7fffffffnat, 31) == 0xffffffffnat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp0(), 0x7fffffffnat, 31) == spec_cp1()
            && spec_scalar_bits_run(0x1nat, 0x7fffffffnat, 31) == 0xffffffffnat
    ) by (compute_only);
}

proof fn lemma_chunk2()
    ensures
        spec_bits_run(spec_cp1(), 0xffffffffnat, 32) == spec_cp2(),
        spec_scalar_bits_run(0xffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffnat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp1(), 0xffffffffnat, 32) == spec_cp2()
            && spec_scalar_bits_run(0xffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffnat
    ) by (compute_only);
}

proof fn lemma_chunk3()
    ensures
        spec_bits_run(spec_cp2(), 0xffffffffnat, 32) == spec_cp3(),
        spec_scalar_bits_run(0xffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffnat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp2(), 0xffffffffnat, 32) == spec_cp3()
            && spec_scalar_bits_run(0xffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffnat
    ) by (compute_only);
}

proof fn lemma_chunk4()
    ensures
        spec_bits_run(spec_cp3(), 0xffffffffnat, 32) == spec_cp4(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffffffffffnat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp3(), 0xffffffffnat, 32) == spec_cp4()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffffffffffnat
    ) by (compute_only);
}

proof fn lemma_chunk5()
    ensures
        spec_bits_run(spec_cp4(), 0xffffffffnat, 32) == spec_cp5(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffffffffffffffffffnat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp4(), 0xffffffffnat, 32) == spec_cp5()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffffffffffffffffffnat
    ) by (compute_only);
}

proof fn lemma_chunk6()
    ensures
        spec_bits_run(spec_cp5(), 0xffffffffnat, 32) == spec_cp6(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffnat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp5(), 0xffffffffnat, 32) == spec_cp6()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffnat, 0xffffffffnat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffnat
    ) by (compute_only);
}

proof fn lemma_chunk7()
    ensures
        spec_bits_run(spec_cp6(), 0xc7634d81nat, 32) == spec_cp7(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffnat, 0xc7634d81nat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81nat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp6(), 0xc7634d81nat, 32) == spec_cp7()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffnat, 0xc7634d81nat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81nat
    ) by (compute_only);
}

proof fn lemma_chunk8()
    ensures
        spec_bits_run(spec_cp7(), 0xf4372ddfnat, 32) == spec_cp8(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81nat, 0xf4372ddfnat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddfnat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp7(), 0xf4372ddfnat, 32) == spec_cp8()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81nat, 0xf4372ddfnat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddfnat
    ) by (compute_only);
}

proof fn lemma_chunk9()
    ensures
        spec_bits_run(spec_cp8(), 0x581a0db2nat, 32) == spec_cp9(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddfnat, 0x581a0db2nat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db2nat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp8(), 0x581a0db2nat, 32) == spec_cp9()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddfnat, 0x581a0db2nat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db2nat
    ) by (compute_only);
}

proof fn lemma_chunk10()
    ensures
        spec_bits_run(spec_cp9(), 0x48b0a77anat, 32) == spec_cp10(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db2nat, 0x48b0a77anat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77anat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp9(), 0x48b0a77anat, 32) == spec_cp10()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db2nat, 0x48b0a77anat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77anat
    ) by (compute_only);
}

proof fn lemma_chunk11()
    ensures
        spec_bits_run(spec_cp10(), 0xecec196anat, 32) == spec_cp11(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77anat, 0xecec196anat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196anat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp10(), 0xecec196anat, 32) == spec_cp11()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77anat, 0xecec196anat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196anat
    ) by (compute_only);
}

proof fn lemma_chunk12()
    ensures
        spec_bits_run(spec_cp11(), 0xccc52972nat, 32) == spec_cp12(),
        spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196anat, 0xccc52972nat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972nat,
{
    reveal(spec_bits_run);
    reveal(spec_scalar_bits_run);
    reveal(spec_p384_jac_double);
    reveal(spec_p384_jac_add);
    assert(
        spec_bits_run(spec_cp11(), 0xccc52972nat, 32) == spec_cp12()
            && spec_scalar_bits_run(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196anat, 0xccc52972nat, 32) == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972nat
    ) by (compute_only);
}

proof fn lemma_final_opposite()
    ensures
        spec_p384_jac_add(spec_cp12(), spec_gj()) == (P384JacSpec { x: 1, y: 1, z: 0 }),
{
    reveal(spec_p384_jac_add);
    assert(spec_p384_jac_add(spec_cp12(), spec_gj()) == (P384JacSpec { x: 1, y: 1, z: 0 }))
        by (compute_only);
}

/// Exact generator prime order on NIST P-384: `[n]G == Infinity`.
#[verifier::rlimit(300)]
pub proof fn lemma_p384_g_order_n()
    ensures
        spec_p384_scalar_mul(spec_p384_n(), spec_p384_g()) == P384Affine::Infinity,
{
    lemma_gj_facts();
    let g = spec_p384_g();
    lemma_scalar_mul_one(g);
    assert(spec_p384_jac_to_affine(spec_cp0()) == spec_p384_scalar_mul(1, g));

    lemma_chunk1();
    lemma_bits_run_sound(spec_cp0(), 0x1nat, 0x7fffffffnat, 31);

    lemma_chunk2();
    lemma_bits_run_sound(spec_cp1(), 0xffffffffnat, 0xffffffffnat, 32);

    lemma_chunk3();
    lemma_bits_run_sound(spec_cp2(), 0xffffffffffffffffnat, 0xffffffffnat, 32);

    lemma_chunk4();
    lemma_bits_run_sound(spec_cp3(), 0xffffffffffffffffffffffffnat, 0xffffffffnat, 32);

    lemma_chunk5();
    lemma_bits_run_sound(spec_cp4(), 0xffffffffffffffffffffffffffffffffnat, 0xffffffffnat, 32);

    lemma_chunk6();
    lemma_bits_run_sound(spec_cp5(), 0xffffffffffffffffffffffffffffffffffffffffnat, 0xffffffffnat, 32);

    lemma_chunk7();
    lemma_bits_run_sound(spec_cp6(), 0xffffffffffffffffffffffffffffffffffffffffffffffffnat, 0xc7634d81nat, 32);

    lemma_chunk8();
    lemma_bits_run_sound(spec_cp7(), 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81nat, 0xf4372ddfnat, 32);

    lemma_chunk9();
    lemma_bits_run_sound(spec_cp8(), 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddfnat, 0x581a0db2nat, 32);

    lemma_chunk10();
    lemma_bits_run_sound(spec_cp9(), 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db2nat, 0x48b0a77anat, 32);

    lemma_chunk11();
    lemma_bits_run_sound(spec_cp10(), 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77anat, 0xecec196anat, 32);

    lemma_chunk12();
    lemma_bits_run_sound(spec_cp11(), 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196anat, 0xccc52972nat, 32);

    let cp12 = spec_cp12();
    assert(spec_on_p384_jacobian_vals(cp12.x, cp12.y, cp12.z));
    assert(spec_p384_jac_to_affine(cp12) == spec_p384_scalar_mul(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972nat, g));
    lemma_final_opposite();
    lemma_p384_jac_add_on_curve(cp12, spec_gj());
    lemma_p384_jac_add_affine(cp12, spec_gj());
    let inf = P384JacSpec { x: 1, y: 1, z: 0 };
    crate::p384::arith::lemma_p384_constants64_facts();
    vstd::arithmetic::div_mod::lemma_small_mod(0, super::verify_arith::spec_p384_p());
    assert(inf.z % super::verify_arith::spec_p384_p() == 0);
    assert(spec_p384_jac_to_affine(inf) == P384Affine::Infinity);
    let sn1 = spec_p384_scalar_mul(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972nat, g);
    assert(spec_p384_add_affine(sn1, g) == P384Affine::Infinity);
    super::verify_ecdsa::lemma_p384_scalar_mul_wf(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972nat, g);
    lemma_p384_add_comm(sn1, g);
    assert(0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972nat + 1 == spec_p384_n()) by (compute_only);
    assert(spec_p384_scalar_mul(spec_p384_n(), g) == spec_p384_add_affine(g, sn1));
}

/// If `[a]P == Infinity` then `[a * b]P == Infinity`.
proof fn lemma_inf_multiples(a: nat, b: nat, pt: P384Affine)
    requires
        spec_p384_affine_wf(pt),
        spec_p384_scalar_mul(a, pt) == P384Affine::Infinity,
    ensures
        spec_p384_scalar_mul(a * b, pt) == P384Affine::Infinity,
    decreases b,
{
    if b == 0 {
        assert(a * b == 0) by (nonlinear_arith)
            requires b == 0;
        assert(spec_p384_scalar_mul(0, pt) == P384Affine::Infinity);
    } else {
        let bm1 = (b - 1) as nat;
        lemma_inf_multiples(a, bm1, pt);
        assert(a * b == a * bm1 + a) by (nonlinear_arith)
            requires b == bm1 + 1;
        lemma_p384_scalar_mul_add(a * bm1, a, pt);
        lemma_p384_add_identity(P384Affine::Infinity);
    }
}

/// Scalar multiplication of `G` depends only on the scalar modulo the prime order `n`.
pub proof fn lemma_p384_g_mul_mod_n(m: nat)
    ensures
        spec_p384_scalar_mul(m, spec_p384_g())
            == spec_p384_scalar_mul(m % spec_p384_n(), spec_p384_g()),
{
    lemma_gj_facts();
    lemma_p384_g_order_n();
    crate::p384::arith::lemma_p384_constants64_facts();
    let n = spec_p384_n();
    let g = spec_p384_g();
    let q = m / n;
    let r = m % n;
    assert(m == q * n + r) by (nonlinear_arith)
        requires n > 0, q == m / n, r == m % n;
    lemma_inf_multiples(n, q, g);
    assert(q * n == n * q) by (nonlinear_arith);
    lemma_p384_scalar_mul_add(q * n, r, g);
    lemma_p384_add_identity(spec_p384_scalar_mul(r, g));
}

/// Any scalar `1 <= k < n` maps `G` to a finite point: `[k]G != Infinity`.
pub proof fn lemma_p384_g_scalar_nonzero_not_inf(k: nat)
    requires
        1 <= k < spec_p384_n(),
    ensures
        spec_p384_scalar_mul(k, spec_p384_g()) != P384Affine::Infinity,
{
    lemma_gj_facts();
    crate::p384::arith::lemma_p384_constants64_facts();
    let n = spec_p384_n();
    let g = spec_p384_g();
    if spec_p384_scalar_mul(k, g) == P384Affine::Infinity {
        lemma_p384_fn_inv_mul(k);
        let w = spec_p384_fn_inv(k);
        lemma_inf_multiples(k, w, g);
        lemma_p384_g_mul_mod_n(k * w);
        assert((k * w) % n == 1);
        lemma_scalar_mul_one(g);
        assert(g == P384Affine::Infinity);
        assert(false);
    }
}

/// FIPS 186-5 verification algebra over `F_n`: if `(k * s) mod n == (z + r * d) mod n` with
/// `1 <= k < n`, `1 <= s < n`, then `(u1 + u2 * d) mod n == k` for `w = s^(n-2) mod n`,
/// `u1 = z * w mod n`, `u2 = r * w mod n`.
pub proof fn lemma_p384_ecdsa_verify_scalar_recovery(k: nat, z: nat, r: nat, d: nat, s: nat)
    requires
        1 <= k < spec_p384_n(),
        1 <= s < spec_p384_n(),
        (k * s) % spec_p384_n() == (z + r * d) % spec_p384_n(),
    ensures
        ({
            let n = spec_p384_n();
            let w = spec_p384_fn_inv(s);
            let u1 = (z * w) % n;
            let u2 = (r * w) % n;
            (u1 + u2 * d) % n == k
        }),
{
    crate::p384::arith::lemma_p384_constants64_facts();
    lemma_p384_fn_inv_mul(s);
    let n = spec_p384_n();
    let ni = n as int;
    let w = spec_p384_fn_inv(s);
    let u1 = (z * w) % n;
    let u2 = (r * w) % n;
    let a = (z * w) as int;
    let b = ((r * w) * d) as int;
    assert((s * w) % n == 1);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a, b, ni);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((r * w) as int, d as int, ni);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(u1 as int, (u2 * d) as int, ni);
    vstd::arithmetic::div_mod::lemma_small_mod(u1, n);
    assert((u1 + u2 * d) % n == (a + b) % ni);
    assert(z * w + (r * w) * d == (z + r * d) * w) by (nonlinear_arith);
    assert(a + b == ((z + r * d) * w) as int);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((z + r * d) as int, w as int, ni);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((k * s) as int, w as int, ni);
    assert(((k * s) * w) as int == (k * (s * w)) as int) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(k as int, (s * w) as int, ni);
    vstd::arithmetic::div_mod::lemma_small_mod(k, n);
    assert((k * 1) % n == k);
}

pub proof fn lemma_p384_g_wf()
    ensures
        spec_p384_affine_wf(spec_p384_g()),
{
    lemma_gj_facts();
}

/// `[a]([b]P) == [a * b]P` for well-formed `P`.
pub proof fn lemma_p384_scalar_mul_mul(a: nat, b: nat, pt: P384Affine)
    requires
        spec_p384_affine_wf(pt),
    ensures
        spec_p384_scalar_mul(a, spec_p384_scalar_mul(b, pt)) == spec_p384_scalar_mul(a * b, pt),
    decreases a,
{
    let q = spec_p384_scalar_mul(b, pt);
    if a == 0 {
        assert(a * b == 0) by (nonlinear_arith)
            requires a == 0;
        assert(spec_p384_scalar_mul(0, q) == P384Affine::Infinity);
        assert(spec_p384_scalar_mul(0, pt) == P384Affine::Infinity);
    } else {
        let am1 = (a - 1) as nat;
        lemma_p384_scalar_mul_mul(am1, b, pt);
        assert(spec_p384_scalar_mul(a, q)
            == spec_p384_add_affine(q, spec_p384_scalar_mul(am1, q)));
        assert(a * b == b + am1 * b) by (nonlinear_arith)
            requires a == am1 + 1;
        lemma_p384_scalar_mul_add(b, am1 * b, pt);
    }
}

} // verus!
