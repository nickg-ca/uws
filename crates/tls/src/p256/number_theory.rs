//! Machine-checked Lucas primality certificates for `spec_p256_p()` and `spec_p256_n()`.

use vstd::prelude::*;

verus! {

#[cfg(verus_only)]
use crate::math::{
    lemma_lucas_prime_12, lemma_small_prime, spec_is_prime, spec_lucas_cert12_ok, spec_no_div_upto,
};
#[cfg(verus_only)]
use super::arith32::{spec_p256_n, spec_p256_p};

proof fn lemma_certify_leaf_primes_p()
    ensures
        spec_is_prime(2),
        spec_is_prime(3),
        spec_is_prime(5),
        spec_is_prime(7),
        spec_is_prime(11),
        spec_is_prime(17),
        spec_is_prime(23),
        spec_is_prime(53),
        spec_is_prime(107),
        spec_is_prime(157),
        spec_is_prime(173),
        spec_is_prime(181),
        spec_is_prime(197),
        spec_is_prime(241),
        spec_is_prime(257),
        spec_is_prime(313),
        spec_is_prime(641),
        spec_is_prime(661),
        spec_is_prime(727),
        spec_is_prime(757),
        spec_is_prime(919),
{
    assert(
        spec_no_div_upto(2, 1)
            && spec_no_div_upto(3, 2)
            && spec_no_div_upto(5, 4)
            && spec_no_div_upto(7, 6)
            && spec_no_div_upto(11, 10)
            && spec_no_div_upto(17, 16)
            && spec_no_div_upto(23, 22)
            && spec_no_div_upto(53, 31)
            && spec_no_div_upto(107, 31)
            && spec_no_div_upto(157, 31)
            && spec_no_div_upto(173, 31)
            && spec_no_div_upto(181, 31)
            && spec_no_div_upto(197, 31)
            && spec_no_div_upto(241, 31)
            && spec_no_div_upto(257, 31)
            && spec_no_div_upto(313, 31)
            && spec_no_div_upto(641, 31)
            && spec_no_div_upto(661, 31)
            && spec_no_div_upto(727, 31)
            && spec_no_div_upto(757, 31)
            && spec_no_div_upto(919, 31)
    ) by (compute_only);
    lemma_small_prime(2);
    lemma_small_prime(3);
    lemma_small_prime(5);
    lemma_small_prime(7);
    lemma_small_prime(11);
    lemma_small_prime(17);
    lemma_small_prime(23);
    lemma_small_prime(53);
    lemma_small_prime(107);
    lemma_small_prime(157);
    lemma_small_prime(173);
    lemma_small_prime(181);
    lemma_small_prime(197);
    lemma_small_prime(241);
    lemma_small_prime(257);
    lemma_small_prime(313);
    lemma_small_prime(641);
    lemma_small_prime(661);
    lemma_small_prime(727);
    lemma_small_prime(757);
    lemma_small_prime(919);
}

proof fn lemma_certify_leaf_primes_n()
    ensures
        spec_is_prime(2),
        spec_is_prime(3),
        spec_is_prime(5),
        spec_is_prime(7),
        spec_is_prime(11),
        spec_is_prime(13),
        spec_is_prime(17),
        spec_is_prime(19),
        spec_is_prime(29),
        spec_is_prime(31),
        spec_is_prime(37),
        spec_is_prime(41),
        spec_is_prime(43),
        spec_is_prime(71),
        spec_is_prime(97),
        spec_is_prime(127),
        spec_is_prime(131),
        spec_is_prime(151),
        spec_is_prime(229),
        spec_is_prime(263),
        spec_is_prime(311),
        spec_is_prime(337),
        spec_is_prime(373),
        spec_is_prime(727),
{
    assert(
        spec_no_div_upto(2, 1)
            && spec_no_div_upto(3, 2)
            && spec_no_div_upto(5, 4)
            && spec_no_div_upto(7, 6)
            && spec_no_div_upto(11, 10)
            && spec_no_div_upto(13, 12)
            && spec_no_div_upto(17, 16)
            && spec_no_div_upto(19, 18)
            && spec_no_div_upto(29, 28)
            && spec_no_div_upto(31, 30)
            && spec_no_div_upto(37, 31)
            && spec_no_div_upto(41, 31)
            && spec_no_div_upto(43, 31)
            && spec_no_div_upto(71, 31)
            && spec_no_div_upto(97, 31)
            && spec_no_div_upto(127, 31)
            && spec_no_div_upto(131, 31)
            && spec_no_div_upto(151, 31)
            && spec_no_div_upto(229, 31)
            && spec_no_div_upto(263, 31)
            && spec_no_div_upto(311, 31)
            && spec_no_div_upto(337, 31)
            && spec_no_div_upto(373, 31)
            && spec_no_div_upto(727, 31)
    ) by (compute_only);
    lemma_small_prime(2);
    lemma_small_prime(3);
    lemma_small_prime(5);
    lemma_small_prime(7);
    lemma_small_prime(11);
    lemma_small_prime(13);
    lemma_small_prime(17);
    lemma_small_prime(19);
    lemma_small_prime(29);
    lemma_small_prime(31);
    lemma_small_prime(37);
    lemma_small_prime(41);
    lemma_small_prime(43);
    lemma_small_prime(71);
    lemma_small_prime(97);
    lemma_small_prime(127);
    lemma_small_prime(131);
    lemma_small_prime(151);
    lemma_small_prime(229);
    lemma_small_prime(263);
    lemma_small_prime(311);
    lemma_small_prime(337);
    lemma_small_prime(373);
    lemma_small_prime(727);
}

#[verifier::rlimit(30)]
proof fn lemma_p256_p_subfactors_a1()
    ensures
        spec_is_prime(1087),
        spec_is_prime(1531),
        spec_is_prime(2411),
        spec_is_prime(3677),
        spec_is_prime(3769),
        spec_is_prime(4349),
{
    lemma_certify_leaf_primes_p();
    assert(spec_lucas_cert12_ok(1087, 3, 2, 3, 181, 0, 0, 0, 0, 0, 0, 0, 0, 0)) by (compute_only);
    lemma_lucas_prime_12(1087, 3, 2, 3, 181, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    assert(spec_lucas_cert12_ok(1531, 2, 2, 3, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0)) by (compute_only);
    lemma_lucas_prime_12(1531, 2, 2, 3, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0);
    assert(spec_lucas_cert12_ok(2411, 6, 2, 5, 241, 0, 0, 0, 0, 0, 0, 0, 0, 0)) by (compute_only);
    lemma_lucas_prime_12(2411, 6, 2, 5, 241, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    assert(spec_lucas_cert12_ok(3677, 2, 2, 919, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) by (compute_only);
    lemma_lucas_prime_12(3677, 2, 2, 919, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    assert(spec_lucas_cert12_ok(3769, 7, 2, 3, 157, 0, 0, 0, 0, 0, 0, 0, 0, 0)) by (compute_only);
    lemma_lucas_prime_12(3769, 7, 2, 3, 157, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    assert(spec_lucas_cert12_ok(4349, 2, 2, 1087, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) by (compute_only);
    lemma_lucas_prime_12(4349, 2, 2, 1087, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
}

#[verifier::rlimit(30)]
proof fn lemma_p256_p_subfactors_a2()
    ensures
        spec_is_prime(17449),
        spec_is_prime(18169),
        spec_is_prime(65537),
{
    lemma_certify_leaf_primes_p();
    assert(spec_is_prime(17449)) by {
        assert(spec_lucas_cert12_ok(17449, 14, 2, 3, 727, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(17449, 14, 2, 3, 727, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(18169)) by {
        assert(spec_lucas_cert12_ok(18169, 11, 2, 3, 757, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(18169, 11, 2, 3, 757, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(65537)) by {
        assert(spec_lucas_cert12_ok(65537, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(65537, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(30)]
proof fn lemma_p256_p_subfactors_a3()
    ensures
        spec_is_prime(78283),
        spec_is_prime(490463),
        spec_is_prime(704251),
{
    lemma_certify_leaf_primes_p();
    lemma_p256_p_subfactors_a1();
    assert(spec_is_prime(78283)) by {
        assert(spec_lucas_cert12_ok(78283, 3, 2, 3, 4349, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(78283, 3, 2, 3, 4349, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(490463)) by {
        assert(spec_lucas_cert12_ok(490463, 14, 2, 7, 53, 661, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(490463, 14, 2, 7, 53, 661, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(704251)) by {
        assert(spec_lucas_cert12_ok(704251, 2, 2, 3, 5, 313, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(704251, 2, 2, 3, 5, 313, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

proof fn lemma_p256_p_subfactors_a()
    ensures
        spec_is_prime(1531),
        spec_is_prime(2411),
        spec_is_prime(3677),
        spec_is_prime(3769),
        spec_is_prime(17449),
        spec_is_prime(18169),
        spec_is_prime(65537),
        spec_is_prime(78283),
        spec_is_prime(490463),
        spec_is_prime(704251),
{
    lemma_p256_p_subfactors_a1();
    lemma_p256_p_subfactors_a2();
    lemma_p256_p_subfactors_a3();
}

#[verifier::rlimit(30)]
proof fn lemma_p256_p_subfactors_b1()
    ensures
        spec_is_prime(6700417),
        spec_is_prime(34282281433),
{
    lemma_certify_leaf_primes_p();
    lemma_p256_p_subfactors_a();
    assert(spec_is_prime(6700417)) by {
        assert(spec_lucas_cert12_ok(6700417, 5, 2, 3, 17449, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(6700417, 5, 2, 3, 17449, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(204061199)) by {
        assert(spec_lucas_cert12_ok(204061199, 11, 2, 11, 23, 107, 3769, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(204061199, 11, 2, 11, 23, 107, 3769, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(34282281433)) by {
        assert(spec_lucas_cert12_ok(34282281433, 17, 2, 3, 7, 204061199, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(34282281433, 17, 2, 3, 7, 204061199, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(30)]
proof fn lemma_p256_p_subfactors_b2()
    ensures
        spec_is_prime(66417393611),
        spec_is_prime(11290956913871),
{
    lemma_certify_leaf_primes_p();
    lemma_p256_p_subfactors_a();
    assert(spec_is_prime(66417393611)) by {
        assert(spec_lucas_cert12_ok(66417393611, 6, 2, 5, 53, 173, 197, 3677, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(66417393611, 6, 2, 5, 53, 173, 197, 3677, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(11290956913871)) by {
        assert(
            spec_lucas_cert12_ok(11290956913871, 13, 2, 5, 17, 66417393611, 0, 0, 0, 0, 0, 0, 0, 0)
        ) by (compute_only);
        lemma_lucas_prime_12(11290956913871, 13, 2, 5, 17, 66417393611, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(30)]
proof fn lemma_p256_p_subfactors_b()
    ensures
        spec_is_prime(6700417),
        spec_is_prime(34282281433),
        spec_is_prime(11290956913871),
        spec_is_prime(46076956964474543),
{
    lemma_certify_leaf_primes_p();
    lemma_p256_p_subfactors_a();
    lemma_p256_p_subfactors_b1();
    lemma_p256_p_subfactors_b2();
    assert(spec_is_prime(46076956964474543)) by {
        assert(
            spec_lucas_cert12_ok(
                46076956964474543, 5, 2, 23, 18169, 78283, 704251, 0, 0, 0, 0, 0, 0, 0,
            )
        ) by (compute_only);
        lemma_lucas_prime_12(
            46076956964474543, 5, 2, 23, 18169, 78283, 704251, 0, 0, 0, 0, 0, 0, 0,
        );
    };
}

#[verifier::rlimit(30)]
proof fn lemma_p256_p_subfactors()
    ensures
        spec_is_prime(1531),
        spec_is_prime(65537),
        spec_is_prime(490463),
        spec_is_prime(6700417),
        spec_is_prime(835945042244614951780389953367877943453916927241nat),
{
    lemma_certify_leaf_primes_p();
    lemma_p256_p_subfactors_a();
    lemma_p256_p_subfactors_b();
    let p46: nat = 774023187263532362759620327192479577272145303nat;
    assert(
        spec_lucas_cert12_ok(
            774023187263532362759620327192479577272145303nat,
            3,
            2,
            3,
            2411,
            34282281433,
            11290956913871,
            46076956964474543,
            0,
            0,
            0,
            0,
            0,
            0,
        )
    ) by (compute_only);
    lemma_lucas_prime_12(
        p46, 3, 2, 3, 2411, 34282281433, 11290956913871, 46076956964474543, 0, 0, 0, 0, 0, 0,
    );
    let p48: nat = 835945042244614951780389953367877943453916927241nat;
    assert(
        spec_lucas_cert12_ok(
            835945042244614951780389953367877943453916927241nat,
            11,
            2,
            3,
            5,
            774023187263532362759620327192479577272145303nat,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        )
    ) by (compute_only);
    lemma_lucas_prime_12(p48, 11, 2, 3, 5, p46, 0, 0, 0, 0, 0, 0, 0, 0);
}

/// Machine-checked Lucas primality proof for the NIST P-256 base field modulus `spec_p256_p()`.
pub proof fn lemma_p256_p_is_prime()
    ensures
        spec_is_prime(spec_p256_p()),
{
    lemma_certify_leaf_primes_p();
    lemma_p256_p_subfactors();
    let p = spec_p256_p();
    let p48: nat = 835945042244614951780389953367877943453916927241nat;
    assert(
        spec_lucas_cert12_ok(
            spec_p256_p(),
            6,
            2,
            3,
            5,
            17,
            257,
            641,
            1531,
            65537,
            490463,
            6700417,
            835945042244614951780389953367877943453916927241nat,
            0,
        )
    ) by (compute_only);
    lemma_lucas_prime_12(p, 6, 2, 3, 5, 17, 257, 641, 1531, 65537, 490463, 6700417, p48, 0);
}

#[verifier::rlimit(30)]
proof fn lemma_p256_n_subfactors_a1()
    ensures
        spec_is_prime(1201),
        spec_is_prime(1297),
        spec_is_prime(1511),
        spec_is_prime(3023),
        spec_is_prime(3407),
        spec_is_prime(9547),
{
    lemma_certify_leaf_primes_n();
    assert(spec_is_prime(1201)) by {
        assert(spec_lucas_cert12_ok(1201, 11, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(1201, 11, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(1297)) by {
        assert(spec_lucas_cert12_ok(1297, 10, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(1297, 10, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(1511)) by {
        assert(spec_lucas_cert12_ok(1511, 11, 2, 5, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(1511, 11, 2, 5, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(3023)) by {
        assert(spec_lucas_cert12_ok(3023, 5, 2, 1511, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(3023, 5, 2, 1511, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(3407)) by {
        assert(spec_lucas_cert12_ok(3407, 5, 2, 13, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(3407, 5, 2, 13, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(9547)) by {
        assert(spec_lucas_cert12_ok(9547, 2, 2, 3, 37, 43, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(9547, 2, 2, 3, 37, 43, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(30)]
proof fn lemma_p256_n_subfactors_a2()
    ensures
        spec_is_prime(16879),
        spec_is_prime(17449),
        spec_is_prime(38189),
{
    lemma_certify_leaf_primes_n();
    lemma_p256_n_subfactors_a1();
    assert(spec_is_prime(16879)) by {
        assert(spec_lucas_cert12_ok(16879, 3, 2, 3, 29, 97, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(16879, 3, 2, 3, 29, 97, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(17449)) by {
        assert(spec_lucas_cert12_ok(17449, 14, 2, 3, 727, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(17449, 14, 2, 3, 727, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(38189)) by {
        assert(spec_lucas_cert12_ok(38189, 2, 2, 9547, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(38189, 2, 2, 9547, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(60)]
proof fn lemma_p256_n_subfactors_a()
    ensures
        spec_is_prime(1201),
        spec_is_prime(1297),
        spec_is_prime(3023),
        spec_is_prime(3407),
        spec_is_prime(16879),
        spec_is_prime(17449),
        spec_is_prime(38189),
        spec_is_prime(104471),
        spec_is_prime(126241),
        spec_is_prime(155317),
{
    lemma_certify_leaf_primes_n();
    lemma_p256_n_subfactors_a1();
    lemma_p256_n_subfactors_a2();
    assert(spec_is_prime(104471)) by {
        assert(spec_lucas_cert12_ok(104471, 11, 2, 5, 31, 337, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(104471, 11, 2, 5, 31, 337, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(126241)) by {
        assert(spec_lucas_cert12_ok(126241, 7, 2, 3, 5, 263, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(126241, 7, 2, 3, 5, 263, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(155317)) by {
        assert(spec_lucas_cert12_ok(155317, 5, 2, 3, 7, 43, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(155317, 5, 2, 3, 7, 43, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(30)]
proof fn lemma_p256_n_subfactors_b1()
    ensures
        spec_is_prime(3969899),
        spec_is_prime(187019741),
{
    lemma_certify_leaf_primes_n();
    lemma_p256_n_subfactors_a();
    assert(spec_is_prime(3969899)) by {
        assert(spec_lucas_cert12_ok(3969899, 2, 2, 19, 104471, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(3969899, 2, 2, 19, 104471, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(9350987)) by {
        assert(spec_lucas_cert12_ok(9350987, 2, 2, 17, 229, 1201, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(9350987, 2, 2, 17, 229, 1201, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(187019741)) by {
        assert(spec_lucas_cert12_ok(187019741, 2, 2, 5, 9350987, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(187019741, 2, 2, 5, 9350987, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(80)]
proof fn lemma_p256_n_subfactors_b()
    ensures
        spec_is_prime(187019741),
        spec_is_prime(191039911),
        spec_is_prime(622491383),
        spec_is_prime(1002328039319),
{
    lemma_certify_leaf_primes_n();
    lemma_p256_n_subfactors_a();
    lemma_p256_n_subfactors_b1();
    assert(spec_is_prime(191039911)) by {
        assert(spec_lucas_cert12_ok(191039911, 3, 2, 3, 5, 41, 155317, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(191039911, 3, 2, 3, 5, 41, 155317, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(311245691)) by {
        assert(spec_lucas_cert12_ok(311245691, 2, 2, 5, 7, 17, 29, 311, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(311245691, 2, 2, 5, 7, 17, 29, 311, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(622491383)) by {
        assert(spec_lucas_cert12_ok(622491383, 5, 2, 311245691, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            by (compute_only);
        lemma_lucas_prime_12(622491383, 5, 2, 311245691, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
    assert(spec_is_prime(1002328039319)) by {
        assert(
            spec_lucas_cert12_ok(1002328039319, 19, 2, 126241, 3969899, 0, 0, 0, 0, 0, 0, 0, 0, 0)
        ) by (compute_only);
        lemma_lucas_prime_12(1002328039319, 19, 2, 126241, 3969899, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    };
}

#[verifier::rlimit(80)]
proof fn lemma_p256_n_subfactors()
    ensures
        spec_is_prime(3407),
        spec_is_prime(17449),
        spec_is_prime(38189),
        spec_is_prime(187019741),
        spec_is_prime(622491383),
        spec_is_prime(1002328039319),
        spec_is_prime(2624747550333869278416773953nat),
{
    lemma_certify_leaf_primes_n();
    lemma_p256_n_subfactors_a();
    lemma_p256_n_subfactors_b();
    assert(
        spec_lucas_cert12_ok(
            208150935158385979, 2, 2, 3, 11, 43, 127, 3023, 191039911, 0, 0, 0, 0, 0,
        )
    ) by (compute_only);
    lemma_lucas_prime_12(
        208150935158385979, 2, 2, 3, 11, 43, 127, 3023, 191039911, 0, 0, 0, 0, 0,
    );
    let n28: nat = 2624747550333869278416773953nat;
    assert(
        spec_lucas_cert12_ok(
            2624747550333869278416773953nat,
            7,
            2,
            3,
            1297,
            16879,
            208150935158385979,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        )
    ) by (compute_only);
    lemma_lucas_prime_12(n28, 7, 2, 3, 1297, 16879, 208150935158385979, 0, 0, 0, 0, 0, 0, 0);
}

/// Machine-checked Lucas primality proof for the NIST P-256 scalar group order `spec_p256_n()`.
pub proof fn lemma_p256_n_is_prime()
    ensures
        spec_is_prime(spec_p256_n()),
{
    lemma_certify_leaf_primes_n();
    lemma_p256_n_subfactors();
    let n = spec_p256_n();
    let n28: nat = 2624747550333869278416773953nat;
    assert(
        spec_lucas_cert12_ok(
            spec_p256_n(),
            7,
            2,
            3,
            71,
            131,
            373,
            3407,
            17449,
            38189,
            187019741,
            622491383,
            1002328039319,
            2624747550333869278416773953nat,
        )
    ) by (compute_only);
    lemma_lucas_prime_12(
        n,
        7,
        2,
        3,
        71,
        131,
        373,
        3407,
        17449,
        38189,
        187019741,
        622491383,
        1002328039319,
        n28,
    );
}


} // verus!
