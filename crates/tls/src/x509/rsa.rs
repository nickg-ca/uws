//! RSA-2048..4096 (`e = 65537`) PKCS#1 v1.5 and RSA-PSS signature verification.

use vstd::prelude::*;

use crate::math::{mul_u32_to_u64, split_u64_lo_hi};
use crate::sha256::{read_u32_be, sha256, write_u32_be};

verus! {

#[cfg(verus_only)]
use crate::math::{lemma_be_bytes_frame, lemma_be_bytes_word_step, lemma_cancel_r_mod, lemma_mod_congruent_eq, lemma_mod_small_int, lemma_mont_mixed_eval, lemma_mont_to_eval, lemma_u256_prefix_bound, lemma_u256_prefix_frame, lemma_u256_prefix_step, lemma_u256_prefix_zero_iff, spec_be_bytes_prefix, spec_pow32, spec_u256_prefix};

#[cfg(verus_only)]
use crate::sha256::{lemma_spec_sha256_len, lemma_u32_be_bytes_unique, spec_sha256, spec_u32_be_bytes};

// ===========================================================================
// 3. RSA-2048..4096 (`e = 65537`) PKCS#1 v1.5 & RSA-PSS Signature Verification
// ===========================================================================

pub type U4096 = [u32; 128];

/// Textbook repeated-multiplication exponentiation `base^exp` over `nat`.
pub open spec fn spec_nat_pow(base: nat, exp: nat) -> nat
    decreases exp,
{
    if exp == 0 {
        1
    } else {
        base * spec_nat_pow(base, (exp - 1) as nat)
    }
}

/// Canonical modular exponentiation `(base^exp) mod m` (`0` when `m == 0`).
pub open spec fn spec_rsa_pow_mod(base: nat, exp: nat, m: nat) -> nat {
    if m == 0 {
        0
    } else {
        spec_nat_pow(base, exp) % m
    }
}

/// Canonical fixed-width big-endian `I2OSP(val, len)` byte encoding (RFC 8017 §4.1).
pub open spec fn spec_nat_to_be_bytes(val: nat, len: nat) -> Seq<u8>
    decreases len,
{
    if len == 0 {
        Seq::empty()
    } else {
        spec_nat_to_be_bytes(val / 256, (len - 1) as nat).push((val % 256) as u8)
    }
}

/// Well-formedness and range validation for RSA-2048..4096 (`e = 65537`) verification inputs:
/// `mod_be` is a 32-bit-aligned 2048..4096-bit odd modulus with top bit set, and `sig` has
/// the same length with integer representative `s < n` (RFC 8017 §5.2.2 `RSAVP1`).
pub open spec fn spec_rsa_valid_inputs(mod_be: Seq<u8>, sig: Seq<u8>) -> bool {
    let mod_len = mod_be.len();
    let n = spec_be_bytes_prefix(mod_be, mod_len as nat);
    let s = spec_be_bytes_prefix(sig, sig.len() as nat);
    256 <= mod_len <= 512
        && mod_len % 4 == 0
        && sig.len() == mod_len
        && n >= vstd::arithmetic::power2::pow2((8 * mod_len - 1) as nat)
        && n % 2 == 1
        && s < n
}

/// Canonical `mod_be.len()`-byte big-endian encoded message `I2OSP(s^65537 mod n, k)`
/// produced by RFC 8017 §5.2.2 `RSAVP1((n, 65537), s)`.
pub open spec fn spec_rsa_em(mod_be: Seq<u8>, sig: Seq<u8>) -> Seq<u8> {
    let n = spec_be_bytes_prefix(mod_be, mod_be.len() as nat);
    let s = spec_be_bytes_prefix(sig, sig.len() as nat);
    spec_nat_to_be_bytes(spec_rsa_pow_mod(s, 65537, n), mod_be.len() as nat)
}

/// ASN.1 DER `DigestInfo` prefix for SHA-256 (RFC 8017 §9.2 Notes 1).
pub open spec fn spec_pkcs1_digest_info_sha256() -> Seq<u8> {
    seq![
        0x30u8, 0x31u8, 0x30u8, 0x0du8, 0x06u8, 0x09u8, 0x60u8, 0x86u8, 0x48u8, 0x01u8,
        0x65u8, 0x03u8, 0x04u8, 0x02u8, 0x01u8, 0x05u8, 0x00u8, 0x04u8, 0x20u8,
    ]
}

/// ASN.1 DER `DigestInfo` prefix for SHA-384 (RFC 8017 §9.2 Notes 1).
pub open spec fn spec_pkcs1_digest_info_sha384() -> Seq<u8> {
    seq![
        0x30u8, 0x41u8, 0x30u8, 0x0du8, 0x06u8, 0x09u8, 0x60u8, 0x86u8, 0x48u8, 0x01u8,
        0x65u8, 0x03u8, 0x04u8, 0x02u8, 0x02u8, 0x05u8, 0x00u8, 0x04u8, 0x30u8,
    ]
}

/// RFC 8017 §9.2 `EMSA-PKCS1-v1_5-ENCODE` target block
/// `0x00 || 0x01 || 0xff^(mod_len - 3 - t_len) || 0x00 || DigestInfo || H`.
pub open spec fn spec_pkcs1_v15_expected_em(
    mod_len: nat,
    digest_info: Seq<u8>,
    msg_hash: Seq<u8>,
) -> Seq<u8> {
    let t_len = digest_info.len() + msg_hash.len();
    let ps_len = (mod_len - 3 - t_len) as nat;
    seq![0x00u8, 0x01u8]
        + Seq::new(ps_len, |_i: int| 0xffu8)
        + seq![0x00u8]
        + digest_info
        + msg_hash
}

/// RFC 8017 §8.2.2 `RSASSA-PKCS1-v1_5-VERIFY` specification with SHA-256 (`e = 65537`).
pub open spec fn spec_rsa_pkcs1_v15_verify_sha256(
    mod_be: Seq<u8>,
    msg_hash: Seq<u8>,
    sig: Seq<u8>,
) -> bool {
    msg_hash.len() == 32
        && spec_rsa_valid_inputs(mod_be, sig)
        && spec_rsa_em(mod_be, sig)
            == spec_pkcs1_v15_expected_em(
                mod_be.len() as nat,
                spec_pkcs1_digest_info_sha256(),
                msg_hash,
            )
}

/// RFC 8017 §8.2.2 `RSASSA-PKCS1-v1_5-VERIFY` specification with SHA-384 (`e = 65537`).
pub open spec fn spec_rsa_pkcs1_v15_verify_sha384(
    mod_be: Seq<u8>,
    msg_hash: Seq<u8>,
    sig: Seq<u8>,
) -> bool {
    msg_hash.len() == 48
        && spec_rsa_valid_inputs(mod_be, sig)
        && spec_rsa_em(mod_be, sig)
            == spec_pkcs1_v15_expected_em(
                mod_be.len() as nat,
                spec_pkcs1_digest_info_sha384(),
                msg_hash,
            )
}

/// Concatenation of `num_blocks` 32-byte MGF1-SHA256 blocks `SHA-256(seed || I2OSP(c, 4))`
/// for `c = 0 .. num_blocks - 1`.
pub open spec fn spec_mgf1_sha256_blocks(seed: Seq<u8>, num_blocks: nat) -> Seq<u8>
    decreases num_blocks,
{
    if num_blocks == 0 {
        Seq::empty()
    } else {
        let c = (num_blocks - 1) as u32;
        spec_mgf1_sha256_blocks(seed, (num_blocks - 1) as nat)
            + spec_sha256(seed + spec_u32_be_bytes(c))
    }
}

/// RFC 8017 Appendix B.2.1 `MGF1` instantiated with SHA-256.
pub open spec fn spec_mgf1_sha256(seed: Seq<u8>, mask_len: nat) -> Seq<u8> {
    let num_blocks: nat = (mask_len + 31) / 32;
    spec_mgf1_sha256_blocks(seed, num_blocks).subrange(0, mask_len as int)
}

/// RFC 8017 §9.1.2 step 7-8 `DB = (maskedDB ^ dbMask)` with top bit cleared (`DB[0] &= 0x7f`
/// for `8 * emLen - emBits = 1`).
pub open spec fn spec_pss_unmask_db(masked_db: Seq<u8>, db_mask: Seq<u8>) -> Seq<u8> {
    Seq::new(
        masked_db.len(),
        |i: int|
            if i == 0 {
                (masked_db[0] ^ db_mask[0]) & 0x7fu8
            } else {
                masked_db[i] ^ db_mask[i]
            },
    )
}

/// RFC 8017 §8.1.2 & §9.1.2 `RSASSA-PSS-VERIFY` specification for TLS 1.3 `rsa_pss_rsae_sha256`
/// (`Hash = SHA-256`, `MGF = MGF1-SHA256`, `sLen = 32`, `e = 65537`, `emBits = 8 * mod_len - 1`).
pub open spec fn spec_rsa_pss_sha256_verify(
    mod_be: Seq<u8>,
    m_hash: Seq<u8>,
    sig: Seq<u8>,
) -> bool {
    if m_hash.len() != 32 || !spec_rsa_valid_inputs(mod_be, sig) {
        false
    } else {
        let em = spec_rsa_em(mod_be, sig);
        let em_len = mod_be.len();
        let db_len = (em_len - 33) as int;
        let zero_pad_len = (em_len - 66) as nat;
        let masked_db = em.subrange(0, db_len);
        let h = em.subrange(db_len, db_len + 32);
        let db_mask = spec_mgf1_sha256(h, db_len as nat);
        let db = spec_pss_unmask_db(masked_db, db_mask);
        let salt = db.subrange(zero_pad_len as int + 1, db_len);
        let m_prime = Seq::new(8, |_i: int| 0u8) + m_hash + salt;
        em[em_len - 1] == 0xbcu8
            && (em[0] & 0x80u8) == 0u8
            && db.subrange(0, zero_pad_len as int + 1)
                == Seq::new(zero_pad_len, |_i: int| 0u8) + seq![0x01u8]
            && h == spec_sha256(m_prime)
    }
}

pub open spec fn spec_rsa_mont_params_ok(m: &U4096, m0_inv: u32, k: nat) -> bool {
    spec_u256_prefix(m@, k) > 0
        && (((m@[0] as nat) * (m0_inv as nat)) % 0x1_0000_0000) == 0xffff_ffff
}

pub open spec fn spec_nr_step_u32(m0: u32, inv: u32) -> u32 {
    let p: nat = ((m0 as nat) * (inv as nat)) % 0x1_0000_0000;
    let t: nat = ((2 + 0x1_0000_0000 - p) as nat) % 0x1_0000_0000;
    (((inv as nat) * t) % 0x1_0000_0000) as u32
}

pub open spec fn spec_nr_inv_iter(m0: u32, step: nat) -> u32
    decreases step,
{
    if step == 0 {
        1u32
    } else {
        spec_nr_step_u32(m0, spec_nr_inv_iter(m0, (step - 1) as nat))
    }
}

/// Equivalence between `spec_nat_pow` / `spec_rsa_pow_mod` and `vstd::arithmetic::power::pow`.
pub proof fn lemma_spec_rsa_pow_mod_eq_vstd_pow(base: nat, exp: nat, m: nat)
    ensures
        vstd::arithmetic::power::pow(base as int, exp) >= 0,
        spec_nat_pow(base, exp) == vstd::arithmetic::power::pow(base as int, exp) as nat,
        m > 0 ==> spec_rsa_pow_mod(base, exp, m)
            == (vstd::arithmetic::power::pow(base as int, exp) as nat) % m,
    decreases exp,
{
    reveal(vstd::arithmetic::power::pow);
    if exp == 0 {
        assert(spec_nat_pow(base, 0) == 1);
        assert(vstd::arithmetic::power::pow(base as int, 0) == 1);
    } else {
        lemma_spec_rsa_pow_mod_eq_vstd_pow(base, (exp - 1) as nat, m);
        let p_prev = vstd::arithmetic::power::pow(base as int, (exp - 1) as nat);
        let b_i = base as int;
        assert(b_i * p_prev >= 0) by (nonlinear_arith)
            requires
                b_i >= 0,
                p_prev >= 0,
        ;
        assert(((b_i * p_prev) as nat) == base * (p_prev as nat)) by (nonlinear_arith)
            requires
                b_i == base as int,
                p_prev >= 0,
        ;
    }
}

proof fn lemma_rsa_nat_pow_add(b: nat, e1: nat, e2: nat)
    ensures
        spec_nat_pow(b, e1 + e2) == spec_nat_pow(b, e1) * spec_nat_pow(b, e2),
    decreases e1,
{
    if e1 == 0 {
        assert(spec_nat_pow(b, 0) == 1);
        assert(1nat * spec_nat_pow(b, e2) == spec_nat_pow(b, e2));
    } else {
        lemma_rsa_nat_pow_add(b, (e1 - 1) as nat, e2);
        assert(((e1 + e2 - 1) as nat) == ((e1 - 1) as nat) + e2);
        let p1 = spec_nat_pow(b, (e1 - 1) as nat);
        let p2 = spec_nat_pow(b, e2);
        assert(b * (p1 * p2) == (b * p1) * p2) by (nonlinear_arith);
    }
}

proof fn lemma_rsa_nat_pow_sq_mod(b: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        ((spec_nat_pow(b, e) % m) * (spec_nat_pow(b, e) % m)) % m
            == spec_nat_pow(b, 2 * e) % m,
{
    lemma_rsa_nat_pow_add(b, e, e);
    assert(2 * e == e + e);
    let a = spec_nat_pow(b, e) as int;
    let mi = m as int;
    let r = (spec_nat_pow(b, e) % m) as int;
    let q = a / mi;
    assert(a == q * mi + r) by (nonlinear_arith)
        requires
            mi > 0,
            q == a / mi,
            r == a % mi,
    ;
    let k = q * q * mi + 2 * q * r;
    assert(a * a - r * r == k * mi) by (nonlinear_arith)
        requires
            a == q * mi + r,
            k == q * q * mi + 2 * q * r,
    ;
    lemma_mod_congruent_eq(r * r, a * a, k, mi);
}

proof fn lemma_rsa_nat_pow_mul_base_mod(b: nat, e: nat, m: nat)
    requires
        m > 0,
    ensures
        ((spec_nat_pow(b, e) % m) * b) % m == spec_nat_pow(b, e + 1) % m,
{
    assert(spec_nat_pow(b, e + 1) == b * spec_nat_pow(b, e));
    let a = spec_nat_pow(b, e) as int;
    let bi = b as int;
    let mi = m as int;
    let r = (spec_nat_pow(b, e) % m) as int;
    let q = a / mi;
    assert(a == q * mi + r) by (nonlinear_arith)
        requires
            mi > 0,
            q == a / mi,
            r == a % mi,
    ;
    assert(bi * a - r * bi == (q * bi) * mi) by (nonlinear_arith)
        requires
            a == q * mi + r,
    ;
    lemma_mod_congruent_eq(r * bi, bi * a, q * bi, mi);
}

proof fn lemma_rsa_pow32_eq_pow2(k: nat)
    ensures
        spec_pow32(k) == vstd::arithmetic::power2::pow2(32 * k),
    decreases k,
{
    vstd::arithmetic::power2::lemma2_to64();
    if k == 0 {
        assert(spec_pow32(0) == 1);
        assert(vstd::arithmetic::power2::pow2(0) == 1);
    } else {
        lemma_rsa_pow32_eq_pow2((k - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_adds(32, 32 * ((k - 1) as nat));
        assert(32 + 32 * ((k - 1) as nat) == 32 * k);
    }
}

proof fn lemma_rsa_nat_to_be_bytes_len(val: nat, len: nat)
    ensures
        spec_nat_to_be_bytes(val, len).len() == len,
    decreases len,
{
    if len > 0 {
        lemma_rsa_nat_to_be_bytes_len(val / 256, (len - 1) as nat);
    }
}

proof fn lemma_rsa_be_bytes_prefix_bound(b: Seq<u8>, n: nat)
    requires
        n <= b.len(),
    ensures
        spec_be_bytes_prefix(b, n) < vstd::arithmetic::power2::pow2(8 * n),
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n > 0 {
        lemma_rsa_be_bytes_prefix_bound(b, (n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_adds(8 * ((n - 1) as nat), 8);
        assert(8 * ((n - 1) as nat) + 8 == 8 * n);
        let prev = spec_be_bytes_prefix(b, (n - 1) as nat);
        let p = vstd::arithmetic::power2::pow2(8 * ((n - 1) as nat));
        let byte = b[(n - 1) as int] as nat;
        assert(byte < 256);
        assert(prev * 256 + byte < p * 256) by (nonlinear_arith)
            requires
                prev < p,
                byte < 256,
        ;
    }
}

proof fn lemma_rsa_be_bytes_to_nat_roundtrip(b: Seq<u8>, n: nat)
    requires
        n <= b.len(),
    ensures
        spec_nat_to_be_bytes(spec_be_bytes_prefix(b, n), n) == b.subrange(0, n as int),
    decreases n,
{
    if n == 0 {
        assert(spec_nat_to_be_bytes(0, 0) =~= b.subrange(0, 0));
    } else {
        lemma_rsa_be_bytes_to_nat_roundtrip(b, (n - 1) as nat);
        let prev = spec_be_bytes_prefix(b, (n - 1) as nat);
        let byte = b[(n - 1) as int] as nat;
        let val = spec_be_bytes_prefix(b, n);
        assert(val == prev * 256 + byte);
        assert(val / 256 == prev && val % 256 == byte) by (nonlinear_arith)
            requires
                byte < 256,
                val == prev * 256 + byte,
        ;
        assert(((val % 256) as u8) == b[(n - 1) as int]);
        assert(b.subrange(0, (n - 1) as int).push(b[(n - 1) as int]) =~= b.subrange(0, n as int));
    }
}

pub proof fn lemma_rsa_nat_to_be_bytes_roundtrip(val: nat, n: nat)
    requires
        val < vstd::arithmetic::power2::pow2(8 * n),
    ensures
        spec_be_bytes_prefix(spec_nat_to_be_bytes(val, n), n) == val,
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n == 0 {
        assert(vstd::arithmetic::power2::pow2(0) == 1);
        assert(val == 0);
    } else {
        vstd::arithmetic::power2::lemma_pow2_adds(8 * ((n - 1) as nat), 8);
        assert(8 * ((n - 1) as nat) + 8 == 8 * n);
        let p = vstd::arithmetic::power2::pow2(8 * ((n - 1) as nat));
        let q = val / 256;
        let r = val % 256;
        assert(q < p && val == q * 256 + r && r < 256) by (nonlinear_arith)
            requires
                val < p * 256,
                q == val / 256,
                r == val % 256,
        ;
        lemma_rsa_nat_to_be_bytes_roundtrip(q, (n - 1) as nat);
        lemma_rsa_nat_to_be_bytes_len(q, (n - 1) as nat);
        let prev_seq = spec_nat_to_be_bytes(q, (n - 1) as nat);
        let cur_seq = spec_nat_to_be_bytes(val, n);
        assert(cur_seq == prev_seq.push(r as u8));
        lemma_be_bytes_frame(cur_seq, prev_seq, (n - 1) as nat);
        assert((cur_seq[(n - 1) as int] as nat) == r);
    }
}

proof fn lemma_rsa_be_bytes_first_byte_bounds(b: Seq<u8>, k: nat)
    requires
        1 <= k <= b.len(),
    ensures
        (b[0] as nat) * vstd::arithmetic::power2::pow2(8 * ((k - 1) as nat))
            <= spec_be_bytes_prefix(b, k),
        spec_be_bytes_prefix(b, k)
            < ((b[0] as nat) + 1) * vstd::arithmetic::power2::pow2(8 * ((k - 1) as nat)),
    decreases k,
{
    vstd::arithmetic::power2::lemma2_to64();
    if k == 1 {
        assert(spec_be_bytes_prefix(b, 0) == 0);
        assert(spec_be_bytes_prefix(b, 1) == (b[0] as nat));
        assert(vstd::arithmetic::power2::pow2(0) == 1);
        let b0 = b[0] as nat;
        assert(b0 * 1 == b0 && (b0 + 1) * 1 == b0 + 1) by (nonlinear_arith);
    } else {
        lemma_rsa_be_bytes_first_byte_bounds(b, (k - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_adds(8 * ((k - 2) as nat), 8);
        assert(8 * ((k - 2) as nat) + 8 == 8 * ((k - 1) as nat));
        let p_prev = vstd::arithmetic::power2::pow2(8 * ((k - 2) as nat));
        let p_cur = vstd::arithmetic::power2::pow2(8 * ((k - 1) as nat));
        let prev = spec_be_bytes_prefix(b, (k - 1) as nat);
        let byte = b[(k - 1) as int] as nat;
        let b0 = b[0] as nat;
        assert(b0 * p_cur <= prev * 256 + byte && prev * 256 + byte < (b0 + 1) * p_cur)
            by (nonlinear_arith)
            requires
                p_cur == p_prev * 256,
                b0 * p_prev <= prev,
                prev < (b0 + 1) * p_prev,
                byte < 256,
        ;
    }
}

proof fn lemma_rsa_be_bytes_msb_iff(b: Seq<u8>, len: nat)
    requires
        1 <= len == b.len(),
    ensures
        ((b[0] & 0x80u8) != 0u8)
            <==> (spec_be_bytes_prefix(b, len)
                >= vstd::arithmetic::power2::pow2((8 * len - 1) as nat)),
{
    vstd::arithmetic::power2::lemma2_to64();
    lemma_rsa_be_bytes_first_byte_bounds(b, len);
    vstd::arithmetic::power2::lemma_pow2_adds(8 * ((len - 1) as nat), 7);
    vstd::arithmetic::power2::lemma_pow2_pos(8 * ((len - 1) as nat));
    assert(8 * ((len - 1) as nat) + 7 == ((8 * len - 1) as nat));
    let p = vstd::arithmetic::power2::pow2(8 * ((len - 1) as nat));
    let thresh = vstd::arithmetic::power2::pow2((8 * len - 1) as nat);
    assert(thresh == p * 128);
    let b0 = b[0];
    assert(((b0 & 0x80u8) != 0u8) <==> (b0 >= 128u8)) by (bit_vector);
    let b0_n = b0 as nat;
    let val = spec_be_bytes_prefix(b, len);
    if b0 >= 128u8 {
        assert(val >= p * 128) by (nonlinear_arith)
            requires
                b0_n >= 128,
                b0_n * p <= val,
        ;
    } else {
        assert(val < p * 128) by (nonlinear_arith)
            requires
                b0_n < 128,
                p >= 1,
                val < (b0_n + 1) * p,
        ;
    }
}

proof fn lemma_rsa_be_bytes_lsb_odd_iff(b: Seq<u8>, len: nat)
    requires
        1 <= len == b.len(),
    ensures
        ((b[(len - 1) as int] & 1u8) != 0u8) <==> (spec_be_bytes_prefix(b, len) % 2 == 1),
{
    let last = b[(len - 1) as int];
    assert(((last & 1u8) != 0u8) <==> (last % 2u8 == 1u8)) by (bit_vector);
    let prev = spec_be_bytes_prefix(b, (len - 1) as nat);
    let last_n = last as nat;
    let val = spec_be_bytes_prefix(b, len);
    assert(val == prev * 256 + last_n);
    assert(val % 2 == last_n % 2) by (nonlinear_arith)
        requires
            val == prev * 256 + last_n,
    ;
}

proof fn lemma_rsa_be_bytes_prefix_mono_strict(a: Seq<u8>, b: Seq<u8>, m: nat, n: nat)
    requires
        m <= n,
        n <= a.len(),
        n <= b.len(),
        spec_be_bytes_prefix(a, m) < spec_be_bytes_prefix(b, m),
    ensures
        spec_be_bytes_prefix(a, n) < spec_be_bytes_prefix(b, n),
    decreases n - m,
{
    if n > m {
        lemma_rsa_be_bytes_prefix_mono_strict(a, b, m, (n - 1) as nat);
        let pa = spec_be_bytes_prefix(a, (n - 1) as nat);
        let pb = spec_be_bytes_prefix(b, (n - 1) as nat);
        let ba = a[(n - 1) as int] as nat;
        let bb = b[(n - 1) as int] as nat;
        assert(pa * 256 + ba < pb * 256 + bb) by (nonlinear_arith)
            requires
                pa < pb,
                ba < 256,
        ;
    }
}

proof fn lemma_rsa_u256_prefix_drop_low(limbs: Seq<u32>, k: nat)
    requires
        1 <= k <= limbs.len(),
    ensures
        spec_u256_prefix(limbs, k)
            == (limbs[0] as nat)
                + 0x1_0000_0000
                    * spec_u256_prefix(limbs.subrange(1, limbs.len() as int), (k - 1) as nat),
    decreases k,
{
    let tail = limbs.subrange(1, limbs.len() as int);
    if k == 1 {
        assert(spec_u256_prefix(limbs, 0) == 0);
        assert(spec_pow32(0) == 1);
        assert(spec_u256_prefix(tail, 0) == 0);
        assert((limbs[0] as nat) * 1 == (limbs[0] as nat)) by (nonlinear_arith);
    } else {
        lemma_rsa_u256_prefix_drop_low(limbs, (k - 1) as nat);
        lemma_u256_prefix_step(limbs, (k - 1) as nat);
        lemma_u256_prefix_step(tail, (k - 2) as nat);
        assert(tail[(k - 2) as int] == limbs[(k - 1) as int]);
        let p_km2 = spec_pow32((k - 2) as nat);
        let p_km1 = spec_pow32((k - 1) as nat);
        assert(p_km1 == 0x1_0000_0000 * p_km2);
        let t_prev = spec_u256_prefix(tail, (k - 2) as nat);
        let hi_n = limbs[(k - 1) as int] as nat;
        assert(
            0x1_0000_0000 * t_prev + hi_n * p_km1
                == 0x1_0000_0000 * (t_prev + hi_n * p_km2)
        ) by (nonlinear_arith)
            requires
                p_km1 == 0x1_0000_0000 * p_km2,
        ;
    }
}

proof fn lemma_rsa_u256_prefix_mod2(limbs: Seq<u32>, k: nat)
    requires
        1 <= k <= limbs.len(),
    ensures
        spec_u256_prefix(limbs, k) % 2 == (limbs[0] as nat) % 2,
{
    lemma_rsa_u256_prefix_drop_low(limbs, k);
    let tail_val = spec_u256_prefix(limbs.subrange(1, limbs.len() as int), (k - 1) as nat);
    let l0 = limbs[0] as nat;
    assert((l0 + 0x1_0000_0000 * tail_val) % 2 == l0 % 2) by (nonlinear_arith);
}

proof fn lemma_rsa_limbs_be_bytes_eq(limbs: Seq<u32>, bytes: Seq<u8>, k: nat)
    requires
        k <= limbs.len(),
        4 * k <= bytes.len(),
        forall|j: int|
            0 <= j < k
                ==> (#[trigger] limbs[(k - 1 - j) as int] as nat)
                    == (bytes[j * 4] as nat) * 0x100_0000
                        + (bytes[j * 4 + 1] as nat) * 0x1_0000
                        + (bytes[j * 4 + 2] as nat) * 0x100
                        + (bytes[j * 4 + 3] as nat),
    ensures
        spec_u256_prefix(limbs, k) == spec_be_bytes_prefix(bytes, 4 * k),
    decreases k,
{
    if k == 0 {
        assert(spec_u256_prefix(limbs, 0) == 0);
        assert(spec_be_bytes_prefix(bytes, 0) == 0);
    } else {
        let tail = limbs.subrange(1, limbs.len() as int);
        assert forall|j: int| 0 <= j < (k - 1) as int implies
            (#[trigger] tail[((k - 1) - 1 - j) as int] as nat)
                == (bytes[j * 4] as nat) * 0x100_0000
                    + (bytes[j * 4 + 1] as nat) * 0x1_0000
                    + (bytes[j * 4 + 2] as nat) * 0x100
                    + (bytes[j * 4 + 3] as nat)
        by {
            assert(tail[((k - 1) - 1 - j) as int] == limbs[(k - 1 - j) as int]);
        }
        lemma_rsa_limbs_be_bytes_eq(tail, bytes, (k - 1) as nat);
        lemma_rsa_u256_prefix_drop_low(limbs, k);
        let off = (4 * ((k - 1) as nat)) as nat;
        lemma_be_bytes_word_step(bytes, off);
        assert(off + 4 == 4 * k);
        let j_last = (k - 1) as int;
        assert((limbs[0] as nat) == (limbs[(k - 1 - j_last) as int] as nat));
    }
}

proof fn lemma_nr_quad_step(m0: u32, inv: u32, d: int, k_div: int)
    requires
        d > 0,
        k_div > 0,
        (d * d) * k_div == 0x1_0000_0000,
        (((m0 as int) * (inv as int) - 1) % d) == 0,
    ensures
        (((m0 as int) * (spec_nr_step_u32(m0, inv) as int) - 1) % (d * d)) == 0,
{
    let w: int = 0x1_0000_0000;
    let m = m0 as int;
    let x = inv as int;
    let p_n: nat = ((m0 as nat) * (inv as nat)) % 0x1_0000_0000;
    let t_n: nat = ((2 + 0x1_0000_0000 - p_n) as nat) % 0x1_0000_0000;
    let nx_n: nat = ((inv as nat) * t_n) % 0x1_0000_0000;
    assert((spec_nr_step_u32(m0, inv) as int) == (nx_n as int));
    let p = p_n as int;
    let t = t_n as int;
    let nx = nx_n as int;
    let d2 = d * d;

    let q0 = (m * x - 1) / d;
    assert(m * x == q0 * d + 1) by (nonlinear_arith)
        requires
            d > 0,
            (m * x - 1) % d == 0,
            q0 == (m * x - 1) / d,
    ;
    let qp = (m * x) / w;
    assert(m * x == qp * w + p) by (nonlinear_arith)
        requires
            w == 0x1_0000_0000,
            qp == (m * x) / w,
            p == (m * x) % w,
    ;
    let qt = (2 + w - p) / w;
    assert(2 + w - p == qt * w + t) by (nonlinear_arith)
        requires
            w == 0x1_0000_0000,
            qt == (2 + w - p) / w,
            t == (2 + w - p) % w,
    ;
    let qn = (x * t) / w;
    assert(x * t == qn * w + nx) by (nonlinear_arith)
        requires
            w == 0x1_0000_0000,
            qn == (x * t) / w,
            nx == (x * t) % w,
    ;
    let mx = m * x;
    let c_w = qp + 1 - qt;
    assert(t == 2 - mx + c_w * w) by (nonlinear_arith)
        requires
            mx == qp * w + p,
            2 + w - p == qt * w + t,
            c_w == qp + 1 - qt,
    ;
    assert(m * (x * t) == mx * t) by (nonlinear_arith)
        requires
            mx == m * x,
    ;
    assert(m * (qn * w + nx) == (m * qn) * w + m * nx) by (nonlinear_arith);
    assert(mx * t == mx * (2 - mx) + (mx * c_w) * w) by (nonlinear_arith)
        requires
            t == 2 - mx + c_w * w,
    ;
    assert((mx * c_w) * w - (m * qn) * w == (mx * c_w - m * qn) * w) by (nonlinear_arith);
    assert(m * nx - 1 == mx * (2 - mx) - 1 + (mx * c_w - m * qn) * w);
    assert(mx * (2 - mx) - 1 == -(q0 * q0) * d2) by (nonlinear_arith)
        requires
            mx == q0 * d + 1,
            d2 == d * d,
    ;
    let c_d2 = -(q0 * q0) + (mx * c_w - m * qn) * k_div;
    assert(m * nx - 1 == c_d2 * d2) by (nonlinear_arith)
        requires
            m * nx - 1 == mx * (2 - mx) - 1 + (mx * c_w - m * qn) * w,
            mx * (2 - mx) - 1 == -(q0 * q0) * d2,
            d2 * k_div == w,
            c_d2 == -(q0 * q0) + (mx * c_w - m * qn) * k_div,
    ;
    assert(d2 > 0) by (nonlinear_arith)
        requires
            d > 0,
            d2 == d * d,
    ;
    lemma_mod_congruent_eq(0, m * nx - 1, c_d2, d2);
    lemma_mod_small_int(0, d2);
}

proof fn lemma_rsa_nr_inv_odd_u32(m0: u32)
    requires
        (m0 as nat) % 2 == 1,
    ensures
        ({
            let inv5 = spec_nr_inv_iter(m0, 5) as nat;
            let neg_inv5: nat = ((0x1_0000_0000 - inv5) as nat) % 0x1_0000_0000;
            ((m0 as nat) * neg_inv5) % 0x1_0000_0000 == 0xffff_ffff
        }),
{
    let i0 = spec_nr_inv_iter(m0, 0);
    let i1 = spec_nr_inv_iter(m0, 1);
    let i2 = spec_nr_inv_iter(m0, 2);
    let i3 = spec_nr_inv_iter(m0, 3);
    let i4 = spec_nr_inv_iter(m0, 4);
    let i5 = spec_nr_inv_iter(m0, 5);
    assert(i0 == 1u32);
    let m = m0 as int;
    assert(((m * (i0 as int) - 1) % 2) == 0) by (nonlinear_arith)
        requires
            m % 2 == 1,
            i0 == 1u32,
    ;
    lemma_nr_quad_step(m0, i0, 2, 0x4000_0000);
    lemma_nr_quad_step(m0, i1, 4, 0x1000_0000);
    lemma_nr_quad_step(m0, i2, 16, 0x100_0000);
    lemma_nr_quad_step(m0, i3, 256, 0x1_0000);
    lemma_nr_quad_step(m0, i4, 65536, 1);
    let w: int = 0x1_0000_0000;
    assert(65536int * 65536int == w);
    let x5 = i5 as int;
    assert((m * x5 - 1) % w == 0);
    assert(x5 > 0) by (nonlinear_arith)
        requires
            x5 >= 0,
            w == 0x1_0000_0000,
            (m * x5 - 1) % w == 0,
    ;
    let neg_x5 = w - x5;
    let inv5 = i5 as nat;
    let neg_inv5: nat = ((0x1_0000_0000 - inv5) as nat) % 0x1_0000_0000;
    assert((neg_inv5 as int) == neg_x5) by (nonlinear_arith)
        requires
            w == 0x1_0000_0000,
            0 < x5 < w,
            inv5 == (x5 as nat),
            neg_x5 == w - x5,
            neg_inv5 == ((0x1_0000_0000 - inv5) as nat) % 0x1_0000_0000,
    ;
    let q5 = (m * x5 - 1) / w;
    assert(m * x5 == q5 * w + 1) by (nonlinear_arith)
        requires
            w == 0x1_0000_0000,
            (m * x5 - 1) % w == 0,
            q5 == (m * x5 - 1) / w,
    ;
    assert(m * neg_x5 == (m - q5 - 1) * w + 0xffff_ffff) by (nonlinear_arith)
        requires
            w == 0x1_0000_0000,
            neg_x5 == w - x5,
            m * x5 == q5 * w + 1,
    ;
    lemma_mod_congruent_eq(0xffff_ffff, m * neg_x5, m - q5 - 1, w);
    lemma_mod_small_int(0xffff_ffff, w);
}

proof fn lemma_rsa_sq_invertible_mod_m(p: nat, u: nat, k: nat, m: nat) -> (res: (nat, nat))
    requires
        p * u == k * m + 1,
    ensures
        (p * p) * res.0 == res.1 * m + 1,
{
    let u2 = u * u;
    let pu = p * u;
    let p_u2 = p * u2;
    let k2 = k * k * m + 2 * k;
    assert(pu * u == p_u2) by (nonlinear_arith)
        requires
            pu == p * u,
            u2 == u * u,
            p_u2 == p * u2,
    ;
    assert((p * p) * u2 == pu * pu) by (nonlinear_arith)
        requires
            pu == p * u,
            pu * u == p_u2,
            p_u2 == p * u2,
    ;
    assert((k * m + 1) * (k * m + 1) == k2 * m + 1) by (nonlinear_arith)
        requires
            k2 == k * k * m + 2 * k,
    ;
    (u2, k2)
}

proof fn lemma_rsa_pow32_invertible_mod_odd(m: nat, limbs: nat) -> (res: (nat, nat))
    requires
        m > 1,
        m % 2 == 1,
    ensures
        spec_pow32(limbs) * res.0 == res.1 * m + 1,
    decreases limbs,
{
    if limbs == 0 {
        assert(spec_pow32(0) == 1);
        assert(1nat * 1nat == 0nat * m + 1);
        (1nat, 0nat)
    } else {
        let (u_prev, k_prev) = lemma_rsa_pow32_invertible_mod_odd(m, (limbs - 1) as nat);
        let u0: nat = (m + 1) / 2;
        assert(2 * u0 == 1 * m + 1) by (nonlinear_arith)
            requires
                m % 2 == 1,
                u0 == (m + 1) / 2,
        ;
        let (u1, k1) = lemma_rsa_sq_invertible_mod_m(2, u0, 1, m);
        let (u2, k2) = lemma_rsa_sq_invertible_mod_m(4, u1, k1, m);
        let (u3, k3) = lemma_rsa_sq_invertible_mod_m(16, u2, k2, m);
        let (u4, k4) = lemma_rsa_sq_invertible_mod_m(256, u3, k3, m);
        let (u5, k5) = lemma_rsa_sq_invertible_mod_m(65536, u4, k4, m);
        assert(65536nat * 65536nat == 0x1_0000_0000nat) by (compute_only);
        let p_prev = spec_pow32((limbs - 1) as nat);
        let u_out = u5 * u_prev;
        let k_out = k5 * k_prev * m + k5 + k_prev;
        assert((0x1_0000_0000nat * p_prev) * u_out == (0x1_0000_0000nat * u5) * (p_prev * u_prev))
            by (nonlinear_arith)
            requires
                u_out == u5 * u_prev,
        ;
        assert((k5 * m + 1) * (k_prev * m + 1) == k_out * m + 1) by (nonlinear_arith)
            requires
                k_out == k5 * k_prev * m + k5 + k_prev,
        ;
        (u_out, k_out)
    }
}

proof fn lemma_rsa_mont_domain_mul_eval(
    x: nat,
    y: nat,
    am: nat,
    bm: nat,
    out: nat,
    r: nat,
    rinv: nat,
    k: nat,
    m: nat,
)
    requires
        m > 0,
        out < m,
        am == (x * r) % m,
        bm == (y * r) % m,
        r * rinv == k * m + 1,
        (out * r) % m == (am * bm) % m,
    ensures
        out == (((x * y) % m) * r) % m,
{
    let xy_mod: nat = (x * y) % m;
    let target: nat = (xy_mod * r) % m;
    let mi = m as int;
    let xi = x as int;
    let yi = y as int;
    let ami = am as int;
    let bmi = bm as int;
    let ri = r as int;
    let xyi = xy_mod as int;
    let ti = target as int;
    assert(0 <= ti < mi) by (nonlinear_arith)
        requires
            mi > 0,
            ti == (xyi * ri) % mi,
    ;
    let qx = (xi * ri) / mi;
    let qy = (yi * ri) / mi;
    let qxy = (xi * yi) / mi;
    let qt = (xyi * ri) / mi;
    assert(xi * ri == qx * mi + ami) by (nonlinear_arith)
        requires
            mi > 0,
            qx == (xi * ri) / mi,
            ami == (xi * ri) % mi,
    ;
    assert(yi * ri == qy * mi + bmi) by (nonlinear_arith)
        requires
            mi > 0,
            qy == (yi * ri) / mi,
            bmi == (yi * ri) % mi,
    ;
    assert(xi * yi == qxy * mi + xyi) by (nonlinear_arith)
        requires
            mi > 0,
            qxy == (xi * yi) / mi,
            xyi == (xi * yi) % mi,
    ;
    assert(xyi * ri == qt * mi + ti) by (nonlinear_arith)
        requires
            mi > 0,
            qt == (xyi * ri) / mi,
            ti == (xyi * ri) % mi,
    ;
    let yr = yi * ri;
    let xyr = (xi * yi) * ri;
    let xyr2 = xyr * ri;
    assert((xi * ri) * yr == xyr2) by (nonlinear_arith)
        requires
            yr == yi * ri,
            xyr == (xi * yi) * ri,
            xyr2 == xyr * ri,
    ;
    assert(xyr == qxy * ri * mi + xyi * ri) by (nonlinear_arith)
        requires
            xyr == (xi * yi) * ri,
            xi * yi == qxy * mi + xyi,
    ;
    assert(xyr2 == qxy * ri * ri * mi + (xyi * ri) * ri) by (nonlinear_arith)
        requires
            xyr2 == xyr * ri,
            xyr == qxy * ri * mi + xyi * ri,
    ;
    assert((xyi * ri) * ri == qt * ri * mi + ti * ri) by (nonlinear_arith)
        requires
            xyi * ri == qt * mi + ti,
    ;
    assert((xi * ri) * yr == qx * yr * mi + ami * yr) by (nonlinear_arith)
        requires
            xi * ri == qx * mi + ami,
    ;
    assert(ami * yr == ami * qy * mi + ami * bmi) by (nonlinear_arith)
        requires
            yr == qy * mi + bmi,
    ;
    let kw = qx * yr + ami * qy - qxy * ri * ri - qt * ri;
    assert(kw * mi == qx * yr * mi + ami * qy * mi - qxy * ri * ri * mi - qt * ri * mi)
        by (nonlinear_arith)
        requires
            kw == qx * yr + ami * qy - qxy * ri * ri - qt * ri,
    ;
    assert(ti * ri - ami * bmi == kw * mi);
    lemma_mod_congruent_eq(ami * bmi, ti * ri, kw, mi);
    lemma_cancel_r_mod(out, target, r, rinv, k, m);
}

#[inline]
pub fn wrapping_mul_u32(a: u32, b: u32) -> (lo: u32)
    ensures
        lo == mul(a, b),
        (lo as nat) == ((a as nat) * (b as nat)) % 0x1_0000_0000,
{
    let (lo, _hi) = split_u64_lo_hi(mul_u32_to_u64(a, b));
    proof {
        let lo_n = lo as nat;
        let hi_n = _hi as nat;
        let prod_n = (a as nat) * (b as nat);
        assert(lo_n == prod_n % 0x1_0000_0000) by (nonlinear_arith)
            requires
                lo_n < 0x1_0000_0000,
                lo_n + hi_n * 0x1_0000_0000 == prod_n,
        ;
        assert(lo == mul(a, b)) by (bit_vector)
            requires
                (lo as u64) == mul(a as u64, b as u64) % 0x1_0000_0000u64,
        ;
    }
    lo
}

#[inline]
pub fn wrapping_sub_u32(a: u32, b: u32) -> (lo: u32)
    ensures
        lo == sub(a, b),
        (lo as nat) == ((a as nat) + 0x1_0000_0000 - (b as nat)) % 0x1_0000_0000,
{
    let d: u64 = (a as u64) + 0x1_0000_0000u64 - (b as u64);
    let (lo, _hi) = split_u64_lo_hi(d);
    proof {
        let lo_n = lo as nat;
        let hi_n = _hi as nat;
        let d_n = d as nat;
        assert(lo_n == d_n % 0x1_0000_0000) by (nonlinear_arith)
            requires
                lo_n < 0x1_0000_0000,
                lo_n + hi_n * 0x1_0000_0000 == d_n,
        ;
        assert(lo == sub(a, b)) by (bit_vector)
            requires
                d == sub(add(a as u64, 0x1_0000_0000u64), b as u64),
                (lo as u64) == d % 0x1_0000_0000u64,
        ;
    }
    lo
}

pub fn rsa_add_raw(a: &U4096, b: &U4096, k: usize) -> (res: (U4096, u64))
    requires
        1 <= k <= 128,
    ensures
        res.1 <= 1,
        spec_u256_prefix(res.0@, k as nat) + (res.1 as nat) * spec_pow32(k as nat)
            == spec_u256_prefix(a@, k as nat) + spec_u256_prefix(b@, k as nat),
{
    let mut out = [0u32; 128];
    let mut carry: u64 = 0;
    let mut i: usize = 0;
    while i < k
        invariant
            0 <= i <= k,
            1 <= k <= 128,
            carry <= 1,
            spec_u256_prefix(out@, i as nat) + (carry as nat) * spec_pow32(i as nat)
                == spec_u256_prefix(a@, i as nat) + spec_u256_prefix(b@, i as nat),
        decreases k - i,
    {
        let ghost prev_out = out@;
        let ghost prev_c = carry;
        let s: u64 = (a[i] as u64) + (b[i] as u64) + carry;
        let (lo, hi) = split_u64_lo_hi(s);
        assert(hi <= 1u64) by (nonlinear_arith)
            requires
                s <= 0x1_ffff_ffffu64,
                (lo as nat) + (hi as nat) * 0x1_0000_0000 == (s as nat),
        ;
        out[i] = lo;
        carry = hi;
        proof {
            lemma_u256_prefix_frame(prev_out, out@, i as nat);
            lemma_u256_prefix_step(out@, i as nat);
            lemma_u256_prefix_step(a@, i as nat);
            lemma_u256_prefix_step(b@, i as nat);
            let p = spec_pow32(i as nat);
            let p_next = spec_pow32((i + 1) as nat);
            assert(p_next == 0x1_0000_0000 * p);
            let lo_n = lo as nat;
            let hi_n = hi as nat;
            let ai_n = a@[i as int] as nat;
            let bi_n = b@[i as int] as nat;
            let pc_n = prev_c as nat;
            assert(lo_n * p + hi_n * p_next == ai_n * p + bi_n * p + pc_n * p)
                by (nonlinear_arith)
                requires
                    lo_n + hi_n * 0x1_0000_0000 == ai_n + bi_n + pc_n,
                    p_next == 0x1_0000_0000 * p,
            ;
        }
        i += 1;
    }
    (out, carry)
}

pub fn rsa_sub_raw(a: &U4096, b: &U4096, k: usize) -> (res: (U4096, u64))
    requires
        1 <= k <= 128,
    ensures
        res.1 <= 1,
        spec_u256_prefix(res.0@, k as nat) + spec_u256_prefix(b@, k as nat)
            == spec_u256_prefix(a@, k as nat) + (res.1 as nat) * spec_pow32(k as nat),
        (res.1 == 0) <==> (spec_u256_prefix(a@, k as nat) >= spec_u256_prefix(b@, k as nat)),
{
    let mut out = [0u32; 128];
    let mut borrow: u64 = 0;
    let mut i: usize = 0;
    while i < k
        invariant
            0 <= i <= k,
            1 <= k <= 128,
            borrow <= 1,
            spec_u256_prefix(out@, i as nat) + spec_u256_prefix(b@, i as nat)
                == spec_u256_prefix(a@, i as nat) + (borrow as nat) * spec_pow32(i as nat),
        decreases k - i,
    {
        let ghost prev_out = out@;
        let ghost prev_b = borrow;
        let lhs: u64 = (a[i] as u64) + 0x1_0000_0000u64;
        let rhs: u64 = (b[i] as u64) + borrow;
        let d: u64 = lhs - rhs;
        let (lo, hi) = split_u64_lo_hi(d);
        assert(hi <= 1u64) by (nonlinear_arith)
            requires
                d <= 0x1_ffff_ffffu64,
                (lo as nat) + (hi as nat) * 0x1_0000_0000 == (d as nat),
        ;
        out[i] = lo;
        borrow = 1u64 - hi;
        proof {
            lemma_u256_prefix_frame(prev_out, out@, i as nat);
            lemma_u256_prefix_step(out@, i as nat);
            lemma_u256_prefix_step(a@, i as nat);
            lemma_u256_prefix_step(b@, i as nat);
            let p = spec_pow32(i as nat);
            let p_next = spec_pow32((i + 1) as nat);
            assert(p_next == 0x1_0000_0000 * p);
            let lo_n = lo as nat;
            let nb_n = borrow as nat;
            let ai_n = a@[i as int] as nat;
            let bi_n = b@[i as int] as nat;
            let pb_n = prev_b as nat;
            let hi_n = hi as nat;
            assert(lo_n + (1 - nb_n) * 0x1_0000_0000 + bi_n + pb_n == ai_n + 0x1_0000_0000)
                by (nonlinear_arith)
                requires
                    nb_n == 1 - hi_n,
                    hi_n <= 1,
                    lo_n + hi_n * 0x1_0000_0000 == (ai_n + 0x1_0000_0000) - (bi_n + pb_n),
                    bi_n + pb_n <= 0x1_0000_0000,
            ;
            assert(lo_n * p + bi_n * p + pb_n * p == ai_n * p + nb_n * p_next)
                by (nonlinear_arith)
                requires
                    lo_n + (1 - nb_n) * 0x1_0000_0000 + bi_n + pb_n == ai_n + 0x1_0000_0000,
                    nb_n <= 1,
                    p_next == 0x1_0000_0000 * p,
            ;
        }
        i += 1;
    }
    proof {
        lemma_u256_prefix_bound(out@, k as nat);
        lemma_u256_prefix_bound(a@, k as nat);
        lemma_u256_prefix_bound(b@, k as nat);
        let rk = spec_pow32(k as nat);
        assert(0nat * rk == 0 && 1nat * rk == rk);
    }
    (out, borrow)
}

pub fn rsa_add_mod(a: &U4096, b: &U4096, m: &U4096, k: usize) -> (out: U4096)
    requires
        1 <= k <= 128,
    ensures
        (spec_u256_prefix(m@, k as nat) > 0
            && spec_u256_prefix(a@, k as nat) < spec_u256_prefix(m@, k as nat)
            && spec_u256_prefix(b@, k as nat) < spec_u256_prefix(m@, k as nat))
            ==> (spec_u256_prefix(out@, k as nat) < spec_u256_prefix(m@, k as nat)
                && spec_u256_prefix(out@, k as nat)
                    == (spec_u256_prefix(a@, k as nat) + spec_u256_prefix(b@, k as nat))
                        % spec_u256_prefix(m@, k as nat)),
{
    let (sum, carry) = rsa_add_raw(a, b, k);
    let (diff, borrow) = rsa_sub_raw(&sum, m, k);
    if carry != 0 || borrow == 0 {
        proof {
            lemma_u256_prefix_bound(m@, k as nat);
            let av = spec_u256_prefix(a@, k as nat) as int;
            let bv = spec_u256_prefix(b@, k as nat) as int;
            let mv = spec_u256_prefix(m@, k as nat) as int;
            let sv = spec_u256_prefix(sum@, k as nat) as int;
            let dv = spec_u256_prefix(diff@, k as nat) as int;
            let rk = spec_pow32(k as nat);
            let p = rk as int;
            if mv > 0 && av < mv && bv < mv {
                if carry == 0 {
                    assert(borrow == 0 && sv == av + bv && dv == av + bv - mv);
                } else {
                    assert(carry == 1);
                    assert((1 as nat) * rk == rk);
                    assert(sv == av + bv - p && borrow == 1 && dv == av + bv - mv);
                }
                lemma_mod_small_int(av + bv - mv, mv);
                lemma_mod_congruent_eq(av + bv - mv, av + bv, 1, mv);
            }
        }
        diff
    } else {
        proof {
            let av = spec_u256_prefix(a@, k as nat) as int;
            let bv = spec_u256_prefix(b@, k as nat) as int;
            let mv = spec_u256_prefix(m@, k as nat) as int;
            let sv = spec_u256_prefix(sum@, k as nat) as int;
            if mv > 0 && av < mv && bv < mv {
                assert(carry == 0 && borrow == 1 && sv == av + bv && av + bv < mv);
                lemma_mod_small_int(av + bv, mv);
            }
        }
        sum
    }
}

/// `k`-limb CIOS Montgomery multiplication `(a * b * 2^(-32*k)) mod m` for `64 <= k <= 128`.
#[verifier::rlimit(30)]
pub fn rsa_mont_mul(a: &U4096, b: &U4096, m: &U4096, m0_inv: u32, k: usize) -> (out: U4096)
    requires
        64 <= k <= 128,
    ensures
        (spec_rsa_mont_params_ok(m, m0_inv, k as nat)
            && spec_u256_prefix(b@, k as nat) < spec_u256_prefix(m@, k as nat))
            ==> (spec_u256_prefix(out@, k as nat) < spec_u256_prefix(m@, k as nat)
                && (spec_u256_prefix(out@, k as nat) * spec_pow32(k as nat))
                    % spec_u256_prefix(m@, k as nat)
                    == (spec_u256_prefix(a@, k as nat) * spec_u256_prefix(b@, k as nat))
                        % spec_u256_prefix(m@, k as nat)),
{
    let mut t: U4096 = [0u32; 128];
    let mut t_hi: u64 = 0;
    let ghost mut k_acc: nat = 0;
    proof {
        lemma_u256_prefix_zero_iff(t@, k as nat);
        assert(spec_u256_prefix(t@, k as nat) == 0);
        assert(spec_pow32(0) == 1);
        assert(spec_u256_prefix(a@, 0) == 0);
        assert(0nat * spec_pow32(k as nat) == 0);
        assert(0nat * spec_u256_prefix(b@, k as nat) == 0);
        assert(0nat * spec_u256_prefix(m@, k as nat) == 0);
    }
    let mut i: usize = 0;
    while i < k
        invariant
            0 <= i <= k,
            64 <= k <= 128,
            t_hi <= 2,
            (spec_rsa_mont_params_ok(m, m0_inv, k as nat)
                && spec_u256_prefix(b@, k as nat) < spec_u256_prefix(m@, k as nat))
                ==> (t_hi <= 1
                    && spec_u256_prefix(t@, k as nat) + (t_hi as nat) * spec_pow32(k as nat)
                        < 2 * spec_u256_prefix(m@, k as nat)
                    && (spec_u256_prefix(t@, k as nat) + (t_hi as nat) * spec_pow32(k as nat))
                        * spec_pow32(i as nat)
                        == spec_u256_prefix(a@, i as nat) * spec_u256_prefix(b@, k as nat)
                            + k_acc * spec_u256_prefix(m@, k as nat)),
        decreases k - i,
    {
        let ai: u32 = a[i];
        let mut s: U4096 = [0u32; 128];
        let mut carry1: u64 = 0;
        proof {
            assert(spec_u256_prefix(s@, 0) == 0);
            assert(spec_u256_prefix(t@, 0) == 0);
            assert(spec_u256_prefix(b@, 0) == 0);
            assert(spec_pow32(0) == 1);
            assert((ai as nat) * 0 == 0);
        }
        let mut j: usize = 0;
        while j < k
            invariant
                0 <= j <= k,
                64 <= k <= 128,
                carry1 <= 0xffff_ffffu64,
                spec_u256_prefix(s@, j as nat) + (carry1 as nat) * spec_pow32(j as nat)
                    == spec_u256_prefix(t@, j as nat)
                        + (ai as nat) * spec_u256_prefix(b@, j as nat),
            decreases k - j,
        {
            let ghost prev_s = s@;
            let ghost prev_c = carry1;
            let prod: u64 = mul_u32_to_u64(ai, b[j]);
            let acc1: u64 = (t[j] as u64) + prod + carry1;
            let (sj, next_c1) = split_u64_lo_hi(acc1);
            s[j] = sj;
            carry1 = next_c1;
            proof {
                lemma_u256_prefix_frame(prev_s, s@, j as nat);
                lemma_u256_prefix_step(s@, j as nat);
                lemma_u256_prefix_step(t@, j as nat);
                lemma_u256_prefix_step(b@, j as nat);
                let p = spec_pow32(j as nat);
                let p_next = spec_pow32((j + 1) as nat);
                assert(p_next == 0x1_0000_0000 * p);
                let sj_n = sj as nat;
                let cn = carry1 as nat;
                let tj_n = t@[j as int] as nat;
                let ai_n = ai as nat;
                let bj_n = b@[j as int] as nat;
                let pc_n = prev_c as nat;
                assert(sj_n * p + cn * p_next == tj_n * p + ai_n * (bj_n * p) + pc_n * p)
                    by (nonlinear_arith)
                    requires
                        sj_n + cn * 0x1_0000_0000 == tj_n + ai_n * bj_n + pc_n,
                        p_next == 0x1_0000_0000 * p,
                ;
                let ai_b_prev = ai_n * spec_u256_prefix(b@, j as nat);
                assert(
                    ai_n * spec_u256_prefix(b@, (j + 1) as nat) == ai_b_prev + ai_n * (bj_n * p)
                ) by (nonlinear_arith)
                    requires
                        spec_u256_prefix(b@, (j + 1) as nat)
                            == spec_u256_prefix(b@, j as nat) + bj_n * p,
                        ai_b_prev == ai_n * spec_u256_prefix(b@, j as nat),
                ;
            }
            j += 1;
        }
        let s_hi: u64 = t_hi + carry1;

        let q: u32 = wrapping_mul_u32(s[0], m0_inv);
        let prod0: u64 = mul_u32_to_u64(q, m[0]);
        let acc0: u64 = (s[0] as u64) + prod0;
        let (_rem0, mut carry2) = split_u64_lo_hi(acc0);
        let ghost c2_init: u64 = carry2;

        let mut t_next: U4096 = [0u32; 128];
        proof {
            lemma_u256_prefix_step(s@, 0);
            lemma_u256_prefix_step(m@, 0);
            assert(spec_u256_prefix(t_next@, 0) == 0);
            assert(spec_u256_prefix(s@, 0) == 0);
            assert(spec_u256_prefix(m@, 0) == 0);
            assert(spec_pow32(0) == 1);
            assert((s@[0] as nat) * 1 == (s@[0] as nat)) by (nonlinear_arith);
            assert((m@[0] as nat) * 1 == (m@[0] as nat)) by (nonlinear_arith);
            assert(0x1_0000_0000nat * 0 == 0) by (nonlinear_arith);
            assert(spec_u256_prefix(s@, 1) == (s@[0] as nat));
            assert(spec_u256_prefix(m@, 1) == (m@[0] as nat));
            assert(spec_pow32(1) == 0x1_0000_0000);
        }
        let mut idx: usize = 1;
        while idx < k
            invariant
                1 <= idx <= k,
                64 <= k <= 128,
                carry2 <= 0xffff_ffffu64,
                (_rem0 as nat)
                    + 0x1_0000_0000 * spec_u256_prefix(t_next@, (idx - 1) as nat)
                    + (carry2 as nat) * spec_pow32(idx as nat)
                    == spec_u256_prefix(s@, idx as nat)
                        + (q as nat) * spec_u256_prefix(m@, idx as nat),
            decreases k - idx,
        {
            let ghost prev_tn = t_next@;
            let ghost prev_c2 = carry2;
            let prodk: u64 = mul_u32_to_u64(q, m[idx]);
            let acc2: u64 = (s[idx] as u64) + prodk + carry2;
            let (t_lo, next_c2) = split_u64_lo_hi(acc2);
            t_next[idx - 1] = t_lo;
            carry2 = next_c2;
            proof {
                lemma_u256_prefix_frame(prev_tn, t_next@, (idx - 1) as nat);
                lemma_u256_prefix_step(t_next@, (idx - 1) as nat);
                lemma_u256_prefix_step(s@, idx as nat);
                lemma_u256_prefix_step(m@, idx as nat);
                let p_km1 = spec_pow32((idx - 1) as nat);
                let p_k = spec_pow32(idx as nat);
                let p_kp1 = spec_pow32((idx + 1) as nat);
                assert(p_k == 0x1_0000_0000 * p_km1);
                assert(p_kp1 == 0x1_0000_0000 * p_k);
                let t_n = t_lo as nat;
                let c_n = carry2 as nat;
                let sk_n = s@[idx as int] as nat;
                let q_n = q as nat;
                let mk_n = m@[idx as int] as nat;
                let pc_n = prev_c2 as nat;
                assert(
                    0x1_0000_0000 * (t_n * p_km1) + c_n * p_kp1
                        == sk_n * p_k + q_n * (mk_n * p_k) + pc_n * p_k
                ) by (nonlinear_arith)
                    requires
                        t_n + c_n * 0x1_0000_0000 == sk_n + q_n * mk_n + pc_n,
                        p_k == 0x1_0000_0000 * p_km1,
                        p_kp1 == 0x1_0000_0000 * p_k,
                ;
                let tn_prev_val = spec_u256_prefix(t_next@, (idx - 1) as nat);
                assert(
                    0x1_0000_0000 * spec_u256_prefix(t_next@, idx as nat)
                        == 0x1_0000_0000 * tn_prev_val + 0x1_0000_0000 * (t_n * p_km1)
                ) by (nonlinear_arith)
                    requires
                        spec_u256_prefix(t_next@, idx as nat) == tn_prev_val + t_n * p_km1,
                ;
                let m_prev_val = spec_u256_prefix(m@, idx as nat);
                assert(
                    q_n * spec_u256_prefix(m@, (idx + 1) as nat)
                        == q_n * m_prev_val + q_n * (mk_n * p_k)
                ) by (nonlinear_arith)
                    requires
                        spec_u256_prefix(m@, (idx + 1) as nat) == m_prev_val + mk_n * p_k,
                ;
            }
            idx += 1;
        }
        let top: u64 = s_hi + carry2;
        let (t_last, t_hi_next) = split_u64_lo_hi(top);
        assert(t_hi_next <= 2u64) by (nonlinear_arith)
            requires
                top <= 0x2_0000_0000u64,
                (t_last as nat) + (t_hi_next as nat) * 0x1_0000_0000 == (top as nat),
        ;
        let ghost prev_tn_km1 = t_next@;
        t_next[k - 1] = t_last;
        let ghost prev_t_val = spec_u256_prefix(t@, k as nat);
        let ghost prev_t_hi = t_hi;
        let ghost prev_tv = prev_t_val + (prev_t_hi as nat) * spec_pow32(k as nat);
        t = t_next;
        t_hi = t_hi_next;
        proof {
            lemma_u256_prefix_frame(prev_tn_km1, t@, (k - 1) as nat);
            lemma_u256_prefix_step(t@, (k - 1) as nat);
            lemma_u256_prefix_bound(t@, k as nat);
            lemma_u256_prefix_bound(m@, k as nat);
            let w: nat = 0x1_0000_0000;
            let p_km1 = spec_pow32((k - 1) as nat);
            let r = spec_pow32(k as nat);
            assert(r == w * p_km1);
            let t_pref_km1 = spec_u256_prefix(t@, (k - 1) as nat);
            let tv_cur = spec_u256_prefix(t@, k as nat);
            assert(tv_cur == t_pref_km1 + (t_last as nat) * p_km1);
            let s_val = spec_u256_prefix(s@, k as nat);
            let c1_n = carry1 as nat;
            let shi_n = s_hi as nat;
            let c2_n = carry2 as nat;
            let top_n = top as nat;
            let tlast_n = t_last as nat;
            let thi_n = t_hi as nat;
            let rem0_n = _rem0 as nat;
            let mv = spec_u256_prefix(m@, k as nat);
            let bv = spec_u256_prefix(b@, k as nat);
            let ai_n = ai as nat;
            let q_n = q as nat;
            let sv = s_val + shi_n * r;
            assert(sv == prev_tv + ai_n * bv) by (nonlinear_arith)
                requires
                    s_val + c1_n * r == prev_t_val + ai_n * bv,
                    shi_n == (prev_t_hi as nat) + c1_n,
                    prev_tv == prev_t_val + (prev_t_hi as nat) * r,
                    sv == s_val + shi_n * r,
            ;
            let new_tv = tv_cur + thi_n * r;
            assert(w * new_tv == w * t_pref_km1 + c2_n * r + shi_n * r) by (nonlinear_arith)
                requires
                    new_tv == tv_cur + thi_n * r,
                    tv_cur == t_pref_km1 + tlast_n * p_km1,
                    r == w * p_km1,
                    tlast_n + thi_n * w == top_n,
                    top_n == shi_n + c2_n,
            ;
            assert(rem0_n + w * new_tv == prev_tv + ai_n * bv + q_n * mv) by (nonlinear_arith)
                requires
                    rem0_n + w * t_pref_km1 + c2_n * r == s_val + q_n * mv,
                    sv == s_val + shi_n * r,
                    sv == prev_tv + ai_n * bv,
                    w * new_tv == w * t_pref_km1 + c2_n * r + shi_n * r,
            ;

            if spec_rsa_mont_params_ok(m, m0_inv, k as nat) && bv < mv {
                let wi: int = 0x1_0000_0000;
                let s0_i = s@[0] as int;
                let m0_i = m@[0] as int;
                let inv_i = m0_inv as int;
                let q_i = q as int;
                let qh_i = (s0_i * inv_i) / wi;
                let c2_i = c2_init as int;
                let rem0_i = _rem0 as int;
                assert(s0_i * inv_i == q_i + qh_i * wi) by (nonlinear_arith)
                    requires
                        wi == 0x1_0000_0000,
                        qh_i == (s0_i * inv_i) / wi,
                        q_i == (s0_i * inv_i) % wi,
                ;
                let q_m0 = (m0_i * inv_i) / wi;
                let u_i = q_m0 + 1;
                assert(m0_i * inv_i + 1 == u_i * wi) by (nonlinear_arith)
                    requires
                        wi == 0x1_0000_0000,
                        q_m0 == (m0_i * inv_i) / wi,
                        (m0_i * inv_i) % wi == 0xffff_ffff,
                        u_i == q_m0 + 1,
                ;
                let d_i = s0_i * u_i - qh_i * m0_i - c2_i;
                assert(rem0_i == d_i * wi) by (nonlinear_arith)
                    requires
                        m0_i * inv_i + 1 == u_i * wi,
                        s0_i * inv_i == q_i + qh_i * wi,
                        rem0_i + c2_i * wi == s0_i + q_i * m0_i,
                        d_i == s0_i * u_i - qh_i * m0_i - c2_i,
                ;
                assert(d_i == 0 && rem0_i == 0) by (nonlinear_arith)
                    requires
                        0 <= rem0_i < wi,
                        rem0_i == d_i * wi,
                ;
                assert(rem0_n == 0);
                assert(w * new_tv == prev_tv + ai_n * bv + q_n * mv);
                assert(new_tv < 2 * mv) by (nonlinear_arith)
                    requires
                        w == 0x1_0000_0000,
                        mv > 0,
                        bv < mv,
                        prev_tv < 2 * mv,
                        ai_n < w,
                        q_n < w,
                        w * new_tv == prev_tv + ai_n * bv + q_n * mv,
                ;
                assert(thi_n <= 1) by (nonlinear_arith)
                    requires
                        mv < r,
                        new_tv < 2 * mv,
                        new_tv == tv_cur + thi_n * r,
                ;

                lemma_u256_prefix_step(a@, i as nat);
                let p_i = spec_pow32(i as nat);
                let p_ip1 = spec_pow32((i + 1) as nat);
                assert(p_ip1 == w * p_i);
                let a_pref_i = spec_u256_prefix(a@, i as nat);
                let a_pref_ip1 = spec_u256_prefix(a@, (i + 1) as nat);
                assert(a_pref_ip1 == a_pref_i + ai_n * p_i);
                let k_prev = k_acc;
                let k_next: nat = k_prev + q_n * p_i;
                let ai_pi = ai_n * p_i;
                let qn_pi = q_n * p_i;
                assert(new_tv * p_ip1 == (w * new_tv) * p_i) by (nonlinear_arith)
                    requires
                        p_ip1 == w * p_i,
                ;
                assert((prev_tv + ai_n * bv + q_n * mv) * p_i == prev_tv * p_i + (ai_n * bv) * p_i + (q_n * mv) * p_i)
                    by (nonlinear_arith);
                assert((ai_n * bv) * p_i == ai_pi * bv) by (nonlinear_arith)
                    requires
                        ai_pi == ai_n * p_i,
                ;
                assert((q_n * mv) * p_i == qn_pi * mv) by (nonlinear_arith)
                    requires
                        qn_pi == q_n * p_i,
                ;
                assert(a_pref_ip1 * bv == a_pref_i * bv + ai_pi * bv) by (nonlinear_arith)
                    requires
                        a_pref_ip1 == a_pref_i + ai_pi,
                ;
                assert(k_next * mv == k_prev * mv + qn_pi * mv) by (nonlinear_arith)
                    requires
                        k_next == k_prev + qn_pi,
                ;
                assert(new_tv * p_ip1 == a_pref_ip1 * bv + k_next * mv);
                k_acc = k_next;
            }
        }
        i += 1;
    }

    let (diff, borrow) = rsa_sub_raw(&t, m, k);
    if t_hi != 0 || borrow == 0 {
        proof {
            if spec_rsa_mont_params_ok(m, m0_inv, k as nat)
                && spec_u256_prefix(b@, k as nat) < spec_u256_prefix(m@, k as nat)
            {
                lemma_u256_prefix_bound(t@, k as nat);
                lemma_u256_prefix_bound(m@, k as nat);
                let mv = spec_u256_prefix(m@, k as nat) as int;
                let av = spec_u256_prefix(a@, k as nat) as int;
                let bv = spec_u256_prefix(b@, k as nat) as int;
                let t_val = spec_u256_prefix(t@, k as nat) as int;
                let d_val = spec_u256_prefix(diff@, k as nat) as int;
                let rk = spec_pow32(k as nat);
                let r_i = rk as int;
                let tv = t_val + (t_hi as int) * r_i;
                let ka = k_acc as int;
                assert(tv * r_i == av * bv + ka * mv);
                if t_hi == 0 {
                    assert(borrow == 0 && d_val == tv - mv);
                } else {
                    assert(t_hi == 1);
                    assert((1 as nat) * rk == rk);
                    assert(t_val < mv && borrow == 1 && d_val == tv - mv);
                }
                assert(0 <= d_val < mv);
                assert(d_val * r_i - av * bv == (ka - r_i) * mv) by (nonlinear_arith)
                    requires
                        tv * r_i == av * bv + ka * mv,
                        d_val == tv - mv,
                ;
                lemma_mod_congruent_eq(av * bv, d_val * r_i, ka - r_i, mv);
            }
        }
        diff
    } else {
        proof {
            if spec_rsa_mont_params_ok(m, m0_inv, k as nat)
                && spec_u256_prefix(b@, k as nat) < spec_u256_prefix(m@, k as nat)
            {
                let mv = spec_u256_prefix(m@, k as nat) as int;
                let av = spec_u256_prefix(a@, k as nat) as int;
                let bv = spec_u256_prefix(b@, k as nat) as int;
                let t_val = spec_u256_prefix(t@, k as nat) as int;
                let r_i = spec_pow32(k as nat) as int;
                let tv = t_val + (t_hi as int) * r_i;
                let ka = k_acc as int;
                assert(t_hi == 0 && borrow == 1 && tv == t_val && t_val < mv);
                assert(tv * r_i == av * bv + ka * mv);
                lemma_mod_congruent_eq(av * bv, t_val * r_i, ka, mv);
            }
        }
        t
    }
}

pub fn be_slice_lt(a: &[u8], b: &[u8]) -> (lt: bool)
    requires
        a@.len() == b@.len(),
    ensures
        lt <==> (spec_be_bytes_prefix(a@, a@.len() as nat)
            < spec_be_bytes_prefix(b@, b@.len() as nat)),
{
    let n = a.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == a@.len(),
            n == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    {
        if a[i] < b[i] {
            proof {
                lemma_be_bytes_frame(a@, b@, i as nat);
                assert(spec_be_bytes_prefix(a@, (i + 1) as nat)
                    < spec_be_bytes_prefix(b@, (i + 1) as nat));
                lemma_rsa_be_bytes_prefix_mono_strict(a@, b@, (i + 1) as nat, n as nat);
            }
            return true;
        }
        if a[i] > b[i] {
            proof {
                lemma_be_bytes_frame(a@, b@, i as nat);
                assert(spec_be_bytes_prefix(b@, (i + 1) as nat)
                    < spec_be_bytes_prefix(a@, (i + 1) as nat));
                lemma_rsa_be_bytes_prefix_mono_strict(b@, a@, (i + 1) as nat, n as nat);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_be_bytes_frame(a@, b@, n as nat);
    }
    false
}

/// Compute `out_em[0..mod_len] = sig^65537 mod mod_be` for an odd RSA-2048..4096 modulus.
/// @ct_contract(id = RsaModexp65537, len(mod_be = 0..=512, sig = 0..=24576), dae_len(out_em = 512), pub_buf(out_em), entry_pub(out_em), exit_pub(out_em), ret = bool)
pub fn rsa_modexp_u65537(mod_be: &[u8], sig: &[u8], out_em: &mut [u8; 512]) -> (ok: bool)
    ensures
        final(out_em)@.len() == 512,
        ok <==> spec_rsa_valid_inputs(mod_be@, sig@),
        ok ==> final(out_em)@.subrange(0, mod_be@.len() as int) == spec_rsa_em(mod_be@, sig@),
        ok ==> spec_be_bytes_prefix(
            final(out_em)@.subrange(0, mod_be@.len() as int),
            mod_be@.len() as nat,
        ) == spec_rsa_pow_mod(
            spec_be_bytes_prefix(sig@, sig@.len() as nat),
            65537,
            spec_be_bytes_prefix(mod_be@, mod_be@.len() as nat),
        ),
{
    let mod_len = mod_be.len();
    if mod_len < 256 || mod_len > 512 || (mod_len % 4) != 0 {
        return false;
    }
    proof {
        lemma_rsa_be_bytes_msb_iff(mod_be@, mod_len as nat);
        lemma_rsa_be_bytes_lsb_odd_iff(mod_be@, mod_len as nat);
    }
    if (mod_be[0] & 0x80) == 0 || (mod_be[mod_len - 1] & 1) == 0 {
        return false;
    }
    if sig.len() != mod_len {
        return false;
    }
    if !be_slice_lt(sig, mod_be) {
        return false;
    }

    let ghost n_val: nat = spec_be_bytes_prefix(mod_be@, mod_len as nat);
    let ghost s_val: nat = spec_be_bytes_prefix(sig@, mod_len as nat);
    let k: usize = mod_len / 4;
    let mut m: U4096 = [0u32; 128];
    let mut s: U4096 = [0u32; 128];
    let mut idx: usize = 0;
    while idx < k
        invariant
            0 <= idx <= k,
            64 <= k <= 128,
            mod_len == k * 4,
            mod_be@.len() == mod_len,
            sig@.len() == mod_len,
            m@.len() == 128,
            s@.len() == 128,
            forall|j: int|
                0 <= j < idx
                    ==> (#[trigger] m@[(k - 1 - j) as int] as nat)
                        == (mod_be@[j * 4] as nat) * 0x100_0000
                            + (mod_be@[j * 4 + 1] as nat) * 0x1_0000
                            + (mod_be@[j * 4 + 2] as nat) * 0x100
                            + (mod_be@[j * 4 + 3] as nat),
            forall|j: int|
                0 <= j < idx
                    ==> (#[trigger] s@[(k - 1 - j) as int] as nat)
                        == (sig@[j * 4] as nat) * 0x100_0000
                            + (sig@[j * 4 + 1] as nat) * 0x1_0000
                            + (sig@[j * 4 + 2] as nat) * 0x100
                            + (sig@[j * 4 + 3] as nat),
        decreases k - idx,
    {
        let ghost prev_m = m@;
        let ghost prev_s = s@;
        m[k - 1 - idx] = read_u32_be(mod_be, idx * 4);
        s[k - 1 - idx] = read_u32_be(sig, idx * 4);
        proof {
            assert forall|j: int| 0 <= j < (idx + 1) as int implies
                (#[trigger] m@[(k - 1 - j) as int] as nat)
                    == (mod_be@[j * 4] as nat) * 0x100_0000
                        + (mod_be@[j * 4 + 1] as nat) * 0x1_0000
                        + (mod_be@[j * 4 + 2] as nat) * 0x100
                        + (mod_be@[j * 4 + 3] as nat)
            by {
                if j < idx as int {
                    assert(m@[(k - 1 - j) as int] == prev_m[(k - 1 - j) as int]);
                }
            }
            assert forall|j: int| 0 <= j < (idx + 1) as int implies
                (#[trigger] s@[(k - 1 - j) as int] as nat)
                    == (sig@[j * 4] as nat) * 0x100_0000
                        + (sig@[j * 4 + 1] as nat) * 0x1_0000
                        + (sig@[j * 4 + 2] as nat) * 0x100
                        + (sig@[j * 4 + 3] as nat)
            by {
                if j < idx as int {
                    assert(s@[(k - 1 - j) as int] == prev_s[(k - 1 - j) as int]);
                }
            }
        }
        idx += 1;
    }
    proof {
        lemma_rsa_limbs_be_bytes_eq(m@, mod_be@, k as nat);
        lemma_rsa_limbs_be_bytes_eq(s@, sig@, k as nat);
        assert(4 * (k as nat) == (mod_len as nat));
        assert(spec_u256_prefix(m@, k as nat) == n_val);
        assert(spec_u256_prefix(s@, k as nat) == s_val);
    }

    // Compute m0_inv = (-m[0]^-1) mod 2^32 via 5 Newton-Raphson iterations
    let m0: u32 = m[0];
    let mut inv: u32 = 1;
    let mut step: usize = 0;
    while step < 5
        invariant
            0 <= step <= 5,
            inv == spec_nr_inv_iter(m0, step as nat),
        decreases 5 - step,
    {
        let prod = wrapping_mul_u32(m0, inv);
        let two_minus = wrapping_sub_u32(2, prod);
        inv = wrapping_mul_u32(inv, two_minus);
        proof {
            assert(spec_nr_inv_iter(m0, (step + 1) as nat)
                == spec_nr_step_u32(m0, spec_nr_inv_iter(m0, step as nat)));
        }
        step += 1;
    }
    let m0_inv: u32 = wrapping_sub_u32(0, inv);
    proof {
        lemma_rsa_u256_prefix_mod2(m@, k as nat);
        assert((m0 as nat) % 2 == 1);
        lemma_rsa_nr_inv_odd_u32(m0);
        assert((m0_inv as nat) == ((0x1_0000_0000 - (spec_nr_inv_iter(m0, 5) as nat)) as nat) % 0x1_0000_0000);
        assert(((m0 as nat) * (m0_inv as nat)) % 0x1_0000_0000 == 0xffff_ffff);
    }
    if wrapping_mul_u32(m0, m0_inv) != 0xffff_ffffu32 {
        return false;
    }

    // R mod m = 2^(32*k) - m (< m since mod_be[0] >= 0x80 => m >= 2^(32*k - 1))
    let zero: U4096 = [0u32; 128];
    let (mut r2, _) = rsa_sub_raw(&zero, &m, k);
    proof {
        lemma_u256_prefix_zero_iff(zero@, k as nat);
        lemma_u256_prefix_bound(m@, k as nat);
        lemma_rsa_pow32_eq_pow2(k as nat);
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma_pow2_pos((32 * k - 2) as nat);
        vstd::arithmetic::power2::lemma_pow2_adds((32 * k - 2) as nat, 1);
        vstd::arithmetic::power2::lemma_pow2_adds((32 * k - 1) as nat, 1);
        assert(((8 * mod_len - 1) as nat) == ((32 * k - 1) as nat));
        let p_km2 = vstd::arithmetic::power2::pow2((32 * k - 2) as nat);
        let p_km1 = vstd::arithmetic::power2::pow2((32 * k - 1) as nat);
        let rk = spec_pow32(k as nat);
        assert(p_km1 == p_km2 * 2);
        assert(rk == p_km1 * 2);
        assert(p_km1 % 2 == 0) by (nonlinear_arith)
            requires
                p_km1 == p_km2 * 2,
        ;
        assert(n_val > p_km1);
        assert(n_val > 1);
        assert(1nat * rk == rk);
        let r2_init = spec_u256_prefix(r2@, k as nat);
        assert(r2_init + n_val == rk);
        assert(r2_init < n_val);
        assert(vstd::arithmetic::power2::pow2(0) == 1);
        assert(rk * 1 == rk);
        lemma_mod_small_int((rk - n_val) as int, n_val as int);
        lemma_mod_congruent_eq((rk - n_val) as int, rk as int, 1, n_val as int);
        assert(r2_init == (rk * vstd::arithmetic::power2::pow2(0)) % n_val);
    }
    let total_bits: usize = 32 * k;
    let mut bit: usize = 0;
    while bit < total_bits
        invariant
            0 <= bit <= total_bits,
            64 <= k <= 128,
            total_bits == 32 * k,
            n_val > 1,
            spec_u256_prefix(m@, k as nat) == n_val,
            spec_u256_prefix(r2@, k as nat) < n_val,
            spec_u256_prefix(r2@, k as nat)
                == (spec_pow32(k as nat) * vstd::arithmetic::power2::pow2(bit as nat)) % n_val,
        decreases total_bits - bit,
    {
        let ghost prev_r2 = spec_u256_prefix(r2@, k as nat);
        r2 = rsa_add_mod(&r2, &r2, &m, k);
        proof {
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma_pow2_adds(bit as nat, 1);
            let rk = spec_pow32(k as nat);
            let p_bit = vstd::arithmetic::power2::pow2(bit as nat);
            let p_next = vstd::arithmetic::power2::pow2((bit + 1) as nat);
            assert(p_next == p_bit * 2);
            let x = (rk * p_bit) as int;
            let ni = n_val as int;
            let q = x / ni;
            let rem = prev_r2 as int;
            assert(x == q * ni + rem) by (nonlinear_arith)
                requires
                    ni > 0,
                    q == x / ni,
                    rem == x % ni,
            ;
            assert(2 * x - (rem + rem) == (2 * q) * ni) by (nonlinear_arith)
                requires
                    x == q * ni + rem,
            ;
            assert(((rk * p_next) as int) == 2 * x) by (nonlinear_arith)
                requires
                    p_next == p_bit * 2,
                    x == (rk * p_bit) as int,
            ;
            lemma_mod_congruent_eq(rem + rem, (rk * p_next) as int, 2 * q, ni);
        }
        bit += 1;
    }

    let ghost mut rinv: nat = 0;
    let ghost mut k_inv: nat = 0;
    proof {
        lemma_rsa_pow32_eq_pow2(k as nat);
        assert(((32 * (k as nat)) as nat) == (total_bits as nat));
        assert(spec_u256_prefix(r2@, k as nat) == (spec_pow32(k as nat) * spec_pow32(k as nat)) % n_val);
        assert(spec_rsa_mont_params_ok(&m, m0_inv, k as nat));
        let inv_pair = lemma_rsa_pow32_invertible_mod_odd(n_val, k as nat);
        rinv = inv_pair.0;
        k_inv = inv_pair.1;
    }
    let s_m = rsa_mont_mul(&s, &r2, &m, m0_inv, k);
    proof {
        lemma_mod_small_int(s_val as int, n_val as int);
        lemma_mont_to_eval(
            s_val,
            s_val,
            spec_u256_prefix(r2@, k as nat),
            spec_u256_prefix(s_m@, k as nat),
            spec_pow32(k as nat),
            rinv,
            k_inv,
            n_val,
        );
        vstd::arithmetic::power2::lemma2_to64();
        assert(vstd::arithmetic::power2::pow2(0) == 1);
        assert(spec_nat_pow(s_val, 0) == 1);
        assert(spec_nat_pow(s_val, 1) == s_val * 1);
        assert(s_val * 1 == s_val);
        assert(spec_nat_pow(s_val, 1) % n_val == s_val);
    }
    let mut acc = s_m;
    let mut sq: usize = 0;
    while sq < 16
        invariant
            0 <= sq <= 16,
            64 <= k <= 128,
            n_val > 1,
            spec_u256_prefix(m@, k as nat) == n_val,
            spec_rsa_mont_params_ok(&m, m0_inv, k as nat),
            spec_pow32(k as nat) * rinv == k_inv * n_val + 1,
            spec_u256_prefix(acc@, k as nat) < n_val,
            spec_u256_prefix(acc@, k as nat)
                == ((spec_nat_pow(s_val, vstd::arithmetic::power2::pow2(sq as nat)) % n_val)
                    * spec_pow32(k as nat))
                    % n_val,
        decreases 16 - sq,
    {
        let ghost prev_acc = spec_u256_prefix(acc@, k as nat);
        acc = rsa_mont_mul(&acc, &acc, &m, m0_inv, k);
        proof {
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma_pow2_adds(sq as nat, 1);
            let e_cur = vstd::arithmetic::power2::pow2(sq as nat);
            let e_next = vstd::arithmetic::power2::pow2((sq + 1) as nat);
            assert(e_next == 2 * e_cur);
            let x_cur = spec_nat_pow(s_val, e_cur) % n_val;
            lemma_rsa_mont_domain_mul_eval(
                x_cur,
                x_cur,
                prev_acc,
                prev_acc,
                spec_u256_prefix(acc@, k as nat),
                spec_pow32(k as nat),
                rinv,
                k_inv,
                n_val,
            );
            lemma_rsa_nat_pow_sq_mod(s_val, e_cur, n_val);
        }
        sq += 1;
    }
    let ghost acc_sq16 = spec_u256_prefix(acc@, k as nat);
    acc = rsa_mont_mul(&acc, &s_m, &m, m0_inv, k);
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        assert(vstd::arithmetic::power2::pow2(16) == 65536);
        let x_65536 = spec_nat_pow(s_val, 65536) % n_val;
        lemma_rsa_mont_domain_mul_eval(
            x_65536,
            s_val,
            acc_sq16,
            spec_u256_prefix(s_m@, k as nat),
            spec_u256_prefix(acc@, k as nat),
            spec_pow32(k as nat),
            rinv,
            k_inv,
            n_val,
        );
        lemma_rsa_nat_pow_mul_base_mod(s_val, 65536, n_val);
        assert(65536nat + 1 == 65537);
    }

    let mut one: U4096 = [0u32; 128];
    one[0] = 1;
    proof {
        let one_tail = one@.subrange(1, one@.len() as int);
        lemma_u256_prefix_zero_iff(one_tail, (k - 1) as nat);
        assert(spec_u256_prefix(one_tail, (k - 1) as nat) == 0);
        lemma_rsa_u256_prefix_drop_low(one@, k as nat);
        assert(0x1_0000_0000nat * 0 == 0);
        assert(spec_u256_prefix(one@, k as nat) == 1);
    }
    let em_limbs = rsa_mont_mul(&acc, &one, &m, m0_inv, k);
    proof {
        let pow_mod_val = spec_nat_pow(s_val, 65537) % n_val;
        lemma_mod_small_int(1, n_val as int);
        lemma_mont_mixed_eval(
            pow_mod_val,
            1,
            spec_u256_prefix(acc@, k as nat),
            1,
            spec_u256_prefix(em_limbs@, k as nat),
            spec_pow32(k as nat),
            rinv,
            k_inv,
            n_val,
        );
        assert(pow_mod_val * 1 == pow_mod_val);
        assert(pow_mod_val < n_val);
        lemma_mod_small_int(pow_mod_val as int, n_val as int);
        assert(spec_u256_prefix(em_limbs@, k as nat) == spec_rsa_pow_mod(s_val, 65537, n_val));
    }

    let mut w: usize = 0;
    while w < k
        invariant
            0 <= w <= k,
            64 <= k <= 128,
            mod_len == k * 4,
            out_em@.len() == 512,
            em_limbs@.len() == 128,
            forall|j: int|
                0 <= j < w
                    ==> (#[trigger] em_limbs@[(k - 1 - j) as int] as nat)
                        == (out_em@[j * 4] as nat) * 0x100_0000
                            + (out_em@[j * 4 + 1] as nat) * 0x1_0000
                            + (out_em@[j * 4 + 2] as nat) * 0x100
                            + (out_em@[j * 4 + 3] as nat),
        decreases k - w,
    {
        let ghost prev_out_em = out_em@;
        write_u32_be(out_em, w * 4, em_limbs[k - 1 - w]);
        proof {
            assert forall|j: int| 0 <= j < (w + 1) as int implies
                (#[trigger] em_limbs@[(k - 1 - j) as int] as nat)
                    == (out_em@[j * 4] as nat) * 0x100_0000
                        + (out_em@[j * 4 + 1] as nat) * 0x1_0000
                        + (out_em@[j * 4 + 2] as nat) * 0x100
                        + (out_em@[j * 4 + 3] as nat)
            by {
                if j < w as int {
                    assert(j * 4 + 3 < w * 4);
                    assert(out_em@[j * 4] == prev_out_em[j * 4]);
                    assert(out_em@[j * 4 + 1] == prev_out_em[j * 4 + 1]);
                    assert(out_em@[j * 4 + 2] == prev_out_em[j * 4 + 2]);
                    assert(out_em@[j * 4 + 3] == prev_out_em[j * 4 + 3]);
                }
            }
        }
        w += 1;
    }
    proof {
        lemma_rsa_limbs_be_bytes_eq(em_limbs@, out_em@, k as nat);
        assert(4 * (k as nat) == (mod_len as nat));
        let em_sub = out_em@.subrange(0, mod_len as int);
        lemma_be_bytes_frame(out_em@, em_sub, mod_len as nat);
        assert(spec_be_bytes_prefix(em_sub, mod_len as nat) == spec_rsa_pow_mod(s_val, 65537, n_val));
        lemma_rsa_be_bytes_to_nat_roundtrip(em_sub, mod_len as nat);
        assert(em_sub.subrange(0, mod_len as int) =~= em_sub);
        assert(em_sub == spec_rsa_em(mod_be@, sig@));
    }
    true
}

proof fn lemma_pkcs1_v15_expected_em_index(
    mod_len: nat,
    digest_info: Seq<u8>,
    msg_hash: Seq<u8>,
)
    requires
        digest_info.len() + msg_hash.len() + 3 <= mod_len,
    ensures
        ({
            let exp = spec_pkcs1_v15_expected_em(mod_len, digest_info, msg_hash);
            let t_len = (digest_info.len() + msg_hash.len()) as int;
            let ps_len = (mod_len as int) - 3 - t_len;
            let di_off = 3 + ps_len;
            let h_off = di_off + (digest_info.len() as int);
            exp.len() == mod_len
                && exp[0] == 0x00u8
                && exp[1] == 0x01u8
                && (forall|idx: int| 2 <= idx < 2 + ps_len ==> #[trigger] exp[idx] == 0xffu8)
                && exp[2 + ps_len] == 0x00u8
                && (forall|idx: int|
                    di_off <= idx < h_off ==> #[trigger] exp[idx] == digest_info[idx - di_off])
                && (forall|idx: int|
                    h_off <= idx < (mod_len as int)
                        ==> #[trigger] exp[idx] == msg_hash[idx - h_off])
        }),
{
}

proof fn lemma_mgf1_blocks_len(seed: Seq<u8>, num_blocks: nat)
    ensures
        spec_mgf1_sha256_blocks(seed, num_blocks).len() == 32 * num_blocks,
    decreases num_blocks,
{
    if num_blocks > 0 {
        lemma_mgf1_blocks_len(seed, (num_blocks - 1) as nat);
        let c = (num_blocks - 1) as u32;
        lemma_spec_sha256_len(seed + spec_u32_be_bytes(c));
    }
}

proof fn lemma_mgf1_blocks_index(seed: Seq<u8>, num_blocks: nat, idx: int)
    requires
        num_blocks <= 16,
        0 <= idx < (32 * num_blocks) as int,
    ensures
        spec_mgf1_sha256_blocks(seed, num_blocks)[idx]
            == spec_sha256(seed + spec_u32_be_bytes((idx / 32) as u32))[idx % 32],
    decreases num_blocks,
{
    lemma_mgf1_blocks_len(seed, num_blocks);
    let prev_blocks = (num_blocks - 1) as nat;
    lemma_mgf1_blocks_len(seed, prev_blocks);
    let c = prev_blocks as u32;
    lemma_spec_sha256_len(seed + spec_u32_be_bytes(c));
    if idx < (32 * prev_blocks) as int {
        lemma_mgf1_blocks_index(seed, prev_blocks, idx);
    } else {
        assert(idx / 32 == prev_blocks as int);
        assert(((idx / 32) as u32) == c);
        assert(idx - (32 * prev_blocks) as int == idx % 32);
    }
}

proof fn lemma_mgf1_sha256_index(seed: Seq<u8>, mask_len: nat, idx: int)
    requires
        mask_len <= 512,
        0 <= idx < mask_len as int,
    ensures
        spec_mgf1_sha256(seed, mask_len).len() == mask_len,
        spec_mgf1_sha256(seed, mask_len)[idx]
            == spec_sha256(seed + spec_u32_be_bytes((idx / 32) as u32))[idx % 32],
{
    let num_blocks: nat = (mask_len + 31) / 32;
    assert(num_blocks <= 16 && mask_len <= 32 * num_blocks);
    lemma_mgf1_blocks_len(seed, num_blocks);
    lemma_mgf1_blocks_index(seed, num_blocks, idx);
}

/// Verify RSASSA-PKCS1-v1_5 (`RFC 8017 §8.2.2`) with SHA-256 (`sha256WithRSAEncryption`).
pub fn rsa_pkcs1_v15_verify_sha256(mod_be: &[u8], msg_hash: &[u8; 32], sig: &[u8]) -> (ok: bool)
    ensures
        ok <==> spec_rsa_pkcs1_v15_verify_sha256(mod_be@, msg_hash@, sig@),
{
    let mod_len = mod_be.len();
    if mod_len < 256 || mod_len > 512 {
        return false;
    }
    let mut em = [0u8; 512];
    if !rsa_modexp_u65537(mod_be, sig, &mut em) {
        return false;
    }
    let di_sha256: [u8; 19] = [
        0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01,
        0x05, 0x00, 0x04, 0x20,
    ];
    let ghost em_seq = spec_rsa_em(mod_be@, sig@);
    let ghost exp_em = spec_pkcs1_v15_expected_em(
        mod_len as nat,
        spec_pkcs1_digest_info_sha256(),
        msg_hash@,
    );
    proof {
        assert(di_sha256@ =~= spec_pkcs1_digest_info_sha256());
        lemma_pkcs1_v15_expected_em_index(
            mod_len as nat,
            spec_pkcs1_digest_info_sha256(),
            msg_hash@,
        );
    }
    if em[0] != 0x00 || em[1] != 0x01 {
        proof {
            assert(em_seq[0] == em@[0] && em_seq[1] == em@[1]);
            assert(em_seq != exp_em);
        }
        return false;
    }
    let ps_len = mod_len - 3 - 51;
    let mut i: usize = 0;
    while i < ps_len
        invariant
            0 <= i <= ps_len,
            ps_len + 54 == mod_len,
            256 <= mod_len <= 512,
            mod_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            em@.len() == 512,
            em@.subrange(0, mod_len as int) == em_seq,
            exp_em
                == spec_pkcs1_v15_expected_em(
                    mod_len as nat,
                    spec_pkcs1_digest_info_sha256(),
                    msg_hash@,
                ),
            forall|idx: int| 2 <= idx < 2 + (ps_len as int) ==> #[trigger] exp_em[idx] == 0xffu8,
            forall|idx: int| 2 <= idx < 2 + (i as int) ==> #[trigger] em@[idx] == 0xffu8,
        decreases ps_len - i,
    {
        if em[2 + i] != 0xff {
            proof {
                let bad = (2 + i) as int;
                assert(em_seq[bad] == em@[bad]);
                assert(exp_em[bad] == 0xffu8);
                assert(em_seq != exp_em);
            }
            return false;
        }
        i += 1;
    }
    if em[2 + ps_len] != 0x00 {
        proof {
            let bad = (2 + ps_len) as int;
            assert(em_seq[bad] == em@[bad]);
            assert(exp_em[bad] == 0x00u8);
            assert(em_seq != exp_em);
        }
        return false;
    }
    let di_off = 3 + ps_len;
    let mut j: usize = 0;
    while j < 19
        invariant
            0 <= j <= 19,
            di_off + 51 == mod_len,
            256 <= mod_len <= 512,
            mod_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            em@.len() == 512,
            em@.subrange(0, mod_len as int) == em_seq,
            di_sha256@ == spec_pkcs1_digest_info_sha256(),
            exp_em
                == spec_pkcs1_v15_expected_em(
                    mod_len as nat,
                    spec_pkcs1_digest_info_sha256(),
                    msg_hash@,
                ),
            forall|idx: int|
                (di_off as int) <= idx < (di_off + 19) as int
                    ==> #[trigger] exp_em[idx] == di_sha256@[idx - (di_off as int)],
            forall|idx: int|
                (di_off as int) <= idx < (di_off + j) as int
                    ==> #[trigger] em@[idx] == di_sha256@[idx - (di_off as int)],
        decreases 19 - j,
    {
        if em[di_off + j] != di_sha256[j] {
            proof {
                let bad = (di_off + j) as int;
                assert(em_seq[bad] == em@[bad]);
                assert(exp_em[bad] == di_sha256@[j as int]);
                assert(em_seq != exp_em);
            }
            return false;
        }
        j += 1;
    }
    let h_off = di_off + 19;
    let mut m: usize = 0;
    while m < 32
        invariant
            0 <= m <= 32,
            h_off + 32 == mod_len,
            256 <= mod_len <= 512,
            mod_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            em@.len() == 512,
            em@.subrange(0, mod_len as int) == em_seq,
            msg_hash@.len() == 32,
            exp_em
                == spec_pkcs1_v15_expected_em(
                    mod_len as nat,
                    spec_pkcs1_digest_info_sha256(),
                    msg_hash@,
                ),
            forall|idx: int|
                (h_off as int) <= idx < (mod_len as int)
                    ==> #[trigger] exp_em[idx] == msg_hash@[idx - (h_off as int)],
            forall|idx: int|
                (h_off as int) <= idx < (h_off + m) as int
                    ==> #[trigger] em@[idx] == msg_hash@[idx - (h_off as int)],
        decreases 32 - m,
    {
        if em[h_off + m] != msg_hash[m] {
            proof {
                let bad = (h_off + m) as int;
                assert(em_seq[bad] == em@[bad]);
                assert(exp_em[bad] == msg_hash@[m as int]);
                assert(em_seq != exp_em);
            }
            return false;
        }
        m += 1;
    }
    proof {
        assert forall|idx: int| 0 <= idx < (mod_len as int) implies #[trigger] em_seq[idx] == exp_em[idx] by {
            assert(em_seq[idx] == em@[idx]);
        }
        assert(em_seq =~= exp_em);
    }
    true
}

/// Verify RSASSA-PKCS1-v1_5 (`RFC 8017 §8.2.2`) with SHA-384 (`sha384WithRSAEncryption`).
pub fn rsa_pkcs1_v15_verify_sha384(mod_be: &[u8], msg_hash: &[u8; 48], sig: &[u8]) -> (ok: bool)
    ensures
        ok <==> spec_rsa_pkcs1_v15_verify_sha384(mod_be@, msg_hash@, sig@),
{
    let mod_len = mod_be.len();
    if mod_len < 256 || mod_len > 512 {
        return false;
    }
    let mut em = [0u8; 512];
    if !rsa_modexp_u65537(mod_be, sig, &mut em) {
        return false;
    }
    let di_sha384: [u8; 19] = [
        0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02,
        0x05, 0x00, 0x04, 0x30,
    ];
    let ghost em_seq = spec_rsa_em(mod_be@, sig@);
    let ghost exp_em = spec_pkcs1_v15_expected_em(
        mod_len as nat,
        spec_pkcs1_digest_info_sha384(),
        msg_hash@,
    );
    proof {
        assert(di_sha384@ =~= spec_pkcs1_digest_info_sha384());
        lemma_pkcs1_v15_expected_em_index(
            mod_len as nat,
            spec_pkcs1_digest_info_sha384(),
            msg_hash@,
        );
    }
    if em[0] != 0x00 || em[1] != 0x01 {
        proof {
            assert(em_seq[0] == em@[0] && em_seq[1] == em@[1]);
            assert(em_seq != exp_em);
        }
        return false;
    }
    let ps_len = mod_len - 3 - 67;
    let mut i: usize = 0;
    while i < ps_len
        invariant
            0 <= i <= ps_len,
            ps_len + 70 == mod_len,
            256 <= mod_len <= 512,
            mod_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            em@.len() == 512,
            em@.subrange(0, mod_len as int) == em_seq,
            exp_em
                == spec_pkcs1_v15_expected_em(
                    mod_len as nat,
                    spec_pkcs1_digest_info_sha384(),
                    msg_hash@,
                ),
            forall|idx: int| 2 <= idx < 2 + (ps_len as int) ==> #[trigger] exp_em[idx] == 0xffu8,
            forall|idx: int| 2 <= idx < 2 + (i as int) ==> #[trigger] em@[idx] == 0xffu8,
        decreases ps_len - i,
    {
        if em[2 + i] != 0xff {
            proof {
                let bad = (2 + i) as int;
                assert(em_seq[bad] == em@[bad]);
                assert(exp_em[bad] == 0xffu8);
                assert(em_seq != exp_em);
            }
            return false;
        }
        i += 1;
    }
    if em[2 + ps_len] != 0x00 {
        proof {
            let bad = (2 + ps_len) as int;
            assert(em_seq[bad] == em@[bad]);
            assert(exp_em[bad] == 0x00u8);
            assert(em_seq != exp_em);
        }
        return false;
    }
    let di_off = 3 + ps_len;
    let mut j: usize = 0;
    while j < 19
        invariant
            0 <= j <= 19,
            di_off + 67 == mod_len,
            256 <= mod_len <= 512,
            mod_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            em@.len() == 512,
            em@.subrange(0, mod_len as int) == em_seq,
            di_sha384@ == spec_pkcs1_digest_info_sha384(),
            exp_em
                == spec_pkcs1_v15_expected_em(
                    mod_len as nat,
                    spec_pkcs1_digest_info_sha384(),
                    msg_hash@,
                ),
            forall|idx: int|
                (di_off as int) <= idx < (di_off + 19) as int
                    ==> #[trigger] exp_em[idx] == di_sha384@[idx - (di_off as int)],
            forall|idx: int|
                (di_off as int) <= idx < (di_off + j) as int
                    ==> #[trigger] em@[idx] == di_sha384@[idx - (di_off as int)],
        decreases 19 - j,
    {
        if em[di_off + j] != di_sha384[j] {
            proof {
                let bad = (di_off + j) as int;
                assert(em_seq[bad] == em@[bad]);
                assert(exp_em[bad] == di_sha384@[j as int]);
                assert(em_seq != exp_em);
            }
            return false;
        }
        j += 1;
    }
    let h_off = di_off + 19;
    let mut m: usize = 0;
    while m < 48
        invariant
            0 <= m <= 48,
            h_off + 48 == mod_len,
            256 <= mod_len <= 512,
            mod_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            em@.len() == 512,
            em@.subrange(0, mod_len as int) == em_seq,
            msg_hash@.len() == 48,
            exp_em
                == spec_pkcs1_v15_expected_em(
                    mod_len as nat,
                    spec_pkcs1_digest_info_sha384(),
                    msg_hash@,
                ),
            forall|idx: int|
                (h_off as int) <= idx < (mod_len as int)
                    ==> #[trigger] exp_em[idx] == msg_hash@[idx - (h_off as int)],
            forall|idx: int|
                (h_off as int) <= idx < (h_off + m) as int
                    ==> #[trigger] em@[idx] == msg_hash@[idx - (h_off as int)],
        decreases 48 - m,
    {
        if em[h_off + m] != msg_hash[m] {
            proof {
                let bad = (h_off + m) as int;
                assert(em_seq[bad] == em@[bad]);
                assert(exp_em[bad] == msg_hash@[m as int]);
                assert(em_seq != exp_em);
            }
            return false;
        }
        m += 1;
    }
    proof {
        assert forall|idx: int| 0 <= idx < (mod_len as int) implies #[trigger] em_seq[idx] == exp_em[idx] by {
            assert(em_seq[idx] == em@[idx]);
        }
        assert(em_seq =~= exp_em);
    }
    true
}

/// Verify RSASSA-PSS (`0x0804` `rsa_pss_rsae_sha256`, RFC 8017 §9.1.2 & RFC 8446 §4.2.3)
/// over `m_hash` (`SHA-256(M)`), with MGF1-SHA256 and `sLen = 32`.
#[inline(never)]
pub fn rsa_pss_sha256_verify(mod_be: &[u8], m_hash: &[u8; 32], sig: &[u8]) -> (ok: bool)
    ensures
        ok <==> spec_rsa_pss_sha256_verify(mod_be@, m_hash@, sig@),
{
    let em_len = mod_be.len();
    if em_len < 256 || em_len > 512 {
        return false;
    }
    let mut em = [0u8; 512];
    if !rsa_modexp_u65537(mod_be, sig, &mut em) {
        return false;
    }
    let ghost em_seq = spec_rsa_em(mod_be@, sig@);
    if em[em_len - 1] != 0xbc {
        proof {
            assert(em_seq[(em_len - 1) as int] == em@[(em_len - 1) as int]);
        }
        return false;
    }
    if (em[0] & 0x80) != 0 {
        proof {
            assert(em_seq[0] == em@[0]);
        }
        return false;
    }

    let db_len = em_len - 33;
    let ghost masked_db = em_seq.subrange(0, db_len as int);
    let ghost h_seq = em_seq.subrange(db_len as int, (db_len + 32) as int);
    let ghost db_mask = spec_mgf1_sha256(h_seq, db_len as nat);
    let ghost spec_db = spec_pss_unmask_db(masked_db, db_mask);

    let mut mgf_in = [0u8; 36];
    let mut hi: usize = 0;
    while hi < 32
        invariant
            0 <= hi <= 32,
            223 <= db_len <= 479,
            db_len + 33 == em_len,
            em_len <= 512,
            em@.len() == 512,
            mgf_in@.len() == 36,
            em@.subrange(0, em_len as int) == em_seq,
            h_seq == em_seq.subrange(db_len as int, (db_len + 32) as int),
            forall|idx: int| 0 <= idx < (hi as int) ==> #[trigger] mgf_in@[idx] == h_seq[idx],
        decreases 32 - hi,
    {
        mgf_in[hi] = em[db_len + hi];
        proof {
            assert(em@[(db_len + hi) as int] == em_seq[(db_len + hi) as int]);
            assert(em_seq[(db_len + hi) as int] == h_seq[hi as int]);
        }
        hi += 1;
    }
    proof {
        assert(mgf_in@.subrange(0, 32) =~= h_seq);
        lemma_mgf1_sha256_index(h_seq, db_len as nat, 0);
    }

    let mut db = [0u8; 480];
    let mut out_pos: usize = 0;
    let mut counter: u32 = 0;
    while out_pos < db_len && counter < 16
        invariant
            0 <= out_pos <= db_len,
            223 <= db_len <= 479,
            db_len + 33 == em_len,
            em_len <= 512,
            0 <= counter <= 16,
            out_pos == (counter as usize) * 32 || out_pos == db_len,
            mgf_in@.len() == 36,
            mgf_in@.subrange(0, 32) == h_seq,
            em@.len() == 512,
            em@.subrange(0, em_len as int) == em_seq,
            masked_db == em_seq.subrange(0, db_len as int),
            db_mask == spec_mgf1_sha256(h_seq, db_len as nat),
            db_mask.len() == db_len,
            spec_db == spec_pss_unmask_db(masked_db, db_mask),
            db@.len() == 480,
            forall|idx: int|
                0 <= idx < (out_pos as int)
                    ==> #[trigger] db@[idx] == spec_db[idx],
        decreases 16 - counter,
    {
        write_u32_be(&mut mgf_in, 32, counter);
        proof {
            assert(mgf_in@.subrange(0, 32) =~= h_seq);
            lemma_u32_be_bytes_unique(mgf_in@, 32, counter);
            assert(mgf_in@ =~= h_seq + spec_u32_be_bytes(counter));
        }
        let mask_blk = sha256(&mgf_in);
        let take = if db_len - out_pos < 32 {
            db_len - out_pos
        } else {
            32
        };
        let mut b: usize = 0;
        while b < take
            invariant
                0 <= b <= take,
                take <= 32,
                out_pos + take <= db_len,
                db_len <= 479,
                db_len + 33 == em_len,
                em_len <= 512,
                0 <= counter < 16,
                out_pos == (counter as usize) * 32,
                em@.len() == 512,
                em@.subrange(0, em_len as int) == em_seq,
                masked_db == em_seq.subrange(0, db_len as int),
                db_mask == spec_mgf1_sha256(h_seq, db_len as nat),
                db_mask.len() == db_len,
                spec_db == spec_pss_unmask_db(masked_db, db_mask),
                mask_blk@ == spec_sha256(h_seq + spec_u32_be_bytes(counter)),
                db@.len() == 480,
                forall|idx: int|
                    0 <= idx < (out_pos + b) as int
                        ==> #[trigger] db@[idx] == spec_db[idx],
            decreases take - b,
        {
            let ghost prev_db = db@;
            let pos = out_pos + b;
            let raw = em[pos] ^ mask_blk[b];
            db[pos] = if pos == 0 { raw & 0x7f } else { raw };
            proof {
                let cur = pos as int;
                lemma_mgf1_sha256_index(h_seq, db_len as nat, cur);
                assert(cur / 32 == counter as int);
                assert(((cur / 32) as u32) == counter);
                assert(cur % 32 == b as int);
                assert(db_mask[cur] == mask_blk@[b as int]);
                assert(em@[cur] == em_seq[cur]);
                assert(em_seq[cur] == masked_db[cur]);
                assert(db@[cur] == spec_db[cur]);
                assert forall|idx: int| 0 <= idx < (out_pos + b + 1) as int implies
                    #[trigger] db@[idx] == spec_db[idx]
                by {
                    if idx < cur {
                        assert(db@[idx] == prev_db[idx]);
                    }
                }
            }
            b += 1;
        }
        out_pos = out_pos + take;
        counter += 1;
    }
    if out_pos != db_len {
        return false;
    }

    proof {
        assert(db@.subrange(0, db_len as int) =~= spec_db);
    }
    let zero_pad_len = em_len - 66;
    let ghost expected_pad = Seq::new(zero_pad_len as nat, |_i: int| 0u8) + seq![0x01u8];
    let mut z: usize = 0;
    while z < zero_pad_len
        invariant
            0 <= z <= zero_pad_len,
            zero_pad_len + 66 == em_len,
            zero_pad_len + 33 == db_len,
            db_len + 33 == em_len,
            db_len <= 479,
            em_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            masked_db == em_seq.subrange(0, db_len as int),
            h_seq == em_seq.subrange(db_len as int, (db_len + 32) as int),
            db_mask == spec_mgf1_sha256(h_seq, db_len as nat),
            spec_db == spec_pss_unmask_db(masked_db, db_mask),
            db@.len() == 480,
            db@.subrange(0, db_len as int) == spec_db,
            expected_pad == Seq::new(zero_pad_len as nat, |_i: int| 0u8) + seq![0x01u8],
            forall|idx: int| 0 <= idx < (z as int) ==> #[trigger] db@[idx] == 0x00u8,
        decreases zero_pad_len - z,
    {
        if db[z] != 0x00 {
            proof {
                let bad = z as int;
                assert(spec_db.subrange(0, (zero_pad_len + 1) as int)[bad] == db@[bad]);
                assert(expected_pad[bad] == 0x00u8);
                assert(spec_db.subrange(0, (zero_pad_len + 1) as int) != expected_pad);
            }
            return false;
        }
        z += 1;
    }
    if db[zero_pad_len] != 0x01 {
        proof {
            let bad = zero_pad_len as int;
            assert(spec_db.subrange(0, (zero_pad_len + 1) as int)[bad] == db@[bad]);
            assert(expected_pad[bad] == 0x01u8);
            assert(spec_db.subrange(0, (zero_pad_len + 1) as int) != expected_pad);
        }
        return false;
    }
    proof {
        assert forall|idx: int| 0 <= idx < (zero_pad_len + 1) as int implies
            #[trigger] spec_db.subrange(0, (zero_pad_len + 1) as int)[idx] == expected_pad[idx]
        by {
            assert(spec_db[idx] == db@[idx]);
        }
        assert(spec_db.subrange(0, (zero_pad_len + 1) as int) =~= expected_pad);
    }

    let mut m_prime = [0u8; 72];
    let mut k: usize = 0;
    while k < 32
        invariant
            0 <= k <= 32,
            zero_pad_len + 33 == db_len,
            db_len <= 479,
            m_prime@.len() == 72,
            m_hash@.len() == 32,
            db@.len() == 480,
            db@.subrange(0, db_len as int) == spec_db,
            forall|idx: int| 0 <= idx < 8 ==> #[trigger] m_prime@[idx] == 0u8,
            forall|idx: int|
                8 <= idx < 8 + (k as int) ==> #[trigger] m_prime@[idx] == m_hash@[idx - 8],
            forall|idx: int|
                40 <= idx < 40 + (k as int)
                    ==> #[trigger] m_prime@[idx] == spec_db[(zero_pad_len + 1) as int + (idx - 40)],
        decreases 32 - k,
    {
        let ghost prev_mp = m_prime@;
        m_prime[8 + k] = m_hash[k];
        m_prime[40 + k] = db[zero_pad_len + 1 + k];
        proof {
            let db_idx = (zero_pad_len + 1 + k) as int;
            assert(db@[db_idx] == spec_db[db_idx]);
            assert forall|idx: int| 0 <= idx < 8 implies #[trigger] m_prime@[idx] == 0u8 by {
                assert(m_prime@[idx] == prev_mp[idx]);
            }
            assert forall|idx: int| 8 <= idx < 8 + (k + 1) as int implies
                #[trigger] m_prime@[idx] == m_hash@[idx - 8]
            by {
                if idx < 8 + (k as int) {
                    assert(m_prime@[idx] == prev_mp[idx]);
                }
            }
            assert forall|idx: int| 40 <= idx < 40 + (k + 1) as int implies
                #[trigger] m_prime@[idx] == spec_db[(zero_pad_len + 1) as int + (idx - 40)]
            by {
                if idx < 40 + (k as int) {
                    assert(m_prime@[idx] == prev_mp[idx]);
                }
            }
        }
        k += 1;
    }
    proof {
        let salt = spec_db.subrange((zero_pad_len + 1) as int, db_len as int);
        assert(m_prime@ =~= Seq::new(8, |_i: int| 0u8) + m_hash@ + salt);
    }
    let h_prime = sha256(&m_prime);
    let mut c: usize = 0;
    while c < 32
        invariant
            0 <= c <= 32,
            zero_pad_len + 66 == em_len,
            zero_pad_len + 33 == db_len,
            db_len + 33 == em_len,
            em_len <= 512,
            em_len == mod_be@.len(),
            em_seq == spec_rsa_em(mod_be@, sig@),
            masked_db == em_seq.subrange(0, db_len as int),
            h_seq == em_seq.subrange(db_len as int, (db_len + 32) as int),
            db_mask == spec_mgf1_sha256(h_seq, db_len as nat),
            spec_db == spec_pss_unmask_db(masked_db, db_mask),
            h_prime@.len() == 32,
            h_prime@
                == spec_sha256(
                    Seq::new(8, |_i: int| 0u8)
                        + m_hash@
                        + spec_db.subrange((zero_pad_len + 1) as int, db_len as int),
                ),
            em@.len() == 512,
            em@.subrange(0, em_len as int) == em_seq,
            forall|idx: int| 0 <= idx < (c as int) ==> #[trigger] h_prime@[idx] == h_seq[idx],
        decreases 32 - c,
    {
        if h_prime[c] != em[db_len + c] {
            proof {
                assert(em@[(db_len + c) as int] == em_seq[(db_len + c) as int]);
                assert(em_seq[(db_len + c) as int] == h_seq[c as int]);
                assert(h_seq != h_prime@);
            }
            return false;
        }
        proof {
            assert(em@[(db_len + c) as int] == em_seq[(db_len + c) as int]);
            assert(em_seq[(db_len + c) as int] == h_seq[c as int]);
        }
        c += 1;
    }
    proof {
        assert(h_seq =~= h_prime@);
    }
    true
}


} // verus!
