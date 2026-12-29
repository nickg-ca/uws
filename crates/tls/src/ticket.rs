//! TLS 1.3 stateless resumption ticket sealing, opening, and PSK binder.

use vstd::prelude::*;

use crate::aead::{
    chacha20_poly1305_compute_tag, chacha20_poly1305_encrypt, chacha20_xor, ct_barrier_u8,
    ct_eq_32, ct_select_u8, zeroize_16, zeroize_32, zeroize_slice,
};
use crate::sha256::{
    derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, read_u32_be, sha256, write_u32_be,
};
use crate::*;

verus! {

#[cfg(verus_only)]
use crate::aead::{
    lemma_chacha20_xor_involution, spec_chacha20_poly1305_tag, spec_chacha20_stream_byte,
    spec_rfc8439_chacha20_poly1305_tag,
};
#[cfg(verus_only)]
use crate::record::lemma_or_xor_eq_zero;
#[cfg(verus_only)]
use crate::sha256::{spec_derive_secret, spec_hkdf_expand_label, spec_hkdf_extract, spec_hmac_sha256, spec_sha256};

/// 42-byte stateless ticket plaintext:
/// `"UWST" || u16_be(cipher_suite) || u32_be(issued_epoch) || resumption_psk[0..32]`.
pub open spec fn spec_ticket_plaintext(
    cipher_suite: u16,
    issued_epoch: u32,
    resumption_psk: Seq<u8>,
) -> Seq<u8> {
    seq![
        0x55u8, 0x57u8, 0x53u8, 0x54u8,
        ((cipher_suite >> 8u16) & 0xffu16) as u8,
        (cipher_suite & 0xffu16) as u8,
        ((issued_epoch >> 24u32) & 0xffu32) as u8,
        ((issued_epoch >> 16u32) & 0xffu32) as u8,
        ((issued_epoch >> 8u32) & 0xffu32) as u8,
        (issued_epoch & 0xffu32) as u8,
    ] + resumption_psk.subrange(0, 32)
}

pub open spec fn spec_ticket_be_u32(b: Seq<u8>, off: int) -> u32 {
    ((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32)
}

pub open spec fn spec_ticket_pt_from_ct(
    ticket_key: Seq<u8>,
    nonce: Seq<u8>,
    ct: Seq<u8>,
) -> Seq<u8> {
    Seq::new(42, |k: int| ct[k] ^ spec_chacha20_stream_byte(ticket_key, 1, nonce, k))
}

/// Complete authentication and lifetime predicate for a 70-byte stateless resumption ticket.
pub open spec fn spec_ticket_valid(
    ticket_key: Seq<u8>,
    ticket: Seq<u8>,
    expected_cipher_suite: u16,
    cur_epoch: u32,
    max_age: u32,
) -> bool {
    let nonce = ticket.subrange(0, 12);
    let ct = ticket.subrange(12, 54);
    let tag = ticket.subrange(54, 70);
    let pt = spec_ticket_pt_from_ct(ticket_key, nonce, ct);
    let issued = spec_ticket_be_u32(pt, 6);
    &&& ticket.len() == 70
    &&& tag == spec_chacha20_poly1305_tag(ticket_key, nonce, spec_ticket_aad(), ct)
    &&& tag == spec_rfc8439_chacha20_poly1305_tag(ticket_key, nonce, spec_ticket_aad(), ct)
    &&& pt[0] == 0x55u8 && pt[1] == 0x57u8 && pt[2] == 0x53u8 && pt[3] == 0x54u8
    &&& pt[4] == (((expected_cipher_suite >> 8u16) & 0xffu16) as u8)
    &&& pt[5] == ((expected_cipher_suite & 0xffu16) as u8)
    &&& issued <= cur_epoch
    &&& (cur_epoch as int) - (issued as int) <= (max_age as int)
}

/// Round-trip theorem: any ticket produced by `seal_resumption_ticket` satisfies
/// `spec_ticket_valid` within its lifetime window and decrypts to the exact `resumption_psk`.
pub proof fn lemma_ticket_seal_open_roundtrip(
    ticket_key: Seq<u8>,
    nonce: Seq<u8>,
    resumption_psk: Seq<u8>,
    ticket: Seq<u8>,
    cipher_suite: u16,
    issued_epoch: u32,
    cur_epoch: u32,
    max_age: u32,
)
    requires
        ticket_key.len() == 32,
        nonce.len() == 12,
        resumption_psk.len() == 32,
        ticket.len() == 70,
        ticket.subrange(0, 12) == nonce,
        ({
            let pt = spec_ticket_plaintext(cipher_suite, issued_epoch, resumption_psk);
            let ct = ticket.subrange(12, 54);
            let tag = ticket.subrange(54, 70);
            &&& forall|k: int|
                0 <= k < 42
                    ==> #[trigger] ct[k] == (pt[k] ^ spec_chacha20_stream_byte(ticket_key, 1, nonce, k))
            &&& tag == spec_chacha20_poly1305_tag(ticket_key, nonce, spec_ticket_aad(), ct)
            &&& tag == spec_rfc8439_chacha20_poly1305_tag(ticket_key, nonce, spec_ticket_aad(), ct)
        }),
        issued_epoch <= cur_epoch,
        (cur_epoch as int) - (issued_epoch as int) <= (max_age as int),
    ensures
        spec_ticket_valid(ticket_key, ticket, cipher_suite, cur_epoch, max_age),
        spec_ticket_pt_from_ct(
            ticket_key,
            ticket.subrange(0, 12),
            ticket.subrange(12, 54),
        ).subrange(10, 42) == resumption_psk,
{
    let pt_orig = spec_ticket_plaintext(cipher_suite, issued_epoch, resumption_psk);
    let ct = ticket.subrange(12, 54);
    let pt_dec = spec_ticket_pt_from_ct(ticket_key, nonce, ct);
    assert(pt_orig.len() == 42);
    lemma_chacha20_xor_involution(ticket_key, 1, nonce, pt_orig, ct, pt_dec);
    assert(pt_dec == pt_orig);
    let b0 = pt_dec[6];
    let b1 = pt_dec[7];
    let b2 = pt_dec[8];
    let b3 = pt_dec[9];
    assert((((b0 as u32) << 24u32) | ((b1 as u32) << 16u32) | ((b2 as u32) << 8u32) | (b3 as u32))
        == issued_epoch) by (bit_vector)
        requires
            b0 == (((issued_epoch >> 24u32) & 0xffu32) as u8),
            b1 == (((issued_epoch >> 16u32) & 0xffu32) as u8),
            b2 == (((issued_epoch >> 8u32) & 0xffu32) as u8),
            b3 == ((issued_epoch & 0xffu32) as u8),
    ;
    assert(spec_ticket_be_u32(pt_dec, 6) == issued_epoch);
    assert(pt_dec.subrange(10, 42) =~= resumption_psk);
}

/// Seal a 42-byte stateless TLS 1.3 session resumption payload
/// (`"UWST" || u16_be(cipher_suite) || u32_be(issued_epoch) || resumption_psk`)
/// under `ticket_key` and `nonce` using `ChaCha20-Poly1305` (`AAD = "uws-tls13-nst-v1"`),
/// producing a 70-byte self-authenticating ticket (`nonce[12] || ciphertext[42] || tag[16]`).
#[inline(never)]
/// @ct_contract(id = TlsSealTicket, secret(ticket_key, nonce, resumption_psk), m2_secret(out_ticket))
pub fn seal_resumption_ticket(
    ticket_key: &[u8; 32],
    nonce: &[u8; 12],
    resumption_psk: &[u8; 32],
    out_ticket: &mut [u8; STATELESS_TICKET_LEN],
    cipher_suite: u16,
    issued_epoch: u32,
)
    ensures
        final(out_ticket)@.subrange(0, 12) == nonce@,
        ({
            let pt = spec_ticket_plaintext(cipher_suite, issued_epoch, resumption_psk@);
            let ct = final(out_ticket)@.subrange(12, 54);
            let tag = final(out_ticket)@.subrange(54, 70);
            &&& forall|k: int|
                0 <= k < 42
                    ==> #[trigger] ct[k]
                        == (pt[k] ^ spec_chacha20_stream_byte(ticket_key@, 1, nonce@, k))
            &&& tag == spec_chacha20_poly1305_tag(ticket_key@, nonce@, spec_ticket_aad(), ct)
            &&& tag == spec_rfc8439_chacha20_poly1305_tag(ticket_key@, nonce@, spec_ticket_aad(), ct)
        }),
{
    let mut pt = [0u8; 42];
    // Magic: "UWST" = [0x55, 0x57, 0x53, 0x54]
    pt[0] = 0x55;
    pt[1] = 0x57;
    pt[2] = 0x53;
    pt[3] = 0x54;
    write_u16_be(&mut pt, 4, cipher_suite);
    write_u32_be(&mut pt, 6, issued_epoch);
    let ghost b6 = pt@[6];
    let ghost b7 = pt@[7];
    let ghost b8 = pt@[8];
    let ghost b9 = pt@[9];
    proof {
        assert(
            b6 == (((issued_epoch >> 24u32) & 0xffu32) as u8)
                && b7 == (((issued_epoch >> 16u32) & 0xffu32) as u8)
                && b8 == (((issued_epoch >> 8u32) & 0xffu32) as u8)
                && b9 == ((issued_epoch & 0xffu32) as u8)
        ) by (bit_vector)
            requires
                (b6 as u64) * 0x100_0000u64 + (b7 as u64) * 0x1_0000u64
                    + (b8 as u64) * 0x100u64 + (b9 as u64) == (issued_epoch as u64);
    }
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            pt@[0] == 0x55u8 && pt@[1] == 0x57u8 && pt@[2] == 0x53u8 && pt@[3] == 0x54u8,
            pt@[4] == (((cipher_suite >> 8u16) & 0xffu16) as u8),
            pt@[5] == ((cipher_suite & 0xffu16) as u8),
            pt@[6] == (((issued_epoch >> 24u32) & 0xffu32) as u8),
            pt@[7] == (((issued_epoch >> 16u32) & 0xffu32) as u8),
            pt@[8] == (((issued_epoch >> 8u32) & 0xffu32) as u8),
            pt@[9] == ((issued_epoch & 0xffu32) as u8),
            forall|k: int| 0 <= k < i ==> #[trigger] pt@[10 + k] == resumption_psk@[k],
        decreases 32 - i,
    {
        pt[10 + i] = resumption_psk[i];
        i += 1;
    }
    let ghost pt_spec = spec_ticket_plaintext(cipher_suite, issued_epoch, resumption_psk@);
    proof {
        assert(pt@.len() == 42 && pt_spec.len() == 42);
        assert(resumption_psk@.subrange(0, 32) =~= resumption_psk@);
        assert forall|k: int| 0 <= k < 42 implies pt@[k] == pt_spec[k] by {
            if k < 10 {
                assert(pt@[k] == pt_spec[k]);
            } else {
                assert(pt@[10 + (k - 10)] == resumption_psk@[k - 10]);
                assert(pt_spec[k] == resumption_psk@.subrange(0, 32)[k - 10]);
            }
        };
        assert(pt@ =~= pt_spec);
    }

    let mut n: usize = 0;
    while n < 12
        invariant
            0 <= n <= 12,
            forall|k: int| 0 <= k < n ==> #[trigger] out_ticket@[k] == nonce@[k],
        decreases 12 - n,
    {
        out_ticket[n] = nonce[n];
        n += 1;
    }
    let ghost out_after_nonce = out_ticket@;

    let aad = ticket_aad();
    let _enc_len = chacha20_poly1305_encrypt(
        ticket_key,
        nonce,
        &aad,
        &pt,
        &mut out_ticket[12..STATELESS_TICKET_LEN],
    );
    proof {
        assert(_enc_len == 58);
        assert(out_ticket@.subrange(0, 12) =~= out_after_nonce.subrange(0, 12));
        assert(out_ticket@.subrange(0, 12) =~= nonce@);
        let tail = out_ticket@.subrange(12, 70);
        let ct = out_ticket@.subrange(12, 54);
        let tag = out_ticket@.subrange(54, 70);
        assert(tail.subrange(0, 42) =~= ct);
        assert(tail.subrange(42, 58) =~= tag);
        assert(aad@ == spec_ticket_aad());
        assert forall|k: int| 0 <= k < 42 implies
            #[trigger] ct[k] == (pt_spec[k] ^ spec_chacha20_stream_byte(ticket_key@, 1, nonce@, k))
        by {
            assert(ct[k] == tail[k]);
            assert(pt@[k] == pt_spec[k]);
        };
        assert(tag == spec_chacha20_poly1305_tag(ticket_key@, nonce@, spec_ticket_aad(), ct));
        assert(tag == spec_rfc8439_chacha20_poly1305_tag(ticket_key@, nonce@, spec_ticket_aad(), ct));
    }
    zeroize_slice(&mut pt);
}

/// Constant-time stateless TLS 1.3 resumption ticket authenticator and opener.
///
/// Verifies the `ChaCha20-Poly1305` authentication tag (`AAD = "uws-tls13-nst-v1"`),
/// `"UWST"` magic header, `expected_cipher_suite` binding, and lifetime window
/// (`issued_epoch <= cur_epoch && cur_epoch - issued_epoch <= max_age`) without
/// secret-dependent branches or memory accesses. Writes the 32-byte `resumption_psk`
/// to `out_psk` on success, or scrubs `out_psk` to all zeros on rejection.
#[inline(never)]
/// @ct_contract(id = TlsOpenTicket, secret(ticket_key, ticket), dae(max_age), ret = bool_m2)
pub fn open_resumption_ticket(
    ticket_key: &[u8; 32],
    ticket: &[u8; STATELESS_TICKET_LEN],
    out_psk: &mut [u8; 32],
    expected_cipher_suite: u16,
    cur_epoch: u32,
    max_age: u32,
) -> (ok: bool)
    ensures
        ok <==> spec_ticket_valid(ticket_key@, ticket@, expected_cipher_suite, cur_epoch, max_age),
        ok ==> final(out_psk)@ == spec_ticket_pt_from_ct(
            ticket_key@,
            ticket@.subrange(0, 12),
            ticket@.subrange(12, 54),
        ).subrange(10, 42),
        !ok ==> (forall|k: int| 0 <= k < 32 ==> final(out_psk)@[k] == 0u8),
{
    let mut nonce = [0u8; 12];
    let mut n: usize = 0;
    while n < 12
        invariant
            0 <= n <= 12,
            forall|k: int| 0 <= k < n ==> #[trigger] nonce@[k] == ticket@[k],
        decreases 12 - n,
    {
        nonce[n] = ticket[n];
        n += 1;
    }
    proof {
        assert(nonce@ =~= ticket@.subrange(0, 12));
    }

    let mut ct = [0u8; 42];
    let mut c: usize = 0;
    while c < 42
        invariant
            0 <= c <= 42,
            forall|k: int| 0 <= k < c ==> #[trigger] ct@[k] == ticket@[12 + k],
        decreases 42 - c,
    {
        ct[c] = ticket[12 + c];
        c += 1;
    }
    proof {
        assert(ct@ =~= ticket@.subrange(12, 54));
    }

    let mut got_tag = [0u8; 16];
    let mut t: usize = 0;
    while t < 16
        invariant
            0 <= t <= 16,
            forall|k: int| 0 <= k < t ==> #[trigger] got_tag@[k] == ticket@[54 + k],
        decreases 16 - t,
    {
        got_tag[t] = ticket[54 + t];
        t += 1;
    }
    proof {
        assert(got_tag@ =~= ticket@.subrange(54, 70));
    }

    let aad = ticket_aad();
    let mut expected_tag = chacha20_poly1305_compute_tag(ticket_key, &nonce, &aad, &ct);
    let mut pt = [0u8; 42];
    chacha20_xor(ticket_key, 1, &nonce, &ct, &mut pt);
    proof {
        assert(pt@ =~= spec_ticket_pt_from_ct(ticket_key@, nonce@, ct@));
    }

    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> got_tag@[k] == expected_tag@[k]),
        decreases 16 - i,
    {
        let prev = diff;
        let gi = got_tag[i];
        let ei = expected_tag[i];
        proof {
            lemma_or_xor_eq_zero(prev, gi, ei);
        }
        // CT: prevent short-circuit branch in constant-time comparison.
        diff = ct_barrier_u8(prev | (gi ^ ei));
        i += 1;
    }
    proof {
        assert((diff == 0u8) <==> (got_tag@ == expected_tag@)) by {
            if got_tag@ == expected_tag@ {
                assert(forall|k: int| 0 <= k < 16 ==> got_tag@[k] == expected_tag@[k]);
            }
            if forall|k: int| 0 <= k < 16 ==> got_tag@[k] == expected_tag@[k] {
                assert(got_tag@ =~= expected_tag@);
            }
        }
    }

    let cs_hi: u8 = ((expected_cipher_suite >> 8) & 0xff) as u8;
    let cs_lo: u8 = (expected_cipher_suite & 0xff) as u8;
    proof { lemma_or_xor_eq_zero(diff, pt@[0], 0x55u8); }
    // CT: prevent short-circuit branch in constant-time comparison.
    diff = ct_barrier_u8(diff | (pt[0] ^ 0x55u8));
    proof { lemma_or_xor_eq_zero(diff, pt@[1], 0x57u8); }
    // CT: prevent short-circuit branch in constant-time comparison.
    diff = ct_barrier_u8(diff | (pt[1] ^ 0x57u8));
    proof { lemma_or_xor_eq_zero(diff, pt@[2], 0x53u8); }
    // CT: prevent short-circuit branch in constant-time comparison.
    diff = ct_barrier_u8(diff | (pt[2] ^ 0x53u8));
    proof { lemma_or_xor_eq_zero(diff, pt@[3], 0x54u8); }
    // CT: prevent short-circuit branch in constant-time comparison.
    diff = ct_barrier_u8(diff | (pt[3] ^ 0x54u8));
    proof { lemma_or_xor_eq_zero(diff, pt@[4], cs_hi); }
    // CT: prevent short-circuit branch in constant-time comparison.
    diff = ct_barrier_u8(diff | (pt[4] ^ cs_hi));
    proof { lemma_or_xor_eq_zero(diff, pt@[5], cs_lo); }
    // CT: prevent short-circuit branch in constant-time comparison.
    diff = ct_barrier_u8(diff | (pt[5] ^ cs_lo));

    let issued = read_u32_be(&pt, 6);
    let diff_u32: u32 = diff as u32;
    let diff_zero_raw: u8 = ((0x100u32 - diff_u32) >> 8) as u8;
    assert((diff_zero_raw <= 1u8) && ((diff_zero_raw == 1u8) <==> (diff == 0u8))) by (bit_vector)
        requires
            diff_u32 == (diff as u32),
            diff_zero_raw == ((sub(0x100u32, diff_u32) >> 8u32) as u8),
    ;
    // CT: prevent short-circuit branch in constant-time comparison.
    let diff_zero = ct_barrier_u8(diff_zero_raw);

    let iss64: u64 = issued as u64;
    let cur64: u64 = cur_epoch as u64;
    let max64: u64 = max_age as u64;
    let d1: u64 = (0x1_0000_0000u64 + cur64) - iss64;
    let d2: u64 = (0x1_0000_0000u64 + iss64 + max64) - cur64;
    let nf_raw: u8 = ((d1 >> 32) & 1u64) as u8;
    let ne_raw: u8 = (((d2 >> 32) | (d2 >> 33)) & 1u64) as u8;
    assert(
        (nf_raw <= 1u8)
            && (ne_raw <= 1u8)
            && ((nf_raw == 1u8) <==> (issued <= cur_epoch))
            && ((ne_raw == 1u8) <==> (cur64 <= add(iss64, max64)))
    ) by (bit_vector)
        requires
            iss64 == (issued as u64),
            cur64 == (cur_epoch as u64),
            max64 == (max_age as u64),
            d1 == sub(add(0x1_0000_0000u64, cur64), iss64),
            d2 == sub(add(add(0x1_0000_0000u64, iss64), max64), cur64),
            nf_raw == (((d1 >> 32u64) & 1u64) as u8),
            ne_raw == ((((d2 >> 32u64) | (d2 >> 33u64)) & 1u64) as u8),
    ;
    // CT: prevent secret-dependent branch or compiler folding.
    let not_future = ct_barrier_u8(nf_raw);
    // CT: prevent secret-dependent branch or compiler folding.
    let not_expired = ct_barrier_u8(ne_raw);

    let ok_u8_raw: u8 = diff_zero & not_future & not_expired;
    assert(
        (ok_u8_raw <= 1u8)
            && ((ok_u8_raw == 1u8) <==> (diff_zero == 1u8 && not_future == 1u8 && not_expired == 1u8))
    ) by (bit_vector)
        requires
            diff_zero <= 1u8,
            not_future <= 1u8,
            not_expired <= 1u8,
            ok_u8_raw == (diff_zero & not_future & not_expired),
    ;
    // CT: prevent short-circuit branch in constant-time comparison.
    let all_ok = ct_barrier_u8(ok_u8_raw);
    let ghost pt_view = pt@;

    let mut k: usize = 0;
    while k < 32
        invariant
            0 <= k <= 32,
            all_ok <= 1u8,
            pt@ == pt_view,
            all_ok == 1u8 ==> (forall|m: int| 0 <= m < k ==> #[trigger] out_psk@[m] == pt@[10 + m]),
            all_ok == 0u8 ==> (forall|m: int| 0 <= m < k ==> out_psk@[m] == 0u8),
        decreases 32 - k,
    {
        out_psk[k] = ct_select_u8(0u8, pt[10 + k], all_ok);
        k += 1;
    }
    proof {
        assert(ticket@.len() == 70);
        assert(nonce@ == ticket@.subrange(0, 12));
        assert(ct@ == ticket@.subrange(12, 54));
        assert(got_tag@ == ticket@.subrange(54, 70));
        assert(aad@ == spec_ticket_aad());
        assert(pt_view == spec_ticket_pt_from_ct(ticket_key@, nonce@, ct@));
        let pb0 = pt_view[6];
        let pb1 = pt_view[7];
        let pb2 = pt_view[8];
        let pb3 = pt_view[9];
        assert((issued as u64) == (((pb0 as u32) << 24u32)
            | ((pb1 as u32) << 16u32)
            | ((pb2 as u32) << 8u32)
            | (pb3 as u32)) as u64) by (bit_vector)
            requires
                (issued as u64) == add(
                    add(
                        add(mul(pb0 as u64, 0x100_0000u64), mul(pb1 as u64, 0x1_0000u64)),
                        mul(pb2 as u64, 0x100u64),
                    ),
                    pb3 as u64,
                );
        assert(issued == spec_ticket_be_u32(pt_view, 6));
        assert(expected_tag@ == spec_chacha20_poly1305_tag(ticket_key@, nonce@, spec_ticket_aad(), ct@));
        assert(expected_tag@ == spec_rfc8439_chacha20_poly1305_tag(ticket_key@, nonce@, spec_ticket_aad(), ct@));
        assert((cur64 <= add(iss64, max64)) <==> ((cur_epoch as int) - (issued as int) <= (max_age as int)));
        assert((all_ok == 1u8) <==> (
            got_tag@ == expected_tag@
            && pt_view[0] == 0x55u8 && pt_view[1] == 0x57u8
            && pt_view[2] == 0x53u8 && pt_view[3] == 0x54u8
            && pt_view[4] == cs_hi && pt_view[5] == cs_lo
            && issued <= cur_epoch
            && (cur_epoch as int) - (issued as int) <= (max_age as int)
        ));
        assert((all_ok == 1u8) <==> spec_ticket_valid(
            ticket_key@,
            ticket@,
            expected_cipher_suite,
            cur_epoch,
            max_age,
        ));
        if all_ok == 1u8 {
            assert(out_psk@ =~= pt_view.subrange(10, 42));
        }
    }

    zeroize_slice(&mut pt);
    zeroize_16(&mut expected_tag);
    all_ok == 1u8
}

pub open spec fn spec_tls13_finished_verify_data(
    base_key: Seq<u8>,
    transcript_hash: Seq<u8>,
) -> Seq<u8> {
    let fk = spec_hkdf_expand_label(
        base_key,
        seq![0x66u8, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64], // "finished"
        Seq::empty(),
        32,
    );
    spec_hmac_sha256(fk, transcript_hash)
}

pub open spec fn spec_compute_psk_binder(
    resumption_psk: Seq<u8>,
    ch_trunc_hash: Seq<u8>,
) -> Seq<u8> {
    let early_secret = spec_hkdf_extract(Seq::new(32, |_i: int| 0u8), resumption_psk);
    let binder_key = spec_derive_secret(
        early_secret,
        seq![0x72u8, 0x65, 0x73, 0x20, 0x62, 0x69, 0x6e, 0x64, 0x65, 0x72], // "res binder"
        spec_sha256(Seq::empty()),
    );
    spec_tls13_finished_verify_data(binder_key, ch_trunc_hash)
}

/// Compute the RFC 8446 §4.2.11.2 resumption PSK binder over `ch_trunc_hash`
/// (`SHA-256(ClientHello[..ch_trunc_hs_len])`).
#[inline(never)]
pub fn compute_psk_binder(
    resumption_psk: &[u8; 32],
    ch_trunc_hash: &[u8; 32],
) -> (binder: [u8; 32])
    ensures
        binder@ == spec_compute_psk_binder(resumption_psk@, ch_trunc_hash@),
{
    let zero_32 = [0u8; 32];
    let empty_bytes: [u8; 0] = [];
    let empty_hash = sha256(&empty_bytes);
    // "res binder"
    let label_res_binder: [u8; 10] = [0x72, 0x65, 0x73, 0x20, 0x62, 0x69, 0x6e, 0x64, 0x65, 0x72];
    // "finished"
    let label_finished: [u8; 8] = [0x66, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64];
    proof {
        assert(zero_32@ =~= Seq::new(32, |_i: int| 0u8));
        assert(empty_bytes@ =~= Seq::<u8>::empty());
        assert(label_res_binder@ =~= seq![0x72u8, 0x65, 0x73, 0x20, 0x62, 0x69, 0x6e, 0x64, 0x65, 0x72]);
        assert(label_finished@ =~= seq![0x66u8, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64]);
    }

    let mut early_secret = hkdf_extract(&zero_32, resumption_psk);
    let mut binder_key = derive_secret(&early_secret, &label_res_binder, &empty_hash);
    let mut finished_key = [0u8; 32];
    hkdf_expand_label(&binder_key, &label_finished, &empty_bytes, &mut finished_key);
    let binder = hmac_sha256(&finished_key, ch_trunc_hash);

    zeroize_32(&mut early_secret);
    zeroize_32(&mut binder_key);
    zeroize_32(&mut finished_key);
    binder
}

/// Constant-time RFC 8446 §4.2.11.2 resumption PSK binder verification.
#[inline(never)]
/// @ct_contract(id = TlsVerifyPskBinder, secret(resumption_psk, ch_trunc_hash, offered_binder), ret = bool_m2)
pub fn verify_psk_binder_ct(
    resumption_psk: &[u8; 32],
    ch_trunc_hash: &[u8; 32],
    offered_binder: &[u8; 32],
) -> (ok: bool)
    ensures
        ok <==> (offered_binder@ == spec_compute_psk_binder(resumption_psk@, ch_trunc_hash@)),
{
    let mut expected_binder = compute_psk_binder(resumption_psk, ch_trunc_hash);
    let ok = ct_eq_32(&expected_binder, offered_binder);
    zeroize_32(&mut expected_binder);
    ok
}


} // verus!
