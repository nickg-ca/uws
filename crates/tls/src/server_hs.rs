//! TLS 1.3 server handshake flight generation and client Finished verification.

use vstd::prelude::*;

use crate::aead::{
    ct_barrier_u8, ct_eq_32, ct_is_zero_32, zeroize_12, zeroize_32, zeroize_64, zeroize_slice,
};
use crate::p384::p384_ecdsa_sign_der;
use crate::sha256::{
    Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, sha256, write_u32_be,
};
use crate::x25519::{x25519, x25519_basepoint};
use crate::*;

verus! {

#[cfg(verus_only)]
use crate::aead::spec_tls13_record_nonce;
#[cfg(verus_only)]
use crate::math::spec_be_bytes_prefix;
#[cfg(verus_only)]
use crate::p384::{
    spec_ecdsa_p384_signed_k, spec_encode_der_ecdsa_sig48,
    spec_p384_n, spec_p384_nonce_k,
};
#[cfg(verus_only)]
use crate::sha256::{
    spec_hkdf_extract, spec_sha256, spec_sha256_ctx_matches,
};
#[cfg(verus_only)]
use crate::sha384::spec_sha384;
#[cfg(verus_only)]
use crate::x509::spec_tls13_server_cv_message;

/// Functional equivalence predicate asserting that `tk` holds the derived TLS 1.3
/// traffic key and IV for `(cipher_suite, traffic_secret)`.
pub open spec fn spec_traffic_keys_match(
    tk: TrafficKeys,
    cipher_suite: u16,
    traffic_secret: Seq<u8>,
) -> bool {
    tk.cipher_suite == cipher_suite
        && tk.key@ == spec_derive_traffic_key_bytes(cipher_suite, traffic_secret)
        && tk.iv@ == spec_derive_traffic_iv(traffic_secret)
}

/// Functional predicate asserting that a resumed handshake carries a valid ticket and binder.
#[verifier::opaque]
pub open spec fn spec_resumed_ticket_binder_ok(
    ch: ClientHelloParsed,
    client_hello_hs: Seq<u8>,
    ticket_key: Option<&[u8; 32]>,
    cur_epoch: u32,
) -> bool {
    ticket_key is Some
        && ch.ch_trunc_hs_len <= client_hello_hs.len()
        && ({
            let tkey = ticket_key->Some_0@;
            let psk = spec_ticket_pt_from_ct(
                tkey,
                ch.offered_ticket@.subrange(0, 12),
                ch.offered_ticket@.subrange(12, 54),
            ).subrange(10, 42);
            &&& spec_ticket_valid(
                tkey,
                ch.offered_ticket@,
                ch.cipher_suite,
                cur_epoch,
                DEFAULT_TICKET_LIFETIME_SECS,
            )
            &&& ch.offered_binder@ == spec_compute_psk_binder(
                psk,
                spec_sha256(client_hello_hs.subrange(0, ch.ch_trunc_hs_len as int)),
            )
        })
}

/// Expected server `EncryptedExtensions` handshake message bytes under RFC 7301 §3.1:
/// selects `"http/1.1"` iff `has_alpn == true`, otherwise emits empty `EncryptedExtensions`.
pub open spec fn spec_server_ee_hs(has_alpn: bool) -> Seq<u8> {
    if has_alpn {
        seq![
            TLS_HS_ENCRYPTED_EXTENSIONS, 0x00u8, 0x00u8, 0x11u8,
            0x00u8, 0x0fu8,
            0x00u8, 0x10u8, 0x00u8, 0x0bu8,
            0x00u8, 0x09u8,
            0x08u8, 0x68u8, 0x74u8, 0x74u8, 0x70u8, 0x2fu8, 0x31u8, 0x2eu8, 0x31u8,
        ]
    } else {
        seq![TLS_HS_ENCRYPTED_EXTENSIONS, 0x00u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8]
    }
}

/// Functional key-schedule, transcript, and resumption-authentication witness predicate.
#[verifier::opaque]
pub open spec fn spec_server_hs_keys_consistent_with(
    ch: ClientHelloParsed,
    client_hello_hs: Seq<u8>,
    out_flight: Seq<u8>,
    out_keys: Tls13ResumableSessionKeys,
    ticket_key: Option<&[u8; 32]>,
    cur_epoch: u32,
    hs_secret: Seq<u8>,
    th_s_fin: Seq<u8>,
    full_transcript: Seq<u8>,
    m_before_sfin: Seq<u8>,
) -> bool {
    let sid_len = ch.session_id_len as int;
    let is_hybrid = ch.key_share_group == TLS_GROUP_X25519MLKEM768;
    let ks_ext_total_len: int = if is_hybrid { 1128 } else { 40 };
    let sh_exts_len: int = 6 + ks_ext_total_len + (if out_keys.resumed { 6int } else { 0int });
    let sh_rec_len: int = 5 + 4 + 40 + sid_len + sh_exts_len;
    let sh_hs = out_flight.subrange(5, sh_rec_len);
    let m_after_ee = client_hello_hs + sh_hs + spec_server_ee_hs(ch.has_alpn_ext);
    let th_hello = spec_sha256(client_hello_hs + sh_hs);
    let c_hs = spec_tls13_c_hs_traffic(hs_secret, th_hello);
    let s_hs = spec_tls13_s_hs_traffic(hs_secret, th_hello);
    let ms = spec_tls13_master_secret(hs_secret);
    let c_ap = spec_tls13_c_ap_traffic(ms, th_s_fin);
    let s_ap = spec_tls13_s_ap_traffic(ms, th_s_fin);
    &&& sh_rec_len <= out_flight.len()
    &&& hs_secret.len() == 32
    &&& th_s_fin.len() == 32
    &&& m_before_sfin.len() >= m_after_ee.len()
    &&& m_before_sfin.subrange(0, m_after_ee.len() as int) == m_after_ee
    &&& full_transcript == m_before_sfin
        + seq![TLS_HS_FINISHED, 0x00u8, 0x00u8, 32u8]
        + spec_tls13_finished_verify_data(s_hs, spec_sha256(m_before_sfin))
    &&& th_s_fin == spec_sha256(full_transcript)
    &&& spec_sha256_ctx_matches(&out_keys.transcript_after_sfin, full_transcript)
    &&& spec_traffic_keys_match(out_keys.c_hs_keys, ch.cipher_suite, c_hs)
    &&& spec_traffic_keys_match(out_keys.c_ap_keys, ch.cipher_suite, c_ap)
    &&& spec_traffic_keys_match(out_keys.s_ap_keys, ch.cipher_suite, s_ap)
    &&& out_keys.expected_client_verify_data@
        == spec_tls13_finished_verify_data(c_hs, th_s_fin)
    &&& (out_keys.resumed ==> spec_resumed_ticket_binder_ok(
        ch,
        client_hello_hs,
        ticket_key,
        cur_epoch,
    ))
}

proof fn lemma_server_hs_keys_consistent_intro(
    ch: ClientHelloParsed,
    client_hello_hs: Seq<u8>,
    out_flight: Seq<u8>,
    out_keys: Tls13ResumableSessionKeys,
    ticket_key: Option<&[u8; 32]>,
    cur_epoch: u32,
    hs_secret: Seq<u8>,
    th_hello: Seq<u8>,
    sh_rec_len: int,
    th_s_fin: Seq<u8>,
    full_transcript: Seq<u8>,
    m_before_sfin: Seq<u8>,
)
    requires
        sh_rec_len == 5 + 4 + 40 + (ch.session_id_len as int)
            + 6 + (if ch.key_share_group == TLS_GROUP_X25519MLKEM768 { 1128int } else { 40int })
            + (if out_keys.resumed { 6int } else { 0int }),
        sh_rec_len <= out_flight.len(),
        hs_secret.len() == 32,
        th_s_fin.len() == 32,
        th_hello == spec_sha256(client_hello_hs + out_flight.subrange(5, sh_rec_len)),
        ({
            let m_after_ee = client_hello_hs + out_flight.subrange(5, sh_rec_len) + spec_server_ee_hs(ch.has_alpn_ext);
            m_before_sfin.len() >= m_after_ee.len()
                && m_before_sfin.subrange(0, m_after_ee.len() as int) == m_after_ee
        }),
        full_transcript == m_before_sfin
            + seq![TLS_HS_FINISHED, 0x00u8, 0x00u8, 32u8]
            + spec_tls13_finished_verify_data(
                spec_tls13_s_hs_traffic(hs_secret, th_hello),
                spec_sha256(m_before_sfin),
            ),
        th_s_fin == spec_sha256(full_transcript),
        spec_sha256_ctx_matches(&out_keys.transcript_after_sfin, full_transcript),
        spec_traffic_keys_match(
            out_keys.c_hs_keys,
            ch.cipher_suite,
            spec_tls13_c_hs_traffic(hs_secret, th_hello),
        ),
        spec_traffic_keys_match(
            out_keys.c_ap_keys,
            ch.cipher_suite,
            spec_tls13_c_ap_traffic(spec_tls13_master_secret(hs_secret), th_s_fin),
        ),
        spec_traffic_keys_match(
            out_keys.s_ap_keys,
            ch.cipher_suite,
            spec_tls13_s_ap_traffic(spec_tls13_master_secret(hs_secret), th_s_fin),
        ),
        out_keys.expected_client_verify_data@
            == spec_tls13_finished_verify_data(
                spec_tls13_c_hs_traffic(hs_secret, th_hello),
                th_s_fin,
            ),
        out_keys.resumed ==> spec_resumed_ticket_binder_ok(
            ch,
            client_hello_hs,
            ticket_key,
            cur_epoch,
        ),
    ensures
        spec_server_hs_keys_consistent(
            ch,
            client_hello_hs,
            out_flight,
            out_keys,
            ticket_key,
            cur_epoch,
        ),
{
    assert(spec_server_hs_keys_consistent_with(
        ch,
        client_hello_hs,
        out_flight,
        out_keys,
        ticket_key,
        cur_epoch,
        hs_secret,
        th_s_fin,
        full_transcript,
        m_before_sfin,
    )) by {
        reveal(spec_server_hs_keys_consistent_with);
    };
}

/// Functional key-schedule, transcript, and resumption-authentication predicate for
/// a successful `build_server_handshake_flight_resumable_into` flight.
pub open spec fn spec_server_hs_keys_consistent(
    ch: ClientHelloParsed,
    client_hello_hs: Seq<u8>,
    out_flight: Seq<u8>,
    out_keys: Tls13ResumableSessionKeys,
    ticket_key: Option<&[u8; 32]>,
    cur_epoch: u32,
) -> bool {
    exists|hs_secret: Seq<u8>, th_s_fin: Seq<u8>, full_transcript: Seq<u8>, m_before_sfin: Seq<u8>|
        #[trigger] spec_server_hs_keys_consistent_with(
            ch,
            client_hello_hs,
            out_flight,
            out_keys,
            ticket_key,
            cur_epoch,
            hs_secret,
            th_s_fin,
            full_transcript,
            m_before_sfin,
        )
}

/// Functional soundness predicate for an accepted TLS 1.3 client `Finished` record (`seq = 0`).
pub open spec fn spec_client_finished_record_valid(
    c_hs_keys: TrafficKeys,
    record: Seq<u8>,
    expected_verify_data: Seq<u8>,
) -> bool {
    exists|inner: Seq<u8>|
        spec_tls13_record_decrypt_valid(
            c_hs_keys,
            0,
            record,
            TLS_CONTENT_HANDSHAKE,
            36,
            inner,
        )
        && inner[0] == TLS_HS_FINISHED
        && inner[1] == 0x00u8
        && inner[2] == 0x00u8
        && inner[3] == 32u8
        && inner.subrange(4, 36) == expected_verify_data
}


/// Complete session keys and expected client Finished tag produced when the server
/// generates its TLS 1.3 handshake flight.
#[derive(Clone, Copy)]
pub struct Tls13SessionKeys {
    pub c_hs_keys: TrafficKeys,
    pub c_ap_keys: TrafficKeys,
    pub s_ap_keys: TrafficKeys,
    pub expected_client_verify_data: [u8; 32],
}

impl Tls13SessionKeys {
    /// Scrub all handshake/application traffic keys and expected client Finished tag.
    pub fn zeroize(&mut self) {
        self.c_hs_keys.zeroize();
        self.c_ap_keys.zeroize();
        self.s_ap_keys.zeroize();
        zeroize_32(&mut self.expected_client_verify_data);
    }
}

/// Resumable TLS 1.3 server session state extending traffic keys with `master_secret`,
/// the running SHA-256 transcript state immediately after server `Finished`, and whether
/// the session was established via stateless `psk_dhe_ke` resumption.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Tls13ResumableSessionKeys {
    pub expected_client_verify_data: [u8; 32],
    pub master_secret: [u8; 32],
    pub transcript_after_sfin: Sha256,
    pub c_hs_keys: TrafficKeys,
    pub c_ap_keys: TrafficKeys,
    pub s_ap_keys: TrafficKeys,
    pub resumed: bool,
}

impl Tls13ResumableSessionKeys {
    pub open spec fn wf(&self) -> bool {
        self.transcript_after_sfin.wf()
    }

    pub const fn zeroed() -> (s: Tls13ResumableSessionKeys)
        ensures
            s.wf(),
            !s.resumed,
    {
        let ztk = TrafficKeys {
            cipher_suite: 0,
            key: [0u8; 32],
            iv: [0u8; 12],
        };
        Tls13ResumableSessionKeys {
            c_hs_keys: ztk,
            c_ap_keys: ztk,
            s_ap_keys: ztk,
            expected_client_verify_data: [0u8; 32],
            master_secret: [0u8; 32],
            transcript_after_sfin: Sha256 {
                state: [0u32; 8],
                buf: [0u8; 64],
                buf_len: 0,
                total_bytes: 0,
            },
            resumed: false,
        }
    }

    /// Scrub all handshake/application traffic keys, master secret, expected verify_data,
    /// and buffered SHA-256 transcript bytes.
    #[inline(never)]
    pub fn zeroize(&mut self)
        ensures
            final(self).wf(),
            !final(self).resumed,
            forall|k: int| 0 <= k < 32 ==> final(self).master_secret@[k] == 0u8,
            forall|k: int| 0 <= k < 32 ==> final(self).expected_client_verify_data@[k] == 0u8,
    {
        self.c_hs_keys.zeroize();
        self.c_ap_keys.zeroize();
        self.s_ap_keys.zeroize();
        zeroize_32(&mut self.expected_client_verify_data);
        zeroize_32(&mut self.master_secret);
        self.transcript_after_sfin.zeroize();
        self.resumed = false;
    }

    /// Convert into legacy `Tls13SessionKeys`, scrubbing `master_secret` and transcript buffer.
    pub fn into_session_keys(&mut self) -> (sk: Tls13SessionKeys)
        ensures
            final(self).wf(),
            forall|k: int| 0 <= k < 32 ==> final(self).master_secret@[k] == 0u8,
    {
        let sk = Tls13SessionKeys {
            c_hs_keys: self.c_hs_keys,
            c_ap_keys: self.c_ap_keys,
            s_ap_keys: self.s_ap_keys,
            expected_client_verify_data: self.expected_client_verify_data,
        };
        zeroize_32(&mut self.master_secret);
        zeroize_64(&mut self.transcript_after_sfin.buf);
        self.transcript_after_sfin.buf_len = 0;
        self.transcript_after_sfin.total_bytes = 0;
        sk
    }
}

/// Build the TLS 1.3 server handshake flight, supporting stateless `psk_dhe_ke` session
/// resumption when `ticket_key` is `Some` and `ch` carries an authentic, unexpired ticket
/// and matching RFC 8446 §4.2.11.2 binder (skipping `Certificate` and `CertificateVerify`
/// on resumption while preserving ephemeral `X25519` forward secrecy).
/// Build a 7-byte plaintext TLS 1.3 alert record (`TLS_CONTENT_ALERT`, legacy 0x0303, len 2).
pub fn build_plaintext_alert_record(level: u8, desc: u8) -> (rec: [u8; 7]) {
    [TLS_CONTENT_ALERT, 0x03, 0x03, 0x00, 0x02, level, desc]
}

#[inline(never)]
/// @ct_contract(id = ServerBuildCertVerify, secret(th_cert, cert_priv), dae(cert_key_alg), entry_pub(cv_hs), exit_pub(cv_hs, 0..ret), ret = usize(0..=112))
pub(crate) fn build_server_certificate_verify(
    th_cert: &[u8; 32],
    cert_key_alg: u8,
    cert_priv: &[u8; 48],
    cv_hs: &mut [u8; 116],
) -> (cv_hs_len: usize)
    ensures
        16 <= cv_hs_len <= 112,
        ({
            let sig_len = cv_hs_len - 8;
            let body_len = cv_hs_len - 4;
            let digest = spec_sha384(spec_tls13_server_cv_message(th_cert@));
            &&& 8 <= sig_len <= 104
            &&& final(cv_hs)@[0] == TLS_HS_CERTIFICATE_VERIFY
            &&& final(cv_hs)@[1] == 0x00u8
            &&& final(cv_hs)@[2] == 0x00u8
            &&& final(cv_hs)@[3] == (body_len as u8)
            &&& final(cv_hs)@[4] == 0x05u8
            &&& final(cv_hs)@[5] == 0x03u8
            &&& final(cv_hs)@[6] == 0x00u8
            &&& final(cv_hs)@[7] == (sig_len as u8)
            &&& exists|sig: Seq<u8>, h2o: Seq<u8>|
                sig.len() == 96
                && h2o.len() == 48
                && spec_be_bytes_prefix(h2o, 48)
                    == spec_be_bytes_prefix(digest, 48) % spec_p384_n()
                && #[trigger] spec_ecdsa_p384_signed_k(
                    cert_priv@,
                    digest,
                    sig,
                    spec_p384_nonce_k(cert_priv@, h2o),
                )
                && spec_encode_der_ecdsa_sig48(sig)
                    == final(cv_hs)@.subrange(8, cv_hs_len as int)
        }),
{
    let mut cv_input = [0x20u8; 130];
    // "TLS 1.3, server CertificateVerify" (33 bytes)
    let cv_ctx: [u8; 33] = [
        0x54, 0x4c, 0x53, 0x20, 0x31, 0x2e, 0x33, 0x2c, 0x20, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72,
        0x20, 0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x65, 0x56, 0x65, 0x72,
        0x69, 0x66, 0x79,
    ];
    let mut cx: usize = 0;
    while cx < 33
        invariant
            0 <= cx <= 33,
            forall|k: int| 0 <= k < 64 ==> cv_input@[k] == 0x20u8,
            forall|k: int| 0 <= k < cx ==> #[trigger] cv_input@[64 + k] == cv_ctx@[k],
        decreases 33 - cx,
    {
        cv_input[64 + cx] = cv_ctx[cx];
        cx += 1;
    }
    cv_input[97] = 0x00;
    let mut ct: usize = 0;
    while ct < 32
        invariant
            0 <= ct <= 32,
            forall|k: int| 0 <= k < 64 ==> cv_input@[k] == 0x20u8,
            forall|k: int| 0 <= k < 33 ==> #[trigger] cv_input@[64 + k] == cv_ctx@[k],
            cv_input@[97] == 0x00u8,
            forall|k: int| 0 <= k < ct ==> #[trigger] cv_input@[98 + k] == th_cert@[k],
        decreases 32 - ct,
    {
        cv_input[98 + ct] = th_cert[ct];
        ct += 1;
    }
    proof {
        let exp_cv = spec_tls13_server_cv_message(th_cert@);
        assert(cv_input@.len() == 130 && exp_cv.len() == 130);
        assert forall|k: int| 0 <= k < 130 implies cv_input@[k] == exp_cv[k] by {
            if k < 64 {
                assert(cv_input@[k] == 0x20u8);
            } else if k < 97 {
                assert(cv_input@[64 + (k - 64)] == cv_ctx@[k - 64]);
            } else if k == 97 {
                assert(cv_input@[97] == 0x00u8);
            } else {
                assert(cv_input@[98 + (k - 98)] == th_cert@[k - 98]);
            }
        };
        assert(cv_input@ =~= exp_cv);
    }
    let mut sig_der = [0u8; 104];
    let sig_len = {
        let _ = cert_key_alg;
        let cv_hash = crate::sha384::sha384(&cv_input);
        // SignatureScheme ecdsa_secp384r1_sha384 = 0x0503
        cv_hs[4] = 0x05;
        cv_hs[5] = 0x03;
        p384_ecdsa_sign_der(cert_priv, &cv_hash, &mut sig_der)
    };
    if sig_len > 104 {
        return 16;
    }

    let cv_body_len = 4 + sig_len;
    let cv_hs_len = 4 + cv_body_len;
    cv_hs[0] = TLS_HS_CERTIFICATE_VERIFY;
    cv_hs[1] = 0x00;
    cv_hs[2] = 0x00;
    cv_hs[3] = cv_body_len as u8;
    cv_hs[6] = 0x00;
    cv_hs[7] = sig_len as u8;
    // Copy all 104 bytes of `sig_der` unconditionally so the copy does not branch on
    // `sig_len`; only `&cv_hs[..cv_hs_len]` (`cv_hs_len == 8 + sig_len <= 112`) is hashed and encrypted.
    let mut cs: usize = 0;
    while cs < 104
        invariant
            0 <= cs <= 104,
            cv_hs@[0] == TLS_HS_CERTIFICATE_VERIFY,
            cv_hs@[1] == 0x00u8,
            cv_hs@[2] == 0x00u8,
            cv_hs@[3] == (cv_body_len as u8),
            cv_hs@[4] == 0x05u8,
            cv_hs@[5] == 0x03u8,
            cv_hs@[6] == 0x00u8,
            cv_hs@[7] == (sig_len as u8),
            forall|k: int| 0 <= k < cs ==> #[trigger] cv_hs@[8 + k] == sig_der@[k],
        decreases 104 - cs,
    {
        cv_hs[8 + cs] = sig_der[cs];
        cs += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < (sig_len as int) implies
            cv_hs@.subrange(8, cv_hs_len as int)[k] == sig_der@.subrange(0, sig_len as int)[k]
        by {
            assert(cv_hs@[8 + k] == sig_der@[k]);
        };
        assert(cv_hs@.subrange(8, cv_hs_len as int) =~= sig_der@.subrange(0, sig_len as int));
    }
    cv_hs_len
}

/// Build the TLS 1.3 server handshake flight with selectable leaf signing key (`TLS_CERT_KEY_P256`
/// or `TLS_CERT_KEY_P384`), supporting `psk_dhe_ke` resumption. Returns `(7, zeroed)` with a fatal
/// `missing_extension` (`109`) alert record when `signature_algorithms` is absent or
/// `handshake_failure` (`40`) when it does not offer the server certificate's scheme.
#[repr(C)]
pub struct ServerHsFlightResult {
    pub flight_len: usize,
    pub transcript_buf_len: usize,
    pub transcript_total_bytes: u64,
    pub resumed: bool,
}

#[cfg(not(verus_only))]
const _: () = {
    // ServerHsFlightResult is #[repr(C)] with 7 bytes of tail padding after `resumed: bool`.
    assert!(core::mem::size_of::<ServerHsFlightResult>() == 32);
    assert!(core::mem::offset_of!(ServerHsFlightResult, flight_len) == 0);
    assert!(core::mem::offset_of!(ServerHsFlightResult, transcript_buf_len) == 8);
    assert!(core::mem::offset_of!(ServerHsFlightResult, transcript_total_bytes) == 16);
    assert!(core::mem::offset_of!(ServerHsFlightResult, resumed) == 24);
};

/// Encapsulate against a validated FIPS 203 ML-KEM-768 encapsulation key `ek` using
/// secret randomness `m`, zeroizing `m` and `MlKemScratch` on every path and releasing the
/// public ciphertext `out_ct` via `ct_release_slice`.
#[inline(never)]
/// @ct_contract(m3, layer = L1, secret(m), exit_pub(out_ct), ret = bool)
pub fn server_mlkem768_encaps_into(
    ek: &[u8; 1184],
    m: &[u8; 32],
    out_ct: &mut [u8; 1088],
    out_ss: &mut [u8; 32],
) -> (ok: bool)
    ensures
        ok == (crate::mlkem::spec_encaps_internal(ek@, m@, 64) is Some),
        ok ==> (crate::mlkem::spec_encaps_internal(ek@, m@, 64) matches Some(r)
            && final(out_ct)@ == r.0
            && final(out_ss)@ == r.1),
        !ok ==> (crate::mlkem::pke::spec_all_zero(final(out_ct)@)
            && crate::mlkem::pke::spec_all_zero(final(out_ss)@)),
{
    let mut m_local = *m;
    let mut scratch = crate::mlkem::MlKemScratch::new();
    let ok = crate::mlkem::encaps_into(ek, &m_local, out_ct, out_ss, &mut scratch);
    zeroize_32(&mut m_local);
    if !ok {
        zeroize_32(out_ss);
    }
    // `out_ct` is the public ML-KEM ciphertext on success and all-zero on the (ek-determined)
    // `SampleNTT` cap failure path, so it is released on both paths.
    crate::aead::ct_release_slice(out_ct);
    ok
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[inline(never)]
/// @ct_contract(id = ServerBuildHsFlight, sret_size = 32, m3_cap(client_hello_hs = 4091, cert_der = 6144), len(client_hello_hs = 0..=4091, cert_der = 1..=6144), dae_len(out_flight = 7680), m2_secret(server_random), secret(server_x25519_priv, server_mlkem_encaps_m, cert_priv), opt_ptr(ticket_key), pub_buf(out_flight), exit_pub(sret, 0..25))
pub fn build_server_handshake_flight_resumable_into(
    client_hello_hs: &[u8],
    ch: &ClientHelloParsed,
    server_random: &[u8; 32],
    server_x25519_priv: &[u8; 32],
    server_mlkem_encaps_m: &[u8; 32],
    cert_der: &[u8],
    cert_key_alg: u8,
    cert_priv: &[u8; 48],
    ticket_key: Option<&[u8; 32]>,
    cur_epoch: u32,
    out_keys: &mut Tls13ResumableSessionKeys,
    out_flight: &mut [u8],
) -> (res: ServerHsFlightResult)
    requires
        ch.session_id_len <= 32,
        1 <= cert_der@.len() <= 6144,
        old(out_flight)@.len() >= 7680,
    ensures
        final(out_flight)@.len() == old(out_flight)@.len(),
        res.flight_len <= final(out_flight)@.len(),
        res.flight_len <= 7635,
        final(out_keys).wf(),
        res.transcript_buf_len < 64,
        res.resumed == final(out_keys).resumed,
        res.resumed ==> res.flight_len <= 1328,
        res.flight_len > 7 ==> spec_server_hs_keys_consistent(
            *ch,
            client_hello_hs@,
            final(out_flight)@,
            *final(out_keys),
            ticket_key,
            cur_epoch,
        ),
{
    if ch.session_id_len > 32 || out_flight.len() < 7680 {
        *out_keys = Tls13ResumableSessionKeys::zeroed();
        return ServerHsFlightResult {
            flight_len: 0,
            transcript_buf_len: 0,
            transcript_total_bytes: 0,
            resumed: false,
        };
    }
    // RFC 8446 §4.2.9 / §4.2.11: `pre_shared_key` without `psk_key_exchange_modes`
    // MUST abort the handshake with fatal `missing_extension` (109).
    if (ch.has_psk_ext || ch.has_offered_psk) && !ch.has_psk_modes_ext {
        let alert = build_plaintext_alert_record(TLS_ALERT_LEVEL_FATAL, TLS_ALERT_MISSING_EXTENSION);
        let mut ai: usize = 0;
        while ai < 7
            invariant
                0 <= ai <= 7,
                out_flight@.len() == old(out_flight)@.len(),
                out_flight@.len() >= 7680,
            decreases 7 - ai,
        {
            out_flight[ai] = alert[ai];
            ai += 1;
        }
        let mut zkeys = Tls13ResumableSessionKeys::zeroed();
        zkeys.c_hs_keys.cipher_suite = ch.cipher_suite;
        zkeys.c_ap_keys.cipher_suite = ch.cipher_suite;
        zkeys.s_ap_keys.cipher_suite = ch.cipher_suite;
        *out_keys = zkeys;
        return ServerHsFlightResult {
            flight_len: 7,
            transcript_buf_len: 0,
            transcript_total_bytes: 0,
            resumed: false,
        };
    }
    if !ch.has_offered_psk {
        let sig_alg_ok = ch.has_sig_algs_ext
            && cert_key_alg == TLS_CERT_KEY_P384
            && ch.offers_ecdsa_p384;
        if !sig_alg_ok {
            let alert_desc = if ch.has_sig_algs_ext {
                TLS_ALERT_HANDSHAKE_FAILURE
            } else {
                TLS_ALERT_MISSING_EXTENSION
            };
            let alert = build_plaintext_alert_record(TLS_ALERT_LEVEL_FATAL, alert_desc);
            let mut ai: usize = 0;
            while ai < 7
                invariant
                    0 <= ai <= 7,
                    out_flight@.len() == old(out_flight)@.len(),
                    out_flight@.len() >= 7680,
                decreases 7 - ai,
            {
                out_flight[ai] = alert[ai];
                ai += 1;
            }
            let mut zkeys = Tls13ResumableSessionKeys::zeroed();
            zkeys.c_hs_keys.cipher_suite = ch.cipher_suite;
            zkeys.c_ap_keys.cipher_suite = ch.cipher_suite;
            zkeys.s_ap_keys.cipher_suite = ch.cipher_suite;
            *out_keys = zkeys;
            return ServerHsFlightResult {
                flight_len: 7,
                transcript_buf_len: 0,
                transcript_total_bytes: 0,
                resumed: false,
            };
        }
    }
    let is_hybrid = ch.key_share_group == TLS_GROUP_X25519MLKEM768;
    let mut x25519_priv_local = *server_x25519_priv;
    if is_hybrid && !crate::mlkem::check_encapsulation_key(&ch.client_mlkem_ek) {
        zeroize_32(&mut x25519_priv_local);
        let alert = build_plaintext_alert_record(TLS_ALERT_LEVEL_FATAL, TLS_ALERT_ILLEGAL_PARAMETER);
        let mut ai: usize = 0;
        while ai < 7
            invariant
                0 <= ai <= 7,
                out_flight@.len() == old(out_flight)@.len(),
                out_flight@.len() >= 7680,
            decreases 7 - ai,
        {
            out_flight[ai] = alert[ai];
            ai += 1;
        }
        let mut zkeys = Tls13ResumableSessionKeys::zeroed();
        zkeys.c_hs_keys.cipher_suite = ch.cipher_suite;
        zkeys.c_ap_keys.cipher_suite = ch.cipher_suite;
        zkeys.s_ap_keys.cipher_suite = ch.cipher_suite;
        *out_keys = zkeys;
        return ServerHsFlightResult {
            flight_len: 7,
            transcript_buf_len: 0,
            transcript_total_bytes: 0,
            resumed: false,
        };
    }
    let server_x25519_pub = x25519_basepoint(&x25519_priv_local);
    let mut shared_secret = x25519(&x25519_priv_local, &ch.client_x25519_pub);
    zeroize_32(&mut x25519_priv_local);
    if ct_is_zero_32(&shared_secret) {
        zeroize_32(&mut shared_secret);
        let mut zkeys = Tls13ResumableSessionKeys::zeroed();
        zkeys.c_hs_keys.cipher_suite = ch.cipher_suite;
        zkeys.c_ap_keys.cipher_suite = ch.cipher_suite;
        zkeys.s_ap_keys.cipher_suite = ch.cipher_suite;
        *out_keys = zkeys;
        return ServerHsFlightResult {
            flight_len: 0,
            transcript_buf_len: 0,
            transcript_total_bytes: 0,
            resumed: false,
        };
    }
    let mut mlkem_ct = [0u8; 1088];
    let mut mlkem_ss = [0u8; 32];
    if is_hybrid {
        if !server_mlkem768_encaps_into(
            &ch.client_mlkem_ek,
            server_mlkem_encaps_m,
            &mut mlkem_ct,
            &mut mlkem_ss,
        ) {
            zeroize_32(&mut shared_secret);
            zeroize_32(&mut mlkem_ss);
            let mut zkeys = Tls13ResumableSessionKeys::zeroed();
            zkeys.c_hs_keys.cipher_suite = ch.cipher_suite;
            zkeys.c_ap_keys.cipher_suite = ch.cipher_suite;
            zkeys.s_ap_keys.cipher_suite = ch.cipher_suite;
            *out_keys = zkeys;
            return ServerHsFlightResult {
                flight_len: 0,
                transcript_buf_len: 0,
                transcript_total_bytes: 0,
                resumed: false,
            };
        }
    }

    let mut resumption_psk = [0u8; 32];
    let mut resumed = false;
    let ghost mut resumed_valid = false;
    if let Some(tkey) = ticket_key {
        if ch.has_psk_dhe_mode
            && ch.has_offered_psk
            && ch.ch_trunc_hs_len <= client_hello_hs.len()
        {
            let max_age_dyn = DEFAULT_TICKET_LIFETIME_SECS;
            let ticket_ok = open_resumption_ticket(
                tkey,
                &ch.offered_ticket,
                &mut resumption_psk,
                ch.cipher_suite,
                cur_epoch,
                max_age_dyn,
            );
            if ticket_ok {
                let ch_trunc_hash = sha256(&client_hello_hs[..ch.ch_trunc_hs_len]);
                if verify_psk_binder_ct(&resumption_psk, &ch_trunc_hash, &ch.offered_binder) {
                    resumed = true;
                    proof {
                        resumed_valid = true;
                        assert(spec_resumed_ticket_binder_ok(
                            *ch,
                            client_hello_hs@,
                            ticket_key,
                            cur_epoch,
                        )) by {
                            reveal(spec_resumed_ticket_binder_ok);
                        };
                    }
                } else {
                    // RFC 8446 §4.2.11.2: a valid PSK identity with a failed binder MUST
                    // abort the handshake with a fatal `decrypt_error` (51) alert.
                    zeroize_32(&mut shared_secret);
                    zeroize_32(&mut mlkem_ss);
                    zeroize_32(&mut resumption_psk);
                    let alert = build_plaintext_alert_record(
                        TLS_ALERT_LEVEL_FATAL,
                        TLS_ALERT_DECRYPT_ERROR,
                    );
                    let mut ai: usize = 0;
                    while ai < 7
                        invariant
                            0 <= ai <= 7,
                            out_flight@.len() == old(out_flight)@.len(),
                            out_flight@.len() >= 7680,
                        decreases 7 - ai,
                    {
                        out_flight[ai] = alert[ai];
                        ai += 1;
                    }
                    let mut zkeys = Tls13ResumableSessionKeys::zeroed();
                    zkeys.c_hs_keys.cipher_suite = ch.cipher_suite;
                    zkeys.c_ap_keys.cipher_suite = ch.cipher_suite;
                    zkeys.s_ap_keys.cipher_suite = ch.cipher_suite;
                    *out_keys = zkeys;
                    return ServerHsFlightResult {
                        flight_len: 7,
                        transcript_buf_len: 0,
                        transcript_total_bytes: 0,
                        resumed: false,
                    };
                }
            }
        }
    }

    if !resumed {
        let sig_alg_ok = ch.has_sig_algs_ext
            && cert_key_alg == TLS_CERT_KEY_P384
            && ch.offers_ecdsa_p384;
        if !sig_alg_ok {
            zeroize_32(&mut shared_secret);
            zeroize_32(&mut mlkem_ss);
            zeroize_32(&mut resumption_psk);
            let alert_desc = if ch.has_sig_algs_ext {
                TLS_ALERT_HANDSHAKE_FAILURE
            } else {
                TLS_ALERT_MISSING_EXTENSION
            };
            let alert = build_plaintext_alert_record(TLS_ALERT_LEVEL_FATAL, alert_desc);
            let mut ai: usize = 0;
            while ai < 7
                invariant
                    0 <= ai <= 7,
                    out_flight@.len() == old(out_flight)@.len(),
                    out_flight@.len() >= 7680,
                decreases 7 - ai,
            {
                out_flight[ai] = alert[ai];
                ai += 1;
            }
            let mut zkeys = Tls13ResumableSessionKeys::zeroed();
            zkeys.c_hs_keys.cipher_suite = ch.cipher_suite;
            zkeys.c_ap_keys.cipher_suite = ch.cipher_suite;
            zkeys.s_ap_keys.cipher_suite = ch.cipher_suite;
            *out_keys = zkeys;
            return ServerHsFlightResult {
                flight_len: 7,
                transcript_buf_len: 0,
                transcript_total_bytes: 0,
                resumed: false,
            };
        }
    }

    let mut transcript = Sha256::new();
    transcript.update(client_hello_hs);

    // 1. Build ServerHello record directly into out_flight[0..sh_rec_len]:
    //   ks_ext_total_len = 1128 when hybrid (4 ext hdr + 4 share hdr + 1088 ct + 32 x25519),
    //                      40 otherwise (4 ext hdr + 4 share hdr + 32 x25519).
    //   exts_len = 6 (supported_versions) + ks_ext_total_len + (6 if resumed else 0).
    //   body_len = 2 (ver) + 32 (rand) + 1 + sid_len + 2 (suite) + 1 (comp) + 2 (exts_len) + exts_len
    let sid_len = ch.session_id_len;
    let ks_ext_total_len: usize = if is_hybrid { 1128 } else { 40 };
    let sh_exts_len: usize = 6 + ks_ext_total_len + if resumed { 6 } else { 0 };
    let sh_body_len = 40 + sid_len + sh_exts_len;
    let sh_hs_len = 4 + sh_body_len;
    let sh_rec_len = 5 + sh_hs_len;

    out_flight[0] = TLS_CONTENT_HANDSHAKE;
    out_flight[1] = 0x03;
    out_flight[2] = 0x03;
    write_u16_be(out_flight, 3, sh_hs_len as u16);

    out_flight[5] = TLS_HS_SERVER_HELLO;
    out_flight[6] = 0x00;
    out_flight[7] = ((sh_body_len >> 8) & 0xff) as u8;
    out_flight[8] = (sh_body_len & 0xff) as u8;
    out_flight[9] = 0x03;
    out_flight[10] = 0x03;

    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            out_flight@.len() == old(out_flight)@.len(),
            out_flight@.len() >= 7680,
        decreases 32 - i,
    {
        out_flight[11 + i] = server_random[i];
        i += 1;
    }
    out_flight[43] = sid_len as u8;
    let mut j: usize = 0;
    while j < sid_len
        invariant
            0 <= j <= sid_len,
            sid_len <= 32,
            out_flight@.len() == old(out_flight)@.len(),
            out_flight@.len() >= 7680,
        decreases sid_len - j,
    {
        out_flight[44 + j] = ch.session_id[j];
        j += 1;
    }
    let mut off = 44 + sid_len;
    write_u16_be(out_flight, off, ch.cipher_suite);
    out_flight[off + 2] = 0x00; // compression method null
    write_u16_be(out_flight, off + 3, sh_exts_len as u16);
    off = off + 5;

    // Extension 1: supported_versions (0x002b), len 2, 0x0304 (TLS 1.3)
    write_u16_be(out_flight, off, TLS_EXT_SUPPORTED_VERSIONS);
    write_u16_be(out_flight, off + 2, 2);
    write_u16_be(out_flight, off + 4, 0x0304);
    off = off + 6;

    // Extension 2: key_share (0x0033)
    write_u16_be(out_flight, off, TLS_EXT_KEY_SHARE);
    if is_hybrid {
        write_u16_be(out_flight, off + 2, 1124);
        write_u16_be(out_flight, off + 4, TLS_GROUP_X25519MLKEM768);
        write_u16_be(out_flight, off + 6, 1120);
        off = off + 8;
        let mut mi: usize = 0;
        while mi < 1088
            invariant
                0 <= mi <= 1088,
                off == 63 + sid_len,
                sid_len <= 32,
                out_flight@.len() == old(out_flight)@.len(),
                out_flight@.len() >= 7680,
            decreases 1088 - mi,
        {
            out_flight[off + mi] = mlkem_ct[mi];
            mi += 1;
        }
        off = off + 1088;
    } else {
        write_u16_be(out_flight, off + 2, 36);
        write_u16_be(out_flight, off + 4, TLS_GROUP_X25519);
        write_u16_be(out_flight, off + 6, 32);
        off = off + 8;
    }
    let mut k: usize = 0;
    while k < 32
        invariant
            0 <= k <= 32,
            off == (if is_hybrid { 1151usize } else { 63usize }) + sid_len,
            sid_len <= 32,
            out_flight@.len() == old(out_flight)@.len(),
            out_flight@.len() >= 7680,
        decreases 32 - k,
    {
        out_flight[off + k] = server_x25519_pub[k];
        k += 1;
    }
    off = off + 32;

    if resumed {
        // Extension 3 (RFC 8446 §4.2.11): pre_shared_key (0x0029), len 2, selected_identity = 0
        write_u16_be(out_flight, off, TLS_EXT_PRE_SHARED_KEY);
        write_u16_be(out_flight, off + 2, 2);
        write_u16_be(out_flight, off + 4, 0x0000);
    }

    let mut flight_pos = sh_rec_len;
    let ghost sh_hs = out_flight@.subrange(5, sh_rec_len as int);
    transcript.update(&out_flight[5..sh_rec_len]);
    let ghost m_ch_sh = client_hello_hs@ + sh_hs;
    proof {
        assert(out_flight@.subrange(5, sh_rec_len as int) =~= sh_hs);
        assert(spec_sha256_ctx_matches(&transcript, m_ch_sh));
    }

    // 2. Append compatibility ChangeCipherSpec record (6 bytes)
    out_flight[flight_pos] = TLS_CONTENT_CHANGE_CIPHER_SPEC;
    out_flight[flight_pos + 1] = 0x03;
    out_flight[flight_pos + 2] = 0x03;
    out_flight[flight_pos + 3] = 0x00;
    out_flight[flight_pos + 4] = 0x01;
    out_flight[flight_pos + 5] = 0x01;
    flight_pos = flight_pos + 6;

    // 3. Key Schedule: Handshake Traffic Secrets
    let zero_32 = [0u8; 32];
    let empty_bytes: [u8; 0] = [];
    let mut early_secret = if resumed {
        hkdf_extract(&zero_32, &resumption_psk)
    } else {
        hkdf_extract(&zero_32, &zero_32)
    };
    zeroize_32(&mut resumption_psk);
    let empty_hash = sha256(&empty_bytes);
    let label_derived: [u8; 7] = [0x64, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64]; // "derived"
    let mut derived_0 = derive_secret(&early_secret, &label_derived, &empty_hash);
    let mut handshake_secret = if is_hybrid {
        let mut ikm = [0u8; 64];
        let mut i0: usize = 0;
        while i0 < 32
            invariant
                0 <= i0 <= 32,
            decreases 32 - i0,
        {
            ikm[i0] = mlkem_ss[i0];
            i0 += 1;
        }
        let mut i1: usize = 0;
        while i1 < 32
            invariant
                0 <= i1 <= 32,
            decreases 32 - i1,
        {
            ikm[32 + i1] = shared_secret[i1];
            i1 += 1;
        }
        let hs = hkdf_extract(&derived_0, &ikm);
        zeroize_64(&mut ikm);
        hs
    } else {
        hkdf_extract(&derived_0, &shared_secret)
    };
    zeroize_32(&mut mlkem_ss);
    zeroize_32(&mut shared_secret);
    zeroize_32(&mut early_secret);
    zeroize_32(&mut derived_0);

    let th_ch_sh = transcript.finalize();
    // "c hs traffic"
    let label_c_hs: [u8; 12] = [0x63, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    // "s hs traffic"
    let label_s_hs: [u8; 12] = [0x73, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    proof {
        assert(th_ch_sh@ == spec_sha256(m_ch_sh));
        assert(label_c_hs@ =~= seq![0x63u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
        assert(label_s_hs@ =~= seq![0x73u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
    }
    let ghost hs_secret_snap = handshake_secret@;
    let mut c_hs_traffic = derive_secret(&handshake_secret, &label_c_hs, &th_ch_sh);
    let mut s_hs_traffic = derive_secret(&handshake_secret, &label_s_hs, &th_ch_sh);
    let ghost c_hs_traffic_snap = c_hs_traffic@;
    let ghost s_hs_traffic_snap = s_hs_traffic@;
    proof {
        assert(c_hs_traffic_snap == spec_tls13_c_hs_traffic(hs_secret_snap, th_ch_sh@));
        assert(s_hs_traffic_snap == spec_tls13_s_hs_traffic(hs_secret_snap, th_ch_sh@));
    }
    let c_hs_keys = derive_traffic_keys(ch.cipher_suite, &c_hs_traffic);
    let mut s_hs_keys = derive_traffic_keys(ch.cipher_suite, &s_hs_traffic);

    // 4. EncryptedExtensions (seq = 0):
    //    RFC 7301 §3.1: select "http/1.1" iff the client offered ALPN (which the parser
    //    guarantees includes "http/1.1"); otherwise emit empty EncryptedExtensions.
    let ee_hs_alpn: [u8; 21] = [
        TLS_HS_ENCRYPTED_EXTENSIONS, 0x00, 0x00, 0x11,
        0x00, 0x0f,
        0x00, 0x10, 0x00, 0x0b,
        0x00, 0x09,
        0x08, b'h', b't', b't', b'p', b'/', b'1', b'.', b'1',
    ];
    let ee_hs_empty: [u8; 6] = [TLS_HS_ENCRYPTED_EXTENSIONS, 0x00, 0x00, 0x02, 0x00, 0x00];
    let ee_hs: &[u8] = if ch.has_alpn_ext { &ee_hs_alpn } else { &ee_hs_empty };
    transcript.update(ee_hs);
    let ghost m_after_ee = m_ch_sh + spec_server_ee_hs(ch.has_alpn_ext);
    let ghost mut tr_msg = m_ch_sh + ee_hs@;
    proof {
        if ch.has_alpn_ext {
            assert(ee_hs_alpn@ =~= spec_server_ee_hs(true));
        } else {
            assert(ee_hs_empty@ =~= spec_server_ee_hs(false));
        }
        assert(tr_msg =~= m_after_ee);
    }
    let ee_rec_len = encrypt_record_into_pub_flight(
        0,
        TLS_CONTENT_HANDSHAKE,
        ee_hs,
        &s_hs_keys,
        out_flight,
        flight_pos,
    );
    flight_pos = flight_pos + ee_rec_len;

    if !resumed {
        // 5. Certificate (seq = 1)
        // If `cert_der[0] == 0x30`, `cert_der` is a single raw ASN.1 DER Certificate SEQUENCE
        // and we wrap it in a single `CertificateEntry` (`[u24 clen][cert_der][0x00, 0x00]`).
        // Otherwise (`cert_der[0] == 0x00`), `cert_der` is already a pre-formatted list of
#[inline(never)]
/// @ct_contract(id = TlsBuildCertMsg, no_rdata, len(cert_der = 1..=6144), dae_len(out = 6160), entry_pub(cert_der), ret = usize(1..=6157))
fn build_server_certificate_message(cert_der: &[u8], cert_hs: &mut [u8; 6160]) -> (cert_hs_len: usize)
    requires
        1 <= cert_der@.len() <= 6144,
        old(cert_hs)@.len() == 6160,
    ensures
        final(cert_hs)@.len() == 6160,
        1 <= cert_hs_len <= 6157,
        cert_hs_len == 4 + 1 + 3 + (if cert_der@[0] == 0x30 { 3 + cert_der@.len() + 2 } else { cert_der@.len() }),
{
    let clen = cert_der.len();
    let is_single_der = cert_der[0] == 0x30;
    let cert_entry_len = if is_single_der { 3 + clen + 2 } else { clen };
    let cert_body_len = 1 + 3 + cert_entry_len;
    let cert_hs_len = 4 + cert_body_len;
    cert_hs[0] = TLS_HS_CERTIFICATE;
    cert_hs[1] = 0x00;
    cert_hs[2] = (cert_body_len / 256) as u8;
    cert_hs[3] = (cert_body_len % 256) as u8;
    cert_hs[4] = 0x00; // certificate_request_context len = 0
    cert_hs[5] = 0x00;
    cert_hs[6] = (cert_entry_len / 256) as u8;
    cert_hs[7] = (cert_entry_len % 256) as u8;
    if is_single_der {
        cert_hs[8] = 0x00;
        cert_hs[9] = (clen / 256) as u8;
        cert_hs[10] = (clen % 256) as u8;
        let mut cb: usize = 0;
        while cb < clen
            invariant
                0 <= cb <= clen,
                clen == cert_der@.len(),
                1 <= clen <= 6144,
                cert_hs@.len() == 6160,
            decreases clen - cb,
        {
            cert_hs[11 + cb] = cert_der[cb];
            cb += 1;
        }
        cert_hs[11 + clen] = 0x00;
        cert_hs[12 + clen] = 0x00;
    } else {
        let mut cb: usize = 0;
        while cb < clen
            invariant
                0 <= cb <= clen,
                clen == cert_der@.len(),
                1 <= clen <= 6144,
                cert_hs@.len() == 6160,
            decreases clen - cb,
        {
            cert_hs[8 + cb] = cert_der[cb];
            cb += 1;
        }
    }
    cert_hs_len
}

        // TLS 1.3 `CertificateEntry` items (e.g. Leaf + Let's Encrypt Intermediate).
        let mut cert_hs = [0u8; 6160];
        let cert_hs_len = build_server_certificate_message(cert_der, &mut cert_hs);

        transcript.update(&cert_hs[..cert_hs_len]);
        proof {
            tr_msg = tr_msg + cert_hs@.subrange(0, cert_hs_len as int);
        }
        let cert_rec_len = encrypt_record_into_pub_flight(
            1,
            TLS_CONTENT_HANDSHAKE,
            &cert_hs[..cert_hs_len],
            &s_hs_keys,
            out_flight,
            flight_pos,
        );
        flight_pos = flight_pos + cert_rec_len;

        // 6. CertificateVerify (seq = 2)
        let th_cert = transcript.finalize();
        let mut cv_hs = [0u8; 116];
        let cv_hs_len =
            build_server_certificate_verify(&th_cert, cert_key_alg, cert_priv, &mut cv_hs);

        transcript.update(&cv_hs[..cv_hs_len]);
        proof {
            tr_msg = tr_msg + cv_hs@.subrange(0, cv_hs_len as int);
        }
        let cv_rec_len = encrypt_record_into_pub_flight(
            2,
            TLS_CONTENT_HANDSHAKE,
            &cv_hs[..cv_hs_len],
            &s_hs_keys,
            out_flight,
            flight_pos,
        );
        flight_pos = flight_pos + cv_rec_len;
    }

    // 7. Server Finished (seq = 1 when resumed, seq = 3 on full handshake)
    let ghost m_before_sfin = tr_msg;
    let th_before_s_fin = transcript.finalize();
    let label_finished: [u8; 8] = [0x66, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64]; // "finished"
    proof {
        assert(th_before_s_fin@ == spec_sha256(m_before_sfin));
        assert(label_finished@ =~= seq![0x66u8, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64]);
        assert(empty_bytes@ =~= Seq::<u8>::empty());
        assert(label_derived@ =~= seq![0x64u8, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64]);
        assert(zero_32@ =~= Seq::new(32, |_i: int| 0u8));
    }
    let mut s_fin_key = [0u8; 32];
    hkdf_expand_label(&s_hs_traffic, &label_finished, &empty_bytes, &mut s_fin_key);
    let mut s_verify_data = hmac_sha256(&s_fin_key, &th_before_s_fin);
    proof {
        assert(s_verify_data@ == spec_tls13_finished_verify_data(s_hs_traffic_snap, th_before_s_fin@));
    }

    let mut fin_hs = [0u8; 36];
    fin_hs[0] = TLS_HS_FINISHED;
    fin_hs[1] = 0x00;
    fin_hs[2] = 0x00;
    fin_hs[3] = 32;
    let mut fv: usize = 0;
    while fv < 32
        invariant
            0 <= fv <= 32,
            fin_hs@[0] == TLS_HS_FINISHED,
            fin_hs@[1] == 0x00u8,
            fin_hs@[2] == 0x00u8,
            fin_hs@[3] == 32u8,
            forall|m: int| 0 <= m < fv ==> #[trigger] fin_hs@[4 + m] == s_verify_data@[m],
        decreases 32 - fv,
    {
        fin_hs[4 + fv] = s_verify_data[fv];
        fv += 1;
    }
    proof {
        let exp_fin = seq![TLS_HS_FINISHED, 0x00u8, 0x00u8, 32u8]
            + spec_tls13_finished_verify_data(s_hs_traffic_snap, spec_sha256(m_before_sfin));
        assert(fin_hs@.len() == 36 && exp_fin.len() == 36);
        assert forall|k: int| 0 <= k < 36 implies fin_hs@[k] == exp_fin[k] by {
            if k >= 4 {
                assert(fin_hs@[4 + (k - 4)] == s_verify_data@[k - 4]);
            }
        };
        assert(fin_hs@ =~= exp_fin);
    }
    zeroize_32(&mut s_verify_data);
    transcript.update(&fin_hs);
    let ghost full_transcript = m_before_sfin + fin_hs@;
    let s_fin_seq: u64 = if resumed { 1 } else { 3 };
    let fin_rec_len = encrypt_record_into_pub_flight(
        s_fin_seq,
        TLS_CONTENT_HANDSHAKE,
        &fin_hs,
        &s_hs_keys,
        out_flight,
        flight_pos,
    );
    zeroize_slice(&mut fin_hs);
    flight_pos = flight_pos + fin_rec_len;

    // 8. Derive Application Traffic Secrets & Expected Client Finished
    let (t_buf_len, t_total_bytes) = finalize_server_app_keys_and_zeroize(
        ch.cipher_suite,
        &mut transcript,
        &mut handshake_secret,
        &mut c_hs_traffic,
        &mut s_hs_traffic,
        &c_hs_keys,
        &mut s_fin_key,
        &label_derived,
        &empty_hash,
        &zero_32,
        &label_finished,
        &empty_bytes,
        resumed,
        ticket_key.is_some(),
        out_keys,
        Ghost(full_transcript),
    );
    s_hs_keys.zeroize();
    proof {
        assert(out_flight@.subrange(5, sh_rec_len as int) =~= sh_hs);
        assert(m_before_sfin.len() >= m_after_ee.len());
        assert(m_before_sfin.subrange(0, m_after_ee.len() as int) =~= m_after_ee);
        assert(full_transcript =~= m_before_sfin
            + seq![TLS_HS_FINISHED, 0x00u8, 0x00u8, 32u8]
            + spec_tls13_finished_verify_data(
                spec_tls13_s_hs_traffic(hs_secret_snap, th_ch_sh@),
                spec_sha256(m_before_sfin),
            ));
        assert(out_keys.resumed ==> resumed_valid);
        lemma_server_hs_keys_consistent_intro(
            *ch,
            client_hello_hs@,
            out_flight@,
            *out_keys,
            ticket_key,
            cur_epoch,
            hs_secret_snap,
            th_ch_sh@,
            sh_rec_len as int,
            spec_sha256(full_transcript),
            full_transcript,
            m_before_sfin,
        );
    }

    ServerHsFlightResult {
        flight_len: flight_pos,
        transcript_buf_len: t_buf_len,
        transcript_total_bytes: t_total_bytes,
        resumed,
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn finalize_server_app_keys_and_zeroize(
    cipher_suite: u16,
    transcript: &mut Sha256,
    handshake_secret: &mut [u8; 32],
    c_hs_traffic: &mut [u8; 32],
    s_hs_traffic: &mut [u8; 32],
    c_hs_keys: &TrafficKeys,
    s_fin_key: &mut [u8; 32],
    label_derived: &[u8; 7],
    empty_hash: &[u8; 32],
    zero_32: &[u8; 32],
    label_finished: &[u8; 8],
    empty_bytes: &[u8; 0],
    resumed: bool,
    has_ticket_key: bool,
    out_keys: &mut Tls13ResumableSessionKeys,
    Ghost(full_transcript): Ghost<Seq<u8>>,
) -> (res: (usize, u64))
    requires
        old(transcript).wf(),
        spec_sha256_ctx_matches(old(transcript), full_transcript),
        label_derived@ == seq![0x64u8, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64],
        empty_hash@ == spec_sha256(Seq::empty()),
        zero_32@ == Seq::new(32, |_i: int| 0u8),
        label_finished@ == seq![0x66u8, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64],
        empty_bytes@ == Seq::<u8>::empty(),
    ensures
        final(out_keys).wf(),
        final(out_keys).resumed == resumed,
        res.0 < 64,
        final(out_keys).c_hs_keys == *c_hs_keys,
        final(out_keys).transcript_after_sfin == *old(transcript),
        ({
            let th_s_fin = spec_sha256(full_transcript);
            let ms = spec_tls13_master_secret(old(handshake_secret)@);
            let c_ap = spec_tls13_c_ap_traffic(ms, th_s_fin);
            let s_ap = spec_tls13_s_ap_traffic(ms, th_s_fin);
            &&& th_s_fin.len() == 32
            &&& spec_traffic_keys_match(final(out_keys).c_ap_keys, cipher_suite, c_ap)
            &&& spec_traffic_keys_match(final(out_keys).s_ap_keys, cipher_suite, s_ap)
            &&& final(out_keys).expected_client_verify_data@
                == spec_tls13_finished_verify_data(old(c_hs_traffic)@, th_s_fin)
        }),
{
    let th_s_fin = transcript.finalize();
    let mut derived_1 = derive_secret(handshake_secret, label_derived, empty_hash);
    let mut master_secret = hkdf_extract(&derived_1, zero_32);
    // "c ap traffic"
    let label_c_ap: [u8; 12] = [0x63, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    // "s ap traffic"
    let label_s_ap: [u8; 12] = [0x73, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    proof {
        assert(th_s_fin@ == spec_sha256(full_transcript));
        assert(master_secret@ == spec_tls13_master_secret(old(handshake_secret)@));
        assert(label_c_ap@ =~= seq![0x63u8, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
        assert(label_s_ap@ =~= seq![0x73u8, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
    }
    let mut c_ap_traffic = derive_secret(&master_secret, &label_c_ap, &th_s_fin);
    let mut s_ap_traffic = derive_secret(&master_secret, &label_s_ap, &th_s_fin);
    let c_ap_keys = derive_traffic_keys(cipher_suite, &c_ap_traffic);
    let s_ap_keys = derive_traffic_keys(cipher_suite, &s_ap_traffic);

    let mut c_fin_key = [0u8; 32];
    hkdf_expand_label(c_hs_traffic, label_finished, empty_bytes, &mut c_fin_key);
    let expected_client_verify_data = hmac_sha256(&c_fin_key, &th_s_fin);

    let want_ms: u8 = if !resumed && has_ticket_key { 1u8 } else { 0u8 };
    // CT: prevent branch on secret want_ms when masking master_secret retention.
    let keep_ms_mask: u8 = 0u8.wrapping_sub(ct_barrier_u8(want_ms));
    let t_buf_len = transcript.buf_len;
    let t_total_bytes = transcript.total_bytes;
    store_resumable_session_keys(
        out_keys,
        c_hs_keys,
        &c_ap_keys,
        &s_ap_keys,
        &expected_client_verify_data,
        &master_secret,
        keep_ms_mask,
        transcript,
        resumed,
    );
    zeroize_32(&mut master_secret);
    zeroize_32(handshake_secret);
    zeroize_32(c_hs_traffic);
    zeroize_32(s_hs_traffic);
    zeroize_32(s_fin_key);
    zeroize_32(&mut derived_1);
    zeroize_32(&mut c_ap_traffic);
    zeroize_32(&mut s_ap_traffic);
    zeroize_32(&mut c_fin_key);

    (t_buf_len, t_total_bytes)
}

#[inline(never)]
fn encrypt_record_into_pub_flight(
    seq: u64,
    inner_content_type: u8,
    plaintext: &[u8],
    keys: &TrafficKeys,
    out_flight: &mut [u8],
    flight_pos: usize,
) -> (rec_len: usize)
    requires
        plaintext@.len() <= 6160,
        flight_pos + plaintext@.len() + 22 <= old(out_flight)@.len(),
        flight_pos + plaintext@.len() + 22 <= usize::MAX,
    ensures
        final(out_flight)@.len() == old(out_flight)@.len(),
        rec_len == plaintext@.len() + 22,
        forall|k: int| 0 <= k < flight_pos ==> final(out_flight)@[k] == old(out_flight)@[k],
{
    let mut enc_rec = [0u8; 6184];
    let rec_len = encrypt_tls13_record(
        keys,
        seq,
        inner_content_type,
        plaintext,
        &mut enc_rec,
    );
    let mut i: usize = 0;
    while i < rec_len
        invariant
            0 <= i <= rec_len,
            rec_len == plaintext@.len() + 22,
            rec_len <= 6182,
            enc_rec@.len() == 6184,
            flight_pos + rec_len <= out_flight@.len(),
            flight_pos + rec_len <= usize::MAX,
            out_flight@.len() == old(out_flight)@.len(),
            forall|k: int| 0 <= k < flight_pos ==> out_flight@[k] == old(out_flight)@[k],
        decreases rec_len - i,
    {
        out_flight[flight_pos + i] = enc_rec[i];
        i += 1;
    }
    rec_len
}

#[inline(never)]
fn store_resumable_session_keys(
    out_keys: &mut Tls13ResumableSessionKeys,
    c_hs_keys: &TrafficKeys,
    c_ap_keys: &TrafficKeys,
    s_ap_keys: &TrafficKeys,
    expected_client_verify_data: &[u8; 32],
    master_secret: &[u8; 32],
    keep_ms_mask: u8,
    transcript: &Sha256,
    resumed: bool,
)
    requires
        transcript.wf(),
    ensures
        final(out_keys).wf(),
        final(out_keys).resumed == resumed,
        final(out_keys).c_hs_keys == *c_hs_keys,
        final(out_keys).c_ap_keys == *c_ap_keys,
        final(out_keys).s_ap_keys == *s_ap_keys,
        final(out_keys).expected_client_verify_data == *expected_client_verify_data,
        final(out_keys).transcript_after_sfin == *transcript,
{
    let mut out_ms = [0u8; 32];
    let mut mi: usize = 0;
    while mi < 32
        invariant
            0 <= mi <= 32,
        decreases 32 - mi,
    {
        out_ms[mi] = master_secret[mi] & keep_ms_mask;
        mi += 1;
    }
    *out_keys = Tls13ResumableSessionKeys {
        c_hs_keys: *c_hs_keys,
        c_ap_keys: *c_ap_keys,
        s_ap_keys: *s_ap_keys,
        expected_client_verify_data: *expected_client_verify_data,
        master_secret: out_ms,
        transcript_after_sfin: *transcript,
        resumed,
    };
}

/// Authenticate and verify the client's encrypted `Finished` record (`seq = 0`), scrub
/// handshake/master secrets, and—when `!keys.resumed` and `ticket_key` is `Some`—derive
/// `resumption_master_secret` + `resumption_psk` (RFC 8446 §7.1 & §4.6.1) and return an
/// encrypted 117-byte `NewSessionTicket` record (`seq = 0` under `keys.s_ap_keys`).
///
/// Returns:
/// - `None` if client `Finished` decryption or `verify_data` authentication fails;
/// - `Some((0, [0u8; 128]))` if client `Finished` is valid and (`keys.resumed || ticket_key.is_none()`);
/// - `Some((117, out_rec))` if client `Finished` is valid and a `NewSessionTicket` record was sealed.
#[inline(never)]
/// @ct_contract(id = ServerVerifyClientFinished, m3_cap(record = 2048), len(record = 0..=2048), secret(ticket_key), m2_secret(ticket_entropy), ret = opt_usize(0..=128), exit_pub(out_rec))
pub fn verify_client_finished_and_issue_ticket_opt(
    keys: &mut Tls13ResumableSessionKeys,
    record: &[u8],
    ticket_key: &[u8; 32],
    ticket_entropy: &[u8; 32],
    cur_epoch: u32,
    meta_packed: u64,
    transcript_total_bytes: u64,
    out_rec: &mut [u8; 128],
) -> (res: Option<usize>)
    requires
        old(keys).wf(),
        record@.len() <= 2048,
        ((meta_packed >> 16) & 0xff) < 64,
    ensures
        final(keys).wf(),
        final(keys).resumed == (((meta_packed >> 24) & 1) != 0),
        forall|k: int| 0 <= k < 32 ==> final(keys).master_secret@[k] == 0u8,
        res matches Some(n) ==> (n == 0 || n == 117),
        ((((meta_packed >> 24) & 1) != 0) || (((meta_packed >> 25) & 1) == 0)) ==> (res matches Some(n) ==> n == 0),
        (!(((meta_packed >> 24) & 1) != 0) && (((meta_packed >> 25) & 1) != 0)) ==> (res matches Some(n) ==> n == 117),
        res.is_some() ==> spec_client_finished_record_valid(
            TrafficKeys {
                cipher_suite: (meta_packed & 0xffff) as u16,
                ..old(keys).c_hs_keys
            },
            record@,
            old(keys).expected_client_verify_data@,
        ),
        res == Some(117usize) ==> exists|nst: Seq<u8>|
            nst.len() == 95
            && final(out_rec)@.subrange(0, 5) == spec_tls13_record_aad(112)
            && spec_tls13_aead_encrypt_matches(
                TrafficKeys {
                    cipher_suite: (meta_packed & 0xffff) as u16,
                    ..old(keys).s_ap_keys
                },
                spec_tls13_record_nonce(old(keys).s_ap_keys.iv@, 0),
                final(out_rec)@.subrange(0, 5),
                nst + seq![TLS_CONTENT_HANDSHAKE],
                final(out_rec)@.subrange(5, 117),
            ),
{
    let cs = (meta_packed & 0xffff) as u16;
    let t_buf_len = ((meta_packed >> 16) & 0xff) as usize;
    let resumed = ((meta_packed >> 24) & 1) != 0;
    let has_tkey = ((meta_packed >> 25) & 1) != 0;
    let tkey_opt: Option<&[u8; 32]> = if has_tkey { Some(ticket_key) } else { None };
    keys.c_hs_keys.cipher_suite = cs;
    keys.c_ap_keys.cipher_suite = cs;
    keys.s_ap_keys.cipher_suite = cs;
    keys.transcript_after_sfin.buf_len = t_buf_len;
    keys.transcript_after_sfin.total_bytes = transcript_total_bytes;
    keys.resumed = resumed;
    let mut zi: usize = 0;
    while zi < 128
        invariant
            0 <= zi <= 128,
        decreases 128 - zi,
    {
        out_rec[zi] = 0;
        zi += 1;
    }
    verify_client_finished_and_issue_ticket_into(
        keys,
        record,
        tkey_opt,
        ticket_entropy,
        cur_epoch,
        out_rec,
    )
}

pub fn verify_client_finished_and_issue_ticket_into(
    keys: &mut Tls13ResumableSessionKeys,
    record: &[u8],
    ticket_key: Option<&[u8; 32]>,
    ticket_entropy: &[u8; 32],
    cur_epoch: u32,
    out_rec: &mut [u8; 128],
) -> (res: Option<usize>)
    requires
        old(keys).wf(),
        record@.len() <= 2048,
    ensures
        final(keys).wf(),
        final(keys).resumed == old(keys).resumed,
        forall|k: int| 0 <= k < 32 ==> final(keys).master_secret@[k] == 0u8,
        res matches Some(n) ==> (n == 0 || n == 117),
        (old(keys).resumed || ticket_key.is_none()) ==> (res matches Some(n) ==> n == 0),
        (!old(keys).resumed && ticket_key.is_some()) ==> (res matches Some(n) ==> n == 117),
        res.is_some() ==> spec_client_finished_record_valid(
            old(keys).c_hs_keys,
            record@,
            old(keys).expected_client_verify_data@,
        ),
        res == Some(117usize) ==> exists|nst: Seq<u8>|
            nst.len() == 95
            && final(out_rec)@.subrange(0, 5) == spec_tls13_record_aad(112)
            && spec_tls13_aead_encrypt_matches(
                old(keys).s_ap_keys,
                spec_tls13_record_nonce(old(keys).s_ap_keys.iv@, 0),
                final(out_rec)@.subrange(0, 5),
                nst + seq![TLS_CONTENT_HANDSHAKE],
                final(out_rec)@.subrange(5, 117),
            ),
{
    let mut pt = [0u8; 2048];
    let (ctype, clen) = match decrypt_tls13_record(&keys.c_hs_keys, 0, record, &mut pt) {
        Some(pair) => pair,
        None => {
            keys.c_hs_keys.zeroize();
            zeroize_32(&mut keys.expected_client_verify_data);
            zeroize_32(&mut keys.master_secret);
            return None;
        }
    };
    if ctype != TLS_CONTENT_HANDSHAKE || clen != 36 {
        zeroize_slice(&mut pt);
        keys.c_hs_keys.zeroize();
        zeroize_32(&mut keys.expected_client_verify_data);
        zeroize_32(&mut keys.master_secret);
        return None;
    }
    let ghost dec_pt_snap = pt@;
    // CT: prevent short-circuit branch in constant-time comparison.
    let hdr_diff: u8 = ct_barrier_u8(
        (pt[0] ^ TLS_HS_FINISHED) | pt[1] | pt[2] | (pt[3] ^ 32u8),
    );
    let hdr_sum: u16 = (hdr_diff as u16) + 0xffu16;
    proof {
        assert((hdr_sum >> 8u16) <= 1u16) by (bit_vector)
            requires hdr_sum == (((hdr_diff as u16) + 0xffu16) as u16);
    }
    // CT: prevent secret-dependent branch or compiler folding.
    let hdr_bad: u8 = ct_barrier_u8((hdr_sum >> 8u16) as u8);
    let hdr_bad_mask: u8 = 0u8.wrapping_sub(hdr_bad);
    proof {
        assert(hdr_bad <= 1 && ((hdr_diff == 0u8) ==> (hdr_bad == 0u8 && hdr_bad_mask == 0u8))
            && ((hdr_diff != 0u8) ==> (hdr_bad == 1u8 && hdr_bad_mask == 0xffu8))) by (bit_vector)
            requires
                hdr_bad == (((((hdr_diff as u16) + 0xffu16) as u16) >> 8u16) as u8),
                hdr_bad_mask == 0u8.wrapping_sub(hdr_bad);
        assert((hdr_diff == 0u8) <==> (
            dec_pt_snap[0] == TLS_HS_FINISHED
            && dec_pt_snap[1] == 0x00u8
            && dec_pt_snap[2] == 0x00u8
            && dec_pt_snap[3] == 32u8
        )) by {
            let b0 = dec_pt_snap[0];
            let b1 = dec_pt_snap[1];
            let b2 = dec_pt_snap[2];
            let b3 = dec_pt_snap[3];
            assert((hdr_diff == 0u8) <==> (
                b0 == TLS_HS_FINISHED && b1 == 0x00u8 && b2 == 0x00u8 && b3 == 32u8
            )) by (bit_vector)
                requires
                    hdr_diff == ((b0 ^ TLS_HS_FINISHED) | b1 | b2 | (b3 ^ 32u8));
        };
    }
    let mut got_vd = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            clen == 36,
            clen <= pt@.len(),
            pt@ == dec_pt_snap,
            forall|k: int| 0 <= k < i ==> #[trigger] got_vd@[k] == dec_pt_snap[4 + k],
        decreases 32 - i,
    {
        got_vd[i] = pt[4 + i];
        i += 1;
    }
    let exp0 = keys.expected_client_verify_data[0];
    let g0 = got_vd[0];
    let poisoned0 = (g0 & !hdr_bad_mask) | ((exp0 ^ 1u8) & hdr_bad_mask);
    proof {
        assert((hdr_bad_mask == 0u8) ==> (poisoned0 == g0)) by (bit_vector)
            requires poisoned0 == ((g0 & !hdr_bad_mask) | ((exp0 ^ 1u8) & hdr_bad_mask));
        assert((hdr_bad_mask == 0xffu8) ==> (poisoned0 == (exp0 ^ 1u8) && poisoned0 != exp0)) by (bit_vector)
            requires poisoned0 == ((g0 & !hdr_bad_mask) | ((exp0 ^ 1u8) & hdr_bad_mask));
    }
    got_vd[0] = poisoned0;
    let ok = ct_eq_32(&got_vd, &keys.expected_client_verify_data);
    proof {
        if ok {
            assert(hdr_bad_mask == 0u8);
            assert(hdr_diff == 0u8);
            assert(dec_pt_snap.subrange(4, 36) =~= old(keys).expected_client_verify_data@);
            assert(spec_client_finished_record_valid(
                old(keys).c_hs_keys,
                record@,
                old(keys).expected_client_verify_data@,
            ));
        }
    }
    zeroize_32(&mut got_vd);
    if !ok {
        zeroize_slice(&mut pt[..36]);
        keys.c_hs_keys.zeroize();
        zeroize_32(&mut keys.expected_client_verify_data);
        zeroize_32(&mut keys.master_secret);
        return None;
    }

    let mut tr_cfin = keys.transcript_after_sfin;
    if tr_cfin.buf_len >= 64 {
        tr_cfin.buf_len = 0;
    }
    tr_cfin.update(&pt[..36]);
    let th_c_fin = tr_cfin.finalize();
    zeroize_slice(&mut pt[..36]);

    keys.c_hs_keys.zeroize();
    zeroize_32(&mut keys.expected_client_verify_data);
    zeroize_64(&mut keys.transcript_after_sfin.buf);
    keys.transcript_after_sfin.buf_len = 0;
    keys.transcript_after_sfin.total_bytes = 0;

    if keys.resumed {
        zeroize_32(&mut keys.master_secret);
        return Some(0);
    }

    let tkey = match ticket_key {
        Some(tk) => tk,
        None => {
            zeroize_32(&mut keys.master_secret);
            return Some(0);
        }
    };

    // RFC 8446 §7.1: resumption_master_secret = Derive-Secret(Master Secret, "res master", CH..ClientFinished)
    let label_res_master: [u8; 10] = [0x72, 0x65, 0x73, 0x20, 0x6d, 0x61, 0x73, 0x74, 0x65, 0x72];
    let mut resumption_master_secret =
        derive_secret(&keys.master_secret, &label_res_master, &th_c_fin);
    zeroize_32(&mut keys.master_secret);

    // Derive hedged unique (aead_nonce[12], ticket_age_add[4], ticket_nonce[8]) from (ticket_entropy || th_c_fin)
    let mut seed = [0u8; 64];
    let mut s0: usize = 0;
    while s0 < 32
        invariant
            0 <= s0 <= 32,
        decreases 32 - s0,
    {
        seed[s0] = ticket_entropy[s0];
        seed[32 + s0] = th_c_fin[s0];
        s0 += 1;
    }
    let mut prf = hmac_sha256(tkey, &seed);
    zeroize_64(&mut seed);

    let mut aead_nonce = [0u8; 12];
    let mut n_idx: usize = 0;
    while n_idx < 12
        invariant
            0 <= n_idx <= 12,
        decreases 12 - n_idx,
    {
        aead_nonce[n_idx] = prf[n_idx];
        n_idx += 1;
    }
    let age_add_0 = prf[12];
    let age_add_1 = prf[13];
    let age_add_2 = prf[14];
    let age_add_3 = prf[15];
    let mut ticket_nonce = [0u8; 8];
    let mut tn_idx: usize = 0;
    while tn_idx < 8
        invariant
            0 <= tn_idx <= 8,
        decreases 8 - tn_idx,
    {
        ticket_nonce[tn_idx] = prf[16 + tn_idx];
        tn_idx += 1;
    }
    zeroize_32(&mut prf);

    // RFC 8446 §4.6.1: resumption_psk = HKDF-Expand-Label(resumption_master_secret, "resumption", ticket_nonce, 32)
    let label_resumption: [u8; 10] = [0x72, 0x65, 0x73, 0x75, 0x6d, 0x70, 0x74, 0x69, 0x6f, 0x6e];
    let mut resumption_psk = [0u8; 32];
    hkdf_expand_label(
        &resumption_master_secret,
        &label_resumption,
        &ticket_nonce,
        &mut resumption_psk,
    );
    zeroize_32(&mut resumption_master_secret);

    let mut sealed_ticket = [0u8; STATELESS_TICKET_LEN];
    seal_resumption_ticket(
        tkey,
        &aead_nonce,
        &resumption_psk,
        &mut sealed_ticket,
        keys.s_ap_keys.cipher_suite,
        cur_epoch,
    );
    zeroize_32(&mut resumption_psk);
    zeroize_12(&mut aead_nonce);

    // RFC 8446 §4.6.1 NewSessionTicket handshake message (95 bytes):
    //   msg_type = 4 (1B), length = 91 (3B), ticket_lifetime (4B), ticket_age_add (4B),
    //   ticket_nonce_len = 8 (1B), ticket_nonce (8B), ticket_len = 70 (2B), ticket (70B), exts_len = 0 (2B)
    let mut nst_hs = [0u8; 95];
    nst_hs[0] = TLS_HS_NEW_SESSION_TICKET;
    nst_hs[1] = 0x00;
    nst_hs[2] = 0x00;
    nst_hs[3] = 91;
    write_u32_be(&mut nst_hs, 4, DEFAULT_TICKET_LIFETIME_SECS);
    nst_hs[8] = age_add_0;
    nst_hs[9] = age_add_1;
    nst_hs[10] = age_add_2;
    nst_hs[11] = age_add_3;
    nst_hs[12] = 8;
    let mut c_tn: usize = 0;
    while c_tn < 8
        invariant
            0 <= c_tn <= 8,
        decreases 8 - c_tn,
    {
        nst_hs[13 + c_tn] = ticket_nonce[c_tn];
        c_tn += 1;
    }
    write_u16_be(&mut nst_hs, 21, STATELESS_TICKET_LEN as u16);
    let mut c_st: usize = 0;
    while c_st < STATELESS_TICKET_LEN
        invariant
            0 <= c_st <= STATELESS_TICKET_LEN,
        decreases STATELESS_TICKET_LEN - c_st,
    {
        nst_hs[23 + c_st] = sealed_ticket[c_st];
        c_st += 1;
    }
    nst_hs[93] = 0x00;
    nst_hs[94] = 0x00;

    let rec_len = encrypt_tls13_record(
        &keys.s_ap_keys,
        0,
        TLS_CONTENT_HANDSHAKE,
        &nst_hs,
        &mut out_rec[..117],
    );
    let ghost out_after_enc = out_rec@;
    let ghost nst_snap = nst_hs@;
    proof {
        assert(out_after_enc.len() == 128);
        assert(out_after_enc.subrange(0, 117).subrange(0, 5) =~= out_after_enc.subrange(0, 5));
        assert(out_after_enc.subrange(0, 117).subrange(5, 117) =~= out_after_enc.subrange(5, 117));
        assert(out_after_enc.subrange(0, 5) == spec_tls13_record_aad(112));
        assert(spec_tls13_aead_encrypt_matches(
            old(keys).s_ap_keys,
            spec_tls13_record_nonce(old(keys).s_ap_keys.iv@, 0),
            out_after_enc.subrange(0, 5),
            nst_snap + seq![TLS_CONTENT_HANDSHAKE],
            out_after_enc.subrange(5, 117),
        ));
    }
    let mut pad: usize = 117;
    while pad < 128
        invariant
            117 <= pad <= 128,
            out_after_enc.len() == 128,
            out_rec@.len() == 128,
            forall|k: int| 0 <= k < 117 ==> #[trigger] out_rec@[k] == out_after_enc[k],
        decreases 128 - pad,
    {
        out_rec[pad] = 0;
        pad += 1;
    }
    proof {
        assert(out_rec@.subrange(0, 5) =~= out_after_enc.subrange(0, 5));
        assert(out_rec@.subrange(5, 117) =~= out_after_enc.subrange(5, 117));
        assert(out_rec@.subrange(0, 5) == spec_tls13_record_aad(112));
        assert(spec_tls13_aead_encrypt_matches(
            old(keys).s_ap_keys,
            spec_tls13_record_nonce(old(keys).s_ap_keys.iv@, 0),
            out_rec@.subrange(0, 5),
            nst_snap + seq![TLS_CONTENT_HANDSHAKE],
            out_rec@.subrange(5, 117),
        ));
    }
    zeroize_slice(&mut nst_hs);
    Some(rec_len)
}

pub fn verify_client_finished_and_issue_ticket(
    keys: &mut Tls13ResumableSessionKeys,
    record: &[u8],
    ticket_key: Option<&[u8; 32]>,
    ticket_entropy: &[u8; 32],
    cur_epoch: u32,
) -> (res: Option<(usize, [u8; 128])>)
    requires
        old(keys).wf(),
        record@.len() <= 2048,
    ensures
        final(keys).wf(),
        final(keys).resumed == old(keys).resumed,
        forall|k: int| 0 <= k < 32 ==> final(keys).master_secret@[k] == 0u8,
        res matches Some((n, _)) ==> (n == 0 || n == 117),
        (old(keys).resumed || ticket_key.is_none()) ==> (res matches Some((n, _)) ==> n == 0),
        (!old(keys).resumed && ticket_key.is_some()) ==> (res matches Some((n, _)) ==> n == 117),
        res.is_some() ==> spec_client_finished_record_valid(
            old(keys).c_hs_keys,
            record@,
            old(keys).expected_client_verify_data@,
        ),
{
    let mut out_rec = [0u8; 128];
    match verify_client_finished_and_issue_ticket_into(
        keys,
        record,
        ticket_key,
        ticket_entropy,
        cur_epoch,
        &mut out_rec,
    ) {
        Some(n) => Some((n, out_rec)),
        None => None,
    }
}

/// Authenticate and verify the client's encrypted `Finished` record (`seq = 0`).
pub fn verify_client_finished_record(
    c_hs_keys: &TrafficKeys,
    expected_verify_data: &[u8; 32],
    record: &[u8],
) -> (ok: bool)
    requires
        record@.len() <= 2048,
    ensures
        ok ==> spec_client_finished_record_valid(*c_hs_keys, record@, expected_verify_data@),
{
    let mut pt = [0u8; 2048];
    let (ctype, clen) = match decrypt_tls13_record(c_hs_keys, 0, record, &mut pt) {
        Some(pair) => pair,
        None => return false,
    };
    if ctype != TLS_CONTENT_HANDSHAKE || clen != 36 {
        zeroize_slice(&mut pt[..clen]);
        return false;
    }
    if pt[0] != TLS_HS_FINISHED || pt[1] != 0x00 || pt[2] != 0x00 || pt[3] != 32 {
        zeroize_slice(&mut pt[..36]);
        return false;
    }
    let ghost dec_pt_snap = pt@;
    let mut got_vd = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            clen == 36,
            clen <= pt@.len(),
            pt@ == dec_pt_snap,
            forall|k: int| 0 <= k < i ==> #[trigger] got_vd@[k] == dec_pt_snap[4 + k],
        decreases 32 - i,
    {
        got_vd[i] = pt[4 + i];
        i += 1;
    }
    let ok = ct_eq_32(&got_vd, expected_verify_data);
    proof {
        if ok {
            assert(dec_pt_snap.subrange(4, 36) =~= expected_verify_data@);
            assert(spec_client_finished_record_valid(*c_hs_keys, record@, expected_verify_data@));
        }
    }
    zeroize_32(&mut got_vd);
    zeroize_slice(&mut pt[..36]);
    ok
}

/// Pack a leaf DER certificate and an optional intermediate DER certificate into
/// a TLS 1.3 `CertificateEntry` list (`[u24 leaf_len][leaf_der][0x00, 0x00]...`).
pub fn encode_tls13_cert_chain_entries(
    leaf_der: &[u8],
    inter_der: &[u8],
    out_entries: &mut [u8; 6144],
) -> (res: Option<usize>)
    ensures
        res matches Some(n) ==> 1 <= n <= 6144,
{
    let l1 = leaf_der.len();
    let l2 = inter_der.len();
    if l1 == 0 || l1 > 3000 {
        return None;
    }
    let total = if l2 == 0 {
        5 + l1
    } else {
        if l2 > 3000 || 10 + l1 + l2 > 6144 {
            return None;
        }
        10 + l1 + l2
    };
    if total > 6144 {
        return None;
    }

    out_entries[0] = 0x00;
    out_entries[1] = ((l1 >> 8) & 0xff) as u8;
    out_entries[2] = (l1 & 0xff) as u8;
    let mut i: usize = 0;
    while i < l1
        invariant
            0 <= i <= l1,
            l1 == leaf_der@.len(),
            5 + l1 <= 6144,
        decreases l1 - i,
    {
        out_entries[3 + i] = leaf_der[i];
        i += 1;
    }
    out_entries[3 + l1] = 0x00;
    out_entries[4 + l1] = 0x00;
    let mut pos = 5 + l1;

    if l2 > 0 {
        out_entries[pos] = 0x00;
        out_entries[pos + 1] = ((l2 >> 8) & 0xff) as u8;
        out_entries[pos + 2] = (l2 & 0xff) as u8;
        let mut j: usize = 0;
        while j < l2
            invariant
                0 <= j <= l2,
                l2 == inter_der@.len(),
                pos == 5 + l1,
                10 + l1 + l2 <= 6144,
            decreases l2 - j,
        {
            out_entries[pos + 3 + j] = inter_der[j];
            j += 1;
        }
        out_entries[pos + 3 + l2] = 0x00;
        out_entries[pos + 4 + l2] = 0x00;
        pos = pos + 5 + l2;
    }
    Some(pos)
}


} // verus!
