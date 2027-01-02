//! Narrow, Verus-verified key vault isolating long-lived server keys (`LongTermKeyVault`)
//! and per-connection TLS 1.3 session keys (`SessionKeyVault`).

use vstd::prelude::*;

use crate::aead::zeroize_32;
use crate::secret::{
    Secret, zeroize_opt_secret_32, zeroize_opt_secret_64, zeroize_secret_32, zeroize_secret_48,
};
use crate::sha256::{Sha256, hkdf_expand_label};
use crate::{
    ClientHelloParsed, ServerHsFlightResult, Tls13ResumableSessionKeys,
    build_server_handshake_flight_resumable_into, decrypt_tls13_record, encrypt_tls13_record,
    open_resumption_ticket, verify_client_finished_and_issue_ticket_opt,
};

verus! {

#[cfg(verus_only)]
use crate::sha256::spec_hkdf_expand_label;

/// Big-endian 8-byte encoding of `v` used as HKDF context for epoch STEK derivation.
pub open spec fn spec_u64_be_bytes(v: u64) -> Seq<u8> {
    seq![
        ((v >> 56) & 0xff) as u8,
        ((v >> 48) & 0xff) as u8,
        ((v >> 40) & 0xff) as u8,
        ((v >> 32) & 0xff) as u8,
        ((v >> 24) & 0xff) as u8,
        ((v >> 16) & 0xff) as u8,
        ((v >> 8) & 0xff) as u8,
        (v & 0xff) as u8,
    ]
}

/// Deterministic 32-byte epoch STEK derived via `HKDF-Expand-Label(master_seed, "uws stek v1", be64(epoch), 32)`.
pub open spec fn spec_epoch_stek(master_seed: Seq<u8>, epoch: u64) -> Seq<u8> {
    spec_hkdf_expand_label(
        master_seed,
        b"uws stek v1"@,
        spec_u64_be_bytes(epoch),
        32,
    )
}

#[inline(always)]
fn u64_to_be_bytes(v: u64) -> (out: [u8; 8])
    ensures
        out@ == spec_u64_be_bytes(v),
{
    let out = [
        ((v >> 56) & 0xff) as u8,
        ((v >> 48) & 0xff) as u8,
        ((v >> 40) & 0xff) as u8,
        ((v >> 32) & 0xff) as u8,
        ((v >> 24) & 0xff) as u8,
        ((v >> 16) & 0xff) as u8,
        ((v >> 8) & 0xff) as u8,
        (v & 0xff) as u8,
    ];
    proof {
        assert(out@ =~= spec_u64_be_bytes(v));
    }
    out
}

/// Long-lived server key vault (`#[repr(C)]`, 288 bytes).
///
/// All secret fields are private and wrapped in `Secret<...>`:
/// - `x25519_priv` (`+0x00`, 32 B)
/// - `mlkem_encaps_m` (`+0x20`, 32 B)
/// - `cert_priv` (`+0x40`, 48 B)
/// - `origin_verify_token` (`+0x70`, 65 B: tag `+0x70`, payload `+0x71..+0xb1`)
/// - `ticket_key` (`+0xb1`, 33 B: tag `+0xb1`, payload `+0xb2..+0xd2`)
/// - `prev_ticket_key` (`+0xd2`, 33 B: tag `+0xd2`, payload `+0xd3..+0xf3`)
/// - `stek_master_seed` (`+0xf3`, 33 B: tag `+0xf3`, payload `+0xf4..+0x114`)
/// - (4 B alignment pad `+0x114..+0x118`)
/// - `stek_epoch` (`+0x118`, 8 B public current 6h epoch `floor(unix_secs / 21_600)`)
#[repr(C)]
#[derive(Clone, Copy)]
pub struct LongTermKeyVault {
    x25519_priv: Secret<[u8; 32]>,
    mlkem_encaps_m: Secret<[u8; 32]>,
    cert_priv: Secret<[u8; 48]>,
    origin_verify_token: Option<Secret<[u8; 64]>>,
    ticket_key: Option<Secret<[u8; 32]>>,
    prev_ticket_key: Option<Secret<[u8; 32]>>,
    stek_master_seed: Option<Secret<[u8; 32]>>,
    stek_epoch: u64,
}

impl LongTermKeyVault {
    pub open spec fn wf(&self) -> bool {
        true
    }

    pub closed spec fn spec_stek_master_seed(&self) -> Option<Seq<u8>> {
        match self.stek_master_seed {
            Some(s) => Some(s.view()@),
            None => None,
        }
    }

    pub closed spec fn spec_stek_epoch(&self) -> u64 {
        self.stek_epoch
    }

    pub closed spec fn spec_ticket_key(&self) -> Option<Seq<u8>> {
        match self.ticket_key {
            Some(k) => Some(k.view()@),
            None => None,
        }
    }

    pub closed spec fn spec_prev_ticket_key(&self) -> Option<Seq<u8>> {
        match self.prev_ticket_key {
            Some(k) => Some(k.view()@),
            None => None,
        }
    }

    pub closed spec fn spec_x25519_priv(&self) -> [u8; 32] {
        self.x25519_priv.0
    }

    pub closed spec fn spec_mlkem_encaps_m(&self) -> [u8; 32] {
        self.mlkem_encaps_m.0
    }

    pub closed spec fn spec_origin_verify_token(&self) -> Option<[u8; 64]> {
        match self.origin_verify_token {
            Some(t) => Some(t.0),
            None => None,
        }
    }

    #[inline(always)]
    pub const fn new(cert_priv: Secret<[u8; 48]>, x25519_priv: Secret<[u8; 32]>) -> Self {
        LongTermKeyVault {
            x25519_priv,
            mlkem_encaps_m: Secret::new([0u8; 32]),
            cert_priv,
            origin_verify_token: None,
            ticket_key: None,
            prev_ticket_key: None,
            stek_master_seed: None,
            stek_epoch: 0,
        }
    }

    #[inline(always)]
    pub const fn zeroed() -> Self {
        LongTermKeyVault {
            x25519_priv: Secret::new([0u8; 32]),
            mlkem_encaps_m: Secret::new([0u8; 32]),
            cert_priv: Secret::new([0u8; 48]),
            origin_verify_token: None,
            ticket_key: None,
            prev_ticket_key: None,
            stek_master_seed: None,
            stek_epoch: 0,
        }
    }

    #[inline(always)]
    pub fn set_origin_verify_token(&mut self, token: Option<Secret<[u8; 64]>>) {
        zeroize_opt_secret_64(&mut self.origin_verify_token);
        self.origin_verify_token = token;
    }

    #[inline(always)]
    pub fn has_origin_verify_token(&self) -> bool {
        self.origin_verify_token.is_some()
    }

    #[inline(always)]
    pub fn copy_origin_verify_token_into(&self, dst: &mut [u8; 64]) -> bool {
        match self.origin_verify_token {
            Some(tok) => {
                *dst = tok.into_inner();
                true
            }
            None => false,
        }
    }

    #[inline(always)]
    pub fn set_ticket_key(&mut self, key: Option<Secret<[u8; 32]>>) {
        zeroize_opt_secret_32(&mut self.ticket_key);
        zeroize_opt_secret_32(&mut self.prev_ticket_key);
        self.ticket_key = key;
        self.prev_ticket_key = None;
    }

    #[inline(always)]
    pub fn has_ticket_key(&self) -> bool {
        self.ticket_key.is_some()
    }

    #[inline(always)]
    pub fn copy_ticket_key_into(&self, dst: &mut [u8; 32]) -> bool {
        match self.ticket_key {
            Some(k) => {
                *dst = k.into_inner();
                true
            }
            None => false,
        }
    }

    #[inline(always)]
    pub fn rotate_ticket_key(&mut self, new_key: Secret<[u8; 32]>) {
        zeroize_opt_secret_32(&mut self.prev_ticket_key);
        self.prev_ticket_key = self.ticket_key;
        self.ticket_key = Some(new_key);
    }

    #[inline(always)]
    pub fn set_x25519_priv(&mut self, new_priv: Secret<[u8; 32]>) {
        zeroize_secret_32(&mut self.x25519_priv);
        self.x25519_priv = new_priv;
    }

    #[inline(always)]
    pub fn set_mlkem_encaps_m(&mut self, new_m: Secret<[u8; 32]>) {
        zeroize_secret_32(&mut self.mlkem_encaps_m);
        self.mlkem_encaps_m = new_m;
    }

    pub closed spec fn spec_cert_priv(&self) -> [u8; 48] {
        self.cert_priv.0
    }

    pub closed spec fn spec_with_cert_priv(&self, new_priv: [u8; 48]) -> LongTermKeyVault {
        LongTermKeyVault {
            cert_priv: Secret(new_priv),
            ..*self
        }
    }

    #[inline(always)]
    pub fn replace_cert_priv(&mut self, new_priv: &Secret<[u8; 48]>)
        ensures
            *final(self) == old(self).spec_with_cert_priv(new_priv.view()),
            final(self).spec_cert_priv() == new_priv.view(),
    {
        zeroize_secret_48(&mut self.cert_priv);
        self.cert_priv = Secret(*new_priv.expose());
    }

    #[inline(always)]
    pub fn stek_epoch(&self) -> (e: u64)
        ensures
            e == self.spec_stek_epoch(),
    {
        self.stek_epoch
    }

    #[inline(always)]
    pub fn has_stek_master_seed(&self) -> (b: bool)
        ensures
            b == self.spec_stek_master_seed().is_some(),
    {
        self.stek_master_seed.is_some()
    }

    #[inline(always)]
    pub fn set_stek_master_seed(&mut self, seed: Secret<[u8; 32]>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_stek_master_seed() == Some(seed.view()@),
            final(self).spec_stek_epoch() == 0,
            final(self).spec_ticket_key().is_none(),
            final(self).spec_prev_ticket_key().is_none(),
            final(self).spec_cert_priv() == old(self).spec_cert_priv(),
            final(self).spec_x25519_priv() == old(self).spec_x25519_priv(),
            final(self).spec_mlkem_encaps_m() == old(self).spec_mlkem_encaps_m(),
            final(self).spec_origin_verify_token() == old(self).spec_origin_verify_token(),
    {
        zeroize_opt_secret_32(&mut self.stek_master_seed);
        zeroize_opt_secret_32(&mut self.ticket_key);
        zeroize_opt_secret_32(&mut self.prev_ticket_key);
        self.stek_master_seed = Some(seed);
        self.stek_epoch = 0;
    }

    /// Deterministically derive the current (and previous when `epoch > 0`) 6-hour epoch STEK
    /// from `stek_master_seed` using `HKDF-Expand-Label(seed, "uws stek v1", be64(epoch), 32)`.
    ///
    /// No-op when `stek_master_seed` is `None`. Zeroizes all stack temporaries before returning.
    #[inline(never)]
    pub fn sync_epoch_stek(&mut self, epoch: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).spec_stek_master_seed().is_some() ==> (
                final(self).spec_ticket_key()
                    == Some(spec_epoch_stek(old(self).spec_stek_master_seed().unwrap(), epoch))
                && (epoch > 0 ==> final(self).spec_prev_ticket_key()
                    == Some(spec_epoch_stek(
                        old(self).spec_stek_master_seed().unwrap(),
                        (epoch - 1) as u64,
                    )))
                && (epoch == 0 ==> final(self).spec_prev_ticket_key().is_none())
                && final(self).spec_stek_epoch() == epoch
                && final(self).spec_stek_master_seed() == old(self).spec_stek_master_seed()
                && final(self).spec_cert_priv() == old(self).spec_cert_priv()
                && final(self).spec_x25519_priv() == old(self).spec_x25519_priv()
                && final(self).spec_mlkem_encaps_m() == old(self).spec_mlkem_encaps_m()
                && final(self).spec_origin_verify_token() == old(self).spec_origin_verify_token()
            ),
            old(self).spec_stek_master_seed().is_none() ==> *final(self) == *old(self),
    {
        let mut seed_copy = match self.stek_master_seed {
            Some(s) => s.into_inner(),
            None => return,
        };
        let label = b"uws stek v1";
        let cur_ctx = u64_to_be_bytes(epoch);
        let mut cur_tk = [0u8; 32];
        hkdf_expand_label(&seed_copy, label, &cur_ctx, &mut cur_tk);

        let mut prev_tk = [0u8; 32];
        if epoch > 0 {
            let prev_ctx = u64_to_be_bytes(epoch - 1);
            hkdf_expand_label(&seed_copy, label, &prev_ctx, &mut prev_tk);
        }

        zeroize_opt_secret_32(&mut self.ticket_key);
        zeroize_opt_secret_32(&mut self.prev_ticket_key);
        self.ticket_key = Some(Secret::new(cur_tk));
        if epoch > 0 {
            self.prev_ticket_key = Some(Secret::new(prev_tk));
        } else {
            self.prev_ticket_key = None;
        }
        self.stek_epoch = epoch;

        zeroize_32(&mut cur_tk);
        zeroize_32(&mut prev_tk);
        zeroize_32(&mut seed_copy);
    }

    #[inline(always)]
    pub fn zeroize(&mut self)
        ensures
            final(self).spec_stek_master_seed().is_none(),
            final(self).spec_stek_epoch() == 0,
    {
        zeroize_secret_48(&mut self.cert_priv);
        zeroize_secret_32(&mut self.x25519_priv);
        zeroize_secret_32(&mut self.mlkem_encaps_m);
        zeroize_opt_secret_64(&mut self.origin_verify_token);
        zeroize_opt_secret_32(&mut self.ticket_key);
        zeroize_opt_secret_32(&mut self.prev_ticket_key);
        zeroize_opt_secret_32(&mut self.stek_master_seed);
        self.stek_epoch = 0;
    }

    #[inline(always)]
    pub fn build_server_handshake_flight(
        &self,
        client_hello_hs: &[u8],
        ch: &ClientHelloParsed,
        server_random: &[u8; 32],
        server_x25519_pub: &[u8; 32],
        cert_der: &[u8],
        cert_key_alg: u8,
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
    {
        let tkey: Option<&[u8; 32]> = match &self.ticket_key {
            Some(cur_tk) => {
                if ch.has_psk_dhe_mode && ch.has_offered_psk {
                    match &self.prev_ticket_key {
                        Some(prev_tk) => {
                            let mut probe_psk = [0u8; 32];
                            let cur_ok = open_resumption_ticket(
                                cur_tk.expose(),
                                &ch.offered_ticket,
                                &mut probe_psk,
                                ch.cipher_suite,
                                cur_epoch,
                                crate::DEFAULT_TICKET_LIFETIME_SECS,
                            );
                            zeroize_32(&mut probe_psk);
                            if cur_ok {
                                Some(cur_tk.expose())
                            } else {
                                Some(prev_tk.expose())
                            }
                        }
                        None => Some(cur_tk.expose()),
                    }
                } else {
                    Some(cur_tk.expose())
                }
            }
            None => None,
        };
        build_server_handshake_flight_resumable_into(
            client_hello_hs,
            ch,
            server_random,
            self.x25519_priv.expose(),
            server_x25519_pub,
            self.mlkem_encaps_m.expose(),
            cert_der,
            cert_key_alg,
            self.cert_priv.expose(),
            tkey,
            cur_epoch,
            out_keys,
            out_flight,
        )
    }
}

/// Per-connection TLS 1.3 session key vault (`#[repr(transparent)]`, 0x140 bytes).
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct SessionKeyVault(Tls13ResumableSessionKeys);

impl SessionKeyVault {
    pub closed spec fn wf(&self) -> bool {
        self.0.wf()
    }

    pub closed spec fn resumed(&self) -> bool {
        self.0.resumed
    }

    #[inline(always)]
    pub const fn zeroed() -> (s: Self)
        ensures
            s.wf(),
    {
        SessionKeyVault(Tls13ResumableSessionKeys::zeroed())
    }

    /// Return the negotiated public cipher suite ID for the server application traffic keys.
    #[inline(always)]
    pub fn s_ap_cipher_suite(&self) -> u16 {
        self.0.s_ap_keys.cipher_suite
    }

    /// Copy the pure-secret server application traffic key (`32 B`) and IV (`12 B`) for
    /// Stage 2 Buddy-Pod offload (`BUDDY_TX_SEC`, intentionally excluding `cipher_suite`).
    #[inline(always)]
    pub fn copy_s_ap_key_iv(&self, out_key: &mut [u8; 32], out_iv: &mut [u8; 12]) {
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
            decreases 32 - i,
        {
            out_key[i] = self.0.s_ap_keys.key[i];
            i += 1;
        }
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
            decreases 12 - j,
        {
            out_iv[j] = self.0.s_ap_keys.iv[j];
            j += 1;
        }
    }

    #[inline(always)]
    pub fn seal_app_record(
        &self,
        seq: u64,
        inner_content_type: u8,
        plaintext: &[u8],
        out: &mut [u8],
    ) -> (written: usize)
        requires
            plaintext@.len() <= 16384,
            old(out)@.len() >= plaintext@.len() + 22,
        ensures
            final(out)@.len() == old(out)@.len(),
            written == plaintext@.len() + 22,
    {
        encrypt_tls13_record(&self.0.s_ap_keys, seq, inner_content_type, plaintext, out)
    }

    #[inline(always)]
    pub fn open_app_record(
        &self,
        seq: u64,
        record: &[u8],
        out_plaintext: &mut [u8],
    ) -> (res: Option<(u8, usize)>)
        requires
            record@.len() <= 16645,
            record@.len() <= old(out_plaintext)@.len() + 21,
        ensures
            final(out_plaintext)@.len() == old(out_plaintext)@.len(),
            res matches Some((_, clen)) ==> clen <= final(out_plaintext)@.len() && clen <= 16623,
    {
        decrypt_tls13_record(&self.0.c_ap_keys, seq, record, out_plaintext)
    }

    #[inline(always)]
    pub fn install_handshake_keys(
        &mut self,
        keys: &Tls13ResumableSessionKeys,
        cipher_suite: u16,
        buf_len: usize,
        total_bytes: u64,
        resumed: bool,
    )
        requires
            buf_len < 64,
        ensures
            final(self).wf(),
            final(self).resumed() == resumed,
    {
        self.0.expected_client_verify_data = keys.expected_client_verify_data;
        self.0.master_secret = keys.master_secret;
        self.0.transcript_after_sfin.state = keys.transcript_after_sfin.state;
        self.0.transcript_after_sfin.buf = keys.transcript_after_sfin.buf;
        self.0.transcript_after_sfin.buf_len = buf_len;
        self.0.transcript_after_sfin.total_bytes = total_bytes;
        self.0.c_hs_keys.key = keys.c_hs_keys.key;
        self.0.c_hs_keys.iv = keys.c_hs_keys.iv;
        self.0.c_hs_keys.cipher_suite = cipher_suite;
        self.0.c_ap_keys.key = keys.c_ap_keys.key;
        self.0.c_ap_keys.iv = keys.c_ap_keys.iv;
        self.0.c_ap_keys.cipher_suite = cipher_suite;
        self.0.s_ap_keys.key = keys.s_ap_keys.key;
        self.0.s_ap_keys.iv = keys.s_ap_keys.iv;
        self.0.s_ap_keys.cipher_suite = cipher_suite;
        self.0.resumed = resumed;
    }

    #[inline(always)]
    pub fn verify_client_finished_and_append_nst(
        &mut self,
        vault: &LongTermKeyVault,
        fin_rec: &[u8],
        server_random: &[u8; 32],
        ticket_epoch_secs: u32,
        hs_buf: &mut [u8; 7680],
        hs_len: usize,
    ) -> (res: Option<usize>)
        requires
            old(self).wf(),
            fin_rec@.len() <= 2048,
        ensures
            final(self).wf(),
            res matches Some(n) ==> (n == 0 || n == 117),
    {
        let mut nst_rec = [0u8; 128];
        let mut keys_copy = self.0;
        let mut tkey_buf = [0u8; 32];
        let has_tkey = match vault.ticket_key {
            Some(k) => {
                tkey_buf = k.into_inner();
                true
            }
            None => false,
        };
        let meta_packed: u64 = (self.0.c_hs_keys.cipher_suite as u64)
            | ((self.0.transcript_after_sfin.buf_len as u64) << 16)
            | ((self.0.resumed as u64) << 24)
            | ((has_tkey as u64) << 25);
        let t_total = self.0.transcript_after_sfin.total_bytes;
        proof {
            let cs = self.0.c_hs_keys.cipher_suite as u64;
            let bl = self.0.transcript_after_sfin.buf_len as u64;
            let res_b = self.0.resumed as u64;
            let tk_b = has_tkey as u64;
            assert((((cs | (bl << 16u64) | (res_b << 24u64) | (tk_b << 25u64)) >> 16u64) & 0xffu64) == bl) by (bit_vector)
                requires cs <= 0xffffu64, bl < 64u64, res_b <= 1u64, tk_b <= 1u64;
        }
        let nst_opt = verify_client_finished_and_issue_ticket_opt(
            &mut keys_copy,
            fin_rec,
            &tkey_buf,
            server_random,
            ticket_epoch_secs,
            meta_packed,
            t_total,
            &mut nst_rec,
        );
        if let Some(nst_len) = nst_opt {
            if nst_len > 0 && nst_len <= 128 && hs_len <= 7680 && 117 <= 7680 - hs_len {
                let mut ni: usize = 0;
                while ni < 117
                    invariant
                        0 <= ni <= 117,
                        hs_len + 117 <= 7680,
                    decreases 117 - ni,
                {
                    hs_buf[hs_len + ni] = nst_rec[ni];
                    ni += 1;
                }
            }
        }
        zeroize_32(&mut tkey_buf);
        keys_copy.zeroize();
        self.0.c_hs_keys.zeroize();
        zeroize_32(&mut self.0.expected_client_verify_data);
        zeroize_32(&mut self.0.master_secret);
        self.0.transcript_after_sfin = Sha256::new();
        nst_opt
    }

    /// Return strictly public metadata `(cipher_suite, transcript_buf_len, transcript_total_bytes, resumed)`
    /// needed to stage a `REQ_KIND_SEAL_NST` request in `BUDDY_TX_PUB` without exposing key material.
    #[inline(always)]
    pub fn nst_req_meta(&self) -> (meta: (u16, u32, u64, bool))
        requires
            self.wf(),
        ensures
            meta.1 < 64,
    {
        (
            self.0.c_hs_keys.cipher_suite,
            self.0.transcript_after_sfin.buf_len as u32,
            self.0.transcript_after_sfin.total_bytes,
            self.0.resumed,
        )
    }

    /// Copy strictly pure-secret session fields needed by Vault Core `2p + 1` to verify
    /// `ClientFinished` and seal `NewSessionTicket` (`REQ_KIND_SEAL_NST`) into `BUDDY_TX_SEC`.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    pub fn copy_nst_req_secrets_into(
        &self,
        expected_client_verify_data: &mut [u8; 32],
        master_secret: &mut [u8; 32],
        transcript_state: &mut [u32; 8],
        transcript_buf: &mut [u8; 64],
        c_hs_key: &mut [u8; 32],
        c_hs_iv: &mut [u8; 12],
        s_ap_key: &mut [u8; 32],
        s_ap_iv: &mut [u8; 12],
    ) {
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
            decreases 32 - i,
        {
            expected_client_verify_data[i] = self.0.expected_client_verify_data[i];
            master_secret[i] = self.0.master_secret[i];
            c_hs_key[i] = self.0.c_hs_keys.key[i];
            s_ap_key[i] = self.0.s_ap_keys.key[i];
            i += 1;
        }
        let mut s: usize = 0;
        while s < 8
            invariant
                0 <= s <= 8,
            decreases 8 - s,
        {
            transcript_state[s] = self.0.transcript_after_sfin.state[s];
            s += 1;
        }
        let mut b: usize = 0;
        while b < 64
            invariant
                0 <= b <= 64,
            decreases 64 - b,
        {
            transcript_buf[b] = self.0.transcript_after_sfin.buf[b];
            b += 1;
        }
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
            decreases 12 - j,
        {
            c_hs_iv[j] = self.0.c_hs_keys.iv[j];
            s_ap_iv[j] = self.0.s_ap_keys.iv[j];
            j += 1;
        }
    }

    /// Zeroize client handshake keys, `expected_client_verify_data`, `master_secret`,
    /// and handshake transcript state after `ClientFinished` verification succeeds.
    #[inline(always)]
    pub fn zeroize_after_client_finished(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.0.c_hs_keys.zeroize();
        zeroize_32(&mut self.0.expected_client_verify_data);
        zeroize_32(&mut self.0.master_secret);
        self.0.transcript_after_sfin = Sha256::new();
    }

    #[inline(always)]
    pub fn zeroize_client_app_keys(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.0.c_ap_keys.zeroize();
    }

    #[inline(always)]
    pub fn zeroize_handshake_and_client_keys(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.0.c_hs_keys.zeroize();
        self.0.c_ap_keys.zeroize();
        zeroize_32(&mut self.0.expected_client_verify_data);
        zeroize_32(&mut self.0.master_secret);
    }

    #[inline(always)]
    pub fn zeroize_all(&mut self)
        ensures
            final(self).wf(),
    {
        self.0.zeroize();
    }

    /// Loopback selftest helper: build and encrypt the 36-byte client `Finished` handshake record.
    #[inline(always)]
    pub fn seal_client_finished_for_selftest(&self, out: &mut [u8]) -> (written: usize)
        requires
            old(out)@.len() >= 36 + 22,
        ensures
            final(out)@.len() == old(out)@.len(),
            written == 36 + 22,
    {
        let mut c_fin_hs = [0u8; 36];
        c_fin_hs[0] = crate::TLS_HS_FINISHED;
        c_fin_hs[3] = 32;
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
            decreases 32 - i,
        {
            c_fin_hs[4 + i] = self.0.expected_client_verify_data[i];
            i += 1;
        }
        encrypt_tls13_record(&self.0.c_hs_keys, 0, crate::TLS_CONTENT_HANDSHAKE, &c_fin_hs, out)
    }

    /// Loopback selftest helper: encrypt a client application-data record with `c_ap_keys`.
    #[inline(always)]
    pub fn seal_client_app_for_selftest(&self, seq: u64, pt: &[u8], out: &mut [u8]) -> (written: usize)
        requires
            pt@.len() <= 16384,
            old(out)@.len() >= pt@.len() + 22,
        ensures
            final(out)@.len() == old(out)@.len(),
            written == pt@.len() + 22,
    {
        encrypt_tls13_record(&self.0.c_ap_keys, seq, crate::TLS_CONTENT_APPLICATION_DATA, pt, out)
    }

    /// Loopback selftest helper: decrypt a server application-data record with `s_ap_keys`.
    #[inline(always)]
    pub fn open_server_app_for_selftest(
        &self,
        seq: u64,
        rec: &[u8],
        out: &mut [u8],
    ) -> (res: Option<(u8, usize)>)
        requires
            rec@.len() <= 16645,
            rec@.len() <= old(out)@.len() + 21,
        ensures
            final(out)@.len() == old(out)@.len(),
            res matches Some((_, clen)) ==> clen <= final(out)@.len() && clen <= 16623,
    {
        decrypt_tls13_record(&self.0.s_ap_keys, seq, rec, out)
    }
}

} // verus!

#[cfg(any(test, feature = "test-helpers"))]
impl LongTermKeyVault {
    #[doc(hidden)]
    #[inline(always)]
    pub fn test_x25519_priv(&self) -> &[u8; 32] {
        self.x25519_priv.expose()
    }

    #[doc(hidden)]
    #[inline(always)]
    pub fn test_cert_priv(&self) -> &[u8; 48] {
        self.cert_priv.expose()
    }

    #[doc(hidden)]
    #[inline(always)]
    pub fn test_ticket_key(&self) -> Option<[u8; 32]> {
        match self.ticket_key {
            Some(k) => Some(k.into_inner()),
            None => None,
        }
    }

    #[doc(hidden)]
    #[inline(always)]
    pub fn test_prev_ticket_key(&self) -> Option<[u8; 32]> {
        match self.prev_ticket_key {
            Some(k) => Some(k.into_inner()),
            None => None,
        }
    }

    #[doc(hidden)]
    #[inline(always)]
    pub fn test_stek_master_seed(&self) -> Option<[u8; 32]> {
        match self.stek_master_seed {
            Some(s) => Some(s.into_inner()),
            None => None,
        }
    }
}

#[cfg(any(test, feature = "test-helpers"))]
impl SessionKeyVault {
    #[doc(hidden)]
    #[inline(always)]
    pub fn test_inner(&self) -> &Tls13ResumableSessionKeys {
        &self.0
    }
}

const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(size_of::<LongTermKeyVault>() == 288);
    assert!(offset_of!(LongTermKeyVault, x25519_priv) == 0x00);
    assert!(offset_of!(LongTermKeyVault, mlkem_encaps_m) == 0x20);
    assert!(offset_of!(LongTermKeyVault, cert_priv) == 0x40);
    assert!(offset_of!(LongTermKeyVault, origin_verify_token) == 0x70);
    assert!(offset_of!(LongTermKeyVault, ticket_key) == 0xb1);
    assert!(offset_of!(LongTermKeyVault, prev_ticket_key) == 0xd2);
    assert!(offset_of!(LongTermKeyVault, stek_master_seed) == 0xf3);
    assert!(offset_of!(LongTermKeyVault, stek_epoch) == 0x118);
    assert!(size_of::<SessionKeyVault>() == 0x140);
};
