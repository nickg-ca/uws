use super::{run_big_stack, std};
use crate::{
    TlsServerConfig, cert_entries_contain_staging_ca_net, parse_cert_entries_framing,
    validate_and_install_p384_sm_bundle,
};
use uws_tls::p384::{build_self_signed_p384_cert_der, p384_keygen_from_seed};
use uws_tls::x509::x509_extract_not_after_unix;

fn wrap_cert_entries(ders: &[&[u8]]) -> std::vec::Vec<u8> {
    let mut out = std::vec::Vec::new();
    for d in ders {
        let len = d.len();
        out.push(((len >> 16) & 0xff) as u8);
        out.push(((len >> 8) & 0xff) as u8);
        out.push((len & 0xff) as u8);
        out.extend_from_slice(d);
        out.push(0);
        out.push(0);
    }
    out
}

fn config_bytes_eq(a: &TlsServerConfig, b: &TlsServerConfig) -> bool {
    a.cert_der == b.cert_der
        && a.cert_len == b.cert_len
        && a.server_random == b.server_random
        && a.cert_key_alg == b.cert_key_alg
}

#[test]
fn sm_install_valid_and_atomic_rollback_matrix() {
    run_big_stack(|| {
        let old_priv = p384_keygen_from_seed(&[0x11u8; 48]);
        let new_priv = p384_keygen_from_seed(&[0x22u8; 48]);
        let wrong_priv = p384_keygen_from_seed(&[0x33u8; 48]);
        let mut new_der_buf = [0u8; 512];
        let new_der_len = build_self_signed_p384_cert_der(&new_priv, &mut new_der_buf);
        let new_der = &new_der_buf[..new_der_len];
        let not_after = x509_extract_not_after_unix(new_der).expect("extract not_after");
        // build_self_signed_p384_cert_der validity is 2025-01-01..2035-01-01.
        let now_valid = 1_800_000_000u64;
        let chain = wrap_cert_entries(&[new_der]);

        assert!(parse_cert_entries_framing(&chain).is_some());
        assert!(!cert_entries_contain_staging_ca_net(&chain));

        let baseline = TlsServerConfig::new_self_signed_p384(old_priv, [0x44u8; 32], [0x55u8; 32]);
        let mut cfg = baseline;

        // 1. Out-of-range scalar (0) -> rejected, unchanged
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &[0u8; 48],
            not_after,
            &chain,
            b"uws.test",
            now_valid,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 2. Mismatched private key -> rejected, unchanged
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &wrong_priv,
            not_after,
            &chain,
            b"uws.test",
            now_valid,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 3. Mismatched UWSTLS02 header not_after -> rejected, unchanged
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after + 1,
            &chain,
            b"uws.test",
            now_valid,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 4. Zero header not_after or zero now_unix -> rejected, unchanged
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            0,
            &chain,
            b"uws.test",
            now_valid,
            false,
        ));
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &chain,
            b"uws.test",
            0,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 5. Expired and not-yet-valid timestamps -> rejected, unchanged
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &chain,
            b"uws.test",
            not_after + 1,
            false,
        ));
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &chain,
            b"uws.test",
            1_700_000_000,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 6. Wrong expected_domain -> rejected, unchanged
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &chain,
            b"other.example.com",
            now_valid,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 7. Trailing garbage in CertificateEntry list -> rejected, unchanged
        let mut trailing = chain.clone();
        trailing.push(0xaa);
        assert!(parse_cert_entries_framing(&trailing).is_none());
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &trailing,
            b"uws.test",
            now_valid,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 8. Staging-CA marker in extension bytes -> rejected when !allow_staging_ca, allowed when allow_staging_ca
        let mut staging_chain = std::vec::Vec::new();
        staging_chain.push(((new_der.len() >> 16) & 0xff) as u8);
        staging_chain.push(((new_der.len() >> 8) & 0xff) as u8);
        staging_chain.push((new_der.len() & 0xff) as u8);
        staging_chain.extend_from_slice(new_der);
        let marker = b"(Staging) Fake LE";
        staging_chain.push(0);
        staging_chain.push(marker.len() as u8);
        staging_chain.extend_from_slice(marker);
        assert!(cert_entries_contain_staging_ca_net(&staging_chain));
        assert!(!validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &staging_chain,
            b"uws.test",
            now_valid,
            false,
        ));
        assert!(config_bytes_eq(&cfg, &baseline));

        // 9. Truncated extension length -> rejected
        let mut trunc_ext = chain.clone();
        let last = trunc_ext.len() - 1;
        trunc_ext[last] = 0x05;
        assert!(parse_cert_entries_framing(&trunc_ext).is_none());

        // 10. > 6 entries -> rejected
        let seven = wrap_cert_entries(&[
            new_der, new_der, new_der, new_der, new_der, new_der, new_der,
        ]);
        assert!(parse_cert_entries_framing(&seven).is_none());

        // 11. Valid install commits exact chain and zero-pads remainder
        assert!(validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &chain,
            b"uws.test",
            now_valid,
            false,
        ));
        assert_eq!(cfg.cert_len, chain.len());
        assert_eq!(&cfg.cert_der[..chain.len()], chain.as_slice());
        assert!(cfg.cert_der[chain.len()..].iter().all(|&b| b == 0));
        assert_eq!(cfg.server_random, baseline.server_random);
        assert_eq!(cfg.cert_key_alg, uws_tls::TLS_CERT_KEY_P384);

        // 12. Staging chain allowed strictly when allow_staging_ca == true
        assert!(validate_and_install_p384_sm_bundle(
            &mut cfg,
            &new_priv,
            not_after,
            &staging_chain,
            b"uws.test",
            now_valid,
            true,
        ));
        assert_eq!(cfg.cert_len, staging_chain.len());
        assert_eq!(
            &cfg.cert_der[..staging_chain.len()],
            staging_chain.as_slice()
        );
    });
}
