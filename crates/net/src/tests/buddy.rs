use super::{run_big_stack, std};
use uws_content_format::{Content, EncodeEntry, encode};
use uws_http::{parse_request, plan_cached_response};
use uws_tls::aead::{TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256};
use uws_tls::record::decrypt_tls13_record_ct;
use uws_tls::{TLS_CONTENT_APPLICATION_DATA, TrafficKeys};

use crate::*;

#[test]
fn buddy_zone_layouts_and_offsets() {
    assert!(core::mem::size_of::<BuddyReqPub>() <= 512);
    assert_eq!(core::mem::size_of::<BuddyReqPub>(), 512);
    assert_eq!(core::mem::size_of::<BuddyRespPub>(), 64);
    assert_eq!(core::mem::size_of::<BuddyAckPub>(), 64);
    assert!(core::mem::size_of::<BuddyPubZone>() <= BUDDY_PUB_ZONE_MAX_BYTES);
    assert_eq!(core::mem::size_of::<BuddyAeadKeyIv>(), 64);
    assert_eq!(core::mem::size_of::<BuddyHsSecrets>(), 320);
    assert!(core::mem::size_of::<BuddySecZone>() <= BUDDY_SEC_ZONE_MAX_BYTES);
    assert_eq!(core::mem::size_of::<BuddyCtZone>(), 64 * 4096);
    assert_eq!(BUDDY_PUB_OFFSET, 0x00000);
    assert_eq!(BUDDY_SEC_OFFSET, 0x04000);
    assert_eq!(BUDDY_CT_OFFSET, 0x06000);

    // Verify 4 KiB-aligned 3-page TlsServerConfig layout.
    assert_eq!(core::mem::size_of::<TlsServerConfig>(), 0x3000);
    assert_eq!(core::mem::align_of::<TlsServerConfig>(), 4096);
    assert_eq!(core::mem::offset_of!(TlsServerConfig, vault), 0x2000);
    assert_eq!(core::mem::size_of::<TrafficKeys>(), 46);
    assert_eq!(core::mem::size_of::<TlsTcpConn>(), 0xa2e8);
}

#[test]
fn buddy_seal_app_record_roundtrip_aes_and_chacha_and_rejects_bad_reqs() {
    run_big_stack(|| {
        let mut body = std::vec::Vec::with_capacity(20_000);
        for i in 0..20_000usize {
            body.push(((i * 37 + 13) & 0xff) as u8);
        }
        let blob = encode(&[EncodeEntry {
            path: b"/asset.bin",
            headers: b"Content-Type: application/octet-stream\r\n",
            identity: &body,
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let parsed = parse_request(b"GET /asset.bin HTTP/1.1\r\nHost: example.com\r\n\r\n");
        let resp = plan_cached_response(&content, &parsed);
        assert!(resp.check_wf_exec(&content));

        let mut expected_wire = std::vec![0u8; resp.len()];
        let copied = resp.copy_range(&content, 0, &mut expected_wire);
        assert_eq!(copied, expected_wire.len());

        let key_iv = BuddyAeadKeyIv {
            key: [0x42u8; 32],
            iv: [0x99u8; 12],
            _pad: [0u8; 20],
        };

        for &suite in &[TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256] {
            let tk = TrafficKeys {
                cipher_suite: suite,
                key: key_iv.key,
                iv: key_iv.iv,
            };
            let mut recovered = std::vec::Vec::new();
            let mut pt_off = 0u32;
            let mut rec_seq = 7u64;
            let mut ct_buf = [0u8; BUDDY_CT_SLOT_BYTES];
            let mut pt_buf = [0u8; BUDDY_CT_SLOT_BYTES];

            while (pt_off as usize) < expected_wire.len() {
                let mut req = BuddyReqPub::zeroed();
                req.req_seq = rec_seq;
                req.req_kind = REQ_KIND_SEAL_APP_RECORD;
                req.cipher_suite = suite;
                req.max_pt = TLS_APP_RECORD_MAX_PT as u32;
                req.pt_off = pt_off;
                req.record_seq = rec_seq;
                req.resp = resp;

                let rec_len = buddy_seal_app_record(&content, &req, &key_iv, &mut ct_buf)
                    .expect("seal succeeds");
                assert!(rec_len >= 23 && rec_len <= TLS_APP_RECORD_MAX_ENC);

                let dec = decrypt_tls13_record_ct(&tk, rec_seq, &ct_buf[..rec_len], &mut pt_buf);
                assert_eq!(dec.ok, 1);
                assert_eq!(dec.content_type, TLS_CONTENT_APPLICATION_DATA as u64);
                let clen = dec.content_len as usize;
                recovered.extend_from_slice(&pt_buf[..clen]);
                pt_off += clen as u32;
                rec_seq += 1;
            }
            assert_eq!(recovered, expected_wire);
        }

        // Invalid request rejections.
        let mut ct_buf = [0u8; BUDDY_CT_SLOT_BYTES];
        let mut req = BuddyReqPub::zeroed();
        req.req_kind = REQ_KIND_SEAL_APP_RECORD;
        req.cipher_suite = TLS_AES_128_GCM_SHA256;
        req.max_pt = 128;
        req.pt_off = 0;
        req.resp = resp;

        // Bad req_kind.
        let mut bad = req;
        bad.req_kind = REQ_KIND_TLS13_HS;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // Bad cipher suite.
        let mut bad = req;
        bad.cipher_suite = 0x1302;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // Zero or oversized max_pt.
        let mut bad = req;
        bad.max_pt = 0;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );
        let mut bad = req;
        bad.max_pt = (TLS_APP_RECORD_MAX_PT as u32) + 1;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // OOB pt_off.
        let mut bad = req;
        bad.pt_off = resp.len() as u32;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // Corrupted CachedResponse inside untrusted BuddyReqPub.
        let mut bad = req;
        bad.resp.entry_idx = content.len() + 5;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );
    });
}
