//! Unit tests for ML-KEM-768 (FIPS 203): NIST ACVP vectors, round-trips, implicit rejection,
//! §7.2/§7.3 key/length checks, and fail-closed `SampleNTT` cap zeroization.

use super::*;
use crate::keccak::shake256;
use crate::mlkem::sample::sample_ntt_capped;

const VECTORS: &str = include_str!("../../test_vectors/mlkem768_acvp.txt");

fn hex_val(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        b'A'..=b'F' => c - b'A' + 10,
        _ => panic!("bad hex digit"),
    }
}

fn unhex_exact<const N: usize>(s: &str) -> [u8; N] {
    let b = s.as_bytes();
    assert_eq!(b.len(), 2 * N);
    let mut out = [0u8; N];
    let mut i = 0;
    while i < N {
        out[i] = (hex_val(b[2 * i]) << 4) | hex_val(b[2 * i + 1]);
        i += 1;
    }
    out
}

fn assert_sampler_zero(hs: &SamplerScratch) {
    assert!(hs.sponge.state.iter().all(|&x| x == 0));
    assert!(hs.sponge.buf.iter().all(|&x| x == 0));
    assert_eq!(hs.sponge.buf_len, 0);
    assert!(hs.xof.state.iter().all(|&x| x == 0));
    assert!(hs.xof.buf.iter().all(|&x| x == 0));
    assert_eq!(hs.xof.pos, 0);
    assert!(hs.blk.iter().all(|&x| x == 0));
}

fn assert_scratch_zero(s: &MlKemScratch) {
    for p in &s.pke.vec {
        assert!(p.iter().all(|&x| x == 0));
    }
    assert!(s.pke.acc.iter().all(|&x| x == 0));
    assert!(s.pke.tmp.iter().all(|&x| x == 0));
    assert!(s.pke.prf_in.iter().all(|&x| x == 0));
    assert!(s.pke.prf_out.iter().all(|&x| x == 0));
    assert_sampler_zero(&s.pke.hs);
    assert!(s.g_in.iter().all(|&x| x == 0));
    assert!(s.g_out.iter().all(|&x| x == 0));
    assert!(s.m_prime.iter().all(|&x| x == 0));
    assert!(s.kbar.iter().all(|&x| x == 0));
    assert!(s.ct_prime.iter().all(|&x| x == 0));
}

#[test]
fn acvp_mlkem768_vectors() {
    let mut keygen_cnt = 0usize;
    let mut encap_cnt = 0usize;
    let mut decap_cnt = 0usize;
    let mut dkcheck_cnt = 0usize;
    let mut ekcheck_cnt = 0usize;

    for raw_line in VECTORS.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split_ascii_whitespace();
        let kind = parts.next().unwrap();
        let tc_id = parts.next().unwrap();
        match kind {
            "KEYGEN" => {
                let d: [u8; 32] = unhex_exact(parts.next().unwrap());
                let z: [u8; 32] = unhex_exact(parts.next().unwrap());
                let ek_exp: [u8; 1184] = unhex_exact(parts.next().unwrap());
                let dk_exp: [u8; 2400] = unhex_exact(parts.next().unwrap());
                assert!(parts.next().is_none());

                let (ek, dk) =
                    keygen_internal(&d, &z).unwrap_or_else(|| panic!("KEYGEN tc {tc_id} hit cap"));
                assert_eq!(ek, ek_exp, "KEYGEN tc {tc_id} ek mismatch");
                assert_eq!(dk, dk_exp, "KEYGEN tc {tc_id} dk mismatch");
                assert!(check_encapsulation_key(&ek));
                assert!(check_decapsulation_key(&dk));
                keygen_cnt += 1;
            }
            "ENCAP" => {
                let ek: [u8; 1184] = unhex_exact(parts.next().unwrap());
                let m: [u8; 32] = unhex_exact(parts.next().unwrap());
                let c_exp: [u8; 1088] = unhex_exact(parts.next().unwrap());
                let k_exp: [u8; 32] = unhex_exact(parts.next().unwrap());
                assert!(parts.next().is_none());

                let (c, k) =
                    encaps_internal(&ek, &m).unwrap_or_else(|| panic!("ENCAP tc {tc_id} hit cap"));
                assert_eq!(c, c_exp, "ENCAP tc {tc_id} ct mismatch");
                assert_eq!(k, k_exp, "ENCAP tc {tc_id} ss mismatch");
                assert_eq!(encaps_checked(&ek, &m), Some((c_exp, k_exp)));
                encap_cnt += 1;
            }
            "DECAP" => {
                let dk: [u8; 2400] = unhex_exact(parts.next().unwrap());
                let c: [u8; 1088] = unhex_exact(parts.next().unwrap());
                let k_exp: [u8; 32] = unhex_exact(parts.next().unwrap());
                let _mode = parts.next().unwrap();
                assert!(parts.next().is_none());

                let k = decaps(&dk, &c).unwrap_or_else(|| panic!("DECAP tc {tc_id} hit cap"));
                assert_eq!(k, k_exp, "DECAP tc {tc_id} ss mismatch");
                assert_eq!(decaps_checked(&dk, &c), Some(k_exp));
                decap_cnt += 1;
            }
            "DKCHECK" => {
                let dk: [u8; 2400] = unhex_exact(parts.next().unwrap());
                let exp = match parts.next().unwrap() {
                    "1" => true,
                    "0" => false,
                    other => panic!("bad flag {other}"),
                };
                assert!(parts.next().is_none());
                assert_eq!(
                    check_decapsulation_key(&dk),
                    exp,
                    "DKCHECK tc {tc_id} mismatch"
                );
                dkcheck_cnt += 1;
            }
            "EKCHECK" => {
                let ek: [u8; 1184] = unhex_exact(parts.next().unwrap());
                let exp = match parts.next().unwrap() {
                    "1" => true,
                    "0" => false,
                    other => panic!("bad flag {other}"),
                };
                assert!(parts.next().is_none());
                assert_eq!(
                    check_encapsulation_key(&ek),
                    exp,
                    "EKCHECK tc {tc_id} mismatch"
                );
                ekcheck_cnt += 1;
            }
            other => panic!("unknown vector kind {other}"),
        }
    }

    assert_eq!(keygen_cnt, 5);
    assert_eq!(encap_cnt, 5);
    assert_eq!(decap_cnt, 10);
    assert_eq!(dkcheck_cnt, 10);
    assert_eq!(ekcheck_cnt, 10);
}

#[test]
fn round_trip_multiple_seeds() {
    let seeds: [(u8, u8, u8); 4] = [
        (0x00, 0x01, 0x02),
        (0x55, 0xAA, 0xFF),
        (0x13, 0x37, 0x42),
        (0xDE, 0xAD, 0xBE),
    ];
    for (i, (ds, zs, ms)) in seeds.iter().enumerate() {
        let mut d = [*ds; 32];
        let mut z = [*zs; 32];
        let mut m = [*ms; 32];
        d[0] ^= i as u8;
        z[31] ^= i as u8;
        m[15] ^= i as u8;

        let (ek, dk) = keygen_internal(&d, &z).unwrap();
        assert!(check_encapsulation_key(&ek));
        let (ct, ss_enc) = encaps_checked(&ek, &m).unwrap();
        assert!(check_decaps_inputs(&dk, &ct));
        let ss_dec = decaps_checked(&dk, &ct).unwrap();
        assert_eq!(ss_enc, ss_dec);
    }
}

#[test]
fn tampered_ciphertext_implicit_rejection() {
    let d = [0x11u8; 32];
    let z = [0x22u8; 32];
    let m = [0x33u8; 32];
    let (ek, dk) = keygen_internal(&d, &z).unwrap();
    let (ct, ss_good) = encaps_internal(&ek, &m).unwrap();

    for &offset in &[0usize, 500, 960, 1087] {
        let mut ct_bad = ct;
        ct_bad[offset] ^= 0x01;
        let ss_rej = decaps(&dk, &ct_bad).expect("ciphertext mismatch must not return None");
        assert_ne!(ss_rej, ss_good);

        let mut j_in = [0u8; 32 + 1088];
        j_in[..32].copy_from_slice(&z);
        j_in[32..].copy_from_slice(&ct_bad);
        let mut expected_kbar = [0u8; 32];
        shake256(&j_in, &mut expected_kbar);
        assert_eq!(ss_rej, expected_kbar);
    }
}

fn inject_12bit(ek: &mut [u8; 1184], coeff_idx: usize, val: u16) {
    let byte_off = (coeff_idx / 2) * 3;
    if coeff_idx % 2 == 0 {
        ek[byte_off] = (val & 0xff) as u8;
        ek[byte_off + 1] = (ek[byte_off + 1] & 0xf0) | (((val >> 8) as u8) & 0x0f);
    } else {
        ek[byte_off + 1] = (ek[byte_off + 1] & 0x0f) | (((val & 0x0f) as u8) << 4);
        ek[byte_off + 2] = (val >> 4) as u8;
    }
}

#[test]
fn malformed_ek_modulus_check() {
    let (ek, _dk) = keygen_internal(&[0x44u8; 32], &[0x55u8; 32]).unwrap();
    let m = [0x66u8; 32];
    assert!(check_encapsulation_key(&ek));

    let positions = [0usize, 1, 256 + 128, 512 + 255];
    for &pos in &positions {
        for &bad_val in &[3329u16, 4095u16] {
            let mut ek_bad = ek;
            inject_12bit(&mut ek_bad, pos, bad_val);
            assert!(!check_encapsulation_key(&ek_bad));
            assert!(encaps_checked(&ek_bad, &m).is_none());
        }
    }
}

#[test]
fn malformed_dk_hash_check() {
    let (_ek, dk) = keygen_internal(&[0x77u8; 32], &[0x88u8; 32]).unwrap();
    let ct = [0u8; 1088];
    assert!(check_decapsulation_key(&dk));

    // Flip byte in stored H(ek) at dk[2336..2368].
    let mut dk_bad_h = dk;
    dk_bad_h[2336] ^= 0x80;
    assert!(!check_decapsulation_key(&dk_bad_h));
    assert!(decaps_checked(&dk_bad_h, &ct).is_none());

    // Flip byte in embedded ek at dk[1152..2336].
    let mut dk_bad_ek = dk;
    dk_bad_ek[1152 + 100] ^= 0x01;
    assert!(!check_decapsulation_key(&dk_bad_ek));
    assert!(decaps_checked(&dk_bad_ek, &ct).is_none());
}

#[test]
fn wrong_lengths() {
    let (ek, dk) = keygen_internal(&[0x99u8; 32], &[0xAAu8; 32]).unwrap();
    let (ct, _) = encaps_internal(&ek, &[0xBBu8; 32]).unwrap();

    let mut ek_short = [0u8; 1183];
    ek_short.copy_from_slice(&ek[..1183]);
    let mut ek_long = [0u8; 1185];
    ek_long[..1184].copy_from_slice(&ek);
    assert!(!check_encapsulation_key(&[]));
    assert!(!check_encapsulation_key(&ek_short));
    assert!(!check_encapsulation_key(&ek_long));
    assert!(encaps_checked(&ek_short, &[0u8; 32]).is_none());
    assert!(encaps_checked(&ek_long, &[0u8; 32]).is_none());

    let mut dk_short = [0u8; 2399];
    dk_short.copy_from_slice(&dk[..2399]);
    let mut dk_long = [0u8; 2401];
    dk_long[..2400].copy_from_slice(&dk);
    assert!(!check_decapsulation_key(&[]));
    assert!(!check_decapsulation_key(&dk_short));
    assert!(!check_decapsulation_key(&dk_long));

    let mut ct_short = [0u8; 1087];
    ct_short.copy_from_slice(&ct[..1087]);
    let mut ct_long = [0u8; 1089];
    ct_long[..1088].copy_from_slice(&ct);
    assert!(!check_decaps_inputs(&dk, &ct_short));
    assert!(!check_decaps_inputs(&dk, &ct_long));
    assert!(!check_decaps_inputs(&dk_short, &ct));
    assert!(decaps_checked(&dk, &ct_short).is_none());
    assert!(decaps_checked(&dk, &ct_long).is_none());
    assert!(decaps_checked(&dk_short, &ct).is_none());
}

#[test]
fn fail_closed_sample_ntt_cap_zeroizes_all() {
    let d = [0x12u8; 32];
    let z = [0x34u8; 32];
    let m = [0x56u8; 32];
    let (ek_good, dk_good) = keygen_internal(&d, &z).unwrap();
    let (ct_good, _) = encaps_internal(&ek_good, &m).unwrap();
    let mut ct_tampered = ct_good;
    ct_tampered[0] ^= 0xff;

    // 1. Direct sample_ntt_capped with max_blocks = 1 (168 bytes = 56 triplets < 256 coeffs).
    let mut poly = [0x1234u16; 256];
    let mut hs = SamplerScratch::new();
    let ok = sample_ntt_capped(&mut poly, &[0x78u8; 32], 0, 0, &mut hs, 1);
    assert!(!ok);
    assert!(poly.iter().all(|&x| x == 0));
    assert_sampler_zero(&hs);

    // 2. keygen_into_capped with max_blocks = 1.
    let mut s = MlKemScratch::new();
    let mut ek = [0xAAu8; 1184];
    let mut dk = [0xAAu8; 2400];
    assert!(!keygen_into_capped(&d, &z, &mut ek, &mut dk, &mut s, 1));
    assert!(ek.iter().all(|&b| b == 0));
    assert!(dk.iter().all(|&b| b == 0));
    assert_scratch_zero(&s);

    // 3. encaps_into_capped with max_blocks = 1.
    let mut ct = [0xAAu8; 1088];
    let mut ss = [0xAAu8; 32];
    assert!(!encaps_into_capped(
        &ek_good, &m, &mut ct, &mut ss, &mut s, 1
    ));
    assert!(ct.iter().all(|&b| b == 0));
    assert!(ss.iter().all(|&b| b == 0));
    assert_scratch_zero(&s);

    // 4. decaps_into_capped with max_blocks = 1 on valid and tampered ciphertexts:
    // FIPS 203 Appendix B requires identical failure result and zeroized intermediates.
    let mut ss1 = [0xAAu8; 32];
    let mut ss2 = [0x55u8; 32];
    assert!(!decaps_into_capped(&dk_good, &ct_good, &mut ss1, &mut s, 1));
    assert_scratch_zero(&s);
    assert!(!decaps_into_capped(
        &dk_good,
        &ct_tampered,
        &mut ss2,
        &mut s,
        1
    ));
    assert_scratch_zero(&s);
    assert_eq!(ss1, [0u8; 32]);
    assert_eq!(ss2, [0u8; 32]);
    assert_eq!(ss1, ss2);

    // 5. Successful calls to public cap-free *_into also leave MlKemScratch completely zeroized.
    assert!(keygen_into(&d, &z, &mut ek, &mut dk, &mut s));
    assert_scratch_zero(&s);
    assert!(encaps_into(&ek, &m, &mut ct, &mut ss, &mut s));
    assert_scratch_zero(&s);
    assert!(decaps_into(&dk, &ct, &mut ss1, &mut s));
    assert_scratch_zero(&s);
    assert_eq!(ss1, ss);
}
