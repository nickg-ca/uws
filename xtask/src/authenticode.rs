use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::config::{TempFileGuard, cfg_var, fetch_gcp_secret};
use crate::util::{build_dir, root};
use crate::{Result, read_le_u16, read_le_u32};

// ---------------------------------------------------------------------------
// UEFI Secure Boot PE32+ Authenticode Signer & Pure-Rust Verifier
// ---------------------------------------------------------------------------

const OID_PKCS7_SIGNED_DATA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x07, 0x02];
const OID_SPC_INDIRECT_DATA: &[u8] = &[0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0x37, 0x02, 0x01, 0x04];
const OID_SPC_PE_IMAGE_DATA: &[u8] = &[0x2b, 0x06, 0x01, 0x04, 0x01, 0x82, 0x37, 0x02, 0x01, 0x0f];
const OID_SHA256: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01];
const OID_RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
const OID_PKCS9_CONTENT_TYPE: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x03];
const OID_PKCS9_MESSAGE_DIGEST: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x04];

/// RFC 8017 §9.2 `DigestInfo` DER prefix for SHA-256 (19 bytes).
const PKCS1_SHA256_DIGEST_INFO_PREFIX: [u8; 19] = [
    0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05,
    0x00, 0x04, 0x20,
];

fn der_tlv(tag: u8, content: &[u8]) -> Vec<u8> {
    let len = content.len();
    let mut out = Vec::with_capacity(5 + len);
    out.push(tag);
    if len < 0x80 {
        out.push(len as u8);
    } else if len <= 0xff {
        out.push(0x81);
        out.push(len as u8);
    } else if len <= 0xffff {
        out.push(0x82);
        out.push((len >> 8) as u8);
        out.push((len & 0xff) as u8);
    } else {
        out.push(0x83);
        out.push((len >> 16) as u8);
        out.push(((len >> 8) & 0xff) as u8);
        out.push((len & 0xff) as u8);
    }
    out.extend_from_slice(content);
    out
}

type DerTlv<'a> = (u8, &'a [u8], &'a [u8], &'a [u8]);

fn der_parse_tlv(input: &[u8]) -> Result<DerTlv<'_>> {
    if input.len() < 2 {
        return Err("ASN.1 DER truncated header".into());
    }
    let tag = input[0];
    let b1 = input[1] as usize;
    let (hdr_len, len) = if (b1 & 0x80) == 0 {
        (2usize, b1)
    } else {
        let nbytes = b1 & 0x7f;
        if nbytes == 0 || nbytes > 3 || input.len() < 2 + nbytes {
            return Err("ASN.1 DER unsupported or truncated length".into());
        }
        let mut l = 0usize;
        for &b in &input[2..2 + nbytes] {
            l = (l << 8) | (b as usize);
        }
        (2 + nbytes, l)
    };
    let end = hdr_len
        .checked_add(len)
        .filter(|&e| e <= input.len())
        .ok_or_else(|| "ASN.1 DER element length exceeds buffer".to_string())?;
    Ok((tag, &input[..end], &input[hdr_len..end], &input[end..]))
}

fn ensure_secure_boot_db_keys() -> Result<(PathBuf, PathBuf, PathBuf, Vec<u8>)> {
    let sb_dir = root().join(".uws-sb");
    let key_pem = cfg_var("UWS_SB_KEY")
        .map(PathBuf::from)
        .unwrap_or_else(|| sb_dir.join("db.key.pem"));
    let cert_der = cfg_var("UWS_SB_CERT")
        .map(PathBuf::from)
        .unwrap_or_else(|| sb_dir.join("db.crt.der"));
    let exported_db = build_dir().join("uws-secure-boot-db.der");
    ensure_secure_boot_db_keys_at(&sb_dir, &key_pem, &cert_der, &exported_db)
}

fn export_secure_boot_cert_files(
    cert_der: &Path,
    cert_pem: &Path,
    exported_db: &Path,
) -> Result<Vec<u8>> {
    if let Some(parent) = cert_pem.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    let status_pem = Command::new("openssl")
        .args(["x509", "-inform", "DER", "-in"])
        .arg(cert_der)
        .args(["-outform", "PEM", "-out"])
        .arg(cert_pem)
        .stderr(Stdio::null())
        .status()
        .map_err(|e| format!("openssl x509 DER->PEM: {e}"))?;
    if !status_pem.success() {
        return Err("openssl x509 failed converting db.crt.der -> db.crt.pem".into());
    }

    let der_bytes = fs::read(cert_der).map_err(|e| format!("read {}: {e}", cert_der.display()))?;
    if let Some(parent) = exported_db.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    fs::write(exported_db, &der_bytes)
        .map_err(|e| format!("write {}: {e}", exported_db.display()))?;
    Ok(der_bytes)
}

/// Sweep/unlink any orphaned temporary Secure Boot key files (`*.pem` matching
/// `.uws-sb-key-*.pem`) left behind by prior interrupted runs.
fn sweep_orphaned_temp_keys(dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if name_str.starts_with(".uws-sb-key-") && name_str.ends_with(".pem") {
            let _ = fs::remove_file(entry.path());
        }
    }
}

/// Precedence: `UWS_SB_KEY` > `UWS_SB_KEY_SECRET` > local `.uws-sb/db.key.pem`.
fn should_use_key_secret(explicit_key: Option<&str>, key_secret: Option<&str>) -> bool {
    explicit_key.is_none() && key_secret.is_some()
}

fn resolve_secure_boot_signing_inputs() -> Result<(PathBuf, PathBuf, Vec<u8>, Option<TempFileGuard>)>
{
    let sb_dir = root().join(".uws-sb");
    let explicit_key = cfg_var("UWS_SB_KEY");
    let key_secret = cfg_var("UWS_SB_KEY_SECRET");
    if should_use_key_secret(explicit_key.as_deref(), key_secret.as_deref())
        && let Some(secret_id) = key_secret
    {
        let cert_der = cfg_var("UWS_SB_CERT")
            .map(PathBuf::from)
            .unwrap_or_else(|| sb_dir.join("db.crt.der"));
        let cert_pem = build_dir().join("uws-secure-boot-db.pem");
        let exported_db = build_dir().join("uws-secure-boot-db.der");
        return resolve_secure_boot_signing_inputs_from_secret(
            &cert_der,
            &cert_pem,
            &exported_db,
            &secret_id,
            fetch_gcp_secret,
        );
    }
    let (key_pem, _cert_der_path, cert_pem, db_cert_der) = ensure_secure_boot_db_keys()?;
    Ok((key_pem, cert_pem, db_cert_der, None))
}

pub(crate) fn resolve_secure_boot_signing_inputs_from_secret<F>(
    cert_der: &Path,
    cert_pem: &Path,
    exported_db: &Path,
    secret_id: &str,
    fetch: F,
) -> Result<(PathBuf, PathBuf, Vec<u8>, Option<TempFileGuard>)>
where
    F: FnOnce(&str) -> Result<Vec<u8>>,
{
    if cert_der.symlink_metadata().is_err() {
        return Err(format!(
            "UWS_SB_KEY_SECRET `{secret_id}` is set, but Secure Boot public cert {} is missing; set UWS_SB_CERT to your db.crt.der path",
            cert_der.display()
        ));
    }
    let pem_bytes = fetch(secret_id)?;
    if pem_bytes.is_empty() {
        return Err(format!("secret `{secret_id}` is empty"));
    }
    fs::create_dir_all(build_dir())
        .map_err(|e| format!("create {}: {e}", build_dir().display()))?;
    sweep_orphaned_temp_keys(&build_dir());
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let key_tmp = build_dir().join(format!(".uws-sb-key-{}-{nonce}.pem", std::process::id()));
    let mut file = {
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .open(&key_tmp)
        }
        #[cfg(not(unix))]
        {
            fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&key_tmp)
        }
    }
    .map_err(|e| format!("create temp Secure Boot key {}: {e}", key_tmp.display()))?;
    let guard = TempFileGuard(key_tmp.clone());
    {
        use std::io::Write;
        file.write_all(&pem_bytes)
            .map_err(|e| format!("write temp Secure Boot key: {e}"))?;
        file.flush()
            .map_err(|e| format!("flush temp Secure Boot key: {e}"))?;
    }
    drop(file);
    let der_bytes = export_secure_boot_cert_files(cert_der, cert_pem, exported_db)?;
    Ok((key_tmp, cert_pem.to_path_buf(), der_bytes, Some(guard)))
}

fn ensure_secure_boot_db_keys_at(
    sb_dir: &Path,
    key_pem: &Path,
    cert_der: &Path,
    exported_db: &Path,
) -> Result<(PathBuf, PathBuf, PathBuf, Vec<u8>)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        let mut db = fs::DirBuilder::new();
        db.recursive(true).mode(0o700);
        db.create(sb_dir)
            .map_err(|e| format!("create {}: {e}", sb_dir.display()))?;
        fs::set_permissions(sb_dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| format!("chmod 0700 {}: {e}", sb_dir.display()))?;
    }
    #[cfg(not(unix))]
    {
        fs::create_dir_all(sb_dir).map_err(|e| format!("create {}: {e}", sb_dir.display()))?;
    }

    let cert_pem = sb_dir.join("db.crt.pem");
    let key_exists = key_pem.symlink_metadata().is_ok();
    let cert_exists = cert_der.symlink_metadata().is_ok();
    if key_exists != cert_exists {
        return Err(format!(
            "refusing to overwrite partial UEFI Secure Boot keypair: key={} ({}), cert={} ({}); fix UWS_SB_KEY/UWS_SB_CERT or remove the orphaned file explicitly",
            key_pem.display(),
            if key_exists { "exists" } else { "missing" },
            cert_der.display(),
            if cert_exists { "exists" } else { "missing" },
        ));
    }

    if !key_exists && !cert_exists {
        eprintln!(
            "xtask: generating UEFI Secure Boot RSA-2048 db keypair in {}...",
            sb_dir.display()
        );
        // Pre-create `key_pem` atomically with mode 0o600 on Unix so the unencrypted RSA
        // private key is never group/world-readable during `openssl req` generation.
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .open(key_pem)
                .map_err(|e| format!("create 0600 {}: {e}", key_pem.display()))?;
        }
        let status = Command::new("openssl")
            .args([
                "req",
                "-new",
                "-x509",
                "-newkey",
                "rsa:2048",
                "-nodes",
                "-sha256",
                "-days",
                "3650",
                "-subj",
                "/CN=uws UEFI Secure Boot db",
                "-keyout",
            ])
            .arg(key_pem)
            .args(["-outform", "DER", "-out"])
            .arg(cert_der)
            .stderr(Stdio::null())
            .status()
            .map_err(|e| {
                let _ = fs::remove_file(key_pem);
                let _ = fs::remove_file(cert_der);
                format!("openssl req (Secure Boot db keygen): {e}")
            })?;
        if !status.success() {
            let _ = fs::remove_file(key_pem);
            let _ = fs::remove_file(cert_der);
            return Err(format!(
                "openssl req failed generating Secure Boot db: {status}"
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(key_pem, fs::Permissions::from_mode(0o600))
                .map_err(|e| format!("chmod 0600 {}: {e}", key_pem.display()))?;
        }
    }

    let der_bytes = export_secure_boot_cert_files(cert_der, &cert_pem, exported_db)?;
    Ok((
        key_pem.to_path_buf(),
        cert_der.to_path_buf(),
        cert_pem,
        der_bytes,
    ))
}

/// Compute the Microsoft Authenticode / UEFI 2.10 §32.4 SHA-256 PE32+ image hash
/// using our Verus-verified `uws_tls::sha256::Sha256`.
fn compute_pe_authenticode_sha256(pe: &[u8]) -> Result<[u8; 32]> {
    use uws_tls::sha256::Sha256;

    if pe.len() < 0x100 || &pe[0..2] != b"MZ" {
        return Err("Authenticode: invalid MZ header".into());
    }
    let e_lfanew = read_le_u32(pe, 0x3c)? as usize;
    if pe.get(e_lfanew..e_lfanew + 4) != Some(b"PE\0\0") {
        return Err("Authenticode: missing PE\\0\\0 signature".into());
    }
    let coff = e_lfanew + 4;
    let num_sections = read_le_u16(pe, coff + 2)? as usize;
    let opt_hdr_size = read_le_u16(pe, coff + 16)? as usize;
    let opt = coff + 20;
    if read_le_u16(pe, opt)? != 0x020b || opt_hdr_size < 152 {
        return Err("Authenticode: expected PE32+ optional header (>= 152 bytes)".into());
    }
    let size_of_headers = read_le_u32(pe, opt + 60)? as usize;
    let checksum_off = opt + 64;
    let cert_dir_off = opt + 144;
    if size_of_headers > pe.len() || cert_dir_off + 8 > size_of_headers {
        return Err("Authenticode: invalid SizeOfHeaders".into());
    }

    let cert_off = read_le_u32(pe, cert_dir_off)? as usize;
    let cert_size = read_le_u32(pe, cert_dir_off + 4)? as usize;
    let body_end = if cert_size == 0 {
        if cert_off != 0 {
            return Err("Authenticode: non-zero CertTable offset with zero size".into());
        }
        pe.len()
    } else {
        if cert_off < size_of_headers || cert_off + cert_size != pe.len() {
            return Err("Authenticode: Certificate Table must sit at exact end of PE".into());
        }
        cert_off
    };

    let mut h = Sha256::new();
    h.update(&pe[..checksum_off]);
    h.update(&pe[checksum_off + 4..cert_dir_off]);
    h.update(&pe[cert_dir_off + 8..size_of_headers]);

    let mut sum_hashed = size_of_headers;
    let sec_table = opt + opt_hdr_size;
    let mut secs: Vec<(usize, usize)> = Vec::with_capacity(num_sections);
    for i in 0..num_sections {
        let sh = sec_table + i * 40;
        let raw_size = read_le_u32(pe, sh + 16)? as usize;
        let raw_ptr = read_le_u32(pe, sh + 20)? as usize;
        if raw_size > 0 {
            secs.push((raw_ptr, raw_size));
        }
    }
    secs.sort_by_key(|&(ptr, _)| ptr);

    let mut prev_end = size_of_headers;
    for (raw_ptr, raw_size) in secs {
        if raw_ptr < prev_end || raw_ptr + raw_size > body_end {
            return Err("Authenticode: overlapping or out-of-bounds PE section".into());
        }
        h.update(&pe[raw_ptr..raw_ptr + raw_size]);
        sum_hashed += raw_size;
        prev_end = raw_ptr + raw_size;
    }

    if body_end > sum_hashed {
        h.update(&pe[sum_hashed..body_end]);
    }
    Ok(h.finalize())
}

fn compute_pe_checksum(pe: &[u8], checksum_off: usize) -> u32 {
    let mut sum: u64 = 0;
    let mut i = 0usize;
    while i < pe.len() {
        if i == checksum_off {
            i += 4;
            continue;
        }
        let word = if i + 1 < pe.len() {
            u16::from_le_bytes([pe[i], pe[i + 1]]) as u64
        } else {
            pe[i] as u64
        };
        sum += word;
        sum = (sum & 0xffff) + (sum >> 16);
        i += 2;
    }
    sum = (sum & 0xffff) + (sum >> 16);
    sum = (sum & 0xffff) + (sum >> 16);
    (sum as u32) + (pe.len() as u32)
}

type X509SignerParts = (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>);

fn extract_x509_signer_parts(cert_der: &[u8]) -> Result<X509SignerParts> {
    let (tag, _, cert_body, rest) = der_parse_tlv(cert_der)?;
    if tag != 0x30 || !rest.is_empty() {
        return Err("X.509 db cert: outer SEQUENCE invalid".into());
    }
    let (tbs_tag, _, mut tbs, _) = der_parse_tlv(cert_body)?;
    if tbs_tag != 0x30 {
        return Err("X.509 db cert: missing TBSCertificate SEQUENCE".into());
    }
    if tbs.first().copied() == Some(0xa0) {
        let (_, _, _, after_ver) = der_parse_tlv(tbs)?;
        tbs = after_ver;
    }
    let (ser_tag, serial_tlv, _, tbs) = der_parse_tlv(tbs)?;
    if ser_tag != 0x02 {
        return Err("X.509 db cert: missing serialNumber INTEGER".into());
    }
    let (sig_alg_tag, _, _, tbs) = der_parse_tlv(tbs)?;
    if sig_alg_tag != 0x30 {
        return Err("X.509 db cert: missing signature AlgorithmIdentifier".into());
    }
    let (iss_tag, issuer_tlv, _, tbs) = der_parse_tlv(tbs)?;
    if iss_tag != 0x30 {
        return Err("X.509 db cert: missing issuer Name".into());
    }
    let (_, _, _, tbs) = der_parse_tlv(tbs)?; // validity
    let (_, _, _, tbs) = der_parse_tlv(tbs)?; // subject
    let (spki_tag, _, spki_body, _) = der_parse_tlv(tbs)?;
    if spki_tag != 0x30 {
        return Err("X.509 db cert: missing SubjectPublicKeyInfo".into());
    }
    let (alg_tag, _, alg_body, spk_rest) = der_parse_tlv(spki_body)?;
    if alg_tag != 0x30 {
        return Err("X.509 db cert: invalid SPKI algorithm".into());
    }
    let (oid_tag, _, oid_val, _) = der_parse_tlv(alg_body)?;
    if oid_tag != 0x06 || oid_val != OID_RSA_ENCRYPTION {
        return Err("X.509 db cert: SPKI is not rsaEncryption".into());
    }
    let (bs_tag, _, bs_body, _) = der_parse_tlv(spk_rest)?;
    if bs_tag != 0x03 || bs_body.first().copied() != Some(0x00) {
        return Err("X.509 db cert: invalid SPKI BIT STRING".into());
    }
    let (rsa_tag, _, rsa_body, _) = der_parse_tlv(&bs_body[1..])?;
    if rsa_tag != 0x30 {
        return Err("X.509 db cert: invalid RSAPublicKey SEQUENCE".into());
    }
    let (n_tag, _, mut n_bytes, e_rest) = der_parse_tlv(rsa_body)?;
    let (e_tag, _, mut e_bytes, _) = der_parse_tlv(e_rest)?;
    if n_tag != 0x02 || e_tag != 0x02 {
        return Err("X.509 db cert: invalid RSA modulus/exponent INTEGER".into());
    }
    while n_bytes.first() == Some(&0) && n_bytes.len() > 1 {
        n_bytes = &n_bytes[1..];
    }
    while e_bytes.first() == Some(&0) && e_bytes.len() > 1 {
        e_bytes = &e_bytes[1..];
    }
    Ok((
        issuer_tlv.to_vec(),
        serial_tlv.to_vec(),
        n_bytes.to_vec(),
        e_bytes.to_vec(),
    ))
}

/// Pure-Rust big-integer modular exponentiation `base^exp mod modulus` (supports up to 4096-bit RSA).
fn rsa_modexp_be(base_be: &[u8], exp_be: &[u8], mod_be: &[u8]) -> Result<Vec<u8>> {
    const LIMBS: usize = 66; // 4224 bits (> 4096-bit RSA with headroom for 2x shift/add)
    if mod_be.is_empty() || mod_be.len() > 512 || base_be.len() > mod_be.len() {
        return Err("RSA key/signature size out of supported range (<= 4096 bits)".into());
    }

    let from_be = |bytes: &[u8]| -> [u64; LIMBS] {
        let mut out = [0u64; LIMBS];
        for (i, &b) in bytes.iter().rev().enumerate() {
            out[i / 8] |= (b as u64) << ((i % 8) * 8);
        }
        out
    };
    let ge = |a: &[u64; LIMBS], b: &[u64; LIMBS]| -> bool {
        for i in (0..LIMBS).rev() {
            if a[i] != b[i] {
                return a[i] > b[i];
            }
        }
        true
    };
    let sub_assign = |a: &mut [u64; LIMBS], b: &[u64; LIMBS]| {
        let mut borrow = 0u64;
        for i in 0..LIMBS {
            let (d1, b1) = a[i].overflowing_sub(b[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            a[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
    };
    let add_mod = |a: &mut [u64; LIMBS], b: &[u64; LIMBS], m: &[u64; LIMBS]| {
        let mut carry = 0u64;
        for i in 0..LIMBS {
            let (s1, c1) = a[i].overflowing_add(b[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            a[i] = s2;
            carry = (c1 as u64) + (c2 as u64);
        }
        if ge(a, m) {
            sub_assign(a, m);
        }
    };
    let mul_mod = |a: &[u64; LIMBS], b: &[u64; LIMBS], m: &[u64; LIMBS]| -> [u64; LIMBS] {
        let mut acc = [0u64; LIMBS];
        let total_bits = mod_be.len() * 8;
        for bit_idx in (0..total_bits).rev() {
            // acc = (acc << 1) mod m
            let mut carry = 0u64;
            for limb in &mut acc {
                let next_carry = *limb >> 63;
                *limb = (*limb << 1) | carry;
                carry = next_carry;
            }
            if ge(&acc, m) {
                sub_assign(&mut acc, m);
            }
            if ((b[bit_idx / 64] >> (bit_idx % 64)) & 1) != 0 {
                add_mod(&mut acc, a, m);
            }
        }
        acc
    };

    let m = from_be(mod_be);
    let base = from_be(base_be);
    if ge(&base, &m) {
        return Err("RSA signature integer >= modulus".into());
    }
    let mut result = [0u64; LIMBS];
    result[0] = 1;
    for &byte in exp_be {
        for shift in (0..8).rev() {
            result = mul_mod(&result, &result, &m);
            if ((byte >> shift) & 1) != 0 {
                result = mul_mod(&result, &base, &m);
            }
        }
    }

    let k = mod_be.len();
    let mut out = vec![0u8; k];
    for i in 0..k {
        out[k - 1 - i] = ((result[i / 8] >> ((i % 8) * 8)) & 0xff) as u8;
    }
    Ok(out)
}

pub(crate) fn sign_and_verify_pe_authenticode(unsigned_efi: &Path, signed_out: &Path) -> Result {
    let (key_pem, cert_pem, db_cert_der, _key_guard) = resolve_secure_boot_signing_inputs()?;
    let (issuer_tlv, serial_tlv, _, _) = extract_x509_signer_parts(&db_cert_der)?;

    let mut pe =
        fs::read(unsigned_efi).map_err(|e| format!("read {}: {e}", unsigned_efi.display()))?;
    let e_lfanew = read_le_u32(&pe, 0x3c)? as usize;
    let opt = e_lfanew + 24;
    let checksum_off = opt + 64;
    let cert_dir_off = opt + 144;

    // Strip any prior Certificate Table and pad unsigned PE to 8-byte alignment.
    let old_cert_off = read_le_u32(&pe, cert_dir_off)? as usize;
    let old_cert_size = read_le_u32(&pe, cert_dir_off + 4)? as usize;
    if old_cert_size > 0 && old_cert_off + old_cert_size == pe.len() {
        pe.truncate(old_cert_off);
    }
    pe[cert_dir_off..cert_dir_off + 8].fill(0);
    while pe.len() % 8 != 0 {
        pe.push(0);
    }

    let pe_hash = compute_pe_authenticode_sha256(&pe)?;

    // Build `SpcIndirectDataContent` body (`data || messageDigest`) and full SEQUENCE.
    let spc_pe_image_data = der_tlv(0x30, &[0x03, 0x01, 0x00, 0xa0, 0x02, 0xa2, 0x00]);
    let mut spc_attr_body = der_tlv(0x06, OID_SPC_PE_IMAGE_DATA);
    spc_attr_body.extend_from_slice(&spc_pe_image_data);
    let spc_data = der_tlv(0x30, &spc_attr_body);

    let mut sha256_alg_body = der_tlv(0x06, OID_SHA256);
    sha256_alg_body.extend_from_slice(&[0x05, 0x00]);
    let sha256_alg = der_tlv(0x30, &sha256_alg_body);

    let mut digest_info_body = sha256_alg.clone();
    digest_info_body.extend_from_slice(&der_tlv(0x04, &pe_hash));
    let digest_info = der_tlv(0x30, &digest_info_body);

    let mut spc_seq_body = spc_data;
    spc_seq_body.extend_from_slice(&digest_info);
    let spc_full = der_tlv(0x30, &spc_seq_body);

    // Authenticode PKCS#7 `messageDigest` hashes `spc_seq_body` (contents of SpcIndirectDataContent SEQUENCE).
    let spc_digest = uws_tls::sha256::sha256(&spc_seq_body);

    let mut attr_ct_body = der_tlv(0x06, OID_PKCS9_CONTENT_TYPE);
    attr_ct_body.extend_from_slice(&der_tlv(0x31, &der_tlv(0x06, OID_SPC_INDIRECT_DATA)));
    let attr_ct = der_tlv(0x30, &attr_ct_body);

    let mut attr_md_body = der_tlv(0x06, OID_PKCS9_MESSAGE_DIGEST);
    attr_md_body.extend_from_slice(&der_tlv(0x31, &der_tlv(0x04, &spc_digest)));
    let attr_md = der_tlv(0x30, &attr_md_body);

    let mut attrs = [attr_ct, attr_md];
    attrs.sort();
    let mut attrs_body = Vec::new();
    for a in &attrs {
        attrs_body.extend_from_slice(a);
    }
    let attrs_for_sig = der_tlv(0x31, &attrs_body);
    let attrs_wire = der_tlv(0xa0, &attrs_body);

    // Sign `attrs_for_sig` using RSA-2048 SHA-256 PKCS#1 v1.5.
    let attrs_tmp = build_dir().join("uws-sb-attrs.der");
    fs::write(&attrs_tmp, &attrs_for_sig).map_err(|e| e.to_string())?;
    let sig_out = Command::new("openssl")
        .args(["dgst", "-sha256", "-sign"])
        .arg(&key_pem)
        .arg(&attrs_tmp)
        .output()
        .map_err(|e| format!("openssl dgst -sign: {e}"))?;
    let _ = fs::remove_file(&attrs_tmp);
    if !sig_out.status.success() {
        return Err(format!("openssl dgst -sign failed: {}", sig_out.status));
    }
    let rsa_sig = sig_out.stdout;

    let mut issuer_and_serial_body = issuer_tlv;
    issuer_and_serial_body.extend_from_slice(&serial_tlv);
    let issuer_and_serial = der_tlv(0x30, &issuer_and_serial_body);

    let mut rsa_alg_body = der_tlv(0x06, OID_RSA_ENCRYPTION);
    rsa_alg_body.extend_from_slice(&[0x05, 0x00]);
    let rsa_alg = der_tlv(0x30, &rsa_alg_body);

    let mut signer_info_body = vec![0x02, 0x01, 0x01]; // version = 1
    signer_info_body.extend_from_slice(&issuer_and_serial);
    signer_info_body.extend_from_slice(&sha256_alg);
    signer_info_body.extend_from_slice(&attrs_wire);
    signer_info_body.extend_from_slice(&rsa_alg);
    signer_info_body.extend_from_slice(&der_tlv(0x04, &rsa_sig));
    let signer_info = der_tlv(0x30, &signer_info_body);

    let mut encap_body = der_tlv(0x06, OID_SPC_INDIRECT_DATA);
    encap_body.extend_from_slice(&der_tlv(0xa0, &spc_full));
    let encap_content_info = der_tlv(0x30, &encap_body);

    let mut signed_data_body = vec![0x02, 0x01, 0x01]; // version = 1
    signed_data_body.extend_from_slice(&der_tlv(0x31, &sha256_alg));
    signed_data_body.extend_from_slice(&encap_content_info);
    signed_data_body.extend_from_slice(&der_tlv(0xa0, &db_cert_der));
    signed_data_body.extend_from_slice(&der_tlv(0x31, &signer_info));
    let signed_data = der_tlv(0x30, &signed_data_body);

    let mut content_info_body = der_tlv(0x06, OID_PKCS7_SIGNED_DATA);
    content_info_body.extend_from_slice(&der_tlv(0xa0, &signed_data));
    let pkcs7_der = der_tlv(0x30, &content_info_body);

    let win_cert_len = (8 + pkcs7_der.len()).next_multiple_of(8);
    let cert_off = pe.len();
    let mut win_cert = Vec::with_capacity(win_cert_len);
    win_cert.extend_from_slice(&(win_cert_len as u32).to_le_bytes());
    win_cert.extend_from_slice(&0x0200u16.to_le_bytes()); // WIN_CERT_REVISION_2_0
    win_cert.extend_from_slice(&0x0002u16.to_le_bytes()); // WIN_CERT_TYPE_PKCS_SIGNED_DATA
    win_cert.extend_from_slice(&pkcs7_der);
    win_cert.resize(win_cert_len, 0);

    pe[cert_dir_off..cert_dir_off + 4].copy_from_slice(&(cert_off as u32).to_le_bytes());
    pe[cert_dir_off + 4..cert_dir_off + 8].copy_from_slice(&(win_cert_len as u32).to_le_bytes());
    pe.extend_from_slice(&win_cert);

    let csum = compute_pe_checksum(&pe, checksum_off);
    pe[checksum_off..checksum_off + 4].copy_from_slice(&csum.to_le_bytes());

    // Strict build-time verification (pure-Rust Authenticode + RSA-2048 + OpenSSL PKCS7_verify).
    verify_pe_authenticode(&pe, &db_cert_der, &cert_pem)?;

    fs::write(signed_out, &pe).map_err(|e| format!("write {}: {e}", signed_out.display()))?;
    Ok(())
}

fn verify_pe_authenticode(pe: &[u8], expected_db_cert_der: &[u8], cert_pem: &Path) -> Result {
    let e_lfanew = read_le_u32(pe, 0x3c)? as usize;
    let opt = e_lfanew + 24;
    let checksum_off = opt + 64;
    let cert_dir_off = opt + 144;

    let expected_csum = compute_pe_checksum(pe, checksum_off);
    let actual_csum = read_le_u32(pe, checksum_off)?;
    if actual_csum != expected_csum {
        return Err(format!(
            "Authenticode verify: PE CheckSum mismatch ({actual_csum:#x} != {expected_csum:#x})"
        ));
    }

    let cert_off = read_le_u32(pe, cert_dir_off)? as usize;
    let cert_size = read_le_u32(pe, cert_dir_off + 4)? as usize;
    if !cert_off.is_multiple_of(8)
        || cert_size < 16
        || !cert_size.is_multiple_of(8)
        || cert_off + cert_size != pe.len()
    {
        return Err("Authenticode verify: invalid DataDirectory[4] bounds/alignment".into());
    }

    let win_cert = &pe[cert_off..cert_off + cert_size];
    let dw_len = read_le_u32(win_cert, 0)? as usize;
    let w_rev = read_le_u16(win_cert, 4)?;
    let w_type = read_le_u16(win_cert, 6)?;
    if dw_len != cert_size || w_rev != 0x0200 || w_type != 0x0002 {
        return Err("Authenticode verify: invalid WIN_CERTIFICATE header".into());
    }

    let expected_pe_hash = compute_pe_authenticode_sha256(pe)?;

    // Parse PKCS#7 ContentInfo (allowing 0..7 trailing 8-byte alignment zero bytes).
    let (ci_tag, pkcs7_exact, ci_body, pad) = der_parse_tlv(&win_cert[8..])?;
    if ci_tag != 0x30 || pad.len() >= 8 || pad.iter().any(|&b| b != 0) {
        return Err("Authenticode verify: malformed outer PKCS#7 ContentInfo".into());
    }
    let (oid_tag, _, oid_val, ci_rest) = der_parse_tlv(ci_body)?;
    if oid_tag != 0x06 || oid_val != OID_PKCS7_SIGNED_DATA {
        return Err("Authenticode verify: ContentInfo OID is not signedData".into());
    }
    let (exp0_tag, _, exp0_body, _) = der_parse_tlv(ci_rest)?;
    if exp0_tag != 0xa0 {
        return Err("Authenticode verify: missing [0] EXPLICIT SignedData".into());
    }
    let (sd_tag, _, sd_body, _) = der_parse_tlv(exp0_body)?;
    if sd_tag != 0x30 {
        return Err("Authenticode verify: invalid SignedData SEQUENCE".into());
    }

    let (_, _, _, sd_rest) = der_parse_tlv(sd_body)?; // version
    let (_, _, _, sd_rest) = der_parse_tlv(sd_rest)?; // digestAlgorithms
    let (enc_tag, _, enc_body, sd_rest) = der_parse_tlv(sd_rest)?; // contentInfo
    if enc_tag != 0x30 {
        return Err("Authenticode verify: invalid encapContentInfo".into());
    }
    let (eoid_tag, _, eoid_val, enc_rest) = der_parse_tlv(enc_body)?;
    if eoid_tag != 0x06 || eoid_val != OID_SPC_INDIRECT_DATA {
        return Err("Authenticode verify: encapContentInfo is not SpcIndirectDataContent".into());
    }
    let (ec0_tag, _, ec0_body, _) = der_parse_tlv(enc_rest)?;
    if ec0_tag != 0xa0 {
        return Err("Authenticode verify: missing SpcIndirectDataContent [0]".into());
    }
    let (spc_tag, _, spc_seq_body, _) = der_parse_tlv(ec0_body)?;
    if spc_tag != 0x30 || spc_seq_body.len() < 34 {
        return Err("Authenticode verify: invalid SpcIndirectDataContent SEQUENCE".into());
    }
    let tail = &spc_seq_body[spc_seq_body.len() - 34..];
    if tail[0] != 0x04 || tail[1] != 0x20 || tail[2..] != expected_pe_hash {
        return Err(
            "Authenticode verify: PE SHA-256 digest mismatch in SpcIndirectDataContent".into(),
        );
    }

    let (certs_tag, _, certs_body, sd_rest) = der_parse_tlv(sd_rest)?;
    if certs_tag != 0xa0 || certs_body != expected_db_cert_der {
        return Err(
            "Authenticode verify: embedded X.509 certificate does not match db.crt.der".into(),
        );
    }

    let (sis_tag, _, sis_body, _) = der_parse_tlv(sd_rest)?;
    if sis_tag != 0x31 {
        return Err("Authenticode verify: missing signerInfos SET".into());
    }
    let (si_tag, _, si_body, _) = der_parse_tlv(sis_body)?;
    if si_tag != 0x30 {
        return Err("Authenticode verify: invalid SignerInfo SEQUENCE".into());
    }
    let (_, _, _, si_rest) = der_parse_tlv(si_body)?; // version
    let (_, _, _, si_rest) = der_parse_tlv(si_rest)?; // issuerAndSerialNumber
    let (_, _, _, si_rest) = der_parse_tlv(si_rest)?; // digestAlgorithm
    let (aa_tag, _, attrs_body, si_rest) = der_parse_tlv(si_rest)?;
    if aa_tag != 0xa0 {
        return Err("Authenticode verify: missing authenticatedAttributes [0]".into());
    }
    let (_, _, _, si_rest) = der_parse_tlv(si_rest)?; // digestEncryptionAlgorithm
    let (sig_tag, _, rsa_sig, _) = der_parse_tlv(si_rest)?;
    if sig_tag != 0x04 {
        return Err("Authenticode verify: missing encryptedDigest OCTET STRING".into());
    }

    // Verify `messageDigest` attribute == SHA-256(spc_seq_body).
    let expected_spc_digest = uws_tls::sha256::sha256(spc_seq_body);
    let mut rem_attrs = attrs_body;
    let mut found_md = false;
    while !rem_attrs.is_empty() {
        let (atag, _, abody, next) = der_parse_tlv(rem_attrs)?;
        rem_attrs = next;
        if atag != 0x30 {
            return Err("Authenticode verify: non-SEQUENCE attribute".into());
        }
        let (ot, _, oval, aval_set) = der_parse_tlv(abody)?;
        if ot == 0x06 && oval == OID_PKCS9_MESSAGE_DIGEST {
            let (st, _, sbody, _) = der_parse_tlv(aval_set)?;
            let (vt, _, vbody, _) = der_parse_tlv(sbody)?;
            if st != 0x31 || vt != 0x04 || vbody != expected_spc_digest {
                return Err("Authenticode verify: PKCS#9 messageDigest mismatch".into());
            }
            found_md = true;
        }
    }
    if !found_md {
        return Err("Authenticode verify: missing PKCS#9 messageDigest attribute".into());
    }

    // Pure-Rust RSA PKCS#1 v1.5 signature verification against `db.crt.der` SPKI.
    let (_, _, modulus_be, exponent_be) = extract_x509_signer_parts(expected_db_cert_der)?;
    let em = rsa_modexp_be(rsa_sig, &exponent_be, &modulus_be)?;
    let k = modulus_be.len();
    if k < 256 {
        return Err("Authenticode verify: RSA modulus < 2048 bits".into());
    }
    let attrs_hash = uws_tls::sha256::sha256(&der_tlv(0x31, attrs_body));
    let mut expected_em = vec![0xffu8; k];
    expected_em[0] = 0x00;
    expected_em[1] = 0x01;
    let sep_idx = k - 1 - PKCS1_SHA256_DIGEST_INFO_PREFIX.len() - 32;
    expected_em[sep_idx] = 0x00;
    expected_em[sep_idx + 1..sep_idx + 1 + 19].copy_from_slice(&PKCS1_SHA256_DIGEST_INFO_PREFIX);
    expected_em[k - 32..].copy_from_slice(&attrs_hash);
    if em != expected_em {
        return Err("Authenticode verify: RSA PKCS#1 v1.5 signature check FAILED".into());
    }

    // Cross-verify full PKCS#7 DER parsing (`openssl pkcs7 -inform DER -noout -print_certs`)
    // AND OpenSSL's `PKCS7_verify` via detached `SpcIndirectDataContent` (matching EDK2's
    // `AuthenticodeVerify` in `CryptAuthenticode.c`, which detaches `contents->d.other` and
    // passes `spc_seq_body` as `InData` to `PKCS7_verify`).
    let p7_full_tmp = build_dir().join("uws-sb-full.p7b");
    fs::write(&p7_full_tmp, pkcs7_exact).map_err(|e| e.to_string())?;
    let ossl_parse = Command::new("openssl")
        .args(["pkcs7", "-inform", "DER", "-noout", "-print_certs", "-in"])
        .arg(&p7_full_tmp)
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("openssl pkcs7: {e}"))?;
    let _ = fs::remove_file(&p7_full_tmp);
    if !ossl_parse.status.success() {
        return Err(format!(
            "Authenticode verify: OpenSSL d2i_PKCS7 rejected SignedData: {}",
            String::from_utf8_lossy(&ossl_parse.stderr).trim()
        ));
    }

    let mut detached_sd_body = vec![0x02, 0x01, 0x01];
    let (_, _, _, after_ver) = der_parse_tlv(sd_body)?;
    let (_, da_tlv, _, after_da) = der_parse_tlv(after_ver)?;
    let (_, _, _, after_enc) = der_parse_tlv(after_da)?;
    detached_sd_body.extend_from_slice(da_tlv);
    detached_sd_body.extend_from_slice(&der_tlv(0x30, &der_tlv(0x06, OID_SPC_INDIRECT_DATA)));
    detached_sd_body.extend_from_slice(after_enc);
    let mut detached_ci_body = der_tlv(0x06, OID_PKCS7_SIGNED_DATA);
    detached_ci_body.extend_from_slice(&der_tlv(0xa0, &der_tlv(0x30, &detached_sd_body)));
    let detached_p7 = der_tlv(0x30, &detached_ci_body);
    let p7_tmp = build_dir().join("uws-sb-verify.p7b");
    let spc_tmp = build_dir().join("uws-sb-verify.spc");
    fs::write(&p7_tmp, &detached_p7).map_err(|e| e.to_string())?;
    fs::write(&spc_tmp, spc_seq_body).map_err(|e| e.to_string())?;
    let ossl = Command::new("openssl")
        .args([
            "smime", "-verify", "-inform", "DER", "-binary", "-purpose", "any", "-in",
        ])
        .arg(&p7_tmp)
        .arg("-content")
        .arg(&spc_tmp)
        .arg("-CAfile")
        .arg(cert_pem)
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("openssl smime -verify: {e}"))?;
    let _ = fs::remove_file(&p7_tmp);
    let _ = fs::remove_file(&spc_tmp);
    if !ossl.status.success() {
        return Err(format!(
            "Authenticode verify: OpenSSL PKCS7_verify rejected signature: {}",
            String::from_utf8_lossy(&ossl.stderr).trim()
        ));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_pe32_plus() -> Vec<u8> {
        let mut pe = vec![0u8; 1024];
        pe[0..2].copy_from_slice(b"MZ");
        let e_lfanew = 0x80usize;
        pe[0x3c..0x40].copy_from_slice(&(e_lfanew as u32).to_le_bytes());
        pe[e_lfanew..e_lfanew + 4].copy_from_slice(b"PE\0\0");
        let coff = e_lfanew + 4;
        pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes()); // AMD64
        pe[coff + 2..coff + 4].copy_from_slice(&1u16.to_le_bytes()); // 1 section
        pe[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes()); // SizeOfOptionalHeader
        pe[coff + 18..coff + 20].copy_from_slice(&0x0022u16.to_le_bytes());
        let opt = coff + 20;
        pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes()); // PE32+
        pe[opt + 24..opt + 32].copy_from_slice(&0x0001_4000_0000u64.to_le_bytes());
        pe[opt + 32..opt + 36].copy_from_slice(&0x1000u32.to_le_bytes());
        pe[opt + 36..opt + 40].copy_from_slice(&0x200u32.to_le_bytes());
        pe[opt + 56..opt + 60].copy_from_slice(&0x2000u32.to_le_bytes()); // SizeOfImage
        pe[opt + 60..opt + 64].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfHeaders = 512
        pe[opt + 68..opt + 70].copy_from_slice(&10u16.to_le_bytes()); // EFI_APPLICATION
        pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes

        let sh = opt + 240;
        pe[sh..sh + 5].copy_from_slice(b".text");
        pe[sh + 8..sh + 12].copy_from_slice(&0x200u32.to_le_bytes()); // VirtualSize
        pe[sh + 12..sh + 16].copy_from_slice(&0x1000u32.to_le_bytes()); // VirtualAddress
        pe[sh + 16..sh + 20].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfRawData = 512
        pe[sh + 20..sh + 24].copy_from_slice(&0x200u32.to_le_bytes()); // PointerToRawData = 512
        pe[sh + 36..sh + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes());
        pe[0x200..0x204].copy_from_slice(&[0x48, 0x31, 0xc0, 0xc3]); // xor rax, rax; ret
        pe
    }

    #[test]
    fn test_pe_authenticode_sign_and_tamper_rejection() {
        fs::create_dir_all(build_dir()).unwrap();
        let in_pe = build_dir().join("test-unsigned.efi");
        let out_pe = build_dir().join("test-signed.efi");
        fs::write(&in_pe, synthetic_pe32_plus()).unwrap();

        sign_and_verify_pe_authenticode(&in_pe, &out_pe).expect("sign & verify synthetic PE32+");
        let signed = fs::read(&out_pe).unwrap();
        let (_, _, cert_pem, db_der) = ensure_secure_boot_db_keys().unwrap();

        // 1. Valid signed PE32+ passes verification.
        verify_pe_authenticode(&signed, &db_der, &cert_pem).expect("valid signed PE32+");

        // 2. Flipping 1 bit in `.text` (even after fixing PE CheckSum) MUST fail digest check.
        let mut tampered_code = signed.clone();
        tampered_code[0x200] ^= 0x01;
        let csum_off = (read_le_u32(&tampered_code, 0x3c).unwrap() as usize) + 24 + 64;
        let new_csum = compute_pe_checksum(&tampered_code, csum_off);
        tampered_code[csum_off..csum_off + 4].copy_from_slice(&new_csum.to_le_bytes());
        let err_code = verify_pe_authenticode(&tampered_code, &db_der, &cert_pem)
            .expect_err("tampered .text must fail Authenticode verification");
        assert!(err_code.contains("digest mismatch"), "got: {err_code}");

        // 3. Flipping 1 bit in the RSA signature (even after fixing PE CheckSum) MUST fail RSA check.
        let mut tampered_sig = signed.clone();
        let sig_idx = tampered_sig.len() - 16;
        tampered_sig[sig_idx] ^= 0x80;
        let new_csum2 = compute_pe_checksum(&tampered_sig, csum_off);
        tampered_sig[csum_off..csum_off + 4].copy_from_slice(&new_csum2.to_le_bytes());
        let err_sig = verify_pe_authenticode(&tampered_sig, &db_der, &cert_pem)
            .expect_err("tampered RSA signature must fail Authenticode verification");
        assert!(
            err_sig.contains("RSA PKCS#1 v1.5 signature check FAILED"),
            "got: {err_sig}"
        );

        // 4. Unsigned PE32+ MUST be rejected.
        let unsigned = synthetic_pe32_plus();
        assert!(verify_pe_authenticode(&unsigned, &db_der, &cert_pem).is_err());

        let _ = fs::remove_file(&in_pe);
        let _ = fs::remove_file(&out_pe);
    }

    #[test]
    fn test_secure_boot_keys_fail_closed_and_permissions() {
        let base = std::env::temp_dir().join(format!(
            "uws_sb_key_test_{}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = fs::remove_dir_all(&base);
        let sb_dir = base.join(".uws-sb");
        let key_pem = sb_dir.join("db.key.pem");
        let cert_der = sb_dir.join("db.crt.der");
        let exported = base.join("exported.der");

        // 1. Existing key with missing cert -> must fail closed and preserve key untouched.
        fs::create_dir_all(&sb_dir).unwrap();
        fs::write(&key_pem, b"EXISTING-KEY-DO-NOT-CLOBBER").unwrap();
        let err = ensure_secure_boot_db_keys_at(&sb_dir, &key_pem, &cert_der, &exported)
            .expect_err("must refuse to clobber existing key when cert is missing");
        assert!(err.contains("partial UEFI Secure Boot keypair"), "{err}");
        assert_eq!(fs::read(&key_pem).unwrap(), b"EXISTING-KEY-DO-NOT-CLOBBER");
        assert!(!cert_der.exists());

        // 2. Existing cert with missing key -> must fail closed and preserve cert untouched.
        fs::remove_file(&key_pem).unwrap();
        fs::write(&cert_der, b"EXISTING-CERT-DO-NOT-CLOBBER").unwrap();
        let err = ensure_secure_boot_db_keys_at(&sb_dir, &key_pem, &cert_der, &exported)
            .expect_err("must refuse to clobber existing cert when key is missing");
        assert!(err.contains("partial UEFI Secure Boot keypair"), "{err}");
        assert_eq!(
            fs::read(&cert_der).unwrap(),
            b"EXISTING-CERT-DO-NOT-CLOBBER"
        );
        assert!(!key_pem.exists());

        // 3. Neither exists -> generates cleanly with 0o700 dir and 0o600 key on Unix.
        fs::remove_dir_all(&sb_dir).unwrap();
        let (k, c, p, der) = ensure_secure_boot_db_keys_at(&sb_dir, &key_pem, &cert_der, &exported)
            .expect("fresh Secure Boot keygen must succeed");
        assert_eq!(k, key_pem);
        assert_eq!(c, cert_der);
        assert!(p.exists());
        assert!(!der.is_empty());
        assert_eq!(fs::read(&exported).unwrap(), der);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dir_mode = fs::metadata(&sb_dir).unwrap().permissions().mode() & 0o777;
            let key_mode = fs::metadata(&key_pem).unwrap().permissions().mode() & 0o777;
            assert_eq!(dir_mode, 0o700, "sb_dir mode must be 0o700");
            assert_eq!(key_mode, 0o600, "key_pem mode must be 0o600");
        }

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn test_secure_boot_key_precedence_and_orphan_sweep() {
        // Precedence: UWS_SB_KEY > UWS_SB_KEY_SECRET > .uws-sb/db.key.pem
        assert!(should_use_key_secret(None, Some("uws-sb-key")));
        assert!(!should_use_key_secret(
            Some("/explicit/key.pem"),
            Some("uws-sb-key")
        ));
        assert!(!should_use_key_secret(None, None));
        assert!(!should_use_key_secret(Some("/explicit/key.pem"), None));

        // Orphaned temp keys matching `.uws-sb-key-*.pem` are swept while unrelated files remain.
        let base = std::env::temp_dir().join(format!(
            "uws_sb_sweep_test_{}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let orphan1 = base.join(".uws-sb-key-123-456.pem");
        let orphan2 = base.join(".uws-sb-key-999-0.pem");
        let keep = base.join("other.pem");
        fs::write(&orphan1, b"stale1").unwrap();
        fs::write(&orphan2, b"stale2").unwrap();
        fs::write(&keep, b"keep").unwrap();

        sweep_orphaned_temp_keys(&base);
        assert!(!orphan1.exists());
        assert!(!orphan2.exists());
        assert!(keep.exists());

        let _ = fs::remove_dir_all(&base);
    }
}
