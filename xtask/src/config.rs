use std::path::PathBuf;
use std::process::Command;
use std::{env, fs};

use crate::Result;
use crate::util::{build_dir, cargo, root, run};

pub(crate) fn site() -> Result {
    let src = env::var("UWS_SITE")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root().join("examples/lorem"));
    run(cargo()
        .args(["run", "--quiet", "--release", "-p", "uws-site-build", "--"])
        .arg(src)
        .arg(build_dir().join("site")))
}

pub(crate) fn content() -> Result {
    let site_dir = if let Some(external_dir) = cfg_var("UWS_SITE_DIR") {
        let p = PathBuf::from(external_dir);
        if !p.is_dir() {
            return Err(format!("UWS_SITE_DIR `{}` is not a directory", p.display()));
        }
        p
    } else {
        site()?;
        build_dir().join("site")
    };
    run(cargo()
        .args(["run", "--quiet", "--release", "-p", "uws-content-gen", "--"])
        .arg(site_dir)
        .arg(build_dir().join("content.bin")))
}

/// Read a configuration value from process environment or `.uws.env` in workspace root.
pub(crate) fn cfg_var(key: &str) -> Option<String> {
    if let Ok(v) = env::var(key)
        && !v.trim().is_empty()
    {
        return Some(v.trim().to_string());
    }
    let env_path = env::var("UWS_ENV_FILE")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root().join(".uws.env"));
    let contents = fs::read_to_string(env_path).ok()?;
    for line in contents.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if let Some((k, v)) = trimmed.split_once('=')
            && k.trim() == key
        {
            let val = v.trim().trim_matches('"').trim_matches('\'');
            if !val.is_empty() {
                return Some(val.to_string());
            }
        }
    }
    None
}

fn validate_gcp_secret_id(secret_id: &str) -> Result<()> {
    if secret_id.is_empty()
        || secret_id.len() > 255
        || !secret_id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(format!(
            "invalid GCP Secret Manager secret ID `{secret_id}`"
        ));
    }
    Ok(())
}

fn resolve_secrets_project_with(
    secrets_project: Option<String>,
    gcp_project: Option<String>,
) -> Result<String> {
    let project = secrets_project.or(gcp_project).ok_or_else(|| {
        "set UWS_SECRETS_PROJECT (or UWS_GCP_PROJECT) to fetch secrets from GCP Secret Manager"
            .to_string()
    })?;
    if project.is_empty()
        || project.starts_with('-')
        || !project
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b':' || b == b'.')
    {
        return Err(format!("invalid GCP project ID `{project}`"));
    }
    Ok(project)
}

pub(crate) fn fetch_gcp_secret(secret_id: &str) -> Result<Vec<u8>> {
    validate_gcp_secret_id(secret_id)?;
    let project =
        resolve_secrets_project_with(cfg_var("UWS_SECRETS_PROJECT"), cfg_var("UWS_GCP_PROJECT"))?;
    let out = Command::new("gcloud")
        .args([
            "secrets",
            "versions",
            "access",
            "latest",
            "--secret",
            secret_id,
            "--project",
            &project,
        ])
        .output()
        .map_err(|e| format!("run gcloud secrets versions access {secret_id}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "gcloud secrets versions access {secret_id} (project {project}) failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(out.stdout)
}

fn resolve_origin_verify_token_with<F>(
    direct: Option<String>,
    secret_id: Option<String>,
    fetch: F,
) -> Result<Option<String>>
where
    F: FnOnce(&str) -> Result<Vec<u8>>,
{
    if let Some(tok) = direct {
        return Ok(Some(tok));
    }
    let Some(secret_id) = secret_id else {
        return Ok(None);
    };
    let raw = fetch(&secret_id)?;
    let s = std::str::from_utf8(&raw)
        .map_err(|_| format!("secret `{secret_id}` is not valid UTF-8"))?
        .trim()
        .to_string();
    if s.is_empty() {
        return Err(format!("secret `{secret_id}` is empty"));
    }
    Ok(Some(s))
}

pub(crate) fn resolve_origin_verify_token() -> Result<Option<String>> {
    resolve_origin_verify_token_with(
        cfg_var("UWS_ORIGIN_VERIFY_TOKEN"),
        cfg_var("UWS_ORIGIN_VERIFY_TOKEN_SECRET"),
        fetch_gcp_secret,
    )
}

#[derive(Debug)]
pub(crate) struct TempFileGuard(pub(crate) PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

const ACME_PROD_HOST: &str = "acme-v02.api.letsencrypt.org";
pub(crate) const ACME_STAGING_HOST: &str = "acme-staging-v02.api.letsencrypt.org";

/// Enforce an explicit ACME v2 host allowlist (`acme-v02.api.letsencrypt.org` vs
/// `acme-staging-v02.api.letsencrypt.org`) and bidirectional Secret Manager isolation so
/// staging builds never target a production secret and production builds never target a
/// staging secret or untrusted ACME endpoint.
pub(crate) fn validate_acme_secret_safety(
    staging: bool,
    acme_host: Option<&str>,
    tls_secret: Option<&str>,
    prod_secret_cfg: Option<&str>,
) -> Result {
    let host = acme_host
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(if staging {
            ACME_STAGING_HOST
        } else {
            ACME_PROD_HOST
        });
    let secret = tls_secret
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("uws-tls");

    if host != ACME_PROD_HOST && host != ACME_STAGING_HOST {
        return Err(format!(
            "refusing untrusted UWS_ACME_HOST=`{host}` (allowed: `{ACME_PROD_HOST}` or `{ACME_STAGING_HOST}`)"
        ));
    }

    if staging || host == ACME_STAGING_HOST {
        if host != ACME_STAGING_HOST {
            return Err(format!(
                "refusing `--staging` build against production UWS_ACME_HOST=`{host}`"
            ));
        }
        if !secret.to_ascii_lowercase().contains("staging") {
            return Err(format!(
                "refusing to build kernel with staging UWS_ACME_HOST=`{host}` targeting non-staging secret UWS_TLS_SECRET=`{secret}` (set UWS_TLS_SECRET to a name containing `staging`, e.g. `uws-tls-staging`)"
            ));
        }
        if let Some(prod_sec) = prod_secret_cfg.map(str::trim).filter(|s| !s.is_empty())
            && !prod_sec.to_ascii_lowercase().contains("staging")
            && secret == prod_sec
        {
            return Err(format!(
                "refusing staging build targeting production secret `{secret}`"
            ));
        }
    } else if secret.to_ascii_lowercase().contains("staging") {
        return Err(format!(
            "refusing production ACME build (`{host}`) targeting staging secret UWS_TLS_SECRET=`{secret}`"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::authenticode::resolve_secure_boot_signing_inputs_from_secret;

    #[test]
    fn test_staging_acme_host_guard() {
        assert!(validate_acme_secret_safety(false, None, None, None).is_ok());
        assert!(
            validate_acme_secret_safety(
                false,
                Some("acme-v02.api.letsencrypt.org"),
                Some("uws-tls"),
                Some("uws-tls"),
            )
            .is_ok()
        );
        // Reject untrusted / unknown ACME hosts:
        assert!(
            validate_acme_secret_safety(
                false,
                Some("evil-acme.example.com"),
                Some("uws-tls-staging"),
                Some("uws-tls"),
            )
            .is_err()
        );
        // Reject staging ACME host with production secret:
        assert!(
            validate_acme_secret_safety(
                false,
                Some("acme-staging-v02.api.letsencrypt.org"),
                None,
                None,
            )
            .is_err()
        );
        assert!(
            validate_acme_secret_safety(
                true,
                Some("acme-staging-v02.api.letsencrypt.org"),
                Some("uws-tls"),
                Some("uws-tls"),
            )
            .is_err()
        );
        // Reject `--staging` pointing at production ACME host:
        assert!(
            validate_acme_secret_safety(
                true,
                Some("acme-v02.api.letsencrypt.org"),
                Some("uws-tls-staging"),
                Some("uws-tls"),
            )
            .is_err()
        );
        // Reject production ACME host writing to a staging secret:
        assert!(
            validate_acme_secret_safety(
                false,
                Some("acme-v02.api.letsencrypt.org"),
                Some("uws-tls-staging"),
                Some("uws-tls"),
            )
            .is_err()
        );
        // Valid staging configuration:
        assert!(
            validate_acme_secret_safety(
                true,
                Some("acme-staging-v02.api.letsencrypt.org"),
                Some("uws-tls-staging"),
                Some("uws-tls"),
            )
            .is_ok()
        );
    }

    #[test]
    fn test_secret_manager_config_resolution_and_temp_key_cleanup() {
        assert_eq!(
            resolve_secrets_project_with(Some("ops-proj".into()), Some("serve-proj".into()))
                .unwrap(),
            "ops-proj"
        );
        assert_eq!(
            resolve_secrets_project_with(None, Some("serve-proj".into())).unwrap(),
            "serve-proj"
        );
        assert!(resolve_secrets_project_with(None, None).is_err());
        assert!(resolve_secrets_project_with(Some("-bad".into()), None).is_err());
        assert!(validate_gcp_secret_id("uws-origin-verify-token").is_ok());
        assert!(validate_gcp_secret_id("../bad").is_err());
        assert!(validate_gcp_secret_id("").is_err());

        // Direct env value takes precedence without calling Secret Manager.
        assert_eq!(
            resolve_origin_verify_token_with(
                Some("direct".into()),
                Some("uws-origin-verify-token".into()),
                |_| panic!("must not fetch when direct token is set"),
            )
            .unwrap(),
            Some("direct".into())
        );
        assert_eq!(
            resolve_origin_verify_token_with(None, None, |_| {
                panic!("must not fetch when neither var is set")
            })
            .unwrap(),
            None
        );
        assert_eq!(
            resolve_origin_verify_token_with(None, Some("uws-origin-verify-token".into()), |id| {
                assert_eq!(id, "uws-origin-verify-token");
                Ok(b"fetched-token\n".to_vec())
            },)
            .unwrap(),
            Some("fetched-token".into())
        );
        assert!(
            resolve_origin_verify_token_with(None, Some("empty-tok".into()), |_| Ok(
                b" \n".to_vec()
            ))
            .is_err()
        );

        // Missing public cert fails closed without invoking Secret Manager.
        let base = std::env::temp_dir().join(format!(
            "uws_sb_secret_test_{}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let missing_cert = base.join("missing.der");
        let err = resolve_secure_boot_signing_inputs_from_secret(
            &missing_cert,
            &base.join("out.pem"),
            &base.join("out.der"),
            "uws-sb-key",
            |_| panic!("must not fetch key when cert is missing"),
        )
        .unwrap_err();
        assert!(err.contains("missing"), "{err}");

        // TempFileGuard removes temp file on drop.
        let tmp_file = base.join("ephemeral.pem");
        fs::write(&tmp_file, b"temp").unwrap();
        assert!(tmp_file.exists());
        drop(TempFileGuard(tmp_file.clone()));
        assert!(!tmp_file.exists());

        let _ = fs::remove_dir_all(&base);
    }
}
