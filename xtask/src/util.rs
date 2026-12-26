use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::Result;

pub(crate) fn alloc_boxed_net_state() -> Box<uws_net::NetState> {
    let layout = std::alloc::Layout::new::<uws_net::NetState>();
    // SAFETY: `layout` has non-zero size (`size_of::<NetState>() > 0`), and every field of
    // `NetState::zeroed()` is valid for the all-zero bit pattern (immediately followed by
    // `reset_in_place`). Heap allocation avoids placing a 5+ MiB rvalue on the host stack.
    let ptr = unsafe { std::alloc::alloc_zeroed(layout) as *mut uws_net::NetState };
    if ptr.is_null() {
        std::alloc::handle_alloc_error(layout);
    }
    unsafe { Box::from_raw(ptr) }
}

pub(crate) fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

pub(crate) fn build_dir() -> PathBuf {
    root().join("build")
}

pub(crate) fn target_dir() -> PathBuf {
    match env::var_os("CARGO_TARGET_DIR") {
        Some(dir) if !dir.is_empty() => {
            let p = PathBuf::from(dir);
            if p.is_absolute() { p } else { root().join(p) }
        }
        _ => root().join("target"),
    }
}

fn is_sensitive_env_key(key: &str) -> bool {
    let upper = key.to_ascii_uppercase();
    if upper == "UWS_TLS_SECRET" || upper == "UWS_TLS_SECRET_NAME" {
        return false;
    }
    upper.contains("TOKEN")
        || upper.contains("KEY")
        || upper.contains("SECRET")
        || upper.contains("PASS")
        || upper.contains("CRED")
        || upper.contains("AUTH")
}

pub(crate) fn format_command_redacted(cmd: &Command) -> String {
    let mut out = String::new();
    for (k, v_opt) in cmd.get_envs() {
        let k_str = k.to_string_lossy();
        match v_opt {
            Some(_) if is_sensitive_env_key(&k_str) => {
                out.push_str(&format!("{k_str}=\"<REDACTED>\" "));
            }
            Some(v) => {
                out.push_str(&format!("{k_str}={v:?} "));
            }
            None => {}
        }
    }
    out.push_str(&format!("{:?}", cmd.get_program()));
    for arg in cmd.get_args() {
        out.push(' ');
        out.push_str(&format!("{arg:?}"));
    }
    out
}

pub(crate) fn run(cmd: &mut Command) -> Result {
    let desc = format_command_redacted(cmd);
    eprintln!("xtask: $ {desc}");
    let status = cmd.status().map_err(|e| format!("spawn {desc}: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{desc} failed: {status}"))
    }
}

pub(crate) fn git_revision() -> String {
    if let Ok(out) = Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(root())
        .output()
        && out.status.success()
    {
        let sha = String::from_utf8_lossy(&out.stdout).trim().to_string();
        if !sha.is_empty() && sha.bytes().all(|b| b.is_ascii_hexdigit()) {
            let dirty = Command::new("git")
                .args(["status", "--porcelain", "--untracked-files=no"])
                .current_dir(root())
                .output()
                .map(|st| st.status.success() && !st.stdout.trim_ascii().is_empty())
                .unwrap_or(false);
            let mut rev = if dirty { format!("{sha}-dirty") } else { sha };
            rev.truncate(64);
            return rev;
        }
    }
    "unknown".to_string()
}

pub(crate) fn cargo() -> Command {
    let mut c = Command::new(env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    c.current_dir(root());
    c
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_command_redaction() {
        let mut cmd = Command::new("cargo");
        cmd.arg("rustc")
            .env("UWS_DOMAIN", "example.com")
            .env("UWS_TLS_SECRET", "uws-tls")
            .env(
                "UWS_ORIGIN_VERIFY_TOKEN",
                "super_secret_origin_token_0123456789abcdef0123456789abcdef012345",
            )
            .env("UWS_STATE_PASSPHRASE", "top_secret_state_passphrase")
            .env("GOOGLE_OAUTH_ACCESS_TOKEN", "ya29.secret_oauth_token");
        let formatted = format_command_redacted(&cmd);
        assert!(formatted.contains("UWS_DOMAIN=\"example.com\""));
        assert!(formatted.contains("UWS_TLS_SECRET=\"uws-tls\""));
        assert!(formatted.contains("UWS_ORIGIN_VERIFY_TOKEN=\"<REDACTED>\""));
        assert!(formatted.contains("UWS_STATE_PASSPHRASE=\"<REDACTED>\""));
        assert!(formatted.contains("GOOGLE_OAUTH_ACCESS_TOKEN=\"<REDACTED>\""));
        assert!(!formatted.contains("super_secret_origin_token"));
        assert!(!formatted.contains("top_secret_state_passphrase"));
        assert!(!formatted.contains("ya29.secret_oauth_token"));
    }
}
