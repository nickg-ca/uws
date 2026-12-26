//! Turns a directory of static files into a uws content table.
//!
//! For every file it pre-computes everything the kernel would otherwise do
//! per request: the content type, a strong ETag, cache policy, and gzip +
//! brotli variants (kept only when they are meaningfully smaller). The kernel
//! then serves responses as `status line + stored headers + Content-Length`.
//!
//! Usage: `uws-content-gen <site dir> <output file>`

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use sha2::{Digest, Sha256};
use uws_content_format::{Content, EncodeEntry, encode};

/// Keep a compressed variant only if it is at most this fraction of the original.
const MAX_COMPRESSED_RATIO: f64 = 0.9;

struct File {
    path: String,
    headers: String,
    identity: Vec<u8>,
    gzip: Option<Vec<u8>>,
    br: Option<Vec<u8>>,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: {} <site dir> <output file>", args[0]);
        process::exit(2);
    }
    if let Err(e) = run(Path::new(&args[1]), Path::new(&args[2])) {
        eprintln!("content-gen: {e}");
        process::exit(1);
    }
}

fn run(root: &Path, out: &Path) -> Result<(), String> {
    let mut files = Vec::new();
    for p in walk(root)? {
        let rel = p.strip_prefix(root).unwrap();
        let url = format!(
            "/{}",
            rel.components()
                .map(|c| c.as_os_str().to_string_lossy())
                .collect::<Vec<_>>()
                .join("/")
        );
        let identity = fs::read(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
        files.push(build_file(url, identity));
    }

    let entries: Vec<EncodeEntry<'_>> = files
        .iter()
        .map(|f| EncodeEntry {
            path: f.path.as_bytes(),
            headers: f.headers.as_bytes(),
            identity: &f.identity,
            gzip: f.gzip.as_deref(),
            br: f.br.as_deref(),
        })
        .collect();
    let blob = encode(&entries).map_err(|e| format!("encode: {e:?}"))?;

    // Belt and braces: re-check with the verified parser before writing.
    let content =
        Content::parse(&blob).ok_or("encoder produced a blob the verified parser rejects")?;
    if content.len() != files.len() {
        return Err("entry count mismatch".into());
    }

    if let Some(dir) = out.parent() {
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    }
    fs::write(out, &blob).map_err(|e| format!("write {}: {e}", out.display()))?;

    let (id, gz, br): (usize, usize, usize) = files.iter().fold((0, 0, 0), |(a, b, c), f| {
        (
            a + f.identity.len(),
            b + f.gzip.as_ref().map_or(0, Vec::len),
            c + f.br.as_ref().map_or(0, Vec::len),
        )
    });
    eprintln!(
        "content-gen: {} files ({id} B identity, {gz} B gzip, {br} B br) -> {} ({} B)",
        files.len(),
        out.display(),
        blob.len()
    );
    Ok(())
}

fn build_file(path: String, identity: Vec<u8>) -> File {
    let (content_type, compressible) = content_type(&path, &identity);
    let digest = Sha256::digest(&identity);
    let mut etag = String::with_capacity(32);
    for b in &digest[..16] {
        let _ = write!(etag, "{b:02x}");
    }

    let (gzip, br) = if compressible {
        (
            shrink(&identity, gzip(&identity)),
            shrink(&identity, brotli(&identity)),
        )
    } else {
        (None, None)
    };

    let cache = if content_type.starts_with("text/html") || path.ends_with(".xml") {
        "public, max-age=300"
    } else {
        "public, max-age=86400"
    };
    let etag_prefix = if gzip.is_some() || br.is_some() {
        "W/"
    } else {
        ""
    };
    let mut headers = format!(
        "Content-Type: {content_type}\r\nETag: {etag_prefix}\"{etag}\"\r\nCache-Control: {cache}\r\nX-Content-Type-Options: nosniff\r\n"
    );
    if gzip.is_some() || br.is_some() {
        headers.push_str("Vary: Accept-Encoding\r\n");
    }
    File {
        path,
        headers,
        identity,
        gzip,
        br,
    }
}

fn content_type(path: &str, identity: &[u8]) -> (&'static str, bool) {
    let ext = path.rsplit_once('.').map_or("", |(_, e)| e);
    match ext {
        "html" | "htm" => ("text/html; charset=utf-8", true),
        "css" => ("text/css; charset=utf-8", true),
        "js" | "mjs" => ("text/javascript; charset=utf-8", true),
        "json" => ("application/json", true),
        "xml" => ("application/xml; charset=utf-8", true),
        "txt" | "md" => ("text/plain; charset=utf-8", true),
        "svg" => ("image/svg+xml", true),
        "wasm" => ("application/wasm", true),
        "png" => ("image/png", false),
        "jpg" | "jpeg" => ("image/jpeg", false),
        "gif" => ("image/gif", false),
        "webp" => ("image/webp", false),
        "avif" => ("image/avif", false),
        "ico" => ("image/x-icon", false),
        "woff2" => ("font/woff2", false),
        "pdf" => ("application/pdf", false),
        _ if !identity.is_empty() && std::str::from_utf8(identity).is_ok() => {
            ("text/plain; charset=utf-8", true)
        }
        _ => ("application/octet-stream", false),
    }
}

fn shrink(identity: &[u8], compressed: Vec<u8>) -> Option<Vec<u8>> {
    let small_enough = (compressed.len() as f64) <= identity.len() as f64 * MAX_COMPRESSED_RATIO;
    (small_enough && !compressed.is_empty()).then_some(compressed)
}

fn gzip(data: &[u8]) -> Vec<u8> {
    let mut enc = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::best());
    enc.write_all(data).unwrap();
    enc.finish().unwrap()
}

fn brotli(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let params = brotli::enc::BrotliEncoderParams {
        quality: 11,
        lgwin: 22,
        ..Default::default()
    };
    brotli::BrotliCompress(&mut &data[..], &mut out, &params).unwrap();
    out
}

fn walk(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).map_err(|e| format!("read_dir {}: {e}", d.display()))? {
            let p = e.map_err(|e| e.to_string())?.path();
            let name = p.file_name().unwrap().to_string_lossy();
            if name.starts_with('.') {
                continue;
            }
            if p.is_dir() {
                stack.push(p);
            } else {
                out.push(p);
            }
        }
    }
    out.sort();
    Ok(out)
}
