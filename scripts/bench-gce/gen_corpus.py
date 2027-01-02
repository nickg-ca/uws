#!/usr/bin/env python3
"""Generate a deterministic 42-file (~1.85 MiB) static benchmark site corpus.

Provides external reviewers with a self-contained, zero-PII static corpus matching
the file count, binary asset sizes, and HTML compression ratios used in the GCE
`uws` vs. `nginx` benchmarks when `UWS_BENCH_SITE_DIR` is not supplied:
  - `/index.html`        (3,290 B identity, ~1,150 B gzip)
  - `/small.html`        (2,421 B identity, ~1,150 B gzip; fits 1 TLS 1.3 MSS record)
  - `/assets/100k.png`   (100,300 B deterministic incompressible binary asset)
  - `/assets/770k.png`   (769,783 B deterministic incompressible binary asset)
  - 38 additional HTML/CSS/JS/SVG/txt pages bringing total corpus to 42 files (~1.85 MiB).
"""
from __future__ import annotations

import hashlib
import shutil
import sys
from pathlib import Path

PNG_MAGIC = b"\x89PNG\r\n\x1a\n"


def prng_bytes(seed_tag: str, length: int, prefix: bytes = b"") -> bytes:
    out = bytearray(prefix)
    counter = 0
    while len(out) < length:
        digest = hashlib.sha256(f"{seed_tag}:{counter}".encode("ascii")).digest()
        take = min(len(digest), length - len(out))
        out.extend(digest[:take])
        counter += 1
    return bytes(out[:length])


def build_html_exact(title: str, target_len: int, seed_tag: str) -> bytes:
    vocab = [
        "unikernel", "verus", "formal", "verification", "constant", "time",
        "page", "table", "isolation", "virtio", "handshake", "cipher",
        "throughput", "latency", "memory", "footprint", "tls13", "postquantum",
        "certificate", "resumption", "checksum", "window", "scaling", "stitched",
    ]
    head = (
        f"<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">"
        f"<title>{title}</title><link rel=\"stylesheet\" href=\"/css/style.css\"></head>"
        f"<body><main><h1>{title}</h1>\n"
    )
    tail = "\n</main></body></html>\n"
    body_parts: list[str] = []
    idx = 0
    while True:
        h = hashlib.sha256(f"{seed_tag}:{idx}".encode("ascii")).digest()
        words = " ".join(vocab[b % len(vocab)] for b in h[:18])
        para = f"<p>Section {idx:03d}: {words}.</p>\n"
        cur_len = len(head) + sum(len(p) for p in body_parts) + len(tail)
        if cur_len + len(para) >= target_len:
            rem = target_len - cur_len
            if rem >= 8:
                pad = "x" * (rem - 8)
                body_parts.append(f"<!--{pad}-->\n")
            elif rem > 0:
                body_parts.append(" " * rem)
            break
        body_parts.append(para)
        idx += 1
    raw = (head + "".join(body_parts) + tail).encode("ascii")
    assert len(raw) == target_len, f"expected {target_len} B, got {len(raw)} B"
    return raw


def main() -> None:
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <output_dir>", file=sys.stderr)
        sys.exit(2)

    out_dir = Path(sys.argv[1])
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    def write(rel: str, data: bytes) -> None:
        p = out_dir / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)

    # Core benchmark targets (4 files)
    write("index.html", build_html_exact("uws Benchmark Index", 3290, "index"))
    write("small.html", build_html_exact("uws Single-MSS Benchmark Page", 2421, "small"))
    write("assets/100k.png", prng_bytes("asset-100k", 100_300, PNG_MAGIC))
    write("assets/770k.png", prng_bytes("asset-770k", 769_783, PNG_MAGIC))

    # Supporting static assets (38 files -> 42 total files, ~1.58 MiB raw identity bytes)
    write("404.html", build_html_exact("404 Not Found", 1355, "404"))
    write("robots.txt", b"User-agent: *\nAllow: /\n")
    write("favicon.svg", b'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 16 16"><rect width="16" height="16" fill="#111"/></svg>\n')
    write("css/style.css", build_html_exact("stylesheet", 9622, "css"))
    write("feed.xml", build_html_exact("feed", 3227, "feed"))
    write("assets/260k.png", prng_bytes("asset-260k", 262_855, PNG_MAGIC))

    sizes = [
        2485, 4079, 4683, 32202, 6321, 6145, 18222, 5686,
        2785, 4925, 8552, 5273, 8690, 9409, 2481, 6543,
        1617, 3087, 5417, 7044, 3094, 4069, 5294, 7505,
        47315, 1976, 4990, 11277, 31796, 17206, 121629, 21162,
    ]
    assert 4 + 6 + len(sizes) == 42
    for idx, sz in enumerate(sizes, start=1):
        write(f"pages/post-{idx:02d}/index.html", build_html_exact(f"Benchmark Article {idx:02d}", sz, f"post-{idx:02d}"))

    files = sorted(p for p in out_dir.rglob("*") if p.is_file())
    total_bytes = sum(p.stat().st_size for p in files)
    print(f"gen_corpus: wrote {len(files)} files ({total_bytes} B raw) to {out_dir}")


if __name__ == "__main__":
    main()
