#!/usr/bin/env python3
"""Render Markdown comparison tables from `uws` vs. `nginx` GCE Spot JSONL results."""
from __future__ import annotations

import json
import sys
from pathlib import Path


def load_jsonl(path: Path) -> dict[tuple[str, str], dict]:
    out: dict[tuple[str, str], dict] = {}
    if not path.exists():
        return out
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        obj = json.loads(line)
        out[(obj["target"], obj["case"])] = obj["result"]
    return out


def fmt_num(row: dict | None, key: str = "rps", digits: int = 1) -> str:
    return f"{row[key]:,.{digits}f}" if row else "—"


def fmt_pct(num: dict | None, den: dict | None, key: str = "rps") -> str:
    if not num or not den or den[key] <= 0:
        return "—"
    return f"{100.0 * (num[key] / den[key]):.1f}%"


def fmt_lat(row: dict | None) -> str:
    return f"{row['p50_ms']:.2f} / {row['p99_ms']:.2f}" if row else "—"


def fmt_err(row: dict | None) -> str:
    return str(row["err"]) if row else "—"


def print_n2_section(
    rows: dict[tuple[str, str], dict],
    cases: list[str],
    title: str,
    metric: str = "rps",
    unit: str = "req/s",
) -> None:
    print(f"\n### {title} ({unit})")
    print(
        "| Case | `uws` (2c SMP) | `uws` (`--pod-vault`) | `nginx` 1w | `nginx` 2w | "
        "PV / SMP | SMP / `nginx` 1w | SMP / `nginx` 2w | `uws` SMP p50/p99 (ms) | `err` (SMP/PV) |"
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    shown = 0
    for c in cases:
        r_smp = rows.get(("uws-n2-s123", c))
        r_pv = rows.get(("uws-n2-pv", c))
        r_g1 = rows.get(("nginx-n2-1w", c))
        r_g2 = rows.get(("nginx-n2-2w", c))
        if not any((r_smp, r_pv, r_g1, r_g2)):
            continue
        shown += 1
        print(
            f"| `{c}` | **{fmt_num(r_smp, metric)}** | {fmt_num(r_pv, metric)} | "
            f"{fmt_num(r_g1, metric)} | {fmt_num(r_g2, metric)} | "
            f"{fmt_pct(r_pv, r_smp, metric)} | {fmt_pct(r_smp, r_g1, metric)} | "
            f"{fmt_pct(r_smp, r_g2, metric)} | {fmt_lat(r_smp)} | "
            f"{fmt_err(r_smp)}/{fmt_err(r_pv)} |"
        )
    if shown == 0:
        print("| _(no matching rows)_ | | | | | | | | | |")


def print_micro_section(rows: dict[tuple[str, str], dict]) -> None:
    cases = [
        "cold_mlkem_c1", "cold_mlkem_c16", "cold_x25519_c16", "resume_mlkem_c16",
        "ka_html_id_chacha_c1", "ka_html_id_chacha_c16", "ka_html_id_chacha_c64", "ka_html_id_chacha_c120",
        "ka_html_gz_chacha_c64", "ka_html_id_aes128_c64",
        "ka_100k_chacha_c64", "ka_770k_chacha_c16", "ka_770k_aes128_c16",
    ]
    print("\n### `e2-micro` (AMD EPYC Rome) — 13-Case Suite")
    print(
        "| Case | `uws` (2c SMP) | `uws` (`--pod-vault`) | `nginx` 1w | `nginx` 2w | "
        "PV / SMP | SMP / `nginx` 1w | `uws` SMP p50/p99 (ms) | `err` (SMP/PV) |"
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for c in cases:
        r_smp = rows.get(("uws-micro-s123", c))
        r_pv = rows.get(("uws-micro-pv", c))
        r_g1 = rows.get(("nginx-micro-1w", c))
        r_g2 = rows.get(("nginx-micro-2w", c))
        if not any((r_smp, r_pv, r_g1, r_g2)):
            continue
        print(
            f"| `{c}` | **{fmt_num(r_smp)}** | {fmt_num(r_pv)} | "
            f"{fmt_num(r_g1)} | {fmt_num(r_g2)} | "
            f"{fmt_pct(r_pv, r_smp)} | {fmt_pct(r_smp, r_g1)} | "
            f"{fmt_lat(r_smp)} | {fmt_err(r_smp)}/{fmt_err(r_pv)} |"
        )


def print_audits(rows: dict[tuple[str, str], dict]) -> None:
    print("\n### TLS 1.3 Session-Ticket Resumption (`reused == ok`) Audit")
    resume_rows = [
        (tgt, case, row)
        for (tgt, case), row in sorted(rows.items())
        if case.startswith("resume_")
    ]
    if not resume_rows:
        print("_(no resume rows recorded)_")
    else:
        print("| Target | Case | `ok` | `reused` | Status |")
        print("|---|---|---:|---:|---|")
        for tgt, case, row in resume_rows:
            ok, reused = row["ok"], row["reused"]
            status = "PASS" if (ok > 0 and reused == ok) else "FAIL"
            print(f"| `{tgt}` | `{case}` | {ok} | {reused} | **{status}** |")

    print("\n### Socket-Error (`err`) Audit")
    print("| Target | Cases | Total `err` | `c=64` `err` | Non-Zero `err` Cases |")
    print("|---|---:|---:|---:|---|")
    for tgt in sorted({t for t, _ in rows}):
        trows = [(c, r) for (t, c), r in rows.items() if t == tgt]
        tot_err = sum(r["err"] for _, r in trows)
        c64_err = sum(r["err"] for c, r in trows if c.endswith("_c64"))
        bad = ", ".join(f"{c}={r['err']}" for c, r in sorted(trows) if r["err"] > 0) or "none"
        print(f"| `{tgt}` | {len(trows)} | {tot_err} | {c64_err} | {bad} |")


def main() -> None:
    if len(sys.argv) < 2:
        print(f"usage: {sys.argv[0]} <bench_results.jsonl> [extra_baseline.jsonl ...]", file=sys.stderr)
        sys.exit(2)

    merged: dict[tuple[str, str], dict] = {}
    loaded_desc: list[str] = []
    for arg in sys.argv[1:]:
        p = Path(arg)
        ds = load_jsonl(p)
        merged.update(ds)
        loaded_desc.append(f"`{p.name}` ({len(ds)} rows)")

    print("# `uws` vs. `nginx` — GCE Spot Benchmark Report")
    print(f"_Loaded: {', '.join(loaded_desc)}_")

    hs_cases = [
        "cold_mlkem_c1", "cold_mlkem_c8", "cold_mlkem_c16", "cold_mlkem_c32",
        "cold_x25519_c1", "cold_x25519_c8", "cold_x25519_c16", "cold_x25519_c32",
        "resume_mlkem_c1", "resume_mlkem_c8", "resume_mlkem_c16", "resume_mlkem_c32",
        "resume_x25519_c1", "resume_x25519_c8", "resume_x25519_c16", "resume_x25519_c32",
    ]
    ka_cases = [
        "ka_html_id_chacha_c1", "ka_html_id_chacha_c16", "ka_html_id_chacha_c64", "ka_html_id_chacha_c120",
        "ka_html_gz_chacha_c1", "ka_html_gz_chacha_c16", "ka_html_gz_chacha_c64", "ka_html_gz_chacha_c120",
        "ka_small_gz_aes128_c1", "ka_small_gz_aes128_c16", "ka_small_gz_aes128_c64",
        "ka_html_id_aes128_c1", "ka_html_id_aes128_c16", "ka_html_id_aes128_c64",
        "ka_html_gz_aes128_c1", "ka_html_gz_aes128_c16", "ka_html_gz_aes128_c64",
    ]
    bulk_cases = [
        "ka_100k_chacha_c1", "ka_100k_chacha_c16", "ka_100k_chacha_c64", "ka_100k_chacha_c120",
        "ka_770k_chacha_c1", "ka_770k_chacha_c16", "ka_770k_chacha_c64", "ka_770k_chacha_c120",
        "ka_100k_aes128_c1", "ka_100k_aes128_c16", "ka_100k_aes128_c64",
        "ka_770k_aes128_c1", "ka_770k_aes128_c16", "ka_770k_aes128_c64",
    ]

    print_n2_section(merged, hs_cases, "`n2-standard-2` — TLS 1.3 Handshakes & Resumption", "rps", "hs/s")
    print_n2_section(merged, ka_cases, "`n2-standard-2` — Warm HTTP/1.1 Keep-Alive", "rps", "req/s")
    print_n2_section(merged, bulk_cases, "`n2-standard-2` — Bulk Encrypted Throughput", "mbps", "MiB/s")
    print_micro_section(merged)
    print_audits(merged)


if __name__ == "__main__":
    main()
