#!/usr/bin/env bash
# Benchmark TLS 1.3 full ECDHE+ECDSA handshakes and HTTP/1.1 keep-alive requests
# against the standard release image (`build/disk.raw` via `cargo xtask image --release`),
# or against an already-booted endpoint via `--url https://HOST:PORT`.
#
# Run on real x86_64 hardware (Linux KVM or bare-metal) for realistic latency numbers.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

BENCH_PORT="${BENCH_PORT:-18443}"
BENCH_HANDSHAKES="${BENCH_HANDSHAKES:-100}"
BENCH_KEEPALIVE="${BENCH_KEEPALIVE:-500}"
BENCH_WARMUP="${BENCH_WARMUP:-10}"
BENCH_PATH="${BENCH_PATH:-/}"
ORIGIN_VERIFY_TOKEN="${ORIGIN_VERIFY_TOKEN:-}"

usage() {
  cat <<'EOF'
Usage:
  ./scripts/bench-https.sh
  ./scripts/bench-https.sh --url https://HOST:PORT

Environment overrides:
  BENCH_PORT=18443         Local hostfwd port in QEMU mode
  BENCH_HANDSHAKES=100     Timed full TLS 1.3 handshake + GET iterations
  BENCH_KEEPALIVE=500      Timed keep-alive GET iterations on 1 TLS 1.3 session
  BENCH_WARMUP=10          Warmup iterations excluded from timing
  BENCH_PATH=/             HTTPS request path
  ORIGIN_VERIFY_TOKEN=...  Optional 64-char X-Origin-Verify header value
  UWS_OVMF=...             Override OVMF firmware code image path
EOF
}

URL_MODE=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --url)
      [[ $# -ge 2 ]] || { echo "error: --url requires an argument" >&2; exit 2; }
      URL_MODE="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "error: unexpected argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

find_python3() {
  local cand
  for cand in "${BENCH_PYTHON:-}" /usr/local/bin/python3 /opt/homebrew/bin/python3 "$(command -v python3 2>/dev/null || true)" /usr/bin/python3; do
    [[ -n "$cand" && -x "$cand" ]] || continue
    if "$cand" -c 'import ssl; assert hasattr(ssl, "TLSVersion") and hasattr(ssl.TLSVersion, "TLSv1_3")' >/dev/null 2>&1; then
      echo "$cand"
      return 0
    fi
  done
  echo "error: no python3 with TLS 1.3 (OpenSSL >= 1.1.1) found; set BENCH_PYTHON" >&2
  return 1
}

PYTHON_BIN="$(find_python3)"

run_bench_client() {
  local label="$1"
  local host="$2"
  local port="$3"
  ORIGIN_VERIFY_TOKEN="$ORIGIN_VERIFY_TOKEN" "$PYTHON_BIN" - "$label" "$host" "$port" "$BENCH_PATH" "$BENCH_WARMUP" "$BENCH_HANDSHAKES" "$BENCH_KEEPALIVE" <<'PYEOF'
import math
import os
import socket
import ssl
import sys
import time

label, host, port_s, req_path, warmup_s, hs_s, ka_s = sys.argv[1:8]
tok = os.environ.get("ORIGIN_VERIFY_TOKEN", "")
port = int(port_s)
warmup = int(warmup_s)
hs_iters = int(hs_s)
ka_iters = int(ka_s)

extra_hdr = f"X-Origin-Verify: {tok}\r\n" if tok else ""
req_close = (
    f"GET {req_path} HTTP/1.1\r\nHost: {host}\r\n{extra_hdr}Connection: close\r\n\r\n"
).encode("ascii")
req_ka = (
    f"GET {req_path} HTTP/1.1\r\nHost: {host}\r\n{extra_hdr}Connection: keep-alive\r\n\r\n"
).encode("ascii")

ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
ctx.minimum_version = ssl.TLSVersion.TLSv1_3
ctx.maximum_version = ssl.TLSVersion.TLSv1_3
ctx.check_hostname = False
ctx.verify_mode = ssl.CERT_NONE


class BufferedTlsReader:
    def __init__(self, ssock):
        self.ssock = ssock
        self.buf = bytearray()

    def read_http_response(self):
        while b"\r\n\r\n" not in self.buf:
            chunk = self.ssock.recv(4096)
            if not chunk:
                raise RuntimeError("EOF before end of HTTP headers")
            self.buf.extend(chunk)
        hdr_end = self.buf.index(b"\r\n\r\n") + 4
        hdr_bytes = bytes(self.buf[:hdr_end])
        del self.buf[:hdr_end]

        status_line = hdr_bytes.split(b"\r\n", 1)[0]
        if not status_line.startswith(b"HTTP/1.1 200"):
            raise RuntimeError(f"unexpected HTTP status: {status_line!r}")

        content_len = None
        for line in hdr_bytes.split(b"\r\n")[1:]:
            if b":" in line:
                k, v = line.split(b":", 1)
                if k.strip().lower() == b"content-length":
                    content_len = int(v.strip())
                    break
        if content_len is None:
            raise RuntimeError("missing Content-Length in response")

        while len(self.buf) < content_len:
            chunk = self.ssock.recv(4096)
            if not chunk:
                raise RuntimeError("EOF before Content-Length satisfied")
            self.buf.extend(chunk)
        del self.buf[:content_len]


def one_full_handshake():
    raw = socket.create_connection((host, port), timeout=10.0)
    raw.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    try:
        with ctx.wrap_socket(raw, server_hostname=host) as ss:
            ss.sendall(req_close)
            BufferedTlsReader(ss).read_http_response()
    finally:
        try:
            raw.close()
        except OSError:
            pass


def pct(sorted_ms, p):
    if not sorted_ms:
        return 0.0
    idx = min(len(sorted_ms) - 1, max(0, math.ceil((p / 100.0) * len(sorted_ms)) - 1))
    return sorted_ms[idx]


# 1. Warmup + Full TLS 1.3 Handshakes
for _ in range(max(1, min(warmup, 5))):
    one_full_handshake()

hs_lat_ms = []
t_hs0 = time.perf_counter()
for _ in range(hs_iters):
    t0 = time.perf_counter()
    one_full_handshake()
    hs_lat_ms.append((time.perf_counter() - t0) * 1000.0)
t_hs_total = time.perf_counter() - t_hs0
hs_lat_ms.sort()
hs_rps = hs_iters / t_hs_total

# 2. Keep-alive HTTP/1.1 over 1 TLS 1.3 connection
raw = socket.create_connection((host, port), timeout=10.0)
raw.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
try:
    with ctx.wrap_socket(raw, server_hostname=host) as ss:
        reader = BufferedTlsReader(ss)
        for _ in range(warmup):
            ss.sendall(req_ka)
            reader.read_http_response()
        ka_lat_ms = []
        t_ka0 = time.perf_counter()
        for _ in range(ka_iters):
            t0 = time.perf_counter()
            ss.sendall(req_ka)
            reader.read_http_response()
            ka_lat_ms.append((time.perf_counter() - t0) * 1000.0)
        t_ka_total = time.perf_counter() - t_ka0
finally:
    try:
        raw.close()
    except OSError:
        pass

ka_lat_ms.sort()
ka_rps = ka_iters / t_ka_total

print(
    f"| `{label}` | {hs_rps:8.2f} hs/s | {pct(hs_lat_ms, 50):6.2f} ms | {pct(hs_lat_ms, 95):6.2f} ms | {pct(hs_lat_ms, 99):6.2f} ms "
    f"| {ka_rps:9.2f} req/s | {pct(ka_lat_ms, 50):6.2f} ms | {pct(ka_lat_ms, 95):6.2f} ms | {pct(ka_lat_ms, 99):6.2f} ms |"
)
PYEOF
}

print_table_header() {
  echo "| Variant / Target | Full TLS 1.3 (`hs/s`) | HS p50 | HS p95 | HS p99 | Keep-Alive (`req/s`) | KA p50 | KA p95 | KA p99 |"
  echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|"
}

if [[ -n "$URL_MODE" ]]; then
  hostport="${URL_MODE#https://}"
  hostport="${hostport%%/*}"
  host="${hostport%%:*}"
  port="${hostport##*:}"
  if [[ "$port" == "$host" || -z "$port" ]]; then
    port=443
  fi
  echo "=== HTTPS Benchmark (target ${host}:${port}, handshakes=${BENCH_HANDSHAKES}, keepalive=${BENCH_KEEPALIVE}, warmup=${BENCH_WARMUP}) ==="
  print_table_header
  run_bench_client "$URL_MODE" "$host" "$port"
  exit 0
fi

find_ovmf() {
  if [[ -n "${UWS_OVMF:-}" ]]; then
    echo "$UWS_OVMF"
    return 0
  fi
  for p in \
    /opt/homebrew/share/qemu/edk2-x86_64-code.fd \
    /usr/local/share/qemu/edk2-x86_64-code.fd \
    /usr/share/OVMF/OVMF_CODE.fd \
    /usr/share/OVMF/OVMF_CODE_4M.fd \
    /usr/share/edk2/x64/OVMF_CODE.fd \
    /usr/share/qemu/edk2-x86_64-code.fd
  do
    if [[ -f "$p" ]]; then
      echo "$p"
      return 0
    fi
  done
  echo "error: OVMF firmware not found; set UWS_OVMF" >&2
  return 1
}

DISK="$root/build/disk.raw"
LOG="$root/build/bench-qemu.log"
if [[ ! -f "$DISK" ]]; then
  echo "=== Building standard release image via cargo xtask image --release ==="
  UWS_ENV_FILE=/dev/null cargo xtask image --release
fi

OVMF="$(find_ovmf)"
OVMF_NAME="$(basename "$OVMF")"
VARS_NAME="${OVMF_NAME//CODE/VARS}"
VARS_NAME="${VARS_NAME//code/vars}"
OVMF_VARS=""
if [[ "$VARS_NAME" != "$OVMF_NAME" && -f "$(dirname "$OVMF")/$VARS_NAME" ]]; then
  OVMF_VARS="$(dirname "$OVMF")/$VARS_NAME"
fi

if [[ "$(uname -s)" == "Linux" && -r /dev/kvm && -w /dev/kvm ]]; then
  QEMU_ACCEL_ARGS=(-enable-kvm -cpu host)
  ACCEL_MODE="KVM (-enable-kvm -cpu host)"
else
  QEMU_ACCEL_ARGS=(-cpu "qemu64,+rdrand,+rdseed,+smep,+smap")
  ACCEL_MODE="QEMU TCG emulation"
fi

QEMU_PID=""
cleanup() {
  if [[ -n "${QEMU_PID:-}" ]]; then
    kill "$QEMU_PID" 2>/dev/null || true
    wait "$QEMU_PID" 2>/dev/null || true
    QEMU_PID=""
  fi
}
trap cleanup EXIT

echo "=== HTTPS Benchmark ==="
echo "accel:      ${ACCEL_MODE}"
echo "port:       127.0.0.1:${BENCH_PORT} -> guest :443"
echo "workload:   warmup=${BENCH_WARMUP}, handshakes=${BENCH_HANDSHAKES}, keepalive=${BENCH_KEEPALIVE}, path=${BENCH_PATH}"
echo ""

rm -f "$LOG"

QEMU_ARGS=(
  -machine q35
  "${QEMU_ACCEL_ARGS[@]}"
  -m 256M
  -display none
  -serial "file:${LOG}"
  -no-reboot
  -netdev "user,id=n0,hostfwd=tcp:127.0.0.1:${BENCH_PORT}-:443"
  -device "virtio-net-pci,netdev=n0"
  -drive "if=pflash,format=raw,readonly=on,file=${OVMF}"
)
if [[ -n "$OVMF_VARS" ]]; then
  VARS_COPY="$root/build/bench-ovmf-vars.fd"
  cp "$OVMF_VARS" "$VARS_COPY"
  QEMU_ARGS+=(-drive "if=pflash,format=raw,file=${VARS_COPY}")
fi
QEMU_ARGS+=(-drive "format=raw,file=${DISK}")

qemu-system-x86_64 "${QEMU_ARGS[@]}" &
QEMU_PID=$!

READY=0
for _ in $(seq 1 120); do
  if [[ -f "$LOG" ]] && grep -q "uws: TLS 1.3 HTTPS server ready" "$LOG"; then
    READY=1
    break
  fi
  if ! kill -0 "$QEMU_PID" 2>/dev/null; then
    echo "error: QEMU exited early; log:" >&2
    cat "$LOG" >&2 || true
    exit 1
  fi
  sleep 0.25
done
if [[ "$READY" -ne 1 ]]; then
  echo "error: timed out waiting for HTTPS readiness; log:" >&2
  cat "$LOG" >&2 || true
  exit 1
fi

ROW="$(run_bench_client "release" "127.0.0.1" "$BENCH_PORT")"
cleanup

print_table_header
echo "$ROW"
