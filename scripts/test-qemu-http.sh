#!/usr/bin/env bash
# Boot the unikernel in QEMU with TCP port forwarding (127.0.0.1:18080 -> :80)
# and run live curl tests against the verified TCP + HTTP/1.1 stack.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

echo "=== Building opt-in plaintext HTTP test image (UWS_ALLOW_PLAINTEXT_HTTP=1) ==="
UWS_ENV_FILE=/dev/null UWS_ALLOW_PLAINTEXT_HTTP=1 UWS_VERBOSE_SERIAL=1 cargo xtask image --release

OVMF=""
for candidate in \
  "${UWS_OVMF:-}" \
  "/opt/homebrew/share/qemu/edk2-x86_64-code.fd" \
  "/usr/local/share/qemu/edk2-x86_64-code.fd" \
  "/usr/share/OVMF/OVMF_CODE.fd" \
  "/usr/share/OVMF/OVMF_CODE_4M.fd" \
  "/usr/share/edk2/x64/OVMF_CODE.fd" \
  "/usr/share/qemu/edk2-x86_64-code.fd"; do
  if [[ -n "$candidate" && -f "$candidate" ]]; then
    OVMF="$candidate"
    break
  fi
done
if [[ -z "$OVMF" ]]; then
  echo "error: OVMF firmware not found; set UWS_OVMF" >&2
  exit 1
fi

LOG="$root/build/qemu-http.log"
rm -f "$LOG"

qemu-system-x86_64 \
  -machine q35 \
  -cpu "qemu64,+rdrand,+rdseed,+smep,+smap" \
  -m 256M \
  -display none \
  -serial "file:${LOG}" \
  -no-reboot \
  -netdev "user,id=n0,hostfwd=tcp:127.0.0.1:18080-:80" \
  -device "virtio-net-pci,netdev=n0" \
  -drive "if=pflash,format=raw,readonly=on,file=${OVMF}" \
  -drive "format=raw,file=${root}/build/disk.raw" &
QEMU_PID=$!
trap 'kill "$QEMU_PID" 2>/dev/null || true; wait "$QEMU_PID" 2>/dev/null || true' EXIT

echo "=== Waiting for HTTP/1.1 server to come up in QEMU (pid ${QEMU_PID}) ==="
for _ in $(seq 1 40); do
  if [[ -f "$LOG" ]] && grep -q "uws: HTTP/1.1 server ready" "$LOG"; then
    break
  fi
  sleep 0.25
done

echo "=== 1. GET / (identity) ==="
OUT_ROOT="$(curl -fsSL -D - http://127.0.0.1:18080/)"
grep -q "HTTP/1.1 200 OK" <<<"$OUT_ROOT"
grep -q "<!doctype html>" <<<"$OUT_ROOT"
echo "OK: 200 OK + HTML body"

echo "=== 2a. GET / --compressed (gzip) ==="
HDR_GZ="$(curl -fsSL --compressed -D - -o /dev/null http://127.0.0.1:18080/)"
grep -qi "Content-Encoding: gzip" <<<"$HDR_GZ"
echo "OK: negotiated Content-Encoding: gzip"

echo "=== 2b. GET / with Accept-Encoding: br, gzip ==="
HDR_COMP="$(curl -fsSL -H "Accept-Encoding: br, gzip" -D - -o /dev/null http://127.0.0.1:18080/)"
grep -qi "Content-Encoding: br" <<<"$HDR_COMP"
echo "OK: negotiated Content-Encoding: br"

echo "=== 3. Conditional GET / with If-None-Match -> 304 Not Modified ==="
ETAG="$(awk -F': ' 'tolower($1)=="etag"{gsub(/\r/,"",$2); print $2}' <<<"$HDR_COMP")"
CODE_304="$(curl -s -o /dev/null -w "%{http_code}" -H "If-None-Match: ${ETAG}" http://127.0.0.1:18080/)"
[[ "$CODE_304" == "304" ]]
echo "OK: If-None-Match ${ETAG} -> ${CODE_304}"

echo "=== 4. GET /posts/lorem-ipsum (directory slug resolution) ==="
OUT_POST="$(curl -fsSL http://127.0.0.1:18080/posts/lorem-ipsum)"
grep -q "Lorem ipsum" <<<"$OUT_POST"
echo "OK: /posts/lorem-ipsum resolved to /posts/lorem-ipsum/index.html"

echo "=== 5. GET /feed.xml (multi-segment XML over TCP) ==="
EXPECTED_FEED_LEN="$(wc -c < "$root/build/site/feed.xml" | tr -d ' ')"
FEED_LEN="$(curl -fsSL http://127.0.0.1:18080/feed.xml | wc -c | tr -d ' ')"
[[ "$FEED_LEN" == "$EXPECTED_FEED_LEN" ]]
echo "OK: /feed.xml received ${FEED_LEN} bytes"

echo "=== 6. HEAD /style.css ==="
HDR_HEAD="$(curl -fsSL -I http://127.0.0.1:18080/style.css)"
grep -qi "Content-Length: 1636" <<<"$HDR_HEAD"
echo "OK: HEAD /style.css Content-Length: 1636"

echo "=== 7. GET /missing -> 404 Not Found ==="
CODE_404="$(curl -s -o /dev/null -w "%{http_code}" http://127.0.0.1:18080/missing)"
[[ "$CODE_404" == "404" ]]
echo "OK: /missing -> ${CODE_404}"

echo "=== QEMU serial console log ==="
grep "^uws" "$LOG"
