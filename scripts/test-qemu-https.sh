#!/usr/bin/env bash
# Boot the unikernel in QEMU with TCP port forwarding (127.0.0.1:18443 -> :443, 127.0.0.1:18080 -> :80)
# and run live curl TLS 1.3 + HTTPS tests against the verified TLS 1.3 + TCP + HTTP/1.1 stack.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
export CURL_SSL_BACKEND=openssl

ORIGIN_TOKEN="0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
AUTH_HDR="X-Origin-Verify: ${ORIGIN_TOKEN}"

echo "=== Building hardened TLS 1.3 + X-Origin-Verify image ==="
UWS_ENV_FILE=/dev/null UWS_VERBOSE_SERIAL=1 UWS_ORIGIN_VERIFY_TOKEN="${ORIGIN_TOKEN}" cargo xtask image --release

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

LOG="$root/build/qemu-https.log"
rm -f "$LOG"

qemu-system-x86_64 \
  -machine q35 \
  -cpu "qemu64,+rdrand,+rdseed,+smep,+smap" \
  -m 256M \
  -display none \
  -serial "file:${LOG}" \
  -no-reboot \
  -netdev "user,id=n0,hostfwd=tcp:127.0.0.1:18443-:443,hostfwd=tcp:127.0.0.1:18080-:80" \
  -device "virtio-net-pci,netdev=n0" \
  -drive "if=pflash,format=raw,readonly=on,file=${OVMF}" \
  -drive "format=raw,file=${root}/build/disk.raw" &
QEMU_PID=$!
trap 'kill "$QEMU_PID" 2>/dev/null || true; wait "$QEMU_PID" 2>/dev/null || true' EXIT

echo "=== Waiting for TLS 1.3 HTTPS server to come up in QEMU (pid ${QEMU_PID}) ==="
for _ in $(seq 1 40); do
  if [[ -f "$LOG" ]] && grep -q "uws: TLS 1.3 HTTPS server ready" "$LOG"; then
    break
  fi
  sleep 0.25
done

echo "=== 0a. Unauthenticated HTTPS GET / without X-Origin-Verify -> 403 Forbidden ==="
CODE_UNAUTH="$(curl -ks -o /dev/null -w "%{http_code}" https://127.0.0.1:18443/)"
[[ "$CODE_UNAUTH" == "403" ]]
echo "OK: missing X-Origin-Verify -> ${CODE_UNAUTH}"

echo "=== 0b. Mismatched X-Origin-Verify -> 403 Forbidden ==="
CODE_BAD="$(curl -ks -o /dev/null -w "%{http_code}" -H "X-Origin-Verify: ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" https://127.0.0.1:18443/)"
[[ "$CODE_BAD" == "403" ]]
echo "OK: mismatched X-Origin-Verify -> ${CODE_BAD}"

echo "=== 0c. Plaintext port :80 disabled by default (SYN silently dropped) ==="
if curl -fsSL --connect-timeout 1 --max-time 2 http://127.0.0.1:18080/ >/dev/null 2>&1; then
  echo "error: plaintext port :80 unexpectedly responded!" >&2
  exit 1
fi
echo "OK: plaintext port :80 dropped"

echo "=== 1. Authenticated HTTPS GET / (TLS 1.3 identity) ==="
OUT_ROOT="$(curl -kv -D - -H "${AUTH_HDR}" https://127.0.0.1:18443/ 2>&1)" || { echo "$OUT_ROOT"; exit 1; }
grep -q "TLSv1.3" <<<"$OUT_ROOT"
grep -q "HTTP/1.1 200 OK" <<<"$OUT_ROOT"
grep -q "<!doctype html>" <<<"$OUT_ROOT"
echo "OK: TLS 1.3 200 OK + HTML body"

echo "=== 2a. HTTPS GET / --compressed (gzip over TLS 1.3) ==="
HDR_GZ="$(curl -kfsSL --compressed -H "${AUTH_HDR}" -D - -o /dev/null https://127.0.0.1:18443/)"
grep -qi "Content-Encoding: gzip" <<<"$HDR_GZ"
echo "OK: negotiated Content-Encoding: gzip over TLS 1.3"

echo "=== 2b. HTTPS GET / with Accept-Encoding: br, gzip ==="
HDR_COMP="$(curl -kfsSL -H "${AUTH_HDR}" -H "Accept-Encoding: br, gzip" -D - -o /dev/null https://127.0.0.1:18443/)"
grep -qi "Content-Encoding: br" <<<"$HDR_COMP"
echo "OK: negotiated Content-Encoding: br over TLS 1.3"

echo "=== 3. Conditional HTTPS GET / with If-None-Match -> 304 Not Modified ==="
ETAG="$(awk -F': ' 'tolower($1)=="etag"{gsub(/\r/,"",$2); print $2}' <<<"$HDR_COMP")"
CODE_304="$(curl -ks -o /dev/null -w "%{http_code}" -H "${AUTH_HDR}" -H "If-None-Match: ${ETAG}" https://127.0.0.1:18443/)"
[[ "$CODE_304" == "304" ]]
echo "OK: If-None-Match ${ETAG} -> ${CODE_304}"

echo "=== 4. HTTPS GET /posts/lorem-ipsum (directory slug resolution) ==="
OUT_POST="$(curl -kfsSL -H "${AUTH_HDR}" https://127.0.0.1:18443/posts/lorem-ipsum)"
grep -q "Lorem ipsum" <<<"$OUT_POST"
echo "OK: /posts/lorem-ipsum resolved to /posts/lorem-ipsum/index.html"

echo "=== 5. HTTPS GET /feed.xml (multi-record XML over TLS 1.3) ==="
EXPECTED_FEED_LEN="$(wc -c < "$root/build/site/feed.xml" | tr -d ' ')"
FEED_LEN="$(curl -kfsSL -H "${AUTH_HDR}" https://127.0.0.1:18443/feed.xml | wc -c | tr -d ' ')"
[[ "$FEED_LEN" == "$EXPECTED_FEED_LEN" ]]
echo "OK: /feed.xml received ${FEED_LEN} bytes over TLS 1.3"

echo "=== 6. HTTPS HEAD /style.css ==="
HDR_HEAD="$(curl -kfsSL -I -H "${AUTH_HDR}" https://127.0.0.1:18443/style.css)"
grep -qi "Content-Length: 1636" <<<"$HDR_HEAD"
echo "OK: HEAD /style.css Content-Length: 1636"

echo "=== 7. HTTPS GET /missing -> 404 Not Found ==="
CODE_404="$(curl -ks -o /dev/null -w "%{http_code}" -H "${AUTH_HDR}" https://127.0.0.1:18443/missing)"
[[ "$CODE_404" == "404" ]]
echo "OK: /missing -> ${CODE_404}"

echo "=== 8. TLS 1.3 HTTP/1.1 Keep-Alive connection reuse (2 requests, 1 handshake) ==="
OUT_KA="$(curl -kv -H "${AUTH_HDR}" https://127.0.0.1:18443/ https://127.0.0.1:18443/style.css 2>&1)" || { echo "$OUT_KA"; exit 1; }
CH_COUNT="$(grep -c "Client hello" <<<"$OUT_KA")"
OK_COUNT="$(grep -c "HTTP/1.1 200 OK" <<<"$OUT_KA")"
[[ "$CH_COUNT" == "1" ]]
[[ "$OK_COUNT" == "2" ]]
echo "OK: HTTP/1.1 keep-alive served ${OK_COUNT} responses over ${CH_COUNT} TLS 1.3 handshake"

echo "=== 9. TLS 1.3 Stateless PSK+DHE Session Resumption (openssl s_client -sess_out / -sess_in) ==="
OPENSSL_BIN="openssl"
if [[ -x "/opt/homebrew/opt/openssl@3/bin/openssl" ]]; then
  OPENSSL_BIN="/opt/homebrew/opt/openssl@3/bin/openssl"
elif [[ -x "/usr/local/opt/openssl@3/bin/openssl" ]]; then
  OPENSSL_BIN="/usr/local/opt/openssl@3/bin/openssl"
fi
SESS_FILE="$root/build/qemu-tls13.sess"
rm -f "$SESS_FILE"
printf "HEAD /style.css HTTP/1.1\r\nHost: 127.0.0.1\r\n%s\r\nConnection: close\r\n\r\n" "${AUTH_HDR}" \
  | "$OPENSSL_BIN" s_client -connect 127.0.0.1:18443 -tls1_3 -ign_eof -sess_out "$SESS_FILE" >/dev/null 2>&1 || true
[[ -s "$SESS_FILE" ]] || { echo "error: NewSessionTicket was not saved to $SESS_FILE" >&2; exit 1; }
OUT_RES="$(printf "HEAD /style.css HTTP/1.1\r\nHost: 127.0.0.1\r\n%s\r\nConnection: close\r\n\r\n" "${AUTH_HDR}" \
  | "$OPENSSL_BIN" s_client -connect 127.0.0.1:18443 -tls1_3 -ign_eof -sess_in "$SESS_FILE" 2>&1)" || true
grep -q "Reused, TLSv1.3" <<<"$OUT_RES" || { echo "$OUT_RES"; exit 1; }
grep -q "HTTP/1.1 200 OK" <<<"$OUT_RES" || { echo "$OUT_RES"; exit 1; }
echo "OK: OpenSSL resumed stateless TLS 1.3 PSK+DHE ticket (Reused, TLSv1.3 + HTTP/1.1 200 OK)"

echo "=== QEMU serial console log ==="
grep "^uws" "$LOG"
