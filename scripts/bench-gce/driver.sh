#!/usr/bin/env bash
# Remote load-generator suite driver executed on `bench-loadgen`.
# Emits structured JSONL lines to stdout and human-readable assertions to stderr.
#
# Usage:
#   driver.sh <n2-full|n2-pv|micro-13> <target_label> <host_ip> [duration_s] [warmup_s]
set -uo pipefail

MODE="${1:?usage: driver.sh <n2-full|n2-pv|micro-13> <label> <host> [dur] [warm]}"
LABEL="${2:?missing label}"
HOST="${3:?missing host}"
DUR="${4:-4}"
WARM="${5:-1}"

BIN="${BENCH_BIN:-/tmp/tls_bench}"
SNI="${UWS_BENCH_SNI:-bench.uws.internal}"
SMALL_GZ_PATH="${UWS_BENCH_PATH_SMALL:-/small.html}"
PNG_100K="${UWS_BENCH_PATH_100K:-/assets/100k.png}"
PNG_770K="${UWS_BENCH_PATH_770K:-/assets/770k.png}"

extract_int() {
  local json="$1" key="$2"
  sed -n "s/.*\"${key}\":\([0-9][0-9]*\).*/\1/p" <<<"$json"
}

run_case() {
  local tag="$1"
  shift
  sleep 0.5
  local out rc
  out="$("$BIN" --host "$HOST" --port 443 --sni "$SNI" --warmup "$WARM" --duration "$DUR" "$@")"
  rc=$?
  if [[ "$rc" -ne 0 || -z "$out" ]]; then
    echo "WARN [${LABEL}] case=${tag} failed (rc=${rc})" >&2
    return 0
  fi
  echo "{\"target\":\"${LABEL}\",\"case\":\"${tag}\",\"result\":${out}}"

  local ok err reused
  ok="$(extract_int "$out" ok)"
  err="$(extract_int "$out" err)"
  reused="$(extract_int "$out" reused)"
  if [[ "$tag" == resume_* ]]; then
    if [[ -z "$ok" || -z "$reused" || "$ok" -eq 0 || "$reused" -ne "$ok" ]]; then
      echo "ASSERT_FAIL [${LABEL}] case=${tag}: reused=${reused:-?} != ok=${ok:-?}" >&2
    else
      echo "ASSERT_OK   [${LABEL}] case=${tag}: reused=${reused}/${ok} (100% ticket reuse)" >&2
    fi
  fi
  if [[ -n "$err" && "$err" -gt 0 ]]; then
    echo "SOCK_ERR    [${LABEL}] case=${tag}: err=${err} ok=${ok:-?}" >&2
  fi
}

case "$MODE" in
  n2-full)
    for c in 1 8 16 32; do
      run_case "cold_mlkem_c${c}" --mode cold --conns "$c" --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 8 16 32; do
      run_case "cold_x25519_c${c}" --mode cold --conns "$c" --path /index.html --group X25519 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 8 16 32; do
      run_case "resume_mlkem_c${c}" --mode resume --conns "$c" --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 8 16 32; do
      run_case "resume_x25519_c${c}" --mode resume --conns "$c" --path /index.html --group X25519 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 16 64 120; do
      run_case "ka_html_id_chacha_c${c}" --mode keepalive --conns "$c" --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 16 64 120; do
      run_case "ka_html_gz_chacha_c${c}" --mode keepalive --conns "$c" --path /index.html --accept-encoding gzip --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 16 64 120; do
      run_case "ka_100k_chacha_c${c}" --mode keepalive --conns "$c" --path "$PNG_100K" --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 16 64 120; do
      run_case "ka_770k_chacha_c${c}" --mode keepalive --conns "$c" --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    done
    for c in 1 16 64; do
      run_case "ka_small_gz_aes128_c${c}" --mode keepalive --conns "$c" --path "$SMALL_GZ_PATH" --accept-encoding gzip --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    done
    for c in 1 16 64; do
      run_case "ka_html_id_aes128_c${c}" --mode keepalive --conns "$c" --path /index.html --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    done
    for c in 1 16 64; do
      run_case "ka_html_gz_aes128_c${c}" --mode keepalive --conns "$c" --path /index.html --accept-encoding gzip --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    done
    for c in 1 16 64; do
      run_case "ka_100k_aes128_c${c}" --mode keepalive --conns "$c" --path "$PNG_100K" --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    done
    for c in 1 16 64; do
      run_case "ka_770k_aes128_c${c}" --mode keepalive --conns "$c" --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    done
    ;;

  n2-pv)
    run_case "cold_mlkem_c1" --mode cold --conns 1 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "cold_mlkem_c16" --mode cold --conns 16 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "resume_mlkem_c16" --mode resume --conns 16 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_chacha_c16" --mode keepalive --conns 16 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_chacha_c64" --mode keepalive --conns 64 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_aes128_c16" --mode keepalive --conns 16 --path /index.html --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    run_case "ka_html_id_aes128_c64" --mode keepalive --conns 64 --path /index.html --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    run_case "ka_770k_aes128_c1" --mode keepalive --conns 1 --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    run_case "ka_770k_aes128_c16" --mode keepalive --conns 16 --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    run_case "ka_770k_chacha_c1" --mode keepalive --conns 1 --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_770k_chacha_c16" --mode keepalive --conns 16 --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    ;;

  micro-13)
    run_case "cold_mlkem_c1" --mode cold --conns 1 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "cold_mlkem_c16" --mode cold --conns 16 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "cold_x25519_c16" --mode cold --conns 16 --path /index.html --group X25519 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "resume_mlkem_c16" --mode resume --conns 16 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_chacha_c1" --mode keepalive --conns 1 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_chacha_c16" --mode keepalive --conns 16 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_chacha_c64" --mode keepalive --conns 64 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_chacha_c120" --mode keepalive --conns 120 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_gz_chacha_c64" --mode keepalive --conns 64 --path /index.html --accept-encoding gzip --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_html_id_aes128_c64" --mode keepalive --conns 64 --path /index.html --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    run_case "ka_100k_chacha_c64" --mode keepalive --conns 64 --path "$PNG_100K" --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_770k_chacha_c16" --mode keepalive --conns 16 --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
    run_case "ka_770k_aes128_c16" --mode keepalive --conns 16 --path "$PNG_770K" --group X25519MLKEM768 --cipher TLS_AES_128_GCM_SHA256
    ;;

  *)
    echo "ERROR: unknown mode '$MODE'" >&2
    exit 2
    ;;
esac
