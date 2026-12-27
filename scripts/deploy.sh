#!/usr/bin/env bash
# Build and deploy uws to a Shielded GCE e2-micro VM:
#   1. Build + M1/M2/M3-verify + Authenticode-sign BOOTX64.EFI and build/uws-gce-image.tar.gz.
#   2. Apply OpenTofu infrastructure (budget guard, Secret Manager, off-server ACME renewer,
#      watchdog, VPC firewall, and Shielded UEFI e2-micro origin).
#   3. If Secret Manager uws-tls has no enabled version yet (first-time bootstrap), trigger
#      uws-cert-renewer to issue the initial Let's Encrypt UWSTLS02 bundle and reset uws-origin.
#   4. Wait for uws-origin Guest Attributes heartbeat & certificate activation, and verify
#      end-to-end HTTPS serving.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -n "${UWS_ENV_FILE:-}" && "${UWS_ENV_FILE}" != /* ]]; then
  UWS_ENV_FILE="${PWD}/${UWS_ENV_FILE}"
fi
cd "$root"

ENV_FILE="${UWS_ENV_FILE:-$root/.uws.env}"
if [[ -f "$ENV_FILE" ]]; then
  set -a
  # shellcheck disable=SC1090
  source "$ENV_FILE"
  set +a
elif [[ -n "${UWS_ENV_FILE:-}" && "${UWS_ENV_FILE}" != "/dev/null" ]]; then
  echo "error: UWS_ENV_FILE '${UWS_ENV_FILE}' not found" >&2
  exit 1
fi

: "${UWS_DOMAIN:?set UWS_DOMAIN in .uws.env}"
: "${UWS_GCP_PROJECT:?set UWS_GCP_PROJECT in .uws.env}"
: "${UWS_BILLING_ACCOUNT:?set UWS_BILLING_ACCOUNT in .uws.env}"
: "${UWS_DNS_ZONE:?set UWS_DNS_ZONE in .uws.env}"

UWS_GCP_ZONE="${UWS_GCP_ZONE:-us-central1-a}"
UWS_TLS_SECRET="${UWS_TLS_SECRET:-uws-tls}"

echo "=== 1. Building verified & Authenticode-signed UEFI image ==="
cargo xtask image --release

echo "=== 2. Applying OpenTofu infrastructure ==="
infra/tofu.sh apply "$@"

ORIGIN_IP="$(infra/tofu.sh output -raw origin_external_ip 2>/dev/null || true)"
[[ "$ORIGIN_IP" == "null" ]] && ORIGIN_IP=""
ORIGIN_IPV6="$(infra/tofu.sh output -raw origin_external_ipv6 2>/dev/null || true)"
[[ "$ORIGIN_IPV6" == "null" ]] && ORIGIN_IPV6=""

if [[ -n "$ORIGIN_IP" && -n "$ORIGIN_IPV6" ]]; then
  echo "=== uws-origin external IPs: IPv4=${ORIGIN_IP}, IPv6=${ORIGIN_IPV6} ==="
elif [[ -n "$ORIGIN_IP" ]]; then
  echo "=== uws-origin external IPv4: ${ORIGIN_IP} ==="
elif [[ -n "$ORIGIN_IPV6" ]]; then
  echo "=== uws-origin external IPv6: ${ORIGIN_IPV6} ==="
else
  echo "=== warning: uws-origin has no external IPv4 or IPv6 output ===" >&2
fi

ENABLED_VER="$(gcloud secrets versions list "$UWS_TLS_SECRET" \
  --project "$UWS_GCP_PROJECT" \
  --filter="state=ENABLED" \
  --limit=1 \
  --format="value(name)" 2>/dev/null || true)"

if [[ -z "$ENABLED_VER" ]]; then
  echo "=== 3. First-time bootstrap: triggering uws-cert-renewer for initial UWSTLS02 certificate ==="
  gcloud pubsub topics publish uws-renewer-ticks \
    --project "$UWS_GCP_PROJECT" \
    --attribute=uws-force-renew=1 \
    --message='{}'
  echo "=== Waiting up to 180s for uws-cert-renewer to populate ${UWS_TLS_SECRET} ==="
  for _ in $(seq 1 36); do
    ENABLED_VER="$(gcloud secrets versions list "$UWS_TLS_SECRET" \
      --project "$UWS_GCP_PROJECT" \
      --filter="state=ENABLED" \
      --limit=1 \
      --format="value(name)" 2>/dev/null || true)"
    if [[ -n "$ENABLED_VER" ]]; then
      break
    fi
    sleep 5
  done
  if [[ -z "$ENABLED_VER" ]]; then
    echo "error: ${UWS_TLS_SECRET} still has no enabled version; check uws-cert-renewer logs" >&2
    exit 1
  fi
fi

echo "=== 4. Waiting for uws-origin Guest Attributes (uws/tls_not_after & uws/heartbeat) ==="
GA_READY=0
for _ in $(seq 1 30); do
  GA="$(gcloud compute instances get-guest-attributes uws-origin \
    --zone "$UWS_GCP_ZONE" \
    --project "$UWS_GCP_PROJECT" \
    --query-path="uws/" 2>/dev/null || true)"
  if grep -q "tls_not_after" <<<"$GA" && grep -q "heartbeat" <<<"$GA"; then
    GA_READY=1
    break
  fi
  sleep 4
done
if [[ "$GA_READY" != "1" ]]; then
  echo "error: timed out after 120s waiting for uws-origin Guest Attributes (uws/tls_not_after & uws/heartbeat)" >&2
  exit 1
fi

gcloud compute instances get-guest-attributes uws-origin \
  --zone "$UWS_GCP_ZONE" \
  --project "$UWS_GCP_PROJECT" \
  --query-path="uws/" || true

if [[ -n "$ORIGIN_IP" ]]; then
  RESOLVE_ADDR="$ORIGIN_IP"
  DISPLAY_ADDR="${ORIGIN_IP}:443"
elif [[ -n "$ORIGIN_IPV6" ]]; then
  RESOLVE_ADDR="[${ORIGIN_IPV6}]"
  DISPLAY_ADDR="[${ORIGIN_IPV6}]:443"
else
  RESOLVE_ADDR=""
  DISPLAY_ADDR=""
fi

if [[ -n "${UWS_WATCHDOG_PROBE_HOSTNAME:-}" ]]; then
  echo "=== 5. Verifying HTTPS response via https://${UWS_WATCHDOG_PROBE_HOSTNAME}/ ==="
  curl -fsSI --retry 4 --retry-delay 4 --retry-all-errors \
    -H "Accept-Encoding: br, gzip" \
    "https://${UWS_WATCHDOG_PROBE_HOSTNAME}/"
elif [[ -z "${UWS_ORIGIN_VERIFY_TOKEN:-}" && -z "${UWS_ORIGIN_VERIFY_TOKEN_SECRET:-}" ]]; then
  if [[ -z "$RESOLVE_ADDR" ]]; then
    echo "error: no external IPv4 or IPv6 address available for direct HTTPS check" >&2
    exit 1
  fi
  echo "=== 5. Verifying direct HTTPS response on https://${UWS_DOMAIN}/ (${DISPLAY_ADDR}) ==="
  curl -fsSI --retry 4 --retry-delay 3 --retry-all-errors \
    --resolve "${UWS_DOMAIN}:443:${RESOLVE_ADDR}" \
    -H "Accept-Encoding: br, gzip" \
    "https://${UWS_DOMAIN}/"
else
  if [[ -n "$DISPLAY_ADDR" ]]; then
    echo "=== 5. X-Origin-Verify authentication is enabled on ${DISPLAY_ADDR}; point your reverse proxy/CDN at https://${RESOLVE_ADDR} ==="
  else
    echo "=== 5. X-Origin-Verify authentication is enabled; no external IP output found ==="
  fi
fi

echo "=== Deployment complete ==="
