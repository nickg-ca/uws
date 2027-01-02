#!/usr/bin/env bash
# Idempotently delete all temporary `uws` GCE benchmark resources and verify zero remain.
#
# Required env:
#   UWS_BENCH_PROJECT   GCP project ID
# Optional env:
#   UWS_BENCH_BUCKET    GCS scratch bucket name (cleans temporary image tarballs if set)
#   UWS_BENCH_REGION    GCE region (default: us-central1)
#   UWS_BENCH_ZONE      GCE zone   (default: us-central1-a)
set -euo pipefail

PROJECT="${UWS_BENCH_PROJECT:?set UWS_BENCH_PROJECT to your GCP project ID}"
BUCKET="${UWS_BENCH_BUCKET:-}"
REGION="${UWS_BENCH_REGION:-us-central1}"
ZONE="${UWS_BENCH_ZONE:-us-central1-a}"

echo "=== Deleting benchmark Spot VMs (if present) ==="
EXISTING_VMS="$(gcloud compute instances list \
  --project="$PROJECT" \
  --zones="$ZONE" \
  --filter="name~'^bench-(loadgen|uws-n2|uws-n2-pv|uws-micro|uws-micro-pv|nginx-n2|nginx-micro)$'" \
  --format="value(name)" 2>/dev/null || true)"
if [[ -n "${EXISTING_VMS// /}" ]]; then
  # shellcheck disable=SC2086
  gcloud compute instances delete $EXISTING_VMS --project="$PROJECT" --zone="$ZONE" --quiet || true
fi

echo "=== Deleting benchmark firewall rules, subnet, and VPC ==="
gcloud compute firewall-rules delete bench-allow-internal bench-allow-ssh-iap \
  --project="$PROJECT" --quiet >/dev/null 2>&1 || true
gcloud compute networks subnets delete bench-subnet \
  --project="$PROJECT" --region="$REGION" --quiet >/dev/null 2>&1 || true
gcloud compute networks delete bench-net \
  --project="$PROJECT" --quiet >/dev/null 2>&1 || true

echo "=== Deleting temporary benchmark GCE images & GCS tarballs ==="
gcloud compute images delete uws-bench-s123-tmp uws-bench-podvault-tmp \
  --project="$PROJECT" --quiet >/dev/null 2>&1 || true

if [[ -n "$BUCKET" ]]; then
  gcloud storage rm \
    "gs://${BUCKET}/uws-bench-tmp/uws-bench-image-s123.tar.gz" \
    "gs://${BUCKET}/uws-bench-tmp/uws-bench-image-podvault.tar.gz" \
    --quiet >/dev/null 2>&1 || true
fi

echo "=== Verifying zero bench-* resources remain ==="
fail=0
assert_zero() {
  local label="$1"
  shift
  local out
  out="$("$@" --format="value(name)" 2>/dev/null || true)"
  echo "--- $label ---"
  if [[ -n "${out// /}" ]]; then
    echo "$out"
    echo "ERROR: $label still has leftover resources!" >&2
    fail=1
  else
    echo "Listed 0 items."
  fi
}

assert_zero "instances" \
  gcloud compute instances list --project="$PROJECT" --filter="name~'^bench-(loadgen|uws-n2|uws-n2-pv|uws-micro|uws-micro-pv|nginx-n2|nginx-micro)$'"
assert_zero "firewall-rules" \
  gcloud compute firewall-rules list --project="$PROJECT" --filter="network~'bench-net$'"
assert_zero "subnets" \
  gcloud compute networks subnets list --project="$PROJECT" --filter="network~'bench-net$'"
assert_zero "networks" \
  gcloud compute networks list --project="$PROJECT" --filter="name=bench-net"
assert_zero "images" \
  gcloud compute images list --project="$PROJECT" --no-standard-images --filter="name~'^uws-bench-(s123|podvault)-tmp$'"

if [[ "$fail" -ne 0 ]]; then
  echo "ERROR: leftover benchmark resources detected above!" >&2
  exit 1
fi
echo "=== TEARDOWN VERIFIED CLEAN (0 temporary benchmark resources remain) ==="
