#!/usr/bin/env bash
# One-time setup for infra/:
#   1. Creates the encrypted OpenTofu state GCS bucket (in UWS_SECRETS_PROJECT if set, else UWS_GCP_PROJECT).
#   2. Pre-creates the Cloud Functions Gen 2 staging bucket `gcf-v2-sources-<project_number>-<region>`
#      in UWS_GCP_PROJECT so least-privilege IAM binding `functions_builder_gcf_sources` succeeds on a
#      brand-new GCP project's first `tofu apply` (GCP otherwise creates this bucket lazily).
#   3. Generates the client-side OpenTofu state encryption passphrase (stored in macOS Keychain on Darwin).
# Idempotent. Requires: gcloud (authenticated as project owner) and openssl.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ENV_FILE="${UWS_ENV_FILE:-${root}/.uws.env}"
if [[ -f "$ENV_FILE" ]]; then
  pre_gcp_project="${UWS_GCP_PROJECT:-}"
  pre_secrets_project="${UWS_SECRETS_PROJECT:-}"
  pre_bucket="${UWS_TOFU_STATE_BUCKET:-}"
  pre_region="${UWS_GCP_REGION:-}"
  set -a
  # shellcheck disable=SC1090
  source "$ENV_FILE"
  set +a
  [[ -n "$pre_gcp_project" ]] && UWS_GCP_PROJECT="$pre_gcp_project"
  [[ -n "$pre_secrets_project" ]] && UWS_SECRETS_PROJECT="$pre_secrets_project"
  [[ -n "$pre_bucket" ]] && UWS_TOFU_STATE_BUCKET="$pre_bucket"
  [[ -n "$pre_region" ]] && UWS_GCP_REGION="$pre_region"
elif [[ -n "${UWS_ENV_FILE:-}" && "${UWS_ENV_FILE}" != "/dev/null" ]]; then
  echo "error: UWS_ENV_FILE '${UWS_ENV_FILE}' not found" >&2
  exit 1
fi

PROJECT="${PROJECT:-${UWS_GCP_PROJECT:?set UWS_GCP_PROJECT in .uws.env}}"
STATE_PROJECT="${UWS_SECRETS_PROJECT:-${PROJECT}}"
BUCKET="${UWS_TOFU_STATE_BUCKET:-${PROJECT}-tofu-state}"
REGION="${UWS_GCP_REGION:-us-central1}"
KEYCHAIN_SERVICE="uws-tofu-state-passphrase"

if ! gcloud storage buckets describe "gs://${BUCKET}" --project "$STATE_PROJECT" >/dev/null 2>&1; then
  gcloud storage buckets create "gs://${BUCKET}" --project "$STATE_PROJECT" --location "$REGION" \
    --default-storage-class STANDARD --uniform-bucket-level-access --public-access-prevention
  gcloud storage buckets update "gs://${BUCKET}" --versioning
  echo "created gs://${BUCKET} in project ${STATE_PROJECT}"
else
  echo "gs://${BUCKET} exists"
fi

PROJECT_NUMBER="$(gcloud projects describe "$PROJECT" --format='value(projectNumber)')"
if [[ -z "$PROJECT_NUMBER" ]]; then
  echo "error: could not resolve projectNumber for GCP project '${PROJECT}'" >&2
  exit 1
fi
GCF_SOURCES_BUCKET="gcf-v2-sources-${PROJECT_NUMBER}-${REGION}"
if ! gcloud storage buckets describe "gs://${GCF_SOURCES_BUCKET}" --project "$PROJECT" >/dev/null 2>&1; then
  gcloud storage buckets create "gs://${GCF_SOURCES_BUCKET}" --project "$PROJECT" --location "$REGION" \
    --default-storage-class STANDARD --uniform-bucket-level-access --public-access-prevention
  echo "created gs://${GCF_SOURCES_BUCKET} in project ${PROJECT}"
else
  echo "gs://${GCF_SOURCES_BUCKET} exists"
fi

if [[ -n "${TF_VAR_state_passphrase:-}" || -n "${UWS_STATE_PASSPHRASE:-}" ]]; then
  echo "using state passphrase from environment (UWS_STATE_PASSPHRASE / TF_VAR_state_passphrase)"
elif [[ "$(uname -s)" == "Darwin" ]] && command -v security >/dev/null 2>&1; then
  if ! security find-generic-password -s "$KEYCHAIN_SERVICE" >/dev/null 2>&1; then
    passphrase="$(openssl rand -base64 33)"
    printf 'add-generic-password -a "%s" -s "%s" -w "%s"\n' \
      "$USER" "$KEYCHAIN_SERVICE" "$passphrase" | security -i
    unset passphrase
    echo "generated state passphrase in macOS Keychain item '${KEYCHAIN_SERVICE}' -- back it up in your password manager"
  else
    echo "macOS Keychain item '${KEYCHAIN_SERVICE}' exists"
  fi
else
  echo "note: generate a 33-byte state passphrase once (e.g. 'openssl rand -base64 33'), store it in your password manager, and export UWS_STATE_PASSPHRASE before running infra/tofu.sh"
fi
