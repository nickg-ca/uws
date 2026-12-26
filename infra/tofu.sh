#!/usr/bin/env bash
# Run OpenTofu for uws with configuration from UWS_ENV_FILE (default .uws.env)
# and state passphrase from UWS_STATE_PASSPHRASE / TF_VAR_state_passphrase (or
# macOS Keychain on Darwin).
#   infra/tofu.sh init | plan | apply | ...
set -euo pipefail
if [[ -n "${UWS_ENV_FILE:-}" && "${UWS_ENV_FILE}" != /* ]]; then
  UWS_ENV_FILE="${PWD}/${UWS_ENV_FILE}"
fi
cd "$(dirname "${BASH_SOURCE[0]}")"

ENV_FILE="${UWS_ENV_FILE:-../.uws.env}"
if [[ -f "$ENV_FILE" ]]; then
  pre_gcp_project="${UWS_GCP_PROJECT:-}"
  pre_secrets_project="${UWS_SECRETS_PROJECT:-}"
  pre_bucket="${UWS_TOFU_STATE_BUCKET:-}"
  pre_region="${UWS_GCP_REGION:-}"
  pre_probe_host="${UWS_WATCHDOG_PROBE_HOSTNAME:-}"
  set -a
  # shellcheck disable=SC1090
  source "$ENV_FILE"
  set +a
  [[ -n "$pre_gcp_project" ]] && UWS_GCP_PROJECT="$pre_gcp_project"
  [[ -n "$pre_secrets_project" ]] && UWS_SECRETS_PROJECT="$pre_secrets_project"
  [[ -n "$pre_bucket" ]] && UWS_TOFU_STATE_BUCKET="$pre_bucket"
  [[ -n "$pre_region" ]] && UWS_GCP_REGION="$pre_region"
  [[ -n "$pre_probe_host" ]] && UWS_WATCHDOG_PROBE_HOSTNAME="$pre_probe_host"
elif [[ -n "${UWS_ENV_FILE:-}" && "${UWS_ENV_FILE}" != "/dev/null" ]]; then
  echo "error: UWS_ENV_FILE '${UWS_ENV_FILE}' not found" >&2
  exit 1
fi

: "${UWS_DOMAIN:?set UWS_DOMAIN in .uws.env}"
: "${UWS_GCP_PROJECT:?set UWS_GCP_PROJECT in .uws.env}"
: "${UWS_BILLING_ACCOUNT:?set UWS_BILLING_ACCOUNT in .uws.env}"
: "${UWS_DNS_ZONE:?set UWS_DNS_ZONE in .uws.env}"

export TF_VAR_project_id="${UWS_GCP_PROJECT}"
export TF_VAR_region="${UWS_GCP_REGION:-us-central1}"
export TF_VAR_zone="${UWS_GCP_ZONE:-us-central1-a}"
export TF_VAR_billing_account="${UWS_BILLING_ACCOUNT}"
if [[ -n "${UWS_BUDGET_CURRENCY:-}" ]]; then
  export TF_VAR_budget_currency="${UWS_BUDGET_CURRENCY}"
fi
export TF_VAR_acme_dns_zone="${UWS_DNS_ZONE}"
export TF_VAR_tls_secret_id="${UWS_TLS_SECRET:-uws-tls}"
export TF_VAR_watchdog_probe_hostname="${UWS_WATCHDOG_PROBE_HOSTNAME:-}"
export TF_VAR_alert_email="${UWS_ALERT_EMAIL:-}"
export TF_VAR_origin_domain="${UWS_DOMAIN:-}"
export TF_VAR_acme_email="${UWS_ACME_EMAIL:-}"
export TF_VAR_acme_account_secret_id="${UWS_ACME_ACCOUNT_SECRET:-uws-acme-account}"
export TF_VAR_renewer_notification_channel="${UWS_RENEWER_NOTIFICATION_CHANNEL:-}"

if [[ -n "${TF_VAR_state_passphrase:-}" ]]; then
  :
elif [[ -n "${UWS_STATE_PASSPHRASE:-}" ]]; then
  TF_VAR_state_passphrase="${UWS_STATE_PASSPHRASE}"
elif [[ "$(uname -s)" == "Darwin" ]] && command -v security >/dev/null 2>&1; then
  TF_VAR_state_passphrase="$(security find-generic-password -s uws-tofu-state-passphrase -w)"
else
  echo "error: export UWS_STATE_PASSPHRASE (or store 'uws-tofu-state-passphrase' in macOS Keychain)" >&2
  exit 1
fi

GOOGLE_OAUTH_ACCESS_TOKEN="${GOOGLE_OAUTH_ACCESS_TOKEN:-$(gcloud auth print-access-token)}"
export TF_VAR_state_passphrase GOOGLE_OAUTH_ACCESS_TOKEN

if [[ "${1:-}" == "init" ]]; then
  BUCKET="${UWS_TOFU_STATE_BUCKET:-${UWS_GCP_PROJECT}-tofu-state}"
  shift
  exec tofu init -backend-config="bucket=${BUCKET}" "$@"
fi

exec tofu "$@"
