# `uws` Deployment & Operations Guide

This guide covers deploying `uws` from scratch on a single GCE Always Free Shielded `e2-micro` VM (`us-central1`) — either **directly exposed on TCP `:443`** or **behind an optional reverse proxy / edge CDN** — along with content updates, automated ACME v2 DNS-01 renewals, monitoring, and recovery.

---

## 1. Prerequisites

1. **Local tools**:
   - Rust toolchain (`rustup`, auto-selected from `rust-toolchain.toml`)
   - OpenTofu `>= 1.10` (`tofu`)
   - Google Cloud CLI (`gcloud`, authenticated via `gcloud auth login`)
   - `curl` and `openssl`
2. **GCP project(s) & delegated ACME DNS zone**:
   - A dedicated serving GCP project (`UWS_GCP_PROJECT`) linked to a billing account (`uws-budget-guard` enforces a monthly spend cap and unlinks billing at `1.5x` budget by default).
   - *(Recommended)* A separate low-cost vault GCP project (`UWS_SECRETS_PROJECT`, with no public VMs and no auto-unlink budget guard) to hold operator-only secrets (`UWS_SB_KEY_SECRET`, optional `UWS_ORIGIN_VERIFY_TOKEN_SECRET`) and the encrypted OpenTofu state bucket (`UWS_TOFU_STATE_BUCKET`), so recovery state remains accessible even if `uws-budget-guard` unlinks billing on `UWS_GCP_PROJECT`.
   - A Cloud DNS managed zone delegated strictly for `_acme-challenge.<domain>` (create an `NS` record at your domain's primary DNS host pointing `_acme-challenge.<domain>` to the Cloud DNS zone's nameservers). This isolates `uws-cert-renewer`'s `roles/dns.admin` permission strictly to `_acme-challenge.<domain>`, never your apex zone. *(Alternatively, if your apex zone is hosted in Cloud DNS, configure an optional `_acme-challenge.<domain>` `CNAME` delegation to a separate dedicated Cloud DNS zone so `uws-cert-renewer`'s `roles/dns.admin` blast radius cannot touch `A`/`AAAA`/`CAA`/`NS` records.)*

---

## 2. Configuration (`.uws.env` & Passphrases)

Copy `.uws.env.example` to `.uws.env` (gitignored) — or maintain an external env file in your site repository and point `UWS_ENV_FILE=/path/to/uws.env` at it:

```sh
cp .uws.env.example .uws.env
```

- **Required variables**:
  - `UWS_DOMAIN`: TLS SAN hostname served by `uws` (e.g., `example.com`).
  - `UWS_GCP_PROJECT`: Serving GCP project ID.
  - `UWS_BILLING_ACCOUNT`: GCP billing account ID (`XXXXXX-XXXXXX-XXXXXX`) for `uws-budget-guard`.
  - `UWS_BUDGET_CURRENCY` *(optional, default `CAD`)*: billing account currency mapped to `TF_VAR_budget_currency` by `infra/tofu.sh`.
  - `UWS_DNS_ZONE`: Cloud DNS managed zone name for `_acme-challenge.<domain>`.
- **Optional IPv6 & IPv4 origin addressing (`infra/variables.tf` & `.uws.env`)**:
  - `enable_ipv6` *(OpenTofu default `true`)*: provisions dual-stack `IPV4_IPV6` (`EXTERNAL`) on the `uws-us-central1` subnetwork and `uws-origin`, exporting `origin_external_ipv6`. *(Note: upgrading a GCE subnetwork from `IPV4_ONLY` to `IPV4_IPV6` is one-way in-place; reverting to `IPV4_ONLY` requires recreating the subnetwork.)*
  - `enable_public_ipv4` *(OpenTofu default `true`)*: attaches an external IPv4 `access_config` to `uws-origin`. Setting `enable_public_ipv4 = false` (with `enable_ipv6 = true` and at least one IPv6 CIDR in `https_source_cidrs`) runs a **`$0/mo` external-IP IPv6-only public origin** while keeping boot-time Metadata (`169.254.169.254`) and Secret Manager (`UWSTLS02`) traffic on internal IPv4 via Private Google Access.
  - `UWS_IPV6_PREFIX_LEN` *(optional compile-time env, default `128`; set `96` on GCE)*: controls whether the unikernel accepts inbound IPv6 traffic on the exact DHCPv6 `/128` (`128`, default for hermetic/QEMU builds) or across GCE's full delegated `/96` block (`96`).
- **Optional reverse-proxy / CDN origin hardening** (leave unset when exposing `uws-origin` directly to browsers on TCP `:443`):
  - `UWS_ORIGIN_VERIFY_TOKEN_SECRET` (preferred, Secret Manager secret ID in `UWS_SECRETS_PROJECT` / `UWS_GCP_PROJECT`) or `UWS_ORIGIN_VERIFY_TOKEN`: 64-byte printable ASCII shared secret (`openssl rand -hex 32`) verified in constant time via `X-Origin-Verify`.
  - `infra/*.auto.tfvars.json` (gitignored): set `https_source_cidrs` (and optionally `ping_source_cidrs`) to your proxy/CDN's edge IPv4 and/or IPv6 CIDR list; OpenTofu automatically partitions IPv4 and IPv6 CIDRs into separate GCE firewall rules (`uws-allow-https-*`, `uws-allow-https-v6-*`, `uws-allow-icmp`, `uws-allow-icmpv6`).
  - `UWS_WATCHDOG_PROBE_HOSTNAME`: hostname for `uws-watchdog` to probe every 15 minutes over verified HTTPS (e.g., `example.com` or your proxy hostname; note that Cloud Run egress probes are IPv4-only, so IPv6-only origins without a dual-stack front-end rely on Guest Attributes monitoring or a dual-stack proxy probe hostname).
- **OpenTofu client-side state encryption passphrase**:
  - OpenTofu encrypts all remote state and plans client-side with AES-GCM (`infra/versions.tf`). Keep this passphrase outside the GCP project holding the state bucket.
  - On **macOS**, `infra/bootstrap.sh` automatically generates and stores `uws-tofu-state-passphrase` in Keychain (back it up in your password manager).
  - On **Linux / CI**, generate a passphrase once (`openssl rand -base64 33`), store it in your password manager, and export `UWS_STATE_PASSPHRASE` in your environment.

---

## 3. First-Time Bootstrap & Deployment

1. **Bootstrap the encrypted OpenTofu state bucket, Gen 2 Cloud Functions staging bucket, and initialize OpenTofu**:
   ```sh
   infra/bootstrap.sh
   infra/tofu.sh init
   ```
2. **Build, verify, sign, and deploy**:
   ```sh
   scripts/deploy.sh
   ```
   `scripts/deploy.sh` runs the full pipeline automatically:
   - Builds the static site (`UWS_SITE` markdown source, defaulting to `examples/lorem`, or pre-built HTML via `UWS_SITE_DIR`), runs the post-link `BOOTX64.EFI` M1, M2, and M3 verification gates, signs `BOOTX64.EFI` for UEFI Secure Boot (`build/uws-secure-boot-db.der`), and packages `build/uws-gce-image.tar.gz`.
   - Runs `infra/tofu.sh apply` to provision the dual-stack VPC, partitioned IPv4/IPv6 firewall rules (`https_source_cidrs`, defaulting to `["0.0.0.0/0", "::/0"]` unless overridden by `infra/*.auto.tfvars.json`), `uws-budget-guard`, Secret Manager (`uws-tls`, `uws-acme-account`), `uws-cert-renewer`, `uws-watchdog`, and the Shielded `e2-micro` VM (`uws-origin`).
   - On first run (when `uws-tls` has no secret version yet), publishes an immediate tick to `uws-renewer-ticks` so `uws-cert-renewer` issues a Let's Encrypt P-384 `UWSTLS02` bundle via DNS-01, stores it in Secret Manager, and resets `uws-origin` to load it at boot.
   - Waits for `uws-origin` Guest Attributes (`uws/heartbeat`, `uws/tls_not_after`, `uws/git_rev`) and verifies live HTTPS serving.
3. **Point public DNS**:
   - **Direct exposure**: point your domain's `A` record to `infra/tofu.sh output -raw origin_external_ip` (when `enable_public_ipv4 = true`) and/or your `AAAA` record to `infra/tofu.sh output -raw origin_external_ipv6` (when `enable_ipv6 = true`).
   - **Behind a reverse proxy / CDN**: point your proxy/CDN origin at `https://<origin_external_ip>` or `https://[<origin_external_ipv6>]` with TLS SNI / `Host: <UWS_DOMAIN>`, strict origin TLS verification enabled, and `X-Origin-Verify` set if configured (ensure `https_source_cidrs` includes the proxy's IPv6 edge CIDRs before switching origin fetch to IPv6), then point your domain's DNS records at the proxy/CDN.
   - **Ephemeral IP note**: `uws-origin` uses ephemeral external IPv4/IPv6 addresses by default, so recreating the VM changes `origin_external_ip` / `origin_external_ipv6`. After a recreate, update your DNS `A`/`AAAA` records or proxy origin (or attach a reserved static external IP).

> **Local QEMU builds (`UWS_GCP_PROJECT` unset):** Running `cargo xtask image --release`, `scripts/test-qemu-{http,https}.sh`, or `scripts/bench-https.sh` without `UWS_GCP_PROJECT` writes `build/disk.raw` only and skips creating `build/uws-gce-image.tar.gz`. Real GCE image builds (`UWS_GCP_PROJECT` set) fail closed if `UWS_DOMAIN` is unset/`example.com` or `UWS_ORIGIN_VERIFY_TOKEN` equals the public QEMU test dummy token.

---

## 4. Updating Site Content or Kernel Code

Point `UWS_SITE` at a Markdown site source directory (compiled into HTML by `uws-site-build`, defaulting to `examples/lorem`), or point `UWS_SITE_DIR` at a pre-built static HTML directory (skipping `uws-site-build` and packing directly with `uws-content-gen`), then re-run:

```sh
# Markdown site source (compiled by uws-site-build):
UWS_SITE=/path/to/your/markdown-site scripts/deploy.sh

# Or pre-built static HTML directory (packed directly by uws-content-gen):
UWS_SITE_DIR=/path/to/your/html-dir scripts/deploy.sh
```

Because `uws-tls` already holds an active `UWSTLS02` certificate bundle in Secret Manager, redeployments do **not** hit Let's Encrypt — the new `uws-origin` VM loads the existing certificate bundle from Secret Manager on boot in ~2 seconds.

---

## 5. Day-2 Operations, Monitoring & Recovery

### Automated Certificate Renewal (`uws-cert-renewer`)
- Cloud Scheduler triggers `uws-cert-renewer` daily at `06:07 UTC` (`uws-renewer-schedule`, staggered away from the 15-minute `uws-watchdog` ticks).
- The renewer checks ACME Renewal Information (ARI) and remaining validity (`<= 30` days fallback). When renewal is due, it completes DNS-01 against `UWS_DNS_ZONE`, validates 6 pre-upload invariants on the new `UWSTLS02` bundle, adds a new Secret Manager version to `uws-tls`, resets `uws-origin`, and verifies `uws/tls_not_after` updated via Guest Attributes.
- **Secret Manager version pruning & Always Free cap (6 active versions):** Because `uws-cert-renewer` only adds new versions and intentionally does not hold version-destruction permissions, superseded P-384 private keys in `uws-tls` will accumulate indefinitely unless pruned. During deployment or routine maintenance, destroy historical versions older than 6 months or `N-2` (`gcloud secrets versions destroy <OLD_VER> --secret="${UWS_TLS_SECRET:-uws-tls}" --project="$UWS_GCP_PROJECT"`) both to limit retained key history and to stay within GCP Secret Manager's Always Free tier (6 active secret versions across a project, including `uws-acme-account` and `uws-tls`).
- **Force an immediate renewal manually**:
  ```sh
  set -a; source .uws.env; set +a
  gcloud pubsub topics publish uws-renewer-ticks \
    --project "$UWS_GCP_PROJECT" \
    --attribute=uws-force-renew=1 \
    --message='{}'
  gcloud logging read 'resource.labels.service_name="uws-cert-renewer"' \
    --project "$UWS_GCP_PROJECT" --limit=20 \
    --format='value(timestamp,severity,jsonPayload.message)'
  ```

### Health Monitoring (`uws-watchdog`)
- During boot sync, `uws-origin` first writes Guest Attributes `uws/status=booting` and `uws/git_rev` (with no heartbeat yet) before fetching the `UWSTLS02` bundle from Secret Manager, and transitions to `uws/status=booted` alongside the initial `uws/heartbeat` and `uws/tls_not_after` only after `validate_and_install_p384_sm_bundle` succeeds. Thereafter it updates `uws/heartbeat` every 120 seconds.
- Every 15 minutes, `uws-watchdog` enforces the `uws/status=booting` -> `uws/status=booted` transition (treating missing status or `status != "booted"` past the 180s initial-boot grace window as unhealthy so Secret Manager boot-sync reboot loops are detected even when `UWS_WATCHDOG_PROBE_HOSTNAME` is unset), verifies `uws/heartbeat` freshness (`<= 600` s), checks `uws/tls_not_after` expiry, optionally performs a cache-bypassing HTTPS origin probe (`UWS_WATCHDOG_PROBE_HOSTNAME`, never following `3xx` redirects), and resets `uws-origin` if a `RUNNING` instance is wedged (never starting a stopped VM so `uws-budget-guard` cannot be overridden). Note that `uws-watchdog`'s soft-reset backoff counter lives in container RAM under `min_instance_count = 0`, so cold starts reset the counter and may issue a fresh soft reset on the next 15-minute tick.
- **Inspect live Guest Attributes and serial console** (never prints secret material):
  ```sh
  set -a; source .uws.env; set +a
  gcloud compute instances get-guest-attributes uws-origin \
    --zone="${UWS_GCP_ZONE:-us-central1-a}" --project="$UWS_GCP_PROJECT" --query-path="uws/"
  gcloud compute instances get-serial-port-output uws-origin \
    --zone="${UWS_GCP_ZONE:-us-central1-a}" --project="$UWS_GCP_PROJECT" | grep "^uws" | tail -n 25
  ```

### Certificate or Image Rollback
- **Roll back to a previous Secret Manager `UWSTLS02` version** (re-add the prior version as the newest enabled version so `versions/latest:access` resolves to it, then reset `uws-origin`):
  ```sh
  set -a; source .uws.env; set +a
  gcloud secrets versions access <PREV_VERSION> --secret="${UWS_TLS_SECRET:-uws-tls}" --project="$UWS_GCP_PROJECT" \
    | gcloud secrets versions add "${UWS_TLS_SECRET:-uws-tls}" --data-file=- --project="$UWS_GCP_PROJECT"
  gcloud compute instances reset uws-origin --zone="${UWS_GCP_ZONE:-us-central1-a}" --project="$UWS_GCP_PROJECT"
  ```
- **Budget-guard Pub/Sub attribute validation (`uws-budget-guard`):** `infra/guard.tf` automatically wires `UWS_EXPECTED_BILLING_ACCOUNT_ID` and `UWS_EXPECTED_BUDGET_ID` onto `uws-budget-guard` so incoming message `attributes` (`billingAccountId` and `budgetId`, normalized across bare UUID or full resource name) are validated strictly against the expected account and budget (mismatched events log `ERROR` and take no action). `monthly_budget` is validated `> 0` in OpenTofu, and alerts with `budgetAmount <= 0` and positive `costAmount` log `ERROR` and fail closed.
- **Local Python unit tests:** `budget-guard` and `watchdog` unit tests run with stdlib Python; for `renewer` tests, install its pinned dependencies first: `pip install -r infra/functions/renewer/requirements.txt`.
- **Recover after a `uws-budget-guard` stop**: raise `monthly_budget` in `infra/variables.tf` (or wait for the new billing month), run `infra/tofu.sh apply` to re-enable `uws-*` firewall rules, and start the stopped VM:
  ```sh
  set -a; source .uws.env; set +a
  infra/tofu.sh apply
  gcloud compute instances start uws-origin \
    --zone="${UWS_GCP_ZONE:-us-central1-a}" --project="$UWS_GCP_PROJECT"
  ```
