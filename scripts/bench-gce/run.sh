#!/usr/bin/env bash
# Turnkey, self-cleaning GCE Spot benchmark harness comparing `uws` (symmetric
# 2-core SMP + Buddy Striping + Stitched Bulk AEAD, plus `--features pod-vault`)
# head-to-head against Debian 13 + `nginx` (1 worker & 2 workers) on matched
# Intel Ice Lake (`n2-standard-2`) and AMD EPYC Rome (`e2-micro`) Spot VMs.
#
# Required environment variables (zero personal project/bucket defaults):
#   UWS_BENCH_PROJECT   Your GCP project ID
#   UWS_BENCH_BUCKET    A scratch GCS bucket in your project (tarballs are deleted immediately after GCE image import)
#
# Usage:
#   UWS_BENCH_PROJECT=my-gcp-project UWS_BENCH_BUCKET=my-scratch-bucket ./scripts/bench-gce/run.sh [options]
#
# Options:
#   --with-nginx        Also provision & benchmark matched Debian 13 + nginx (1w & 2w) Spot VMs
#   --skip-pod-vault    Skip building & benchmarking the optional `--pod-vault` image
#   --skip-build        Reuse existing tarballs in `--out-dir`
#   --no-teardown       Leave Spot VMs up (still auto-deleted at 45m by GCE `--max-run-duration=45m`)
#   --out-dir=DIR       Directory for generated corpus, tarballs, JSONL, and report (default: build/bench-gce)
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"

PROJECT="${UWS_BENCH_PROJECT:-}"
BUCKET="${UWS_BENCH_BUCKET:-}"
REGION="${UWS_BENCH_REGION:-us-central1}"
ZONE="${UWS_BENCH_ZONE:-us-central1-a}"
SNI="${UWS_BENCH_SNI:-bench.uws.internal}"
N2_DUR="${UWS_BENCH_N2_DUR:-4}"
MICRO_DUR="${UWS_BENCH_MICRO_DUR:-4}"
WARMUP="${UWS_BENCH_WARMUP:-1}"
OUT_DIR="${UWS_BENCH_OUT_DIR:-$REPO/build/bench-gce}"

WITH_NGINX=0
WITH_POD_VAULT=1
SKIP_BUILD=0
NO_TEARDOWN=0

usage() {
  sed -n '2,21p' "$0" | sed 's/^# \{0,1\}//'
}

for arg in "$@"; do
  case "$arg" in
    --with-nginx) WITH_NGINX=1 ;;
    --skip-pod-vault) WITH_POD_VAULT=0 ;;
    --skip-build) SKIP_BUILD=1 ;;
    --no-teardown) NO_TEARDOWN=1 ;;
    --out-dir=*) OUT_DIR="${arg#--out-dir=}" ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $arg" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [[ -z "$PROJECT" || -z "$BUCKET" ]]; then
  echo "ERROR: both UWS_BENCH_PROJECT and UWS_BENCH_BUCKET must be set." >&2
  echo "Example:" >&2
  echo "  UWS_BENCH_PROJECT=my-gcp-project UWS_BENCH_BUCKET=my-scratch-bucket ./scripts/bench-gce/run.sh --with-nginx" >&2
  exit 2
fi

export UWS_BENCH_PROJECT="$PROJECT"
export UWS_BENCH_BUCKET="$BUCKET"
export UWS_BENCH_REGION="$REGION"
export UWS_BENCH_ZONE="$ZONE"
export UWS_BENCH_SNI="$SNI"

mkdir -p "$OUT_DIR"
RESULTS="$OUT_DIR/bench_results.jsonl"
META="$OUT_DIR/bench_meta.txt"
REPORT_MD="$OUT_DIR/bench_report.md"
TAR_S123="$OUT_DIR/uws-bench-image-s123.tar.gz"
TAR_PV="$OUT_DIR/uws-bench-image-podvault.tar.gz"
CORPUS_TAR="$OUT_DIR/bench-corpus.tar.gz"

cleanup() {
  local rc=$?
  if [[ "$NO_TEARDOWN" -eq 0 ]]; then
    echo "=== [trap EXIT] Tearing down temporary bench-* GCP resources ==="
    bash "$HERE/teardown.sh" || true
  else
    echo "=== [trap EXIT] --no-teardown set; run ./scripts/bench-gce/teardown.sh when finished ==="
  fi
  exit "$rc"
}
trap cleanup EXIT

SITE_DIR="${UWS_BENCH_SITE_DIR:-}"
if [[ -z "$SITE_DIR" ]]; then
  SITE_DIR="$OUT_DIR/corpus"
  echo "=== Generating deterministic 42-file static benchmark corpus at $SITE_DIR ==="
  python3 "$HERE/gen_corpus.py" "$SITE_DIR"
  PATH_SMALL="${UWS_BENCH_PATH_SMALL:-/small.html}"
  PATH_100K="${UWS_BENCH_PATH_100K:-/assets/100k.png}"
  PATH_770K="${UWS_BENCH_PATH_770K:-/assets/770k.png}"
else
  PATH_SMALL="${UWS_BENCH_PATH_SMALL:?set UWS_BENCH_PATH_SMALL when using custom UWS_BENCH_SITE_DIR}"
  PATH_100K="${UWS_BENCH_PATH_100K:?set UWS_BENCH_PATH_100K when using custom UWS_BENCH_SITE_DIR}"
  PATH_770K="${UWS_BENCH_PATH_770K:?set UWS_BENCH_PATH_770K when using custom UWS_BENCH_SITE_DIR}"
fi

if [[ "$WITH_NGINX" -eq 1 ]]; then
  tar -C "$SITE_DIR" -czf "$CORPUS_TAR" .
fi

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  echo "=== Building & M1/M2/M3-verifying symmetric SMP BOOTX64.EFI ==="
  (
    cd "$REPO"
    env \
      -u UWS_GCP_PROJECT \
      -u UWS_DOMAIN \
      -u UWS_ORIGIN_VERIFY_TOKEN \
      -u UWS_ORIGIN_VERIFY_TOKEN_SECRET \
      -u UWS_SECRETS_PROJECT \
      -u UWS_TLS_SECRET \
      -u UWS_ACME_HOST \
      UWS_ENV_FILE=/dev/null \
      UWS_SITE_DIR="$SITE_DIR" \
      cargo xtask image --release
  )
  python3 "$HERE/pack_gce_tar_gz.py" "$REPO/build/esp/EFI/BOOT/BOOTX64.EFI" "$TAR_S123"

  if [[ "$WITH_POD_VAULT" -eq 1 ]]; then
    echo "=== Building & M1/M2/M3-verifying --pod-vault BOOTX64.EFI ==="
    (
      cd "$REPO"
      env \
        -u UWS_GCP_PROJECT \
        -u UWS_DOMAIN \
        -u UWS_ORIGIN_VERIFY_TOKEN \
        -u UWS_ORIGIN_VERIFY_TOKEN_SECRET \
        -u UWS_SECRETS_PROJECT \
        -u UWS_TLS_SECRET \
        -u UWS_ACME_HOST \
        UWS_ENV_FILE=/dev/null \
        UWS_SITE_DIR="$SITE_DIR" \
        cargo xtask image --release --pod-vault
    )
    python3 "$HERE/pack_gce_tar_gz.py" "$REPO/build/esp/EFI/BOOT/BOOTX64.EFI" "$TAR_PV"
  fi
fi

upload_and_register() {
  local tar="$1" gcs="$2" img="$3"
  echo "=== Importing $img via $gcs ==="
  gcloud storage cp "$tar" "$gcs" --project="$PROJECT" --quiet
  gcloud compute images delete "$img" --project="$PROJECT" --quiet >/dev/null 2>&1 || true
  gcloud compute images create "$img" \
    --project="$PROJECT" \
    --source-uri="$gcs" \
    --guest-os-features=UEFI_COMPATIBLE \
    --quiet
  gcloud storage rm "$gcs" --quiet
}

upload_and_register "$TAR_S123" "gs://${BUCKET}/uws-bench-tmp/uws-bench-image-s123.tar.gz" "uws-bench-s123-tmp"
if [[ "$WITH_POD_VAULT" -eq 1 ]]; then
  upload_and_register "$TAR_PV" "gs://${BUCKET}/uws-bench-tmp/uws-bench-image-podvault.tar.gz" "uws-bench-podvault-tmp"
fi

: > "$RESULTS"
: > "$META"

echo "=== Creating isolated VPC bench-net (10.241.0.0/24 in $ZONE) ==="
if ! gcloud compute networks describe bench-net --project="$PROJECT" >/dev/null 2>&1; then
  gcloud compute networks create bench-net --project="$PROJECT" --subnet-mode=custom --quiet
fi
if ! gcloud compute networks subnets describe bench-subnet --project="$PROJECT" --region="$REGION" >/dev/null 2>&1; then
  gcloud compute networks subnets create bench-subnet \
    --project="$PROJECT" --network=bench-net --region="$REGION" --range=10.241.0.0/24 --quiet
fi
if ! gcloud compute firewall-rules describe bench-allow-internal --project="$PROJECT" >/dev/null 2>&1; then
  gcloud compute firewall-rules create bench-allow-internal \
    --project="$PROJECT" --network=bench-net --direction=INGRESS --action=ALLOW \
    --rules=tcp,udp,icmp --source-ranges=10.241.0.0/24 --quiet
fi
if ! gcloud compute firewall-rules describe bench-allow-ssh-iap --project="$PROJECT" >/dev/null 2>&1; then
  gcloud compute firewall-rules create bench-allow-ssh-iap \
    --project="$PROJECT" --network=bench-net --direction=INGRESS --action=ALLOW \
    --rules=tcp:22 --source-ranges=35.235.240.0/20 --quiet
fi

EXPECTED_VMS=3
echo "=== Creating Spot VMs (45m max-run-duration auto-delete safety fuse) ==="
gcloud compute instances create bench-loadgen \
  --project="$PROJECT" --zone="$ZONE" \
  --machine-type=n2-standard-4 --min-cpu-platform="Intel Ice Lake" \
  --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration=45m \
  --image-family=debian-13 --image-project=debian-cloud \
  --boot-disk-size=10GB --boot-disk-type=pd-standard \
  --network-interface=subnet=bench-subnet,private-network-ip=10.241.0.10,nic-type=VIRTIO_NET,address= \
  --no-service-account --no-scopes --quiet --async

gcloud compute instances create bench-uws-n2 \
  --project="$PROJECT" --zone="$ZONE" \
  --machine-type=n2-standard-2 --min-cpu-platform="Intel Ice Lake" \
  --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration=45m \
  --image=uws-bench-s123-tmp --boot-disk-size=10GB --boot-disk-type=pd-standard \
  --network-interface=subnet=bench-subnet,private-network-ip=10.241.0.21,nic-type=VIRTIO_NET,no-address \
  --no-service-account --no-scopes --no-shielded-secure-boot --quiet --async

if [[ "$WITH_POD_VAULT" -eq 1 ]]; then
  EXPECTED_VMS=$((EXPECTED_VMS + 2))
  gcloud compute instances create bench-uws-n2-pv \
    --project="$PROJECT" --zone="$ZONE" \
    --machine-type=n2-standard-2 --min-cpu-platform="Intel Ice Lake" \
    --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration=45m \
    --image=uws-bench-podvault-tmp --boot-disk-size=10GB --boot-disk-type=pd-standard \
    --network-interface=subnet=bench-subnet,private-network-ip=10.241.0.22,nic-type=VIRTIO_NET,no-address \
    --no-service-account --no-scopes --no-shielded-secure-boot --quiet --async

  gcloud compute instances create bench-uws-micro-pv \
    --project="$PROJECT" --zone="$ZONE" \
    --machine-type=e2-micro \
    --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration=45m \
    --image=uws-bench-podvault-tmp --boot-disk-size=10GB --boot-disk-type=pd-standard \
    --network-interface=subnet=bench-subnet,private-network-ip=10.241.0.32,nic-type=VIRTIO_NET,no-address \
    --no-service-account --no-scopes --no-shielded-secure-boot --quiet --async
fi

if [[ "$WITH_NGINX" -eq 1 ]]; then
  EXPECTED_VMS=$((EXPECTED_VMS + 2))
  gcloud compute instances create bench-nginx-n2 \
    --project="$PROJECT" --zone="$ZONE" \
    --machine-type=n2-standard-2 --min-cpu-platform="Intel Ice Lake" \
    --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration=45m \
    --image-family=debian-13 --image-project=debian-cloud \
    --boot-disk-size=10GB --boot-disk-type=pd-standard \
    --network-interface=subnet=bench-subnet,private-network-ip=10.241.0.23,nic-type=VIRTIO_NET,address= \
    --no-service-account --no-scopes --quiet --async

  gcloud compute instances create bench-nginx-micro \
    --project="$PROJECT" --zone="$ZONE" \
    --machine-type=e2-micro \
    --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration=45m \
    --image-family=debian-13 --image-project=debian-cloud \
    --boot-disk-size=10GB --boot-disk-type=pd-standard \
    --network-interface=subnet=bench-subnet,private-network-ip=10.241.0.33,nic-type=VIRTIO_NET,address= \
    --no-service-account --no-scopes --quiet --async
fi

gcloud compute instances create bench-uws-micro \
  --project="$PROJECT" --zone="$ZONE" \
  --machine-type=e2-micro \
  --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration=45m \
  --image=uws-bench-s123-tmp --boot-disk-size=10GB --boot-disk-type=pd-standard \
  --network-interface=subnet=bench-subnet,private-network-ip=10.241.0.31,nic-type=VIRTIO_NET,no-address \
  --no-service-account --no-scopes --no-shielded-secure-boot --quiet

for _ in $(seq 1 45); do
  running="$(gcloud compute instances list \
    --project="$PROJECT" \
    --filter="name~'^bench-(loadgen|uws-n2|uws-n2-pv|uws-micro|uws-micro-pv|nginx-n2|nginx-micro)$' AND status=RUNNING" \
    --format="value(name)" | wc -l | tr -d ' ')"
  [[ "$running" -eq "$EXPECTED_VMS" ]] && break
  sleep 2
done

ssh_vm() {
  local inst="$1"
  shift
  gcloud compute ssh "$inst" --project="$PROJECT" --zone="$ZONE" --tunnel-through-iap --quiet --command="$*"
}

wait_ssh() {
  local inst="$1"
  for _ in $(seq 1 45); do
    if ssh_vm "$inst" "true" >/dev/null 2>&1; then
      return 0
    fi
    sleep 2
  done
  echo "ERROR: SSH to $inst timed out" >&2
  return 1
}

wait_ssh bench-loadgen

UWS_VMS=(bench-uws-n2 bench-uws-micro)
UWS_IPS=(10.241.0.21 10.241.0.31)
if [[ "$WITH_POD_VAULT" -eq 1 ]]; then
  UWS_VMS=(bench-uws-n2 bench-uws-n2-pv bench-uws-micro bench-uws-micro-pv)
  UWS_IPS=(10.241.0.21 10.241.0.22 10.241.0.31 10.241.0.32)
fi

for vm in "${UWS_VMS[@]}"; do
  raw=""
  for _ in $(seq 1 30); do
    raw="$(gcloud compute instances get-serial-port-output "$vm" --project="$PROJECT" --zone="$ZONE" 2>/dev/null || true)"
    if grep -Eq "uws: SMP:|uws: PANIC:|uws: FATAL:|uws: CPU EXCEPTION" <<<"$raw"; then
      break
    fi
    sleep 2
  done
  {
    echo "=== ${vm} serial ==="
    grep -Ei "uws:|FATAL|PANIC|CPU EXCEPTION" <<<"$raw" | grep -Ev "^uws:   /" | tail -n 50 || true
  } | tee -a "$META"
done

if [[ "$WITH_NGINX" -eq 1 ]]; then
  for nvm in bench-nginx-n2 bench-nginx-micro; do
    wait_ssh "$nvm"
    gcloud compute scp --project="$PROJECT" --zone="$ZONE" --tunnel-through-iap --quiet \
      "$CORPUS_TAR" "$HERE/setup_nginx.sh" "${nvm}:/tmp/"
    ssh_vm "$nvm" "bash /tmp/setup_nginx.sh 1 '$SNI' /tmp/bench-corpus.tar.gz" | tee -a "$META"
  done
fi

gcloud compute scp --project="$PROJECT" --zone="$ZONE" --tunnel-through-iap --quiet \
  "$HERE/tls_bench.c" "$HERE/driver.sh" bench-loadgen:/tmp/

ssh_vm bench-loadgen "
  set -euo pipefail
  export DEBIAN_FRONTEND=noninteractive
  sudo apt-get update -qq
  sudo apt-get install -y -qq gcc libssl-dev wrk curl
  gcc -O3 -pthread /tmp/tls_bench.c -lssl -lcrypto -o /tmp/tls_bench
  chmod +x /tmp/driver.sh
  openssl version
  for ip in ${UWS_IPS[*]}; do
    echo \"sanity probe target=\$ip\"
    /tmp/tls_bench --host \"\$ip\" --port 443 --sni '$SNI' --mode keepalive --conns 1 --warmup 0 --duration 1 --path /index.html --group X25519MLKEM768 --cipher TLS_CHACHA20_POLY1305_SHA256
  done
" | tee -a "$META"

REMOTE_ENV="UWS_BENCH_SNI='$SNI' UWS_BENCH_PATH_SMALL='$PATH_SMALL' UWS_BENCH_PATH_100K='$PATH_100K' UWS_BENCH_PATH_770K='$PATH_770K'"

echo "=== Benchmarking uws-n2-s123 (n2-standard-2, 2c SMP) ==="
ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh n2-full uws-n2-s123 10.241.0.21 ${N2_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"
ssh_vm bench-loadgen "wrk -t4 -c64 -d6s --latency -H 'Host: ${SNI}' https://10.241.0.21/index.html" | tee -a "$META"

if [[ "$WITH_POD_VAULT" -eq 1 ]]; then
  echo "=== Benchmarking uws-n2-pv (n2-standard-2, --pod-vault) ==="
  ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh n2-pv uws-n2-pv 10.241.0.22 ${N2_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"
  ssh_vm bench-loadgen "wrk -t4 -c64 -d6s --latency -H 'Host: ${SNI}' https://10.241.0.22/index.html" | tee -a "$META"
fi

echo "=== Benchmarking uws-micro-s123 (e2-micro, 2c SMP) ==="
ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh micro-13 uws-micro-s123 10.241.0.31 ${MICRO_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"

if [[ "$WITH_POD_VAULT" -eq 1 ]]; then
  echo "=== Benchmarking uws-micro-pv (e2-micro, --pod-vault) ==="
  ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh micro-13 uws-micro-pv 10.241.0.32 ${MICRO_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"
fi

if [[ "$WITH_NGINX" -eq 1 ]]; then
  echo "=== Benchmarking nginx-n2-1w (1 worker) ==="
  ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh n2-full nginx-n2-1w 10.241.0.23 ${N2_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"
  ssh_vm bench-nginx-n2 "bash /tmp/setup_nginx.sh 2 '$SNI' /tmp/bench-corpus.tar.gz" >>"$META"
  echo "=== Benchmarking nginx-n2-2w (2 workers) ==="
  ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh n2-full nginx-n2-2w 10.241.0.23 ${N2_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"

  echo "=== Benchmarking nginx-micro-1w (1 worker) ==="
  ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh micro-13 nginx-micro-1w 10.241.0.33 ${MICRO_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"
  ssh_vm bench-nginx-micro "bash /tmp/setup_nginx.sh 2 '$SNI' /tmp/bench-corpus.tar.gz" >>"$META"
  echo "=== Benchmarking nginx-micro-2w (2 workers) ==="
  ssh_vm bench-loadgen "$REMOTE_ENV /tmp/driver.sh micro-13 nginx-micro-2w 10.241.0.33 ${MICRO_DUR} ${WARMUP}" 2>>"$META" | tee -a "$RESULTS"
fi

python3 "$HERE/report.py" "$RESULTS" | tee "$REPORT_MD"
echo "=== Wrote JSONL results to $RESULTS and Markdown report to $REPORT_MD ==="
