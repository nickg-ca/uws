#!/usr/bin/env bash
# Configure Debian 13 + nginx baseline on a benchmark Spot VM to serve the exact
# same static corpus from tmpfs over TLS 1.3 (X25519MLKEM768 + ECDSA P-384).
set -euo pipefail

WORKERS="${1:-1}"
SNI="${2:-bench.uws.internal}"
CORPUS_TAR="${3:-/tmp/bench-corpus.tar.gz}"

export DEBIAN_FRONTEND=noninteractive
sudo apt-get update -qq
sudo apt-get install -y -qq nginx openssl gzip

sudo mkdir -p /var/www/bench /etc/nginx/certs
if ! mountpoint -q /var/www/bench; then
  sudo mount -t tmpfs -o size=64m tmpfs /var/www/bench
fi
sudo rm -rf /var/www/bench/*
sudo tar -xzf "$CORPUS_TAR" -C /var/www/bench

# Pre-compress text/web assets (.gz) so nginx serves pre-compressed bytes via
# `gzip_static on` identically to uws's pre-compressed `.rdata` table.
sudo find /var/www/bench -type f \
  \( -name '*.html' -o -name '*.css' -o -name '*.js' -o -name '*.xml' -o -name '*.svg' -o -name '*.wasm' \) \
  -exec sh -c 'gzip -9 -k -f "$1"' _ {} \;

# Generate an ECDSA P-384 self-signed certificate matching uws's P-384 server cert.
if [[ ! -f /etc/nginx/certs/bench.key ]]; then
  sudo openssl ecparam -name secp384r1 -genkey -noout -out /etc/nginx/certs/bench.key
  sudo openssl req -new -x509 -key /etc/nginx/certs/bench.key \
    -out /etc/nginx/certs/bench.crt -days 30 -subj "/CN=${SNI}"
fi

sudo tee /etc/nginx/nginx.conf >/dev/null <<EOF
worker_processes ${WORKERS};
worker_rlimit_nofile 65535;
pid /run/nginx.pid;

events {
    worker_connections 4096;
    multi_accept on;
}

http {
    include /etc/nginx/mime.types;
    default_type application/octet-stream;

    access_log off;
    error_log /var/log/nginx/error.log crit;

    sendfile on;
    tcp_nopush off;
    tcp_nodelay on;
    keepalive_timeout 65s;
    keepalive_requests 1000000;

    gzip off;
    gzip_static on;

    server {
        listen 443 ssl;
        server_name ${SNI} _;

        ssl_certificate /etc/nginx/certs/bench.crt;
        ssl_certificate_key /etc/nginx/certs/bench.key;
        ssl_protocols TLSv1.3;
        ssl_ecdh_curve X25519MLKEM768:X25519;
        ssl_conf_command Ciphersuites TLS_CHACHA20_POLY1305_SHA256:TLS_AES_128_GCM_SHA256;
        ssl_prefer_server_ciphers on;
        ssl_session_tickets on;
        ssl_session_cache shared:SSL:10m;
        ssl_session_timeout 6h;

        root /var/www/bench;
        index index.html;

        location / {
            try_files \$uri \$uri/ =404;
        }
    }
}
EOF

sudo nginx -t
sudo systemctl restart nginx

echo "=== nginx host info (workers=${WORKERS}) ==="
uname -a
openssl version
nginx -v 2>&1
lscpu | grep -E "Model name|CPU\(s\):|Flags" | head -n 4
free -m
