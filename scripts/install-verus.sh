#!/usr/bin/env bash
# Install the pinned Verus release into .tools/verus.
# Keep VERUS_VERSION in sync with the `vstd` version in Cargo.toml and the
# Rust toolchain in rust-toolchain.toml (Verus prints the toolchain it needs).
set -euo pipefail

VERUS_VERSION="0.2026.11.02.8bf68ee"

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
dest="$root/.tools/verus"

case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    platform="arm64-macos"
    expected_sha256="${UWS_VERUS_SHA256:-3086974d1afebf8b9f6fee2939b626486a12248c0dab528b9262ea652b863326}"
    ;;
  Darwin-x86_64)
    platform="x86-macos"
    expected_sha256="${UWS_VERUS_SHA256:-c43dc9bac0a35a7551ffd56c838abe6145b85867b50506200631eccf221acd2e}"
    ;;
  Linux-x86_64)
    platform="x86-linux"
    expected_sha256="${UWS_VERUS_SHA256:-f3a0119292df8855e4435da8130bee1873b0e6a60c306accf81a08ea687bba3c}"
    ;;
  Linux-aarch64)
    platform="arm64-linux"
    expected_sha256="${UWS_VERUS_SHA256:-bc28850dd5efd1679a4cf4ffd3309921c3523c69fa4757079e5d12d4122d400d}"
    ;;
  *) echo "unsupported platform: $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    echo "error: neither sha256sum nor shasum found to verify Verus archive" >&2
    exit 1
  fi
}

if [[ -x "$dest/verus" ]] && "$dest/verus" --version 2>/dev/null | grep -q "$VERUS_VERSION"; then
  echo "verus $VERUS_VERSION already installed in $dest"
  exit 0
fi

if [[ -z "$expected_sha256" ]]; then
  echo "error: no pinned SHA-256 configured for ${platform}; populate the verified release digest for verus-${VERUS_VERSION}-${platform}.zip in scripts/install-verus.sh or set UWS_VERUS_SHA256" >&2
  exit 1
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
url="https://github.com/verus-lang/verus/releases/download/release%2F${VERUS_VERSION}/verus-${VERUS_VERSION}-${platform}.zip"
echo "downloading $url"
curl -fsSL -o "$tmp/verus.zip" "$url"

actual_sha256="$(sha256_file "$tmp/verus.zip")"
if [[ "$actual_sha256" != "$expected_sha256" ]]; then
  echo "error: SHA-256 mismatch for verus-${VERUS_VERSION}-${platform}.zip" >&2
  echo "  expected: $expected_sha256" >&2
  echo "  actual:   $actual_sha256" >&2
  exit 1
fi
echo "verified SHA-256: $actual_sha256"

unzip -q "$tmp/verus.zip" -d "$tmp"
rm -rf "$dest"
mkdir -p "$(dirname "$dest")"
mv "$tmp/verus-${platform}" "$dest"
if [[ "$(uname -s)" == Darwin ]]; then
  "$dest/macos_allow_gatekeeper.sh" >/dev/null 2>&1 || true
fi
"$dest/verus" --version
