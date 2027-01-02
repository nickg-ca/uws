#!/usr/bin/env python3
"""
End-to-end QEMU test harness for boot-time Secret Manager `UWSTLS02` sync,
hybrid `X25519MLKEM768` TLS 1.3, and fail-closed boot recovery
(`local-stub-endpoints` feature -> SNI `uws.test`).

Runs 9 isolated QEMU unikernel boots over a userspace virtual Ethernet switch
connected via an OS-preconnected `socket.socketpair(AF_UNIX, SOCK_STREAM)` and
QEMU `-netdev socket,id=n0,fd=<fd>` (avoiding any bind/listen/accept/connect
handshake race or Unix path/sandbox restriction):
  A. Valid `UWSTLS02` boot sync -> metadata guest attributes (`uws/git_rev`),
     heartbeat, outbound + inbound `X25519MLKEM768` (plus `X25519` fallback,
     multi-segment ClientHello, bad ML-KEM encapsulation key -> alert 47), and
     `X-Origin-Verify` HTTPS 200/403/400 checks
  B. Transient Secret Manager 500 -> exponential backoff retry -> recovery ->
     HTTPS 200 OK
  C. Missing bundle (Secret Manager 404) -> 4 retries -> fail-closed reset
  D. Corrupt `UWSTLS02` bundle -> 4 retries -> fail-closed reset
  E. Staging-CA `UWSTLS02` bundle on production kernel -> fail-closed refusal,
     4 retries -> clean reset
  F. Outbound `X25519`-only fallback -> `UWSTLS02` boot sync -> HTTPS 200 OK
  G. Dual-stack IPv6 serving: RS -> RA, stateful DHCPv6 (SOLICIT -> ADVERTISE
     -> REQUEST -> REPLY), NDP (DAD NS -> Override-only NA, multicast NS ->
     Solicited|Override NA, unicast NUD NS -> Solicited|Override NA), ICMPv6
     Echo Request/Reply, and TCPv6 + TLS 1.3 + HTTP/1.1 keep-alive on both
     link-local (`fe80::...`) and leased global unicast (`2001:db8:1::10`)
  H. SMP multi-core serving (`-smp 2`, `mq=on,vectors=6`): SIPI AP bring-up,
     runtime Verus `verify_smp_arenas_isolated_exec` (`CR3 isolation verified,
     ARENA locked R--`), TLS 1.3 `X-Origin-Verify` HTTPS 200/403/400, and
     TLS 1.3 session-ticket resumption (deterministic 6h epoch STEK + SYN cookies)
  I. `--features pod-vault` (`-smp 2`, `mq=on,vectors=6`): hardware-MMU pod
     key-vault privilege separation (Core 0 frontend vault-unmapped, Core 1
     pod-vault NIC-unmapped, `verify_pod_vault_isolated_exec`), full TLS 1.3
     `X25519MLKEM768` + ECDSA P-384 (`REQ_KIND_TLS13_HS`), `ClientFinished` +
     `NewSessionTicket` (`REQ_KIND_SEAL_NST`), `X-Origin-Verify` 200/403/400,
     pipelined keep-alive bulk record striping (`REQ_KIND_SEAL_APP_RECORD`),
     and TLS 1.3 session resumption
"""

from __future__ import annotations

import argparse
import base64
from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import ipaddress
import json
import os
import select
import shutil
import socket
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Callable


REPO_ROOT = Path(__file__).resolve().parent.parent

ORIGIN_VERIFY_TOKEN = (
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
)
DOMAIN = "example.com"
GCP_PROJECT = "stub-project"
TLS_SECRET = "uws-tls-stub"
DNS_ZONE = "stub-zone"
GIT_REV = "e2etest000000"

GUEST_IP = bytes([10, 0, 2, 15])
ROUTER_IP = bytes([10, 0, 2, 2])
NETMASK = bytes([255, 255, 255, 0])
METADATA_IP = bytes([169, 254, 169, 254])
STUB_HTTPS_IP = bytes([10, 0, 2, 20])
CLIENT_IP = bytes([10, 0, 2, 99])

ROUTER_MAC = bytes([0x02, 0x00, 0x00, 0x00, 0x00, 0x02])
CLIENT_MAC = bytes([0x02, 0x00, 0x00, 0x00, 0x00, 0x99])
BCAST_MAC = bytes([0xFF] * 6)

# IPv6 Scenario 7 constants
ROUTER_LL_IP6 = ipaddress.IPv6Address("fe80::1").packed
LEASED_IP6 = ipaddress.IPv6Address("2001:db8:1::10").packed
CLIENT_GLOBAL_IP6 = ipaddress.IPv6Address("2001:db8:2::99").packed
UNSPEC_IP6 = b"\x00" * 16
ALL_NODES_IP6 = ipaddress.IPv6Address("ff02::1").packed
ALL_ROUTERS_IP6 = ipaddress.IPv6Address("ff02::2").packed
ALL_DHCP_IP6 = ipaddress.IPv6Address("ff02::1:2").packed
MAC_ALL_NODES_MCAST = bytes([0x33, 0x33, 0x00, 0x00, 0x00, 0x01])
MAC_ALL_ROUTERS_MCAST = bytes([0x33, 0x33, 0x00, 0x00, 0x00, 0x02])
MAC_ALL_DHCP_MCAST = bytes([0x33, 0x33, 0x00, 0x01, 0x00, 0x02])
DHCPV6_SERVER_DUID = bytes.fromhex("00030001") + ROUTER_MAC

ICMPV6_ECHO_REQUEST = 128
ICMPV6_ECHO_REPLY = 129
ICMPV6_RS = 133
ICMPV6_RA = 134
ICMPV6_NS = 135
ICMPV6_NA = 136
NDP_OPT_SLLA = 1
NDP_OPT_TLLA = 2
NDP_FLAG_SOLICITED = 0x4000_0000
NDP_FLAG_OVERRIDE = 0x2000_0000

DHCPV6_SOLICIT = 1
DHCPV6_ADVERTISE = 2
DHCPV6_REQUEST = 3
DHCPV6_RENEW = 5
DHCPV6_REBIND = 6
DHCPV6_REPLY = 7
DHCPV6_OPT_CLIENTID = 1
DHCPV6_OPT_SERVERID = 2
DHCPV6_OPT_IA_NA = 3
DHCPV6_OPT_IAADDR = 5
DHCPV6_OPT_ELAPSED_TIME = 8
DHCPV6_OPT_STATUS_CODE = 13
DHCPV6_IAID = 1

SPKI_P256_PREFIX = bytes.fromhex(
    "3059301306072a8648ce3d020106082a8648ce3d030107034200"
)
SEC1_P256_ALG = bytes.fromhex("a00a06082a8648ce3d030107")
SPKI_P384_PREFIX = bytes.fromhex(
    "3076301006072a8648ce3d020106052b81040022036200"
)
SEC1_P384_ALG = bytes.fromhex("a00706052b81040022")


# ---------------------------------------------------------------------------
# Base64url, ASN.1 DER, and OpenSSL 3 Helpers
# ---------------------------------------------------------------------------


def b64url_encode(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def b64url_decode(s: str) -> bytes:
    pad = "=" * ((4 - (len(s) % 4)) % 4)
    return base64.urlsafe_b64decode(s + pad)


def find_openssl3() -> str:
    candidates = [
        "/opt/homebrew/opt/openssl@3/bin/openssl",
        "/usr/local/opt/openssl@3/bin/openssl",
        shutil.which("openssl") or "",
    ]
    for c in candidates:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            out = subprocess.check_output([c, "version"], text=True).strip()
            if out.startswith("OpenSSL 3."):
                return c
    raise RuntimeError("OpenSSL 3 CLI not found (install openssl@3)")


def find_ovmf() -> Path:
    env_ovmf = os.environ.get("UWS_OVMF")
    candidates = ([env_ovmf] if env_ovmf else []) + [
        "/opt/homebrew/share/qemu/edk2-x86_64-code.fd",
        "/usr/local/share/qemu/edk2-x86_64-code.fd",
        "/usr/share/OVMF/OVMF_CODE.fd",
        "/usr/share/OVMF/OVMF_CODE_4M.fd",
        "/usr/share/edk2/x64/OVMF_CODE.fd",
        "/usr/share/qemu/edk2-x86_64-code.fd",
    ]
    for c in candidates:
        p = Path(c)
        if p.is_file():
            return p
    raise RuntimeError("OVMF firmware not found; set UWS_OVMF")


def der_read_tl(buf: bytes, off: int) -> tuple[int, int, int]:
    tag = buf[off]
    lbyte = buf[off + 1]
    if lbyte < 0x80:
        return tag, lbyte, off + 2
    num = lbyte & 0x7F
    length = int.from_bytes(buf[off + 2 : off + 2 + num], "big")
    return tag, length, off + 2 + num


def der_encode_int(raw: bytes) -> bytes:
    stripped = raw.lstrip(b"\x00") or b"\x00"
    if stripped[0] & 0x80:
        stripped = b"\x00" + stripped
    return bytes([0x02, len(stripped)]) + stripped


def der_encode_ecdsa_sig(sig_raw_64: bytes) -> bytes:
    assert len(sig_raw_64) == 64
    r_der = der_encode_int(sig_raw_64[:32])
    s_der = der_encode_int(sig_raw_64[32:])
    body = r_der + s_der
    return bytes([0x30, len(body)]) + body


def der_to_pem(label: str, der: bytes) -> str:
    b64 = base64.encodebytes(der).decode("ascii")
    return f"-----BEGIN {label}-----\n{b64}-----END {label}-----\n"


def run_openssl(
    openssl_bin: str, args: list[str], stdin_bytes: bytes | None = None
) -> bytes:
    proc = subprocess.run(
        [openssl_bin, *args],
        input=stdin_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"openssl {' '.join(args)} failed ({proc.returncode}): "
            f"{proc.stderr.decode(errors='replace')}"
        )
    return proc.stdout


def extract_p256_key_parts(openssl_bin: str, key_pem: bytes) -> tuple[bytes, bytes]:
    """Return (priv_scalar_32, pub_uncompressed_65) from an EC P-256 PEM private key."""
    sec1_der = run_openssl(
        openssl_bin, ["ec", "-inform", "PEM", "-outform", "DER"], key_pem
    )
    tag, _, pos = der_read_tl(sec1_der, 0)
    assert tag == 0x30
    vtag, vlen, vpos = der_read_tl(sec1_der, pos)
    assert vtag == 0x02
    ptag, plen, ppos = der_read_tl(sec1_der, vpos + vlen)
    assert ptag == 0x04
    priv_raw = sec1_der[ppos : ppos + plen]
    assert len(priv_raw) <= 32
    priv32 = priv_raw.rjust(32, b"\x00")

    spki_der = run_openssl(
        openssl_bin, ["ec", "-inform", "PEM", "-pubout", "-outform", "DER"], key_pem
    )
    assert len(spki_der) == 91 and spki_der[:26] == SPKI_P256_PREFIX
    pub65 = spki_der[26:]
    assert pub65[0] == 0x04
    return priv32, pub65


def build_sec1_der_from_parts(priv32: bytes, pub65: bytes) -> bytes:
    assert len(priv32) == 32 and len(pub65) == 65 and pub65[0] == 0x04
    body = (
        b"\x02\x01\x01"
        + b"\x04\x20"
        + priv32
        + SEC1_P256_ALG
        + b"\xa1\x44\x03\x42\x00"
        + pub65
    )
    assert len(body) == 119
    return b"\x30\x77" + body


def cert_not_after_unix(openssl_bin: str, cert_pem: bytes) -> int:
    out = run_openssl(
        openssl_bin, ["x509", "-inform", "PEM", "-noout", "-enddate"], cert_pem
    ).decode("ascii")
    line = out.strip()
    assert line.startswith("notAfter="), f"unexpected enddate: {line}"
    dt = datetime.strptime(line[len("notAfter=") :], "%b %d %H:%M:%S %Y %Z")
    return int(dt.replace(tzinfo=timezone.utc).timestamp())


def cert_subject_cn(openssl_bin: str, cert_der: bytes) -> str:
    out = run_openssl(
        openssl_bin, ["x509", "-inform", "DER", "-noout", "-subject"], cert_der
    ).decode("utf-8")
    return out.strip()


def verify_es256_signature(
    openssl_bin: str, pub_x: bytes, pub_y: bytes, signing_input: bytes, sig_raw: bytes
) -> None:
    assert len(pub_x) == 32 and len(pub_y) == 32 and len(sig_raw) == 64
    spki = SPKI_P256_PREFIX + b"\x04" + pub_x + pub_y
    pub_pem = der_to_pem("PUBLIC KEY", spki).encode("ascii")
    sig_der = der_encode_ecdsa_sig(sig_raw)
    with tempfile.TemporaryDirectory(prefix="uws-sig-") as td:
        pub_p = Path(td) / "pub.pem"
        sig_p = Path(td) / "sig.der"
        pub_p.write_bytes(pub_pem)
        sig_p.write_bytes(sig_der)
        proc = subprocess.run(
            [
                openssl_bin,
                "dgst",
                "-sha256",
                "-verify",
                str(pub_p),
                "-signature",
                str(sig_p),
            ],
            input=signing_input,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if proc.returncode != 0:
            raise AssertionError(
                f"ES256 JWS signature verification failed: "
                f"{proc.stderr.decode(errors='replace')}"
            )


def verify_priv_matches_cert_and_key(
    openssl_bin: str, priv32: bytes, cert_der: bytes, expected_pub65: bytes | None = None
) -> None:
    spki = run_openssl(
        openssl_bin, ["x509", "-inform", "DER", "-pubkey", "-noout"], cert_der
    )
    spki_der = run_openssl(
        openssl_bin, ["pkey", "-pubin", "-inform", "PEM", "-outform", "DER"], spki
    )
    assert len(spki_der) == 91 and spki_der[:26] == SPKI_P256_PREFIX
    pub65 = spki_der[26:]
    if expected_pub65 is not None:
        assert pub65 == expected_pub65, "cert public key mismatch"
    sec1_der = build_sec1_der_from_parts(priv32, pub65)
    run_openssl(openssl_bin, ["ec", "-inform", "DER", "-check", "-noout"], sec1_der)
    # Also perform a real sign/verify roundtrip against the cert's SPKI
    with tempfile.TemporaryDirectory(prefix="uws-kv-") as td:
        key_p = Path(td) / "k.der"
        pub_p = Path(td) / "pub.pem"
        sig_p = Path(td) / "sig.der"
        key_p.write_bytes(sec1_der)
        pub_p.write_bytes(spki)
        challenge = b"uws-e2e-priv-cert-roundtrip-check"
        sig = run_openssl(
            openssl_bin,
            ["dgst", "-sha256", "-sign", str(key_p), "-keyform", "DER"],
            challenge,
        )
        sig_p.write_bytes(sig)
        run_openssl(
            openssl_bin,
            ["dgst", "-sha256", "-verify", str(pub_p), "-signature", str(sig_p)],
            challenge,
        )


def der_encode_ecdsa_sig_p384(sig_raw_96: bytes) -> bytes:
    assert len(sig_raw_96) == 96
    r_der = der_encode_int(sig_raw_96[:48])
    s_der = der_encode_int(sig_raw_96[48:])
    body = r_der + s_der
    if len(body) < 128:
        return bytes([0x30, len(body)]) + body
    return bytes([0x30, 0x81, len(body)]) + body


def extract_p384_key_parts(openssl_bin: str, key_pem: bytes) -> tuple[bytes, bytes]:
    """Return (priv_scalar_48, pub_uncompressed_97) from an EC P-384 PEM private key."""
    sec1_der = run_openssl(
        openssl_bin, ["ec", "-inform", "PEM", "-outform", "DER"], key_pem
    )
    tag, _, pos = der_read_tl(sec1_der, 0)
    assert tag == 0x30
    vtag, vlen, vpos = der_read_tl(sec1_der, pos)
    assert vtag == 0x02
    ptag, plen, ppos = der_read_tl(sec1_der, vpos + vlen)
    assert ptag == 0x04
    priv_raw = sec1_der[ppos : ppos + plen]
    assert len(priv_raw) <= 48
    priv48 = priv_raw.rjust(48, b"\x00")

    spki_der = run_openssl(
        openssl_bin, ["ec", "-inform", "PEM", "-pubout", "-outform", "DER"], key_pem
    )
    assert len(spki_der) == 120 and spki_der[:23] == SPKI_P384_PREFIX
    pub97 = spki_der[23:]
    assert pub97[0] == 0x04
    return priv48, pub97


def build_sec1_der_p384_from_parts(priv48: bytes, pub97: bytes) -> bytes:
    assert len(priv48) == 48 and len(pub97) == 97 and pub97[0] == 0x04
    body = (
        b"\x02\x01\x01"
        + b"\x04\x30"
        + priv48
        + SEC1_P384_ALG
        + b"\xa1\x64\x03\x62\x00"
        + pub97
    )
    assert len(body) == 164
    return b"\x30\x81\xa4" + body


def verify_es384_signature(
    openssl_bin: str, pub_x: bytes, pub_y: bytes, signing_input: bytes, sig_raw: bytes
) -> None:
    assert len(pub_x) == 48 and len(pub_y) == 48 and len(sig_raw) == 96
    spki = SPKI_P384_PREFIX + b"\x04" + pub_x + pub_y
    pub_pem = der_to_pem("PUBLIC KEY", spki).encode("ascii")
    sig_der = der_encode_ecdsa_sig_p384(sig_raw)
    with tempfile.TemporaryDirectory(prefix="uws-sig384-") as td:
        pub_p = Path(td) / "pub.pem"
        sig_p = Path(td) / "sig.der"
        pub_p.write_bytes(pub_pem)
        sig_p.write_bytes(sig_der)
        proc = subprocess.run(
            [
                openssl_bin,
                "dgst",
                "-sha384",
                "-verify",
                str(pub_p),
                "-signature",
                str(sig_p),
            ],
            input=signing_input,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if proc.returncode != 0:
            raise AssertionError(
                f"ES384 JWS signature verification failed: "
                f"{proc.stderr.decode(errors='replace')}"
            )


def verify_p384_priv_matches_cert_and_key(
    openssl_bin: str, priv48: bytes, cert_der: bytes, expected_pub97: bytes | None = None
) -> None:
    spki = run_openssl(
        openssl_bin, ["x509", "-inform", "DER", "-pubkey", "-noout"], cert_der
    )
    spki_der = run_openssl(
        openssl_bin, ["pkey", "-pubin", "-inform", "PEM", "-outform", "DER"], spki
    )
    assert len(spki_der) == 120 and spki_der[:23] == SPKI_P384_PREFIX
    pub97 = spki_der[23:]
    if expected_pub97 is not None:
        assert pub97 == expected_pub97, "cert P-384 public key mismatch"
    sec1_der = build_sec1_der_p384_from_parts(priv48, pub97)
    run_openssl(openssl_bin, ["ec", "-inform", "DER", "-check", "-noout"], sec1_der)
    with tempfile.TemporaryDirectory(prefix="uws-kv384-") as td:
        key_p = Path(td) / "k.der"
        pub_p = Path(td) / "pub.pem"
        sig_p = Path(td) / "sig.der"
        key_p.write_bytes(sec1_der)
        pub_p.write_bytes(spki)
        challenge = b"uws-e2e-p384-priv-cert-roundtrip-check"
        sig = run_openssl(
            openssl_bin,
            ["dgst", "-sha384", "-sign", str(key_p), "-keyform", "DER"],
            challenge,
        )
        sig_p.write_bytes(sig)
        run_openssl(
            openssl_bin,
            ["dgst", "-sha384", "-verify", str(pub_p), "-signature", str(sig_p)],
            challenge,
        )


def verify_p384_acct_priv_matches_pub(
    openssl_bin: str, priv48: bytes, pub_x: bytes, pub_y: bytes
) -> None:
    pub97 = b"\x04" + pub_x + pub_y
    sec1_der = build_sec1_der_p384_from_parts(priv48, pub97)
    run_openssl(openssl_bin, ["ec", "-inform", "DER", "-check", "-noout"], sec1_der)


def verify_acct_priv_matches_pub(
    openssl_bin: str, priv32: bytes, pub_x: bytes, pub_y: bytes
) -> None:
    pub65 = b"\x04" + pub_x + pub_y
    sec1_der = build_sec1_der_from_parts(priv32, pub65)
    run_openssl(openssl_bin, ["ec", "-inform", "DER", "-check", "-noout"], sec1_der)


@dataclass
class PkiCert:
    key_pem: bytes
    priv32: bytes
    pub65: bytes
    cert_pem: bytes
    cert_der: bytes
    not_after_unix: int


def _generate_self_signed_x509(
    openssl_bin: str,
    work_dir: Path,
    name: str,
    cn: str,
    ext_section: str,
    days: int,
    curve: str = "prime256v1",
) -> PkiCert:
    key_pem = run_openssl(
        openssl_bin, ["ecparam", "-name", curve, "-genkey", "-noout"]
    )
    if curve == "secp384r1":
        priv, pub = extract_p384_key_parts(openssl_bin, key_pem)
    else:
        priv, pub = extract_p256_key_parts(openssl_bin, key_pem)
    key_path = work_dir / f"{name}.key"
    cnf_path = work_dir / f"{name}.cnf"
    crt_path = work_dir / f"{name}.crt"
    key_path.write_bytes(key_pem)
    cnf_path.write_text(
        f"[req]\nprompt = no\ndistinguished_name = dn\nx509_extensions = v3_ext\n"
        f"[dn]\nCN = {cn}\n[v3_ext]\n{ext_section}\n",
        encoding="ascii",
    )
    digest_flag = "-sha384" if curve == "secp384r1" else "-sha256"
    run_openssl(
        openssl_bin,
        [
            "req",
            "-new",
            "-x509",
            digest_flag,
            "-key",
            str(key_path),
            "-days",
            str(days),
            "-config",
            str(cnf_path),
            "-out",
            str(crt_path),
        ],
    )
    cert_pem = crt_path.read_bytes()
    cert_der = run_openssl(
        openssl_bin, ["x509", "-inform", "PEM", "-outform", "DER"], cert_pem
    )
    na = cert_not_after_unix(openssl_bin, cert_pem)
    return PkiCert(key_pem, priv, pub, cert_pem, cert_der, na)


def generate_self_signed_cert(
    openssl_bin: str,
    work_dir: Path,
    name: str,
    cn: str,
    san: str,
    days: int,
    curve: str = "secp384r1",
) -> PkiCert:
    ext = (
        "basicConstraints = critical, CA:FALSE\n"
        "keyUsage = critical, digitalSignature\n"
        "extendedKeyUsage = serverAuth\n"
        f"subjectAltName = DNS:{san}"
    )
    return _generate_self_signed_x509(
        openssl_bin, work_dir, name, cn, ext, days, curve=curve
    )


def generate_ca_cert(
    openssl_bin: str,
    work_dir: Path,
    name: str,
    cn: str,
    days: int = 3650,
    curve: str = "secp384r1",
) -> PkiCert:
    ext = (
        "basicConstraints = critical, CA:TRUE, pathlen:0\n"
        "keyUsage = critical, keyCertSign, cRLSign"
    )
    return _generate_self_signed_x509(
        openssl_bin, work_dir, name, cn, ext, days, curve=curve
    )


def _sign_csr_with_ca(
    openssl_bin: str,
    work_dir: Path,
    csr_path: Path,
    ca_crt_path: Path,
    ca_key_path: Path,
    out_prefix: str,
    days: int,
) -> tuple[bytes, bytes, int]:
    ext_path = work_dir / f"{out_prefix}.ext"
    crt_path = work_dir / f"{out_prefix}.crt"
    ext_path.write_text(
        "basicConstraints = critical, CA:FALSE\n"
        "keyUsage = critical, digitalSignature\n"
        "extendedKeyUsage = serverAuth\n",
        encoding="ascii",
    )
    run_openssl(
        openssl_bin,
        [
            "x509",
            "-req",
            "-sha384",
            "-in",
            str(csr_path),
            "-inform",
            "DER",
            "-CA",
            str(ca_crt_path),
            "-CAkey",
            str(ca_key_path),
            "-CAcreateserial",
            "-days",
            str(days),
            "-copy_extensions",
            "copy",
            "-extfile",
            str(ext_path),
            "-out",
            str(crt_path),
        ],
    )
    cert_pem = crt_path.read_bytes()
    cert_der = run_openssl(
        openssl_bin, ["x509", "-inform", "PEM", "-outform", "DER"], cert_pem
    )
    na = cert_not_after_unix(openssl_bin, cert_pem)
    return cert_pem, cert_der, na


def sign_leaf_cert_by_ca(
    openssl_bin: str,
    work_dir: Path,
    name: str,
    ca_crt_path: Path,
    ca_key_path: Path,
    cn: str,
    san: str,
    days: int,
    curve: str = "prime256v1",
) -> PkiCert:
    key_pem = run_openssl(
        openssl_bin, ["ecparam", "-name", curve, "-genkey", "-noout"]
    )
    if curve == "secp384r1":
        priv, pub = extract_p384_key_parts(openssl_bin, key_pem)
    else:
        priv, pub = extract_p256_key_parts(openssl_bin, key_pem)
    key_path = work_dir / f"{name}.key"
    csr_cnf = work_dir / f"{name}.csr.cnf"
    csr_path = work_dir / f"{name}.csr"
    key_path.write_bytes(key_pem)
    csr_cnf.write_text(
        f"[req]\nprompt = no\ndistinguished_name = dn\nreq_extensions = v3_req\n"
        f"[dn]\nCN = {cn}\n[v3_req]\nsubjectAltName = DNS:{san}\n",
        encoding="ascii",
    )
    run_openssl(
        openssl_bin,
        [
            "req",
            "-new",
            "-key",
            str(key_path),
            "-config",
            str(csr_cnf),
            "-outform",
            "DER",
            "-out",
            str(csr_path),
        ],
    )
    cert_pem, cert_der, na = _sign_csr_with_ca(
        openssl_bin, work_dir, csr_path, ca_crt_path, ca_key_path, name, days
    )
    return PkiCert(key_pem, priv, pub, cert_pem, cert_der, na)


def sign_leaf_cert_by_ca_p384(
    openssl_bin: str,
    work_dir: Path,
    name: str,
    ca_crt_path: Path,
    ca_key_path: Path,
    cn: str,
    san: str,
    days: int,
) -> PkiCert:
    return sign_leaf_cert_by_ca(
        openssl_bin, work_dir, name, ca_crt_path, ca_key_path, cn, san, days, curve="secp384r1"
    )


def verify_and_sign_csr_der(
    openssl_bin: str,
    work_dir: Path,
    csr_der: bytes,
    ca_crt_path: Path,
    ca_key_path: Path,
    expected_domain: str,
    days: int = 90,
) -> tuple[bytes, bytes, int]:
    """Verify PKCS#10 DER CSR signature & domain, then issue signed X.509v3 leaf cert."""
    csr_path = work_dir / "acme-req.csr"
    csr_path.write_bytes(csr_der)
    csr_text = run_openssl(
        openssl_bin,
        ["req", "-verify", "-inform", "DER", "-in", str(csr_path), "-noout", "-text"],
    ).decode("utf-8")
    assert f"CN={expected_domain}" in csr_text or f"CN = {expected_domain}" in csr_text, (
        f"CSR missing CN={expected_domain}:\n{csr_text}"
    )
    assert f"DNS:{expected_domain}" in csr_text, (
        f"CSR missing SAN DNS:{expected_domain}:\n{csr_text}"
    )
    assert "secp384r1" in csr_text or "P-384" in csr_text, (
        f"CSR is not P-384:\n{csr_text}"
    )
    assert "ecdsa-with-SHA384" in csr_text, (
        f"CSR signature algorithm is not ecdsa-with-SHA384:\n{csr_text}"
    )
    return _sign_csr_with_ca(
        openssl_bin, work_dir, csr_path, ca_crt_path, ca_key_path, "acme-leaf", days
    )


def encode_tls13_cert_entries(cert_ders: list[bytes]) -> bytes:
    parts = []
    for d in cert_ders:
        parts.append(len(d).to_bytes(3, "big"))
        parts.append(d)
        parts.append(b"\x00\x00")
    out = b"".join(parts)
    assert 1 <= len(out) <= 6144
    return out


def decode_tls13_cert_entries(entries: bytes) -> list[bytes]:
    certs = []
    pos = 0
    while pos < len(entries):
        assert pos + 3 <= len(entries)
        dlen = int.from_bytes(entries[pos : pos + 3], "big")
        pos += 3
        assert dlen > 0 and pos + dlen + 2 <= len(entries)
        certs.append(entries[pos : pos + dlen])
        pos += dlen
        ext_len = int.from_bytes(entries[pos : pos + 2], "big")
        pos += 2 + ext_len
    assert pos == len(entries) and len(certs) >= 1
    return certs


def encode_uwstls01(
    cert_priv32: bytes, acct_priv32: bytes, not_after_unix: int, cert_ders: list[bytes]
) -> bytes:
    assert len(cert_priv32) == 32 and len(acct_priv32) == 32
    entries = encode_tls13_cert_entries(cert_ders)
    return (
        b"UWSTLS01"
        + cert_priv32
        + acct_priv32
        + struct.pack(">QH", not_after_unix, len(entries))
        + entries
    )


def decode_uwstls01(bundle: bytes) -> dict:
    assert len(bundle) >= 83
    assert bundle[:8] == b"UWSTLS01", f"bad UWSTLS01 magic: {bundle[:8]!r}"
    cert_priv32 = bundle[8:40]
    acct_priv32 = bundle[40:72]
    not_after_unix, chain_len = struct.unpack(">QH", bundle[72:82])
    assert 1 <= chain_len <= 6144 and 82 + chain_len == len(bundle)
    entries = bundle[82:]
    return {
        "cert_priv32": cert_priv32,
        "acct_priv32": acct_priv32,
        "not_after_unix": not_after_unix,
        "certs": decode_tls13_cert_entries(entries),
    }


def encode_uwstls02(
    cert_priv48: bytes, acct_priv48: bytes, not_after_unix: int, cert_ders: list[bytes]
) -> bytes:
    assert len(cert_priv48) == 48 and len(acct_priv48) == 48
    entries = encode_tls13_cert_entries(cert_ders)
    return (
        b"UWSTLS02"
        + cert_priv48
        + acct_priv48
        + struct.pack(">QH", not_after_unix, len(entries))
        + entries
    )


def decode_uwstls02(bundle: bytes) -> dict:
    assert len(bundle) >= 115
    assert bundle[:8] == b"UWSTLS02", f"bad UWSTLS02 magic: {bundle[:8]!r}"
    cert_priv48 = bundle[8:56]
    acct_priv48 = bundle[56:104]
    not_after_unix, chain_len = struct.unpack(">QH", bundle[104:114])
    assert 1 <= chain_len <= 6144 and 114 + chain_len == len(bundle)
    entries = bundle[114:]
    return {
        "cert_priv48": cert_priv48,
        "acct_priv48": acct_priv48,
        "not_after_unix": not_after_unix,
        "certs": decode_tls13_cert_entries(entries),
    }


def jwk_thumbprint_p384_b64url(pub_x: bytes, pub_y: bytes) -> str:
    canonical = (
        f'{{"crv":"P-384","kty":"EC","x":"{b64url_encode(pub_x)}",'
        f'"y":"{b64url_encode(pub_y)}"}}'
    ).encode("ascii")
    return b64url_encode(hashlib.sha256(canonical).digest())


def jwk_thumbprint_b64url(pub_x: bytes, pub_y: bytes) -> str:
    canonical = (
        f'{{"crv":"P-256","kty":"EC","x":"{b64url_encode(pub_x)}",'
        f'"y":"{b64url_encode(pub_y)}"}}'
    ).encode("ascii")
    return b64url_encode(hashlib.sha256(canonical).digest())


def compute_dns01_txt(token: str, thumbprint: str) -> str:
    key_auth = f"{token}.{thumbprint}".encode("ascii")
    return b64url_encode(hashlib.sha256(key_auth).digest())


# ---------------------------------------------------------------------------
# Packet Checksums & Protocol Builders
# ---------------------------------------------------------------------------


def ones_complement_checksum(data: bytes) -> int:
    if len(data) % 2 == 1:
        data = data + b"\x00"
    total = 0
    for i in range(0, len(data), 2):
        total += (data[i] << 8) | data[i + 1]
    while total >> 16:
        total = (total & 0xFFFF) + (total >> 16)
    return (~total) & 0xFFFF


def transport_checksum(src_ip: bytes, dst_ip: bytes, proto: int, payload: bytes) -> int:
    pseudo = src_ip + dst_ip + struct.pack("!BBH", 0, proto, len(payload))
    return ones_complement_checksum(pseudo + payload)


def build_eth(dst_mac: bytes, src_mac: bytes, ethertype: int, payload: bytes) -> bytes:
    return dst_mac + src_mac + struct.pack("!H", ethertype) + payload


def build_ipv4(
    src_ip: bytes, dst_ip: bytes, proto: int, payload: bytes, ip_id: int = 1
) -> bytes:
    total_len = 20 + len(payload)
    hdr_no_csum = struct.pack(
        "!BBHHHBBH4s4s",
        0x45,
        0,
        total_len,
        ip_id & 0xFFFF,
        0x4000,
        64,
        proto,
        0,
        src_ip,
        dst_ip,
    )
    csum = ones_complement_checksum(hdr_no_csum)
    hdr = hdr_no_csum[:10] + struct.pack("!H", csum) + hdr_no_csum[12:]
    return hdr + payload


def build_udp_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    src_port: int,
    dst_port: int,
    payload: bytes,
    ip_id: int = 1,
) -> bytes:
    udp_len = 8 + len(payload)
    udp_no_csum = struct.pack("!HHHH", src_port, dst_port, udp_len, 0) + payload
    csum = transport_checksum(src_ip, dst_ip, 17, udp_no_csum)
    if csum == 0:
        csum = 0xFFFF
    udp = udp_no_csum[:6] + struct.pack("!H", csum) + payload
    return build_eth(dst_mac, src_mac, 0x0800, build_ipv4(src_ip, dst_ip, 17, udp, ip_id))


def build_tcp_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    src_port: int,
    dst_port: int,
    seq: int,
    ack: int,
    flags: int,
    payload: bytes = b"",
    window: int = 32768,
    mss: int | None = None,
    ip_id: int = 1,
) -> bytes:
    opts = struct.pack("!BBH", 2, 4, mss) if mss is not None else b""
    hdr_words = (20 + len(opts)) // 4
    tcp_no_csum = (
        struct.pack(
            "!HHIIBBHHH",
            src_port,
            dst_port,
            seq & 0xFFFFFFFF,
            ack & 0xFFFFFFFF,
            hdr_words << 4,
            flags,
            window,
            0,
            0,
        )
        + opts
        + payload
    )
    csum = transport_checksum(src_ip, dst_ip, 6, tcp_no_csum)
    tcp = tcp_no_csum[:16] + struct.pack("!H", csum) + tcp_no_csum[18:]
    return build_eth(dst_mac, src_mac, 0x0800, build_ipv4(src_ip, dst_ip, 6, tcp, ip_id))


def seq_lt(a: int, b: int) -> bool:
    return ((a - b) & 0xFFFFFFFF) > 0x80000000


# ---------------------------------------------------------------------------
# IPv6 / ICMPv6 / NDP / DHCPv6 Wire Helpers (RFC 8200, RFC 4861, RFC 8415)
# ---------------------------------------------------------------------------


def derive_eui64_link_local(mac: bytes) -> bytes:
    assert len(mac) == 6
    return bytes(
        [
            0xFE,
            0x80,
            0,
            0,
            0,
            0,
            0,
            0,
            mac[0] ^ 0x02,
            mac[1],
            mac[2],
            0xFF,
            0xFE,
            mac[3],
            mac[4],
            mac[5],
        ]
    )


def solicited_node_multicast(target: bytes) -> bytes:
    assert len(target) == 16
    return bytes(
        [0xFF, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xFF, target[13], target[14], target[15]]
    )


def solicited_node_mcast_mac(target: bytes) -> bytes:
    assert len(target) == 16
    return bytes([0x33, 0x33, 0xFF, target[13], target[14], target[15]])


def transport_checksum_v6(
    src_ip: bytes, dst_ip: bytes, next_header: int, payload: bytes
) -> int:
    assert len(src_ip) == 16 and len(dst_ip) == 16
    pseudo = src_ip + dst_ip + struct.pack("!I3xB", len(payload), next_header)
    return ones_complement_checksum(pseudo + payload)


def build_ipv6(
    src_ip: bytes,
    dst_ip: bytes,
    next_header: int,
    payload: bytes,
    hop_limit: int = 64,
) -> bytes:
    assert len(src_ip) == 16 and len(dst_ip) == 16
    hdr = (
        struct.pack("!IHBB", 0x60000000, len(payload), next_header, hop_limit)
        + src_ip
        + dst_ip
    )
    return hdr + payload


def build_udp_ipv6_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    src_port: int,
    dst_port: int,
    payload: bytes,
    hop_limit: int = 64,
) -> bytes:
    udp_len = 8 + len(payload)
    udp_no_csum = struct.pack("!HHHH", src_port, dst_port, udp_len, 0) + payload
    csum = transport_checksum_v6(src_ip, dst_ip, 17, udp_no_csum)
    if csum == 0:
        csum = 0xFFFF
    udp = udp_no_csum[:6] + struct.pack("!H", csum) + payload
    return build_eth(dst_mac, src_mac, 0x86DD, build_ipv6(src_ip, dst_ip, 17, udp, hop_limit))


def build_tcp_ipv6_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    src_port: int,
    dst_port: int,
    seq: int,
    ack: int,
    flags: int,
    payload: bytes = b"",
    window: int = 32768,
    mss: int | None = None,
    hop_limit: int = 64,
) -> bytes:
    opts = struct.pack("!BBH", 2, 4, mss) if mss is not None else b""
    hdr_words = (20 + len(opts)) // 4
    tcp_no_csum = (
        struct.pack(
            "!HHIIBBHHH",
            src_port,
            dst_port,
            seq & 0xFFFFFFFF,
            ack & 0xFFFFFFFF,
            hdr_words << 4,
            flags,
            window,
            0,
            0,
        )
        + opts
        + payload
    )
    csum = transport_checksum_v6(src_ip, dst_ip, 6, tcp_no_csum)
    tcp = tcp_no_csum[:16] + struct.pack("!H", csum) + tcp_no_csum[18:]
    return build_eth(dst_mac, src_mac, 0x86DD, build_ipv6(src_ip, dst_ip, 6, tcp, hop_limit))


def build_icmpv6_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    itype: int,
    code: int,
    body: bytes,
    hop_limit: int = 255,
) -> bytes:
    icmp_no_csum = struct.pack("!BBH", itype, code, 0) + body
    csum = transport_checksum_v6(src_ip, dst_ip, 58, icmp_no_csum)
    icmp = struct.pack("!BBH", itype, code, csum) + body
    return build_eth(dst_mac, src_mac, 0x86DD, build_ipv6(src_ip, dst_ip, 58, icmp, hop_limit))


def build_ndp_ra_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    slla_mac: bytes,
    router_lifetime: int = 1800,
) -> bytes:
    # Cur Hop Limit=64, Flags=0x80 (M=1 managed stateful DHCPv6), Router Lifetime, Reachable=0, Retrans=0
    body = struct.pack("!BBHII", 64, 0x80, router_lifetime, 0, 0)
    opt_slla = struct.pack("!BB", NDP_OPT_SLLA, 1) + slla_mac
    return build_icmpv6_frame(
        dst_mac, src_mac, src_ip, dst_ip, ICMPV6_RA, 0, body + opt_slla, hop_limit=255
    )


def build_ndp_ns_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    target_ip: bytes,
    slla_mac: bytes | None = None,
) -> bytes:
    assert len(target_ip) == 16
    body = b"\x00\x00\x00\x00" + target_ip
    if slla_mac is not None:
        assert len(slla_mac) == 6
        body += struct.pack("!BB", NDP_OPT_SLLA, 1) + slla_mac
    return build_icmpv6_frame(
        dst_mac, src_mac, src_ip, dst_ip, ICMPV6_NS, 0, body, hop_limit=255
    )


def build_icmpv6_echo_request_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    echo_id: int,
    echo_seq: int,
    data: bytes,
) -> bytes:
    body = struct.pack("!HH", echo_id, echo_seq) + data
    return build_icmpv6_frame(
        dst_mac, src_mac, src_ip, dst_ip, ICMPV6_ECHO_REQUEST, 0, body, hop_limit=64
    )


def build_dhcpv6_reply_frame(
    dst_mac: bytes,
    src_mac: bytes,
    src_ip: bytes,
    dst_ip: bytes,
    msg_type: int,
    xid: bytes,
    client_mac: bytes,
    server_duid: bytes,
    ia_addr: bytes,
    preferred_secs: int = 3600,
    valid_secs: int = 7200,
    t1_secs: int = 1800,
    t2_secs: int = 2880,
) -> bytes:
    assert len(xid) == 3 and len(client_mac) == 6 and len(ia_addr) == 16
    client_duid = struct.pack("!HH", 3, 1) + client_mac
    opt_clientid = struct.pack("!HH", DHCPV6_OPT_CLIENTID, len(client_duid)) + client_duid
    opt_serverid = struct.pack("!HH", DHCPV6_OPT_SERVERID, len(server_duid)) + server_duid
    opt_status = struct.pack("!HHH", DHCPV6_OPT_STATUS_CODE, 2, 0)
    iaaddr_val = ia_addr + struct.pack("!II", preferred_secs, valid_secs) + opt_status
    opt_iaaddr = struct.pack("!HH", DHCPV6_OPT_IAADDR, len(iaaddr_val)) + iaaddr_val
    ia_na_val = struct.pack("!III", DHCPV6_IAID, t1_secs, t2_secs) + opt_iaaddr
    opt_ia_na = struct.pack("!HH", DHCPV6_OPT_IA_NA, len(ia_na_val)) + ia_na_val
    dhcp = bytes([msg_type]) + xid + opt_clientid + opt_serverid + opt_ia_na
    return build_udp_ipv6_frame(
        dst_mac, src_mac, src_ip, dst_ip, 547, 546, dhcp, hop_limit=64
    )


def parse_dhcpv6_client_msg(payload: bytes) -> dict[str, object] | None:
    if len(payload) < 4:
        return None
    msg_type = payload[0]
    xid = payload[1:4]
    off = 4
    client_duid = b""
    server_duid = b""
    has_elapsed = False
    iaid = None
    ia_addr = None
    while off + 4 <= len(payload):
        code, olen = struct.unpack("!HH", payload[off : off + 4])
        voff = off + 4
        if voff + olen > len(payload):
            return None
        val = payload[voff : voff + olen]
        if code == DHCPV6_OPT_CLIENTID:
            client_duid = val
        elif code == DHCPV6_OPT_SERVERID:
            server_duid = val
        elif code == DHCPV6_OPT_ELAPSED_TIME and olen == 2:
            has_elapsed = True
        elif code == DHCPV6_OPT_IA_NA and olen >= 12:
            iaid = struct.unpack("!I", val[:4])[0]
            ioff = 12
            while ioff + 4 <= len(val):
                icode, ilen = struct.unpack("!HH", val[ioff : ioff + 4])
                ivoff = ioff + 4
                if ivoff + ilen > len(val):
                    return None
                if icode == DHCPV6_OPT_IAADDR and ilen >= 24:
                    ia_addr = val[ivoff : ivoff + 16]
                ioff = ivoff + ilen
        off = voff + olen
    return {
        "msg_type": msg_type,
        "xid": xid,
        "client_duid": client_duid,
        "server_duid": server_duid,
        "has_elapsed_time": has_elapsed,
        "iaid": iaid,
        "ia_addr": ia_addr,
    }


def parse_http_response_end(buf: bytes) -> int | None:
    """Return end offset of the first complete HTTP/1.1 response in `buf` (via Content-Length)."""
    hdr_end = buf.find(b"\r\n\r\n")
    if hdr_end < 0:
        return None
    cl = 0
    for ln in buf[:hdr_end].split(b"\r\n")[1:]:
        if b":" in ln:
            k, v = ln.split(b":", 1)
            if k.decode("ascii", errors="replace").strip().lower() == "content-length":
                cl = int(v.decode("ascii", errors="replace").strip())
                break
    total = hdr_end + 4 + cl
    if len(buf) < total:
        return None
    return total


def verify_na_frame(
    frame: bytes,
    expected_dst_mac: bytes,
    expected_src_mac: bytes,
    expected_src_ip: bytes,
    expected_dst_ip: bytes,
    expected_target: bytes,
    expected_flags: int,
    expected_tlla: bytes,
) -> None:
    assert len(frame) >= 86, f"NA frame too short: {len(frame)}"
    dst_mac = frame[0:6]
    src_mac = frame[6:12]
    ethertype = struct.unpack("!H", frame[12:14])[0]
    assert ethertype == 0x86DD, f"expected IPv6 ethertype, got {ethertype:#x}"
    assert dst_mac == expected_dst_mac, f"NA dst_mac {dst_mac.hex()} != {expected_dst_mac.hex()}"
    assert src_mac == expected_src_mac, f"NA src_mac {src_mac.hex()} != {expected_src_mac.hex()}"
    ip = frame[14:]
    assert (ip[0] >> 4) == 6
    plen = struct.unpack("!H", ip[4:6])[0]
    nxt = ip[6]
    hlim = ip[7]
    src_ip = ip[8:24]
    dst_ip = ip[24:40]
    icmp = ip[40 : 40 + plen]
    assert nxt == 58 and hlim == 255, f"NA next={nxt} hop_limit={hlim}"
    assert src_ip == expected_src_ip, f"NA src_ip {src_ip.hex()} != {expected_src_ip.hex()}"
    assert dst_ip == expected_dst_ip, f"NA dst_ip {dst_ip.hex()} != {expected_dst_ip.hex()}"
    assert transport_checksum_v6(src_ip, dst_ip, 58, icmp) == 0, "NA ICMPv6 checksum invalid"
    itype, code, _, flags = struct.unpack("!BBHI", icmp[:8])
    assert itype == ICMPV6_NA and code == 0, f"unexpected ICMPv6 type={itype} code={code}"
    assert flags == expected_flags, f"NA flags {flags:#x} != {expected_flags:#x}"
    target = icmp[8:24]
    assert target == expected_target, f"NA target {target.hex()} != {expected_target.hex()}"
    assert len(icmp) >= 32 and icmp[24] == NDP_OPT_TLLA and icmp[25] == 1, (
        f"NA missing valid TLLA option: {icmp[24:].hex()}"
    )
    tlla = icmp[26:32]
    assert tlla == expected_tlla, f"NA TLLA {tlla.hex()} != {expected_tlla.hex()}"


# ---------------------------------------------------------------------------
# HTTP/1.1 Parsing & Formatting
# ---------------------------------------------------------------------------


@dataclass
class HttpRequest:
    method: str
    path: str
    headers: dict[str, str]
    body: bytes


def try_parse_http_request(buf: bytes) -> tuple[HttpRequest, int] | None:
    hdr_end = buf.find(b"\r\n\r\n")
    if hdr_end < 0:
        return None
    head_bytes = buf[:hdr_end]
    lines = head_bytes.split(b"\r\n")
    if not lines:
        return None
    req_line = lines[0].decode("ascii", errors="replace").split(" ")
    if len(req_line) < 2:
        return None
    method, path = req_line[0], req_line[1]
    headers: dict[str, str] = {}
    for ln in lines[1:]:
        if b":" in ln:
            k, v = ln.split(b":", 1)
            headers[k.decode("ascii").strip().lower()] = v.decode("ascii").strip()
    cl = int(headers.get("content-length", "0"))
    total_len = hdr_end + 4 + cl
    if len(buf) < total_len:
        return None
    body = buf[hdr_end + 4 : total_len]
    return HttpRequest(method, path, headers, body), total_len


def format_http_response(
    status: int,
    reason: str,
    headers: dict[str, str] | None = None,
    body: bytes = b"",
    is_head: bool = False,
) -> bytes:
    hdrs = dict(headers or {})
    hdrs.setdefault("Connection", "close")
    if not is_head or body:
        hdrs.setdefault("Content-Length", str(len(body)))
    else:
        hdrs.setdefault("Content-Length", "0")
    lines = [f"HTTP/1.1 {status} {reason}"]
    for k, v in hdrs.items():
        lines.append(f"{k}: {v}")
    raw_hdr = ("\r\n".join(lines) + "\r\n\r\n").encode("ascii")
    return raw_hdr if is_head else (raw_hdr + body)


# ---------------------------------------------------------------------------
# Stub Backend State Machine (Metadata, Secret Manager, Cloud DNS, ACME v2)
# ---------------------------------------------------------------------------


@dataclass
class StubBackend:
    openssl_bin: str
    work_dir: Path
    scenario_name: str
    sm_access_status: int
    sm_access_body: bytes
    fail_first_new_order: bool = False
    fail_first_add_version: bool = False
    fail_first_sm_access: bool = False
    fail_acme_directory: bool = False
    expected_acct_pub97: bytes | None = None
    ca_cert_path: Path | None = None
    ca_key_path: Path | None = None
    ca_cert_pem: bytes = b""

    oauth_token: str = "ya29.stub-e2e-oauth-token-0123456789"
    dns01_token: str = "stub-dns01-challenge-token-9876543210"
    dns_change_id: str = "12345"

    # Observed telemetry
    metadata_attrs: dict[str, list[str]] = field(default_factory=dict)
    oauth_token_calls: int = 0
    dns_queries: list[tuple[str, int, int]] = field(default_factory=list)
    sm_access_calls: list[tuple[str, str]] = field(default_factory=list)
    sm_add_version_calls: list[tuple[str, str, int, bytes]] = field(default_factory=list)
    cloud_dns_deletes: list[tuple[str, str]] = field(default_factory=list)
    cloud_dns_adds: list[dict] = field(default_factory=list)
    cloud_dns_change_polls: list[tuple[str, str]] = field(default_factory=list)
    acme_posts: list[tuple[str, dict, bytes]] = field(default_factory=list)
    acme_dir_calls: int = 0
    acme_nonce_calls: int = 0

    # Events for synchronization with main test thread
    dns_change_done_event: threading.Event = field(default_factory=threading.Event)

    # Internal ACME state
    _nonce_counter: int = 0
    _active_nonces: set[str] = field(default_factory=set)
    _acct_pub_x: bytes = b""
    _acct_pub_y: bytes = b""
    _jwk_thumb: str = ""
    _new_order_attempts: int = 0
    _authz_polls: int = 0
    _add_version_attempts: int = 0
    _sm_access_attempts: int = 0
    issued_leaf_pem: bytes = b""
    issued_leaf_der: bytes = b""
    issued_not_after_unix: int = 0

    def _next_nonce(self) -> str:
        self._nonce_counter += 1
        n = f"stub-nonce-{self.scenario_name}-{self._nonce_counter}"
        self._active_nonces.add(n)
        return n

    def handle_metadata_http(self, req: HttpRequest) -> bytes:
        flavor = req.headers.get("metadata-flavor", "")
        if flavor != "Google":
            return format_http_response(403, "Forbidden", body=b"missing Metadata-Flavor")

        attr_prefix = "/computeMetadata/v1/instance/guest-attributes/"
        if req.method == "PUT" and req.path.startswith(attr_prefix):
            key = req.path[len(attr_prefix) :]
            val = req.body.decode("utf-8", errors="replace")
            self.metadata_attrs.setdefault(key, []).append(val)
            return format_http_response(200, "OK", body=b"")

        if (
            req.method == "GET"
            and req.path == "/computeMetadata/v1/instance/service-accounts/default/token"
        ):
            self.oauth_token_calls += 1
            body = json.dumps(
                {
                    "access_token": self.oauth_token,
                    "expires_in": 3599,
                    "token_type": "Bearer",
                }
            ).encode("ascii")
            return format_http_response(
                200, "OK", {"Content-Type": "application/json"}, body
            )

        return format_http_response(404, "Not Found", body=b"unknown metadata path")

    def handle_tls_https(self, req: HttpRequest) -> bytes:
        host = req.headers.get("host", "").split(":")[0].lower()
        if host == "secretmanager.googleapis.com":
            return self._handle_secret_manager(req)
        if host == "dns.googleapis.com":
            return self._handle_cloud_dns(req)
        if host == "uws.test":
            return self._handle_acme(req)
        return format_http_response(400, "Bad Request", body=b"unexpected Host")

    def _require_bearer(self, req: HttpRequest) -> str:
        auth = req.headers.get("authorization", "")
        expected = f"Bearer {self.oauth_token}"
        assert auth == expected, f"bad Authorization header: {auth!r}"
        return auth

    def _handle_secret_manager(self, req: HttpRequest) -> bytes:
        auth = self._require_bearer(req)
        access_path = (
            f"/v1/projects/{GCP_PROJECT}/secrets/{TLS_SECRET}/versions/latest:access"
        )
        add_path = f"/v1/projects/{GCP_PROJECT}/secrets/{TLS_SECRET}:addVersion"

        if req.method == "GET" and req.path == access_path:
            self._sm_access_attempts += 1
            self.sm_access_calls.append((req.path, auth))
            if self.fail_first_sm_access and self._sm_access_attempts == 1:
                return format_http_response(
                    500,
                    "Internal Server Error",
                    {"Content-Type": "application/json"},
                    b'{"error":{"code":500,"message":"transient"}}',
                )
            return format_http_response(
                self.sm_access_status,
                "OK" if self.sm_access_status == 200 else "Not Found",
                {"Content-Type": "application/json"},
                self.sm_access_body,
            )

        if req.method == "POST" and req.path == add_path:
            self._add_version_attempts += 1
            payload_obj = json.loads(req.body.decode("utf-8"))
            raw_bundle = base64.b64decode(payload_obj["payload"]["data"])
            if self.fail_first_add_version and self._add_version_attempts == 1:
                self.sm_add_version_calls.append((req.path, auth, 500, raw_bundle))
                return format_http_response(
                    500,
                    "Internal Server Error",
                    {"Content-Type": "application/json"},
                    b'{"error":{"code":500,"message":"transient"}}',
                )
            self.sm_add_version_calls.append((req.path, auth, 200, raw_bundle))
            resp_body = json.dumps(
                {
                    "name": f"projects/{GCP_PROJECT}/secrets/{TLS_SECRET}/versions/2"
                }
            ).encode("ascii")
            return format_http_response(
                200, "OK", {"Content-Type": "application/json"}, resp_body
            )

        return format_http_response(404, "Not Found", body=b"unknown SM path")

    def _handle_cloud_dns(self, req: HttpRequest) -> bytes:
        auth = self._require_bearer(req)
        rr_path = (
            f"/dns/v1/projects/{GCP_PROJECT}/managedZones/{DNS_ZONE}"
            f"/rrsets/_acme-challenge.{DOMAIN}./TXT"
        )
        changes_path = (
            f"/dns/v1/projects/{GCP_PROJECT}/managedZones/{DNS_ZONE}/changes"
        )
        get_change_path = f"{changes_path}/{self.dns_change_id}"

        if req.method == "DELETE" and req.path == rr_path:
            self.cloud_dns_deletes.append((req.path, auth))
            status = 404 if len(self.cloud_dns_deletes) == 1 else 200
            return format_http_response(
                status,
                "Not Found" if status == 404 else "OK",
                {"Content-Type": "application/json"},
                b"{}",
            )

        if req.method == "POST" and req.path == changes_path:
            body_obj = json.loads(req.body.decode("utf-8"))
            adds = body_obj["additions"]
            assert len(adds) == 1
            rec = adds[0]
            assert rec["name"] == f"_acme-challenge.{DOMAIN}."
            assert rec["type"] == "TXT"
            assert rec["ttl"] == 60
            expected_txt = compute_dns01_txt(self.dns01_token, self._jwk_thumb)
            assert rec["rrdatas"] == [f'"{expected_txt}"'], (
                f"DNS-01 TXT mismatch: got {rec['rrdatas']} != {expected_txt!r}"
            )
            self.cloud_dns_adds.append(body_obj)
            resp_body = json.dumps(
                {"id": self.dns_change_id, "status": "pending"}
            ).encode("ascii")
            return format_http_response(
                200, "OK", {"Content-Type": "application/json"}, resp_body
            )

        if req.method == "GET" and req.path == get_change_path:
            self.cloud_dns_change_polls.append((req.path, auth))
            resp_body = json.dumps(
                {"id": self.dns_change_id, "status": "done"}
            ).encode("ascii")
            self.dns_change_done_event.set()
            return format_http_response(
                200, "OK", {"Content-Type": "application/json"}, resp_body
            )

        return format_http_response(404, "Not Found", body=b"unknown Cloud DNS path")

    def _verify_acme_jws(self, path: str, body: bytes, expect_jwk: bool) -> tuple[dict, bytes]:
        jws = json.loads(body.decode("ascii"))
        prot_b64 = jws["protected"]
        pay_b64 = jws["payload"]
        sig_b64 = jws["signature"]
        prot = json.loads(b64url_decode(prot_b64).decode("utf-8"))
        assert prot["alg"] == "ES384", f"bad alg: {prot['alg']}"
        assert prot["url"] == f"https://uws.test{path}", (
            f"bad url: {prot['url']} != https://uws.test{path}"
        )
        nonce = prot["nonce"]
        assert nonce in self._active_nonces, f"unknown/replayed nonce: {nonce!r}"
        self._active_nonces.remove(nonce)

        if expect_jwk:
            assert "jwk" in prot and "kid" not in prot
            jwk = prot["jwk"]
            assert jwk["kty"] == "EC" and jwk["crv"] == "P-384", f"bad jwk: {jwk}"
            self._acct_pub_x = b64url_decode(jwk["x"])
            self._acct_pub_y = b64url_decode(jwk["y"])
            if self.expected_acct_pub97 is not None:
                assert (
                    b"\x04" + self._acct_pub_x + self._acct_pub_y
                    == self.expected_acct_pub97
                ), "ACME newAccount did NOT reuse seeded P-384 acct_priv key!"
            self._jwk_thumb = jwk_thumbprint_p384_b64url(
                self._acct_pub_x, self._acct_pub_y
            )
        else:
            assert prot.get("kid") == "https://uws.test/acme/acct/1"

        signing_input = f"{prot_b64}.{pay_b64}".encode("ascii")
        sig_raw = b64url_decode(sig_b64)
        verify_es384_signature(
            self.openssl_bin, self._acct_pub_x, self._acct_pub_y, signing_input, sig_raw
        )
        pay_bytes = b64url_decode(pay_b64)
        self.acme_posts.append((path, prot, pay_bytes))
        return prot, pay_bytes

    def _handle_acme(self, req: HttpRequest) -> bytes:
        if req.method == "GET" and req.path == "/directory":
            self.acme_dir_calls += 1
            if self.fail_acme_directory:
                return format_http_response(
                    500,
                    "Internal Server Error",
                    {"Content-Type": "application/json"},
                    b'{"error":"simulated directory outage"}',
                )
            body = json.dumps(
                {
                    "newNonce": "https://uws.test/acme/new-nonce",
                    "newAccount": "https://uws.test/acme/new-acct",
                    "newOrder": "https://uws.test/acme/new-order",
                }
            ).encode("ascii")
            return format_http_response(
                200, "OK", {"Content-Type": "application/json"}, body
            )

        if req.method == "HEAD" and req.path == "/acme/new-nonce":
            self.acme_nonce_calls += 1
            return format_http_response(
                200,
                "OK",
                {"Replay-Nonce": self._next_nonce(), "Cache-Control": "no-store"},
                is_head=True,
            )

        if req.method == "POST" and req.path == "/acme/new-acct":
            _, pay = self._verify_acme_jws(req.path, req.body, expect_jwk=True)
            assert json.loads(pay.decode("utf-8")) == {"termsOfServiceAgreed": True}
            body = b'{"status":"valid"}'
            return format_http_response(
                201,
                "Created",
                {
                    "Content-Type": "application/json",
                    "Location": "https://uws.test/acme/acct/1",
                    "Replay-Nonce": self._next_nonce(),
                },
                body,
            )

        if req.method == "POST" and req.path == "/acme/new-order":
            _, pay = self._verify_acme_jws(req.path, req.body, expect_jwk=False)
            assert json.loads(pay.decode("utf-8")) == {
                "identifiers": [{"type": "dns", "value": DOMAIN}]
            }
            self._new_order_attempts += 1
            if self.fail_first_new_order and self._new_order_attempts == 1:
                err_body = json.dumps(
                    {
                        "type": "urn:ietf:params:acme:error:badNonce",
                        "detail": "JWS has an invalid anti-replay nonce",
                    }
                ).encode("ascii")
                return format_http_response(
                    400,
                    "Bad Request",
                    {
                        "Content-Type": "application/problem+json",
                        "Replay-Nonce": self._next_nonce(),
                    },
                    err_body,
                )
            ord_body = json.dumps(
                {
                    "status": "pending",
                    "identifiers": [{"type": "dns", "value": DOMAIN}],
                    "authorizations": ["https://uws.test/acme/authz/1"],
                    "finalize": "https://uws.test/acme/order/1/finalize",
                }
            ).encode("ascii")
            return format_http_response(
                201,
                "Created",
                {
                    "Content-Type": "application/json",
                    "Location": "https://uws.test/acme/order/1",
                    "Replay-Nonce": self._next_nonce(),
                },
                ord_body,
            )

        if req.method == "POST" and req.path == "/acme/authz/1":
            _, pay = self._verify_acme_jws(req.path, req.body, expect_jwk=False)
            assert pay == b""
            self._authz_polls += 1
            # Poll 1: initial fetch ("pending"); Poll 2 (after challenge trigger): "pending";
            # Poll 3: "valid"
            status = "valid" if self._authz_polls >= 3 else "pending"
            authz_body = json.dumps(
                {
                    "status": status,
                    "identifier": {"type": "dns", "value": DOMAIN},
                    "challenges": [
                        {
                            "type": "dns-01",
                            "status": status,
                            "url": "https://uws.test/acme/chall/1",
                            "token": self.dns01_token,
                        }
                    ],
                }
            ).encode("ascii")
            return format_http_response(
                200,
                "OK",
                {
                    "Content-Type": "application/json",
                    "Replay-Nonce": self._next_nonce(),
                },
                authz_body,
            )

        if req.method == "POST" and req.path == "/acme/chall/1":
            _, pay = self._verify_acme_jws(req.path, req.body, expect_jwk=False)
            assert pay == b"{}"
            chall_body = json.dumps(
                {
                    "type": "dns-01",
                    "status": "pending",
                    "url": "https://uws.test/acme/chall/1",
                    "token": self.dns01_token,
                }
            ).encode("ascii")
            return format_http_response(
                200,
                "OK",
                {
                    "Content-Type": "application/json",
                    "Replay-Nonce": self._next_nonce(),
                },
                chall_body,
            )

        if req.method == "POST" and req.path == "/acme/order/1/finalize":
            _, pay = self._verify_acme_jws(req.path, req.body, expect_jwk=False)
            fin_obj = json.loads(pay.decode("utf-8"))
            csr_der = b64url_decode(fin_obj["csr"])
            assert self.ca_cert_path and self.ca_key_path
            leaf_pem, leaf_der, na = verify_and_sign_csr_der(
                self.openssl_bin,
                self.work_dir,
                csr_der,
                self.ca_cert_path,
                self.ca_key_path,
                DOMAIN,
                days=90,
            )
            self.issued_leaf_pem = leaf_pem
            self.issued_leaf_der = leaf_der
            self.issued_not_after_unix = na
            # Return "processing" without "certificate" so order poll runs next
            fin_body = json.dumps({"status": "processing"}).encode("ascii")
            return format_http_response(
                200,
                "OK",
                {
                    "Content-Type": "application/json",
                    "Replay-Nonce": self._next_nonce(),
                },
                fin_body,
            )

        if req.method == "POST" and req.path == "/acme/order/1":
            _, pay = self._verify_acme_jws(req.path, req.body, expect_jwk=False)
            assert pay == b""
            ord_body = json.dumps(
                {
                    "status": "valid",
                    "certificate": "https://uws.test/acme/cert/1",
                }
            ).encode("ascii")
            return format_http_response(
                200,
                "OK",
                {
                    "Content-Type": "application/json",
                    "Replay-Nonce": self._next_nonce(),
                },
                ord_body,
            )

        if req.method == "POST" and req.path == "/acme/cert/1":
            _, pay = self._verify_acme_jws(req.path, req.body, expect_jwk=False)
            assert pay == b""
            pem_chain = self.issued_leaf_pem + self.ca_cert_pem
            return format_http_response(
                200,
                "OK",
                {
                    "Content-Type": "application/pem-certificate-chain",
                    "Replay-Nonce": self._next_nonce(),
                },
                pem_chain,
            )

        return format_http_response(404, "Not Found", body=b"unknown ACME path")


# ---------------------------------------------------------------------------
# Userspace TCP + OpenSSL MemoryBIO Virtual Network Switch
# ---------------------------------------------------------------------------


TCP_FIN = 0x01
TCP_SYN = 0x02
TCP_RST = 0x04
TCP_PSH = 0x08
TCP_ACK = 0x10


@dataclass
class OutboundTcpSession:
    """Stub TCP endpoint for guest -> stub connections (metadata :80 or TLS :443)."""

    guest_ip: bytes
    guest_port: int
    local_ip: bytes
    local_port: int
    snd_nxt: int
    rcv_nxt: int
    handler: Callable[[HttpRequest], bytes]
    tls_ctx: ssl.SSLContext | None = None
    await_ch: bool = False
    ch_buf: bytearray = field(default_factory=bytearray)
    offered_p256: bool = False
    sh_parsed: bool = False

    ssl_obj: ssl.SSLObject | None = None
    in_bio: ssl.MemoryBIO | None = None
    out_bio: ssl.MemoryBIO | None = None
    hs_done: bool = False
    rx_app: bytearray = field(default_factory=bytearray)
    ooo: dict[int, bytes] = field(default_factory=dict)
    tx_queue: bytearray = field(default_factory=bytearray)
    tx_fin_pending: bool = False
    tx_fin_sent: bool = False
    responded: bool = False
    closed: bool = False

    def __post_init__(self) -> None:
        if self.tls_ctx is not None:
            self.in_bio = ssl.MemoryBIO()
            self.out_bio = ssl.MemoryBIO()
            self.ssl_obj = self.tls_ctx.wrap_bio(
                self.in_bio, self.out_bio, server_side=True
            )


@dataclass
class InboundHttpsClient:
    """Harness-initiated TCP + TLS 1.3 client connecting to guest :443 (IPv4 or IPv6)."""

    src_port: int
    sni_host: str
    http_req: bytes
    client_ctx: ssl.SSLContext
    done_event: threading.Event = field(default_factory=threading.Event)

    snd_nxt: int = 0x20000001
    rcv_nxt: int = 0
    state: str = "INIT"  # INIT -> SYN_SENT -> ESTABLISHED -> CLOSED
    ooo: dict[int, tuple[bytes, bool]] = field(default_factory=dict)

    in_bio: ssl.MemoryBIO | None = None
    out_bio: ssl.MemoryBIO | None = None
    ssl_obj: ssl.SSLObject | None = None
    hs_done: bool = False
    http_sent: bool = False
    resp_buf: bytearray = field(default_factory=bytearray)

    # Optional IPv6 / keep-alive fields (unused by IPv4 Scenarios A-F)
    is_ipv6: bool = False
    src_ip: bytes = b""
    dst_ip: bytes = b""
    peer_mac: bytes = b""
    http_reqs: list[bytes] = field(default_factory=list)
    http_resps: list[bytes] = field(default_factory=list)
    http_req_idx: int = 0
    http_resp_off: int = 0

    tls_version: str = ""
    leaf_der: bytes = b""
    verified_chain: list[bytes] = field(default_factory=list)
    unverified_chain: list[bytes] = field(default_factory=list)
    error: str | None = None

    def __post_init__(self) -> None:
        self.in_bio = ssl.MemoryBIO()
        self.out_bio = ssl.MemoryBIO()
        self.ssl_obj = self.client_ctx.wrap_bio(
            self.in_bio, self.out_bio, server_side=False, server_hostname=self.sni_host
        )


def parse_client_hello_groups_and_sigalgs(
    ch_record: bytes,
) -> tuple[list[int], list[int]] | None:
    if len(ch_record) < 5 or ch_record[0] != 0x16:
        return None
    rec_len = int.from_bytes(ch_record[3:5], "big")
    if len(ch_record) < 5 + rec_len or rec_len < 42:
        return None
    body = ch_record[5 : 5 + rec_len]
    if body[0] != 0x01:
        return None
    pos = 4 + 2 + 32
    if pos >= len(body):
        return None
    sid_len = body[pos]
    pos += 1 + sid_len
    if pos + 2 > len(body):
        return None
    cs_len = int.from_bytes(body[pos : pos + 2], "big")
    pos += 2 + cs_len
    if pos >= len(body):
        return None
    comp_len = body[pos]
    pos += 1 + comp_len
    if pos + 2 > len(body):
        return None
    exts_len = int.from_bytes(body[pos : pos + 2], "big")
    pos += 2
    exts_end = pos + exts_len
    if exts_end > len(body):
        return None
    groups: list[int] = []
    sigalgs: list[int] = []
    while pos + 4 <= exts_end:
        etype = int.from_bytes(body[pos : pos + 2], "big")
        elen = int.from_bytes(body[pos + 2 : pos + 4], "big")
        pos += 4
        if pos + elen > exts_end:
            return None
        edata = body[pos : pos + elen]
        if etype == 0x000A and elen >= 2:
            glen = int.from_bytes(edata[0:2], "big")
            for i in range(2, min(2 + glen, elen) - 1, 2):
                groups.append(int.from_bytes(edata[i : i + 2], "big"))
        elif etype == 0x000D and elen >= 2:
            slen = int.from_bytes(edata[0:2], "big")
            for i in range(2, min(2 + slen, elen) - 1, 2):
                sigalgs.append(int.from_bytes(edata[i : i + 2], "big"))
        pos += elen
    return groups, sigalgs


def parse_server_hello_key_share_group(data: bytes) -> int | None:
    pos = 0
    while pos + 5 <= len(data):
        rtype = data[pos]
        rlen = int.from_bytes(data[pos + 3 : pos + 5], "big")
        if pos + 5 + rlen > len(data):
            return None
        rec = data[pos + 5 : pos + 5 + rlen]
        pos += 5 + rlen
        if rtype != 0x16 or len(rec) < 42 or rec[0] != 0x02:
            continue
        p = 4 + 2 + 32
        if p >= len(rec):
            continue
        sid_len = rec[p]
        p += 1 + sid_len + 2 + 1
        if p + 2 > len(rec):
            continue
        exts_len = int.from_bytes(rec[p : p + 2], "big")
        p += 2
        exts_end = min(p + exts_len, len(rec))
        while p + 4 <= exts_end:
            etype = int.from_bytes(rec[p : p + 2], "big")
            elen = int.from_bytes(rec[p + 2 : p + 4], "big")
            p += 4
            if p + elen > exts_end:
                break
            if etype == 0x0033 and elen >= 2:
                return int.from_bytes(rec[p : p + 2], "big")
            p += elen
    return None


class VirtualNetSwitch:
    def __init__(
        self,
        conn_sock: socket.socket,
        stub_tls_ctx: ssl.SSLContext,
        backend: StubBackend,
        acme_tls_ctx: ssl.SSLContext | None = None,
        enable_ipv6_server: bool = False,
    ) -> None:
        self.stub_tls_ctx = stub_tls_ctx
        self.acme_tls_ctx = acme_tls_ctx
        self.backend = backend
        self.enable_ipv6_server = enable_ipv6_server
        self.guest_mac: bytes | None = None
        self.ip_id: int = 100
        self.negotiated_groups: list[int] = []

        self.outbound_conns: dict[tuple[bytes, int, bytes, int], OutboundTcpSession] = {}
        self.inbound_conns: dict[int, InboundHttpsClient] = {}
        self._pending_inbound: list[InboundHttpsClient] = []
        self.raw_inbound_conns: dict[int, dict[str, Any]] = {}
        self._pending_raw_inbound: list[dict[str, Any]] = []

        # IPv6 state (active when enable_ipv6_server=True)
        self.ipv6_rs_seen = threading.Event()
        self.ipv6_dhcp_bound_ev = threading.Event()
        self.ipv6_events_ev = threading.Event()
        self.ipv6_rs_frames: list[bytes] = []
        self.ipv6_dhcp_msgs: list[int] = []
        self.ipv6_na_frames: list[bytes] = []
        self.ipv6_echo_replies: list[tuple[int, int, bytes, bytes, bytes]] = []
        self.ipv6_inbound_conns: dict[tuple[bytes, int, bytes, int], InboundHttpsClient] = {}
        self._pending_ipv6_inbound: list[InboundHttpsClient] = []

        self._lock = threading.Lock()
        self._wake_r, self._wake_w = os.pipe()
        os.set_blocking(self._wake_r, False)
        self._stop = threading.Event()
        conn_sock.setblocking(False)
        self._conn_sock: socket.socket | None = conn_sock
        self._rx_buf = bytearray()
        self._tx_buf = bytearray()
        self._tx_lock = threading.Lock()
        self._next_iss = 0x50000000
        self._next_cli_port = 41000
        self._thread = threading.Thread(target=self._run, daemon=True)
        self.error: Exception | None = None

    def start(self) -> None:
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        try:
            os.write(self._wake_w, b"x")
        except OSError:
            pass
        self._thread.join(timeout=5)
        for fd in (self._wake_r, self._wake_w):
            try:
                os.close(fd)
            except OSError:
                pass
        if self._conn_sock is not None:
            try:
                self._conn_sock.close()
            except OSError:
                pass

    def run_inbound_https(
        self,
        sni_host: str,
        http_req: bytes,
        client_ctx: ssl.SSLContext,
        timeout: float = 10.0,
    ) -> InboundHttpsClient:
        with self._lock:
            port = self._next_cli_port
            self._next_cli_port += 1
            cli = InboundHttpsClient(
                src_port=port,
                sni_host=sni_host,
                http_req=http_req,
                client_ctx=client_ctx,
            )
            self._pending_inbound.append(cli)
        os.write(self._wake_w, b"c")
        if not cli.done_event.wait(timeout=timeout):
            raise TimeoutError(f"inbound HTTPS request timed out (state={cli.state})")
        if cli.error is not None:
            raise RuntimeError(f"inbound HTTPS failed: {cli.error}")
        return cli

    def send_frame_raw(self, frame: bytes) -> None:
        self._send_frame(frame)
        os.write(self._wake_w, b"f")

    def wait_for_na(
        self, start_idx: int, timeout: float = 5.0
    ) -> bytes:
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            with self._lock:
                if len(self.ipv6_na_frames) > start_idx:
                    return self.ipv6_na_frames[start_idx]
            if self.error is not None:
                raise RuntimeError(f"VirtualNetSwitch failed waiting for NA: {self.error}") from self.error
            self.ipv6_events_ev.wait(timeout=0.05)
            self.ipv6_events_ev.clear()
        raise TimeoutError(f"timed out waiting for ICMPv6 NA (start_idx={start_idx})")

    def wait_for_echo_reply(
        self, echo_id: int, echo_seq: int, timeout: float = 5.0
    ) -> tuple[int, int, bytes, bytes, bytes]:
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            with self._lock:
                for entry in self.ipv6_echo_replies:
                    if entry[0] == echo_id and entry[1] == echo_seq:
                        return entry
            if self.error is not None:
                raise RuntimeError(f"VirtualNetSwitch failed waiting for Echo Reply: {self.error}") from self.error
            self.ipv6_events_ev.wait(timeout=0.05)
            self.ipv6_events_ev.clear()
        raise TimeoutError(f"timed out waiting for ICMPv6 Echo Reply id={echo_id} seq={echo_seq}")

    def run_inbound_https_v6(
        self,
        sni_host: str,
        http_reqs: list[bytes],
        client_ctx: ssl.SSLContext,
        src_ip: bytes,
        dst_ip: bytes,
        peer_mac: bytes,
        timeout: float = 15.0,
    ) -> InboundHttpsClient:
        assert len(http_reqs) >= 1
        with self._lock:
            port = self._next_cli_port
            self._next_cli_port += 1
            cli = InboundHttpsClient(
                src_port=port,
                sni_host=sni_host,
                http_req=http_reqs[0],
                client_ctx=client_ctx,
                is_ipv6=True,
                src_ip=src_ip,
                dst_ip=dst_ip,
                peer_mac=peer_mac,
                http_reqs=list(http_reqs),
            )
            self._pending_ipv6_inbound.append(cli)
        os.write(self._wake_w, b"c")
        if not cli.done_event.wait(timeout=timeout):
            raise TimeoutError(
                f"inbound IPv6 HTTPS request timed out (state={cli.state}, "
                f"hs_done={cli.hs_done}, req_idx={cli.http_req_idx}, resps={len(cli.http_resps)})"
            )
        if cli.error is not None:
            raise RuntimeError(f"inbound IPv6 HTTPS failed: {cli.error}")
        return cli

    def open_raw_inbound_tcp(self, timeout: float = 20.0) -> dict[str, Any]:
        with self._lock:
            port = self._next_cli_port
            self._next_cli_port += 1
            conn = {
                "src_port": port,
                "iss": 0x20000001,
                "snd_una": 0x20000001,
                "snd_nxt": 0x20000001,
                "rcv_nxt": 0,
                "state": "INIT",
                "ooo": {},
                "sent_segs": [],
                "rx_buf": bytearray(),
                "established_ev": threading.Event(),
                "rx_ev": threading.Event(),
                "closed_ev": threading.Event(),
                "error": None,
            }
            self._pending_raw_inbound.append(conn)
        os.write(self._wake_w, b"c")
        deadline = time.monotonic() + timeout
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                with self._lock:
                    st = conn["state"]
                    err = conn["error"]
                raise TimeoutError(
                    f"raw inbound TCP handshake timed out (state={st}, error={err}, switch_err={self.error})"
                )
            if conn["established_ev"].wait(timeout=min(2.0, rem)):
                break
            with self._lock:
                can_retransmit = conn["state"] == "SYN_SENT" and self.guest_mac is not None
                if can_retransmit:
                    syn = build_tcp_frame(
                        self.guest_mac,
                        CLIENT_MAC,
                        CLIENT_IP,
                        GUEST_IP,
                        conn["src_port"],
                        443,
                        conn["iss"],
                        0,
                        TCP_SYN,
                        b"",
                        mss=1360,
                        ip_id=self._next_ip_id(),
                    )
                    self._send_frame(syn)
            if can_retransmit:
                os.write(self._wake_w, b"c")
        if conn["error"] is not None:
            raise RuntimeError(f"raw inbound TCP handshake failed: {conn['error']}")
        return conn

    def send_raw_inbound_tcp(self, conn: dict[str, Any], data: bytes, max_chunk: int = 1360) -> int:
        assert self.guest_mac is not None
        sent_segs = 0
        with self._lock:
            off = 0
            while off < len(data):
                chunk = data[off : off + max_chunk]
                off += len(chunk)
                seg_seq = conn["snd_nxt"]
                conn["sent_segs"].append((seg_seq, chunk))
                frame = build_tcp_frame(
                    self.guest_mac,
                    CLIENT_MAC,
                    CLIENT_IP,
                    GUEST_IP,
                    conn["src_port"],
                    443,
                    seg_seq,
                    conn["rcv_nxt"],
                    TCP_ACK | TCP_PSH,
                    chunk,
                    ip_id=self._next_ip_id(),
                )
                conn["snd_nxt"] = (seg_seq + len(chunk)) & 0xFFFFFFFF
                self._send_frame(frame)
                sent_segs += 1
        if sent_segs:
            os.write(self._wake_w, b"c")
        return sent_segs

    def run_inbound_raw_tcp(self, chunks: list[bytes], timeout: float = 20.0) -> bytes:
        conn = self.open_raw_inbound_tcp(timeout=timeout)
        for ch in chunks:
            self.send_raw_inbound_tcp(conn, ch)
        deadline = time.monotonic() + timeout
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                with self._lock:
                    raise TimeoutError(
                        "raw inbound TCP response timed out "
                        f"(state={conn['state']}, snd_una={conn['snd_una']:#x}, "
                        f"snd_nxt={conn['snd_nxt']:#x}, rcv_nxt={conn['rcv_nxt']:#x}, "
                        f"rx_len={len(conn['rx_buf'])}, unacked_segs={len(conn['sent_segs'])}, "
                        f"error={conn['error']}, switch_err={self.error})"
                    )
            if conn["closed_ev"].wait(timeout=min(2.0, rem)):
                break
            retransmitted = False
            with self._lock:
                if (
                    conn["state"] == "ESTABLISHED"
                    and conn["sent_segs"]
                    and self.guest_mac is not None
                ):
                    rcv_nxt = conn["rcv_nxt"]
                    for seg_seq, payload in conn["sent_segs"]:
                        frame = build_tcp_frame(
                            self.guest_mac,
                            CLIENT_MAC,
                            CLIENT_IP,
                            GUEST_IP,
                            conn["src_port"],
                            443,
                            seg_seq,
                            rcv_nxt,
                            TCP_ACK | TCP_PSH,
                            payload,
                            ip_id=self._next_ip_id(),
                        )
                        self._send_frame(frame)
                        retransmitted = True
            if retransmitted:
                os.write(self._wake_w, b"c")
        with self._lock:
            if conn["error"] is not None and not conn["rx_buf"]:
                raise RuntimeError(f"raw inbound TCP failed: {conn['error']}")
            return bytes(conn["rx_buf"])

    def _next_ip_id(self) -> int:
        self.ip_id = (self.ip_id + 1) & 0xFFFF or 1
        return self.ip_id

    def _has_pending_tx(self) -> bool:
        with self._tx_lock:
            return bool(self._tx_buf)

    def _send_frame(self, frame: bytes) -> None:
        with self._tx_lock:
            self._tx_buf.extend(struct.pack("!I", len(frame)) + frame)

    def _flush_tx(self) -> None:
        conn = self._conn_sock
        if conn is None:
            return
        with self._tx_lock:
            while self._tx_buf:
                try:
                    sent = conn.send(self._tx_buf)
                except BlockingIOError:
                    break
                if sent <= 0:
                    raise RuntimeError("VirtualNetSwitch socket closed during send")
                del self._tx_buf[:sent]

    def _send_tcp_chunks(
        self,
        dst_mac: bytes,
        src_mac: bytes,
        src_ip: bytes,
        dst_ip: bytes,
        src_port: int,
        dst_port: int,
        seq: int,
        ack: int,
        data: bytes,
        push_fin: bool = False,
    ) -> int:
        off = 0
        while off < len(data):
            chunk = data[off : off + 1360]
            off += len(chunk)
            flags = TCP_ACK | TCP_PSH
            if push_fin and off == len(data):
                flags |= TCP_FIN
            frame = build_tcp_frame(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                src_port,
                dst_port,
                seq,
                ack,
                flags,
                chunk,
                ip_id=self._next_ip_id(),
            )
            self._send_frame(frame)
            seq = (seq + len(chunk)) & 0xFFFFFFFF
            if flags & TCP_FIN:
                seq = (seq + 1) & 0xFFFFFFFF
        if push_fin and len(data) == 0:
            frame = build_tcp_frame(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                src_port,
                dst_port,
                seq,
                ack,
                TCP_FIN | TCP_ACK,
                b"",
                ip_id=self._next_ip_id(),
            )
            self._send_frame(frame)
            seq = (seq + 1) & 0xFFFFFFFF
        return seq

    def _run(self) -> None:
        try:
            conn = self._conn_sock
            assert conn is not None
            while not self._stop.is_set():
                self._flush_tx()
                wlist = [conn] if self._has_pending_tx() else []
                rlist, wready, _ = select.select([conn, self._wake_r], wlist, [], 0.05)
                if self._wake_r in rlist:
                    try:
                        os.read(self._wake_r, 4096)
                    except BlockingIOError:
                        pass
                if conn in wready:
                    self._flush_tx()
                if conn in rlist:
                    try:
                        chunk = conn.recv(65536)
                    except BlockingIOError:
                        chunk = b""
                    if not chunk:
                        break
                    self._rx_buf.extend(chunk)
                    while len(self._rx_buf) >= 4:
                        flen = struct.unpack("!I", self._rx_buf[:4])[0]
                        if flen > 65535:
                            raise RuntimeError(
                                f"unexpected stream frame length {flen} (first8={bytes(self._rx_buf[:8]).hex()})"
                            )
                        if len(self._rx_buf) < 4 + flen:
                            break
                        frame = bytes(self._rx_buf[4 : 4 + flen])
                        del self._rx_buf[: 4 + flen]
                        self._handle_rx_frame(frame)
                self._start_pending_inbound()
                self._flush_tx()
        except Exception as exc:
            self.error = exc
            with self._lock:
                for cli in list(self.inbound_conns.values()) + self._pending_inbound:
                    if not cli.done_event.is_set():
                        cli.error = str(exc)
                        cli.done_event.set()
                for cli in list(self.ipv6_inbound_conns.values()) + self._pending_ipv6_inbound:
                    if not cli.done_event.is_set():
                        cli.error = str(exc)
                        cli.done_event.set()
                for rconn in list(self.raw_inbound_conns.values()) + self._pending_raw_inbound:
                    if rconn["error"] is None:
                        rconn["error"] = str(exc)
                    rconn["established_ev"].set()
                    rconn["rx_ev"].set()
                    rconn["closed_ev"].set()

    def _start_pending_inbound(self) -> None:
        if self.guest_mac is None:
            return
        with self._lock:
            pending = self._pending_inbound[:]
            self._pending_inbound.clear()
            pending_raw = self._pending_raw_inbound[:]
            self._pending_raw_inbound.clear()
            pending_v6 = self._pending_ipv6_inbound[:]
            self._pending_ipv6_inbound.clear()
        for cli in pending:
            self.inbound_conns[cli.src_port] = cli
            cli.state = "SYN_SENT"
            syn = build_tcp_frame(
                self.guest_mac,
                CLIENT_MAC,
                CLIENT_IP,
                GUEST_IP,
                cli.src_port,
                443,
                cli.snd_nxt,
                0,
                TCP_SYN,
                b"",
                mss=1360,
                ip_id=self._next_ip_id(),
            )
            cli.snd_nxt = (cli.snd_nxt + 1) & 0xFFFFFFFF
            self._send_frame(syn)
        for rconn in pending_raw:
            self.raw_inbound_conns[rconn["src_port"]] = rconn
            rconn["state"] = "SYN_SENT"
            syn = build_tcp_frame(
                self.guest_mac,
                CLIENT_MAC,
                CLIENT_IP,
                GUEST_IP,
                rconn["src_port"],
                443,
                rconn["snd_nxt"],
                0,
                TCP_SYN,
                b"",
                mss=1360,
                ip_id=self._next_ip_id(),
            )
            rconn["snd_nxt"] = (rconn["snd_nxt"] + 1) & 0xFFFFFFFF
            self._send_frame(syn)
        for cli in pending_v6:
            key = (cli.src_ip, cli.src_port, cli.dst_ip, 443)
            self.ipv6_inbound_conns[key] = cli
            cli.state = "SYN_SENT"
            syn = build_tcp_ipv6_frame(
                self.guest_mac,
                cli.peer_mac,
                cli.src_ip,
                cli.dst_ip,
                cli.src_port,
                443,
                cli.snd_nxt,
                0,
                TCP_SYN,
                b"",
                mss=1220,
            )
            cli.snd_nxt = (cli.snd_nxt + 1) & 0xFFFFFFFF
            self._send_frame(syn)

    def _handle_rx_frame(self, frame: bytes) -> None:
        if len(frame) < 14:
            return
        ethertype = struct.unpack("!H", frame[12:14])[0]
        src_mac = frame[6:12]
        if self.guest_mac is None:
            self.guest_mac = src_mac
        payload = frame[14:]

        if ethertype == 0x0806:
            self._handle_arp(src_mac, payload)
        elif ethertype == 0x0800:
            self._handle_ipv4(src_mac, payload)
        elif ethertype == 0x86DD and self.enable_ipv6_server:
            self._handle_ipv6(frame, src_mac, payload)

    def _send_tcp_v6_chunks(
        self,
        dst_mac: bytes,
        src_mac: bytes,
        src_ip: bytes,
        dst_ip: bytes,
        src_port: int,
        dst_port: int,
        seq: int,
        ack: int,
        data: bytes,
    ) -> int:
        off = 0
        while off < len(data):
            chunk = data[off : off + 1220]
            off += len(chunk)
            frame = build_tcp_ipv6_frame(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                src_port,
                dst_port,
                seq,
                ack,
                TCP_ACK | TCP_PSH,
                chunk,
            )
            self._send_frame(frame)
            seq = (seq + len(chunk)) & 0xFFFFFFFF
        return seq

    def _handle_ipv6(self, frame: bytes, src_mac: bytes, ip: bytes) -> None:
        if len(ip) < 40 or (ip[0] >> 4) != 6:
            return
        plen = struct.unpack("!H", ip[4:6])[0]
        nxt = ip[6]
        hlim = ip[7]
        src_ip = ip[8:24]
        dst_ip = ip[24:40]
        if 40 + plen > len(ip):
            return
        body = ip[40 : 40 + plen]

        if nxt == 58:
            self._handle_icmpv6(frame, src_mac, src_ip, dst_ip, hlim, body)
        elif nxt == 17:
            self._handle_udp_v6(src_mac, src_ip, dst_ip, body)
        elif nxt == 6:
            self._handle_tcp_v6(src_mac, src_ip, dst_ip, body)

    def _handle_icmpv6(
        self,
        frame: bytes,
        src_mac: bytes,
        src_ip: bytes,
        dst_ip: bytes,
        hop_limit: int,
        icmp: bytes,
    ) -> None:
        if len(icmp) < 4:
            return
        itype = icmp[0]
        if itype == ICMPV6_RS and hop_limit == 255 and dst_ip == ALL_ROUTERS_IP6:
            if transport_checksum_v6(src_ip, dst_ip, 58, icmp) != 0:
                return
            with self._lock:
                self.ipv6_rs_frames.append(frame)
            self.ipv6_rs_seen.set()
            return
        if itype == ICMPV6_NA:
            with self._lock:
                self.ipv6_na_frames.append(frame)
            self.ipv6_events_ev.set()
            return
        if itype == ICMPV6_ECHO_REPLY and len(icmp) >= 8:
            if transport_checksum_v6(src_ip, dst_ip, 58, icmp) != 0:
                return
            echo_id, echo_seq = struct.unpack("!HH", icmp[4:8])
            with self._lock:
                self.ipv6_echo_replies.append((echo_id, echo_seq, icmp[8:], src_ip, dst_ip))
            self.ipv6_events_ev.set()

    def _handle_udp_v6(
        self, src_mac: bytes, src_ip: bytes, dst_ip: bytes, udp: bytes
    ) -> None:
        if len(udp) < 8:
            return
        sport, dport, ulen, csum = struct.unpack("!HHHH", udp[:8])
        if csum == 0 or ulen < 8 or ulen > len(udp):
            return
        if transport_checksum_v6(src_ip, dst_ip, 17, udp[:ulen]) != 0:
            return
        data = udp[8:ulen]
        if sport == 546 and dport == 547 and dst_ip == ALL_DHCP_IP6:
            self._handle_dhcpv6(src_mac, src_ip, data)

    def _handle_dhcpv6(self, guest_mac: bytes, guest_ll: bytes, payload: bytes) -> None:
        msg = parse_dhcpv6_client_msg(payload)
        if msg is None:
            return
        msg_type = msg["msg_type"]
        xid = msg["xid"]
        assert isinstance(msg_type, int) and isinstance(xid, bytes)
        assert msg["has_elapsed_time"], "DHCPv6 client message missing ELAPSED_TIME Option 8"
        assert msg["iaid"] == DHCPV6_IAID, f"unexpected DHCPv6 IAID: {msg['iaid']!r}"
        expected_duid = struct.pack("!HH", 3, 1) + guest_mac
        assert msg["client_duid"] == expected_duid, (
            f"unexpected DHCPv6 CLIENTID: {msg['client_duid']!r}"
        )
        with self._lock:
            self.ipv6_dhcp_msgs.append(msg_type)
        if msg_type == DHCPV6_SOLICIT:
            adv = build_dhcpv6_reply_frame(
                guest_mac,
                ROUTER_MAC,
                ROUTER_LL_IP6,
                guest_ll,
                DHCPV6_ADVERTISE,
                xid,
                guest_mac,
                DHCPV6_SERVER_DUID,
                LEASED_IP6,
            )
            self._send_frame(adv)
        elif msg_type == DHCPV6_REQUEST:
            assert msg["server_duid"] == DHCPV6_SERVER_DUID, "DHCPv6 REQUEST wrong SERVERID"
            assert msg["ia_addr"] == LEASED_IP6, "DHCPv6 REQUEST wrong IAADDR"
            rep = build_dhcpv6_reply_frame(
                guest_mac,
                ROUTER_MAC,
                ROUTER_LL_IP6,
                guest_ll,
                DHCPV6_REPLY,
                xid,
                guest_mac,
                DHCPV6_SERVER_DUID,
                LEASED_IP6,
            )
            self._send_frame(rep)
            self.ipv6_dhcp_bound_ev.set()

    def _handle_tcp_v6(
        self, guest_mac: bytes, src_ip: bytes, dst_ip: bytes, tcp: bytes
    ) -> None:
        if len(tcp) < 20:
            return
        if transport_checksum_v6(src_ip, dst_ip, 6, tcp) != 0:
            return
        sport, dport, seq, ack, doff_raw, flags, _, _, _ = struct.unpack(
            "!HHIIBBHHH", tcp[:20]
        )
        doff = (doff_raw >> 4) * 4
        if doff < 20 or doff > len(tcp):
            return
        payload = tcp[doff:]
        key = (dst_ip, dport, src_ip, sport)
        cli = self.ipv6_inbound_conns.get(key)
        if cli is not None:
            self._drive_inbound_tcp_v6(cli, seq, ack, flags, payload)

    def _drive_inbound_tcp_v6(
        self,
        cli: InboundHttpsClient,
        seq: int,
        ack: int,
        flags: int,
        payload: bytes,
    ) -> None:
        assert self.guest_mac is not None
        assert cli.ssl_obj is not None and cli.in_bio is not None and cli.out_bio is not None
        if flags & TCP_RST:
            cli.error = "received TCPv6 RST from guest"
            cli.state = "CLOSED"
            cli.done_event.set()
            return

        if cli.state == "SYN_SENT":
            if (flags & (TCP_SYN | TCP_ACK)) == (TCP_SYN | TCP_ACK) and ack == cli.snd_nxt:
                cli.rcv_nxt = (seq + 1) & 0xFFFFFFFF
                cli.state = "ESTABLISHED"
                try:
                    cli.ssl_obj.do_handshake()
                    cli.hs_done = True
                except ssl.SSLWantReadError:
                    pass
                out_tls = cli.out_bio.read()
                if out_tls:
                    cli.snd_nxt = self._send_tcp_v6_chunks(
                        self.guest_mac,
                        cli.peer_mac,
                        cli.src_ip,
                        cli.dst_ip,
                        cli.src_port,
                        443,
                        cli.snd_nxt,
                        cli.rcv_nxt,
                        out_tls,
                    )
                else:
                    ack_frame = build_tcp_ipv6_frame(
                        self.guest_mac,
                        cli.peer_mac,
                        cli.src_ip,
                        cli.dst_ip,
                        cli.src_port,
                        443,
                        cli.snd_nxt,
                        cli.rcv_nxt,
                        TCP_ACK,
                    )
                    self._send_frame(ack_frame)
            return

        new_data = bytearray()
        got_fin = False
        if len(payload) > 0:
            if seq == cli.rcv_nxt:
                new_data.extend(payload)
                cli.rcv_nxt = (cli.rcv_nxt + len(payload)) & 0xFFFFFFFF
                while cli.rcv_nxt in cli.ooo:
                    nxt_chunk, nxt_fin = cli.ooo.pop(cli.rcv_nxt)
                    new_data.extend(nxt_chunk)
                    cli.rcv_nxt = (cli.rcv_nxt + len(nxt_chunk)) & 0xFFFFFFFF
                    if nxt_fin:
                        cli.rcv_nxt = (cli.rcv_nxt + 1) & 0xFFFFFFFF
                        got_fin = True
            elif seq_lt(cli.rcv_nxt, seq):
                cli.ooo[seq] = (payload, bool(flags & TCP_FIN))
        if (flags & TCP_FIN) and ((seq + len(payload)) & 0xFFFFFFFF) == cli.rcv_nxt:
            cli.rcv_nxt = (cli.rcv_nxt + 1) & 0xFFFFFFFF
            got_fin = True

        if new_data:
            cli.in_bio.write(bytes(new_data))
            if not cli.hs_done:
                try:
                    cli.ssl_obj.do_handshake()
                    cli.hs_done = True
                    cli.tls_version = cli.ssl_obj.version() or ""
                    cli.leaf_der = cli.ssl_obj.getpeercert(binary_form=True) or b""
                except ssl.SSLWantReadError:
                    pass
                except ssl.SSLError as exc:
                    cli.error = f"TLSv6 handshake error: {exc}"
                    cli.state = "CLOSED"
                    cli.done_event.set()
                    return

            if cli.hs_done:
                # Send next queued HTTP request if none is currently in flight.
                reqs = cli.http_reqs or [cli.http_req]
                if cli.http_req_idx == 0 and not cli.http_sent:
                    cli.http_sent = True
                    cli.ssl_obj.write(reqs[0])
                    cli.http_req_idx = 1

                while True:
                    try:
                        pt = cli.ssl_obj.read(65536)
                    except (ssl.SSLWantReadError, ssl.SSLZeroReturnError):
                        break
                    if not pt:
                        break
                    cli.resp_buf.extend(pt)

                # Check for completed HTTP/1.1 responses (supports keep-alive).
                while True:
                    rem_buf = bytes(cli.resp_buf[cli.http_resp_off :])
                    end_rel = parse_http_response_end(rem_buf)
                    if end_rel is None:
                        break
                    cli.http_resps.append(rem_buf[:end_rel])
                    cli.http_resp_off += end_rel

                if len(cli.http_resps) >= len(reqs):
                    # All expected responses received; send close_notify + FIN.
                    try:
                        cli.ssl_obj.unwrap()
                    except (ssl.SSLWantReadError, ssl.SSLError):
                        pass
                    out_tls = cli.out_bio.read()
                    if out_tls:
                        cli.snd_nxt = self._send_tcp_v6_chunks(
                            self.guest_mac,
                            cli.peer_mac,
                            cli.src_ip,
                            cli.dst_ip,
                            cli.src_port,
                            443,
                            cli.snd_nxt,
                            cli.rcv_nxt,
                            out_tls,
                        )
                    cli.state = "CLOSED"
                    fin_frame = build_tcp_ipv6_frame(
                        self.guest_mac,
                        cli.peer_mac,
                        cli.src_ip,
                        cli.dst_ip,
                        cli.src_port,
                        443,
                        cli.snd_nxt,
                        cli.rcv_nxt,
                        TCP_FIN | TCP_ACK,
                    )
                    self._send_frame(fin_frame)
                    cli.done_event.set()
                    return

                if len(cli.http_resps) == cli.http_req_idx and cli.http_req_idx < len(reqs):
                    cli.ssl_obj.write(reqs[cli.http_req_idx])
                    cli.http_req_idx += 1

        out_tls = cli.out_bio.read()
        if out_tls:
            cli.snd_nxt = self._send_tcp_v6_chunks(
                self.guest_mac,
                cli.peer_mac,
                cli.src_ip,
                cli.dst_ip,
                cli.src_port,
                443,
                cli.snd_nxt,
                cli.rcv_nxt,
                out_tls,
            )
        elif new_data or got_fin:
            ack_frame = build_tcp_ipv6_frame(
                self.guest_mac,
                cli.peer_mac,
                cli.src_ip,
                cli.dst_ip,
                cli.src_port,
                443,
                cli.snd_nxt,
                cli.rcv_nxt,
                TCP_ACK,
            )
            self._send_frame(ack_frame)

        if got_fin and not cli.done_event.is_set():
            if not cli.http_resps and cli.resp_buf:
                cli.http_resps.append(bytes(cli.resp_buf))
            cli.state = "CLOSED"
            fin_frame = build_tcp_ipv6_frame(
                self.guest_mac,
                cli.peer_mac,
                cli.src_ip,
                cli.dst_ip,
                cli.src_port,
                443,
                cli.snd_nxt,
                cli.rcv_nxt,
                TCP_FIN | TCP_ACK,
            )
            self._send_frame(fin_frame)
            cli.done_event.set()

    def _handle_arp(self, src_mac: bytes, arp: bytes) -> None:
        if len(arp) < 28:
            return
        oper = struct.unpack("!H", arp[6:8])[0]
        sha, spa, _, tpa = arp[8:14], arp[14:18], arp[18:24], arp[24:28]
        if oper == 1 and tpa in (ROUTER_IP, METADATA_IP, STUB_HTTPS_IP, CLIENT_IP):
            reply_mac = CLIENT_MAC if tpa == CLIENT_IP else ROUTER_MAC
            arp_reply = (
                struct.pack("!HHBBH", 1, 0x0800, 6, 4, 2)
                + reply_mac
                + tpa
                + sha
                + spa
            )
            self._send_frame(build_eth(src_mac, reply_mac, 0x0806, arp_reply))

    def _handle_ipv4(self, src_mac: bytes, ip: bytes) -> None:
        if len(ip) < 20 or (ip[0] >> 4) != 4:
            return
        ihl = (ip[0] & 0x0F) * 4
        total_len = struct.unpack("!H", ip[2:4])[0]
        proto = ip[9]
        src_ip, dst_ip = ip[12:16], ip[16:20]
        body = ip[ihl:total_len]

        if proto == 1:
            self._handle_icmp(src_mac, src_ip, dst_ip, body)
        elif proto == 17:
            self._handle_udp(src_mac, src_ip, dst_ip, body)
        elif proto == 6:
            self._handle_tcp(src_mac, src_ip, dst_ip, body)

    def _handle_icmp(
        self, src_mac: bytes, src_ip: bytes, dst_ip: bytes, icmp: bytes
    ) -> None:
        if len(icmp) < 8 or icmp[0] != 8:
            return
        reply_no_csum = bytes([0, 0, 0, 0]) + icmp[4:]
        csum = ones_complement_checksum(reply_no_csum)
        reply = reply_no_csum[:2] + struct.pack("!H", csum) + reply_no_csum[4:]
        reply_mac = CLIENT_MAC if dst_ip == CLIENT_IP else ROUTER_MAC
        frame = build_eth(
            src_mac,
            reply_mac,
            0x0800,
            build_ipv4(dst_ip, src_ip, 1, reply, self._next_ip_id()),
        )
        self._send_frame(frame)

    def _handle_udp(
        self, src_mac: bytes, src_ip: bytes, dst_ip: bytes, udp: bytes
    ) -> None:
        if len(udp) < 8:
            return
        sport, dport, ulen, _ = struct.unpack("!HHHH", udp[:8])
        data = udp[8:ulen]
        if sport == 68 and dport == 67:
            self._handle_dhcp(src_mac, data)
        elif dst_ip == METADATA_IP and dport == 53:
            self._handle_dns(src_mac, src_ip, sport, data)

    def _handle_dhcp(self, guest_mac: bytes, dhcp: bytes) -> None:
        if len(dhcp) < 240 or dhcp[0] != 1:
            return
        xid = dhcp[4:8]
        chaddr = dhcp[28:34]
        if dhcp[236:240] != b"\x63\x82\x53\x63":
            return
        msg_type = 0
        pos = 240
        while pos < len(dhcp):
            code = dhcp[pos]
            if code == 0:
                pos += 1
            elif code == 255:
                break
            else:
                olen = dhcp[pos + 1]
                if code == 53 and olen >= 1:
                    msg_type = dhcp[pos + 2]
                pos += 2 + olen
        if msg_type not in (1, 3):
            return
        reply_type = 2 if msg_type == 1 else 5  # OFFER / ACK
        opts = bytearray()
        opts.extend([53, 1, reply_type])
        opts.extend([54, 4, *ROUTER_IP])
        opts.extend([51, 4, 0, 1, 0x51, 0x80])  # 86400s
        opts.extend([1, 4, *NETMASK])
        opts.extend([3, 4, *ROUTER_IP])
        opts.extend([6, 4, *METADATA_IP])
        opts.extend([26, 2, 0x05, 0xB4])  # MTU 1460
        opts.append(255)
        pkt = bytearray(max(300, 240 + len(opts)))
        pkt[0] = 2  # BOOTREPLY
        pkt[1] = 1
        pkt[2] = 6
        pkt[4:8] = xid
        pkt[16:20] = GUEST_IP
        pkt[20:24] = ROUTER_IP
        pkt[28:34] = chaddr
        pkt[236:240] = b"\x63\x82\x53\x63"
        pkt[240 : 240 + len(opts)] = opts
        frame = build_udp_frame(
            guest_mac, ROUTER_MAC, ROUTER_IP, BCAST_IP, 67, 68, bytes(pkt), self._next_ip_id()
        )
        self._send_frame(frame)

    def _handle_dns(
        self, guest_mac: bytes, guest_ip: bytes, guest_port: int, dns: bytes
    ) -> None:
        if len(dns) < 12:
            return
        tx_id, flags, qdcount, _, _, _ = struct.unpack("!HHHHHH", dns[:12])
        if qdcount != 1:
            return
        pos = 12
        labels = []
        while pos < len(dns):
            l = dns[pos]
            pos += 1
            if l == 0:
                break
            labels.append(dns[pos : pos + l].decode("ascii", errors="replace"))
            pos += l
        if pos + 4 > len(dns):
            return
        qtype, qclass = struct.unpack("!HH", dns[pos : pos + 4])
        qend = pos + 4
        qname = ".".join(labels).lower()
        self.backend.dns_queries.append((qname, qtype, qclass))
        assert qname == "uws.test" and qtype == 1 and qclass == 1, (
            f"unexpected DNS query: {qname} type={qtype} class={qclass}"
        )
        resp = (
            struct.pack("!HHHHHH", tx_id, 0x8180, 1, 1, 0, 0)
            + dns[12:qend]
            + struct.pack("!HHHIH", 0xC00C, 1, 1, 60, 4)
            + STUB_HTTPS_IP
        )
        frame = build_udp_frame(
            guest_mac,
            ROUTER_MAC,
            METADATA_IP,
            guest_ip,
            53,
            guest_port,
            resp,
            self._next_ip_id(),
        )
        self._send_frame(frame)

    def _handle_tcp(
        self, guest_mac: bytes, src_ip: bytes, dst_ip: bytes, tcp: bytes
    ) -> None:
        if len(tcp) < 20:
            return
        sport, dport, seq, ack, doff_raw, flags, _, _, _ = struct.unpack(
            "!HHIIBBHHH", tcp[:20]
        )
        doff = (doff_raw >> 4) * 4
        payload = tcp[doff:]

        if src_ip == GUEST_IP and dst_ip == CLIENT_IP and sport == 443:
            cli = self.inbound_conns.get(dport)
            if cli is not None:
                self._drive_inbound_tcp(cli, seq, ack, flags, payload)
                return
            rconn = self.raw_inbound_conns.get(dport)
            if rconn is not None:
                self._drive_raw_inbound_tcp(rconn, seq, ack, flags, payload)
            return

        if src_ip == GUEST_IP and (
            (dst_ip == METADATA_IP and dport == 80)
            or (dst_ip == STUB_HTTPS_IP and dport == 443)
        ):
            key = (src_ip, sport, dst_ip, dport)
            self._drive_outbound_tcp(key, guest_mac, seq, ack, flags, payload)

    def _drive_outbound_tcp(
        self,
        key: tuple[bytes, int, bytes, int],
        guest_mac: bytes,
        seq: int,
        ack: int,
        flags: int,
        payload: bytes,
    ) -> None:
        guest_ip, guest_port, local_ip, local_port = key
        if flags & TCP_RST:
            conn = self.outbound_conns.pop(key, None)
            if conn:
                conn.closed = True
            return

        if (flags & TCP_SYN) and not (flags & TCP_ACK):
            conn = self.outbound_conns.get(key)
            # Reuse only if this is a genuine SYN retransmit of an active handshake.
            # Otherwise (e.g. closed/finished session on an ephemeral port reuse),
            # start a fresh OutboundTcpSession.
            if (
                conn is None
                or conn.responded
                or conn.closed
                or conn.tx_fin_sent
                or conn.rcv_nxt != ((seq + 1) & 0xFFFFFFFF)
            ):
                self._next_iss = (self._next_iss + 0x10000) & 0xFFFFFFFF
                iss = self._next_iss
                handler = (
                    self.backend.handle_metadata_http
                    if local_ip == METADATA_IP
                    else self.backend.handle_tls_https
                )
                conn = OutboundTcpSession(
                    guest_ip=guest_ip,
                    guest_port=guest_port,
                    local_ip=local_ip,
                    local_port=local_port,
                    snd_nxt=(iss + 1) & 0xFFFFFFFF,
                    rcv_nxt=(seq + 1) & 0xFFFFFFFF,
                    handler=handler,
                    tls_ctx=None,
                    await_ch=(local_port == 443),
                )
                self.outbound_conns[key] = conn
            syn_ack = build_tcp_frame(
                guest_mac,
                ROUTER_MAC,
                local_ip,
                guest_ip,
                local_port,
                guest_port,
                (conn.snd_nxt - 1) & 0xFFFFFFFF,
                conn.rcv_nxt,
                TCP_SYN | TCP_ACK,
                b"",
                mss=1360,
                ip_id=self._next_ip_id(),
            )
            self._send_frame(syn_ack)
            return

        conn = self.outbound_conns.get(key)
        if conn is None or conn.closed:
            return

        # Reassemble incoming stream
        new_data = bytearray()
        got_fin = False
        if len(payload) > 0:
            if seq == conn.rcv_nxt:
                new_data.extend(payload)
                conn.rcv_nxt = (conn.rcv_nxt + len(payload)) & 0xFFFFFFFF
                while conn.rcv_nxt in conn.ooo:
                    nxt_chunk = conn.ooo.pop(conn.rcv_nxt)
                    new_data.extend(nxt_chunk)
                    conn.rcv_nxt = (conn.rcv_nxt + len(nxt_chunk)) & 0xFFFFFFFF
            elif seq_lt(conn.rcv_nxt, seq):
                conn.ooo[seq] = payload

        if (flags & TCP_FIN) and ((seq + len(payload)) & 0xFFFFFFFF) == conn.rcv_nxt:
            conn.rcv_nxt = (conn.rcv_nxt + 1) & 0xFFFFFFFF
            got_fin = True

        got_new_data = bool(new_data)
        if new_data:
            if conn.await_ch:
                conn.ch_buf.extend(new_data)
                parsed_ch = parse_client_hello_groups_and_sigalgs(bytes(conn.ch_buf))
                if parsed_ch is not None:
                    groups, sigalgs = parsed_ch
                    assert groups == [0x11EC, 0x001D], (
                        f"expected supported_groups [0x11EC, 0x001D], got {[hex(g) for g in groups]}"
                    )
                    assert 0x0503 in sigalgs, (
                        f"ecdsa_secp384r1_sha384 (0x0503) missing from sigalgs: {sigalgs}"
                    )
                    conn.offered_p256 = 0x0403 in sigalgs
                    ctx = (
                        self.acme_tls_ctx
                        if (conn.offered_p256 and self.acme_tls_ctx is not None)
                        else self.stub_tls_ctx
                    )
                    conn.in_bio = ssl.MemoryBIO()
                    conn.out_bio = ssl.MemoryBIO()
                    conn.ssl_obj = ctx.wrap_bio(
                        conn.in_bio, conn.out_bio, server_side=True
                    )
                    conn.await_ch = False
                    new_data = bytes(conn.ch_buf)
                    conn.ch_buf.clear()
                else:
                    new_data = b""

            if conn.ssl_obj is not None and new_data:
                assert conn.in_bio is not None and conn.out_bio is not None
                conn.in_bio.write(bytes(new_data))
                if not conn.hs_done:
                    try:
                        conn.ssl_obj.do_handshake()
                        conn.hs_done = True
                    except ssl.SSLWantReadError:
                        pass
                if conn.hs_done:
                    while True:
                        try:
                            pt = conn.ssl_obj.read(65536)
                        except (ssl.SSLWantReadError, ssl.SSLZeroReturnError):
                            break
                        if not pt:
                            break
                        conn.rx_app.extend(pt)
                out_tls = conn.out_bio.read()
                if out_tls:
                    if not conn.sh_parsed:
                        grp = parse_server_hello_key_share_group(out_tls)
                        if grp is not None:
                            conn.sh_parsed = True
                            self.negotiated_groups.append(grp)
                    conn.tx_queue.extend(out_tls)
            else:
                conn.rx_app.extend(new_data)

        if not conn.responded:
            parsed = try_parse_http_request(bytes(conn.rx_app))
            if parsed is not None:
                req, _ = parsed
                conn.responded = True
                raw_resp = conn.handler(req)
                if conn.ssl_obj is not None:
                    if req.path == "/directory" or req.path.startswith("/acme/"):
                        assert conn.offered_p256, (
                            f"ACME request {req.path} did not offer 0x0403"
                        )
                    else:
                        assert not conn.offered_p256, (
                            f"Non-ACME request {req.path} unexpectedly offered 0x0403"
                        )
                    assert conn.out_bio is not None
                    conn.ssl_obj.write(raw_resp)
                    try:
                        conn.ssl_obj.unwrap()
                    except ssl.SSLWantReadError:
                        pass
                    out_tls = conn.out_bio.read()
                    if out_tls:
                        conn.tx_queue.extend(out_tls)
                else:
                    conn.tx_queue.extend(raw_resp)
                conn.tx_fin_pending = True

        if conn.tx_queue or (conn.tx_fin_pending and not conn.tx_fin_sent):
            tx_bytes = bytes(conn.tx_queue)
            conn.tx_queue.clear()
            fin_now = conn.tx_fin_pending and not conn.tx_fin_sent
            if fin_now:
                conn.tx_fin_sent = True
            conn.snd_nxt = self._send_tcp_chunks(
                guest_mac,
                ROUTER_MAC,
                local_ip,
                guest_ip,
                local_port,
                guest_port,
                conn.snd_nxt,
                conn.rcv_nxt,
                tx_bytes,
                push_fin=fin_now,
            )
        elif got_new_data or got_fin:
            ack_frame = build_tcp_frame(
                guest_mac,
                ROUTER_MAC,
                local_ip,
                guest_ip,
                local_port,
                guest_port,
                conn.snd_nxt,
                conn.rcv_nxt,
                TCP_ACK,
                b"",
                ip_id=self._next_ip_id(),
            )
            self._send_frame(ack_frame)
        if got_fin and conn.tx_fin_sent:
            conn.closed = True
            self.outbound_conns.pop(key, None)

    def _drive_raw_inbound_tcp(
        self,
        rconn: dict[str, Any],
        seq: int,
        ack: int,
        flags: int,
        payload: bytes,
    ) -> None:
        assert self.guest_mac is not None
        ack_frame: bytes | None = None
        set_established = False
        set_rx = False
        set_closed = False
        with self._lock:
            if flags & TCP_RST:
                rconn["error"] = "received TCP RST from guest"
                rconn["state"] = "CLOSED"
                set_established = True
                set_rx = True
                set_closed = True
            elif rconn["state"] == "SYN_SENT":
                if (flags & (TCP_SYN | TCP_ACK)) == (TCP_SYN | TCP_ACK) and ack == rconn["snd_nxt"]:
                    rconn["snd_una"] = ack
                    rconn["rcv_nxt"] = (seq + 1) & 0xFFFFFFFF
                    rconn["state"] = "ESTABLISHED"
                    ack_frame = build_tcp_frame(
                        self.guest_mac,
                        CLIENT_MAC,
                        CLIENT_IP,
                        GUEST_IP,
                        rconn["src_port"],
                        443,
                        rconn["snd_nxt"],
                        rconn["rcv_nxt"],
                        TCP_ACK,
                        b"",
                        ip_id=self._next_ip_id(),
                    )
                    set_established = True
            elif rconn["state"] == "ESTABLISHED":
                if flags & TCP_ACK:
                    snd_una = rconn["snd_una"]
                    snd_nxt = rconn["snd_nxt"]
                    if (
                        ((ack - snd_una) & 0xFFFFFFFF) < 0x80000000
                        and ((snd_nxt - ack) & 0xFFFFFFFF) < 0x80000000
                    ):
                        rconn["snd_una"] = ack
                        rconn["sent_segs"] = [
                            (seg_seq, seg_data)
                            for seg_seq, seg_data in rconn["sent_segs"]
                            if (((seg_seq + len(seg_data)) - ack) & 0xFFFFFFFF) > 0
                            and (((seg_seq + len(seg_data)) - ack) & 0xFFFFFFFF) < 0x80000000
                        ]
                got_fin = bool(flags & TCP_FIN)
                if payload or got_fin:
                    rconn["ooo"][seq] = (payload, got_fin)
                new_data = False
                saw_fin = False
                while rconn["rcv_nxt"] in rconn["ooo"]:
                    seg_data, seg_fin = rconn["ooo"].pop(rconn["rcv_nxt"])
                    if seg_data:
                        rconn["rx_buf"].extend(seg_data)
                        rconn["rcv_nxt"] = (rconn["rcv_nxt"] + len(seg_data)) & 0xFFFFFFFF
                        new_data = True
                    if seg_fin:
                        rconn["rcv_nxt"] = (rconn["rcv_nxt"] + 1) & 0xFFFFFFFF
                        saw_fin = True
                        break
                if new_data or saw_fin:
                    ack_frame = build_tcp_frame(
                        self.guest_mac,
                        CLIENT_MAC,
                        CLIENT_IP,
                        GUEST_IP,
                        rconn["src_port"],
                        443,
                        rconn["snd_nxt"],
                        rconn["rcv_nxt"],
                        TCP_ACK,
                        b"",
                        ip_id=self._next_ip_id(),
                    )
                    set_rx = True
                if saw_fin:
                    rconn["state"] = "CLOSED"
                    set_closed = True
        if ack_frame is not None:
            self._send_frame(ack_frame)
        if set_established:
            rconn["established_ev"].set()
        if set_rx:
            rconn["rx_ev"].set()
        if set_closed:
            rconn["closed_ev"].set()

    def _drive_inbound_tcp(
        self,
        cli: InboundHttpsClient,
        seq: int,
        ack: int,
        flags: int,
        payload: bytes,
    ) -> None:
        assert self.guest_mac is not None
        if cli.done_event.is_set():
            return
        if flags & TCP_RST:
            cli.error = "received TCP RST from guest"
            cli.done_event.set()
            return

        if cli.state == "SYN_SENT":
            if (flags & (TCP_SYN | TCP_ACK)) == (TCP_SYN | TCP_ACK) and ack == cli.snd_nxt:
                cli.rcv_nxt = (seq + 1) & 0xFFFFFFFF
                cli.state = "ESTABLISHED"
                # Bare 3-way handshake ACK first (required by stateless SYN-cookie frontend)
                ack_frame = build_tcp_frame(
                    self.guest_mac,
                    CLIENT_MAC,
                    CLIENT_IP,
                    GUEST_IP,
                    cli.src_port,
                    443,
                    cli.snd_nxt,
                    cli.rcv_nxt,
                    TCP_ACK,
                    b"",
                    ip_id=self._next_ip_id(),
                )
                self._send_frame(ack_frame)
                assert cli.ssl_obj is not None and cli.out_bio is not None
                try:
                    cli.ssl_obj.do_handshake()
                except ssl.SSLWantReadError:
                    pass
                ch = cli.out_bio.read()
                if ch:
                    cli.snd_nxt = self._send_tcp_chunks(
                        self.guest_mac,
                        CLIENT_MAC,
                        CLIENT_IP,
                        GUEST_IP,
                        cli.src_port,
                        443,
                        cli.snd_nxt,
                        cli.rcv_nxt,
                        ch,
                    )
            return

        if cli.state != "ESTABLISHED":
            return

        in_order = bytearray()
        fin_now = False
        if len(payload) > 0 or (flags & TCP_FIN):
            if seq == cli.rcv_nxt:
                in_order.extend(payload)
                cli.rcv_nxt = (cli.rcv_nxt + len(payload)) & 0xFFFFFFFF
                if flags & TCP_FIN:
                    cli.rcv_nxt = (cli.rcv_nxt + 1) & 0xFFFFFFFF
                    fin_now = True
                while cli.rcv_nxt in cli.ooo:
                    c_data, c_fin = cli.ooo.pop(cli.rcv_nxt)
                    in_order.extend(c_data)
                    cli.rcv_nxt = (cli.rcv_nxt + len(c_data)) & 0xFFFFFFFF
                    if c_fin:
                        cli.rcv_nxt = (cli.rcv_nxt + 1) & 0xFFFFFFFF
                        fin_now = True
            elif seq_lt(cli.rcv_nxt, seq):
                cli.ooo[seq] = (payload, bool(flags & TCP_FIN))

        if in_order or fin_now:
            ack_frame = build_tcp_frame(
                self.guest_mac,
                CLIENT_MAC,
                CLIENT_IP,
                GUEST_IP,
                cli.src_port,
                443,
                cli.snd_nxt,
                cli.rcv_nxt,
                TCP_ACK,
                b"",
                ip_id=self._next_ip_id(),
            )
            self._send_frame(ack_frame)

        assert (
            cli.ssl_obj is not None
            and cli.in_bio is not None
            and cli.out_bio is not None
        )
        if in_order:
            cli.in_bio.write(bytes(in_order))
        if fin_now:
            cli.in_bio.write_eof()

        try:
            if not cli.hs_done:
                try:
                    cli.ssl_obj.do_handshake()
                    cli.hs_done = True
                    cli.tls_version = cli.ssl_obj.version() or ""
                    cli.leaf_der = cli.ssl_obj.getpeercert(binary_form=True) or b""
                    cli.verified_chain = list(cli.ssl_obj.get_verified_chain())
                    cli.unverified_chain = list(cli.ssl_obj.get_unverified_chain())
                except ssl.SSLWantReadError:
                    pass

            if cli.hs_done and not cli.http_sent:
                cli.ssl_obj.write(cli.http_req)
                cli.http_sent = True

            if cli.hs_done:
                while True:
                    try:
                        chunk = cli.ssl_obj.read(65536)
                    except ssl.SSLWantReadError:
                        break
                    except ssl.SSLZeroReturnError:
                        fin_now = True
                        break
                    if not chunk:
                        fin_now = True
                        break
                    cli.resp_buf.extend(chunk)
        except Exception as exc:
            cli.error = f"TLS client error: {exc}"
            cli.done_event.set()
            return

        out_tls = cli.out_bio.read()
        if out_tls:
            cli.snd_nxt = self._send_tcp_chunks(
                self.guest_mac,
                CLIENT_MAC,
                CLIENT_IP,
                GUEST_IP,
                cli.src_port,
                443,
                cli.snd_nxt,
                cli.rcv_nxt,
                out_tls,
            )

        if fin_now and cli.hs_done:
            cli.state = "CLOSED"
            fin_frame = build_tcp_frame(
                self.guest_mac,
                CLIENT_MAC,
                CLIENT_IP,
                GUEST_IP,
                cli.src_port,
                443,
                cli.snd_nxt,
                cli.rcv_nxt,
                TCP_FIN | TCP_ACK,
                b"",
                ip_id=self._next_ip_id(),
            )
            self._send_frame(fin_frame)
            cli.done_event.set()


BCAST_IP = bytes([255, 255, 255, 255])


# ---------------------------------------------------------------------------
# Kernel Build, QEMU Runner, and 4 Scenarios
# ---------------------------------------------------------------------------


def build_test_kernel(
    work_dir: Path,
    target_dir: Path,
    extra_features: str = "",
    esp_subdir: str = "esp",
) -> Path:
    env = os.environ.copy()
    env.pop("RUSTFLAGS", None)
    env["CARGO_TARGET_DIR"] = str(target_dir)
    env["UWS_ENV_FILE"] = "/dev/null"

    content_bin = work_dir / "content.bin"
    site_dir = work_dir / "site"
    feat_str = (
        f"local-stub-endpoints,{extra_features}"
        if extra_features
        else "local-stub-endpoints"
    )
    print(f"=== Building isolated content.bin + {feat_str} uws-kernel ===")
    if not content_bin.is_file():
        subprocess.run(
            [
                "cargo",
                "run",
                "--quiet",
                "--release",
                "-p",
                "uws-site-build",
                "--",
                str(REPO_ROOT / "examples" / "lorem"),
                str(site_dir),
            ],
            cwd=REPO_ROOT,
            env=env,
            check=True,
        )
        subprocess.run(
            [
                "cargo",
                "run",
                "--quiet",
                "--release",
                "-p",
                "uws-content-gen",
                "--",
                str(site_dir),
                str(content_bin),
            ],
            cwd=REPO_ROOT,
            env=env,
            check=True,
        )

    map_path = work_dir / f"uws-kernel-{esp_subdir}.map"
    env.update(
        {
            "CARGO_ENCODED_RUSTFLAGS": "-C\x1fjump-tables=no",
            "UWS_CONTENT": str(content_bin),
            "UWS_DOMAIN": DOMAIN,
            "UWS_GCP_PROJECT": GCP_PROJECT,
            "UWS_TLS_SECRET": TLS_SECRET,
            "UWS_DNS_ZONE": DNS_ZONE,
            "UWS_ORIGIN_VERIFY_TOKEN": ORIGIN_VERIFY_TOKEN,
            "UWS_GIT_REV": GIT_REV,
            "UWS_ACME_STAGING": "0",
        }
    )
    subprocess.run(
        [
            "cargo",
            "rustc",
            "-p",
            "uws-kernel",
            "--target",
            "x86_64-unknown-uefi",
            "--release",
            "--features",
            feat_str,
            "--",
            "-C",
            f"link-arg=/MAP:{map_path}",
        ],
        cwd=REPO_ROOT,
        env=env,
        check=True,
    )
    efi = target_dir / "x86_64-unknown-uefi" / "release" / "uws-kernel.efi"
    assert efi.is_file(), f"missing built kernel at {efi}"

    esp_boot = work_dir / esp_subdir / "EFI" / "BOOT"
    esp_boot.mkdir(parents=True, exist_ok=True)
    shutil.copy2(efi, esp_boot / "BOOTX64.EFI")
    return work_dir / esp_subdir


def find_ovmf_vars(ovmf_code: Path) -> Path | None:
    name = ovmf_code.name
    vars_name = name.replace("CODE", "VARS").replace("code", "vars")
    if vars_name == name:
        return None
    vars_path = ovmf_code.with_name(vars_name)
    return vars_path if vars_path.is_file() else None


class QemuSession:
    def __init__(
        self,
        esp_dir: Path,
        ovmf_path: Path,
        work_dir: Path,
        legacy_virtio: bool = False,
        smp: int = 1,
    ) -> None:
        self.esp_dir = esp_dir
        self.ovmf_path = ovmf_path
        self.work_dir = work_dir
        self.legacy_virtio = legacy_virtio
        self.smp = smp

        self.host_sock: socket.socket | None = None
        self.proc: subprocess.Popen[bytes] | None = None
        self.serial_lines: list[str] = []
        self._serial_lock = threading.Lock()
        self._line_cv = threading.Condition(self._serial_lock)
        self._stderr_buf: list[str] = []
        self._threads: list[threading.Thread] = []

    def start(self) -> None:
        host_sock, qemu_sock = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
        qemu_fd = qemu_sock.fileno()
        virtio_dev = (
            "virtio-net-pci,netdev=n0,disable-modern=on,romfile="
            if self.legacy_virtio
            else "virtio-net-pci,netdev=n0,romfile="
        )
        if self.smp > 1:
            virtio_dev += f",mq=on,vectors={2 * self.smp + 2}"
        cmd = [
            "qemu-system-x86_64",
            "-machine",
            "q35",
            "-cpu",
            "Broadwell,+rdrand,+rdseed,+smep,+smap",
            "-m",
            "512M" if self.smp > 2 else "256M",
            "-display",
            "none",
            "-serial",
            "stdio",
        ]
        if self.smp > 1:
            cmd.extend(["-smp", str(self.smp)])
        cmd.extend([
            "-no-reboot",
            "-netdev",
            f"socket,id=n0,fd={qemu_fd}",
            "-device",
            virtio_dev,
            "-drive",
            f"if=pflash,format=raw,readonly=on,file={self.ovmf_path}",
        ])
        ovmf_vars = find_ovmf_vars(self.ovmf_path)
        if ovmf_vars is not None:
            vars_copy = self.work_dir / "ovmf-vars.fd"
            shutil.copy2(ovmf_vars, vars_copy)
            cmd.extend(["-drive", f"if=pflash,format=raw,file={vars_copy}"])
        cmd.extend(["-drive", f"format=raw,file=fat:rw:{self.esp_dir}"])
        try:
            self.proc = subprocess.Popen(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                pass_fds=(qemu_fd,),
            )
        except Exception:
            qemu_sock.close()
            host_sock.close()
            raise
        qemu_sock.close()
        self.host_sock = host_sock
        t_out = threading.Thread(target=self._read_serial, daemon=True)
        t_err = threading.Thread(target=self._read_stderr, daemon=True)
        t_out.start()
        t_err.start()
        self._threads = [t_out, t_err]

    def _read_serial(self) -> None:
        assert self.proc and self.proc.stdout
        while True:
            raw = self.proc.stdout.readline()
            if not raw:
                break
            line = raw.decode("utf-8", errors="replace").rstrip("\r\n")
            with self._line_cv:
                self.serial_lines.append(line)
                self._line_cv.notify_all()

    def _read_stderr(self) -> None:
        assert self.proc and self.proc.stderr
        while True:
            raw = self.proc.stderr.readline()
            if not raw:
                break
            self._stderr_buf.append(raw.decode("utf-8", errors="replace"))

    def wait_for_log(
        self,
        substring: str,
        timeout: float = 30.0,
        switch: VirtualNetSwitch | None = None,
    ) -> str:
        deadline = time.monotonic() + timeout
        with self._line_cv:
            idx = 0
            while True:
                while idx < len(self.serial_lines):
                    ln = self.serial_lines[idx]
                    idx += 1
                    if substring in ln:
                        return ln
                if switch is not None and switch.error is not None:
                    raise RuntimeError(
                        f"VirtualNetSwitch failed while waiting for {substring!r}: {switch.error}\n"
                        f"stderr:\n{''.join(self._stderr_buf)}\n"
                        f"serial:\n{self.dump_serial()}"
                    ) from switch.error
                if self.proc and self.proc.poll() is not None:
                    raise RuntimeError(
                        f"QEMU exited early ({self.proc.returncode}) waiting for {substring!r}\n"
                        f"stderr:\n{''.join(self._stderr_buf)}\n"
                        f"serial:\n{self.dump_serial()}"
                    )
                rem = deadline - time.monotonic()
                if rem <= 0:
                    raise TimeoutError(
                        f"timed out waiting for serial line {substring!r}\n"
                        f"switch_err: {switch.error if switch else None}\n"
                        f"stderr:\n{''.join(self._stderr_buf)}\n"
                        f"serial:\n{self.dump_serial()}"
                    )
                self._line_cv.wait(timeout=min(rem, 0.25))

    def dump_serial(self) -> str:
        return "\n".join(self.serial_lines)

    def stop(self) -> None:
        if self.proc is not None and self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=3)
        for t in self._threads:
            t.join(timeout=2)
        if self.host_sock is not None:
            try:
                self.host_sock.close()
            except OSError:
                pass
            self.host_sock = None


def make_client_ssl_ctx(ca_pem_path: Path | None) -> ssl.SSLContext:
    if ca_pem_path is not None:
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.minimum_version = ssl.TLSVersion.TLSv1_3
        ctx.maximum_version = ssl.TLSVersion.TLSv1_3
        ctx.load_verify_locations(cafile=str(ca_pem_path))
        return ctx
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_3
    ctx.maximum_version = ssl.TLSVersion.TLSv1_3
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    return ctx


def make_server_ssl_ctx(
    cert_path: Path, key_path: Path, *, groups: str | None = None
) -> ssl.SSLContext:
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_3
    ctx.maximum_version = ssl.TLSVersion.TLSv1_3
    ctx.load_cert_chain(certfile=str(cert_path), keyfile=str(key_path))
    if groups is not None:
        ctx.set_ecdh_curve(groups)
    return ctx


def assert_origin_verify_https(
    switch: VirtualNetSwitch,
    sni_host: str,
    client_ctx: ssl.SSLContext,
    expected_leaf_der: bytes | None = None,
    expected_chain_ders: list[bytes] | None = None,
    expect_uws_test_cn: bool = False,
    openssl_bin: str = "",
) -> None:
    # 1. Missing X-Origin-Verify -> 403 Forbidden
    req_no_auth = (
        f"GET / HTTP/1.1\r\nHost: {sni_host}\r\nConnection: close\r\n\r\n"
    ).encode("ascii")
    c1 = switch.run_inbound_https(sni_host, req_no_auth, client_ctx)
    assert c1.tls_version == "TLSv1.3", f"unexpected TLS version: {c1.tls_version}"
    r1 = bytes(c1.resp_buf)
    assert r1.startswith(b"HTTP/1.1 403 "), f"expected 403 without token, got: {r1[:80]!r}"
    if expected_leaf_der is not None:
        assert c1.leaf_der == expected_leaf_der, "served leaf cert DER mismatch"
    if expected_chain_ders is not None:
        assert c1.verified_chain == expected_chain_ders, "served verified chain mismatch"
    if expect_uws_test_cn:
        subj = cert_subject_cn(openssl_bin, c1.leaf_der)
        assert "CN=uws.test" in subj or "CN = uws.test" in subj, (
            f"expected fallback CN=uws.test, got {subj!r}"
        )

    # 2. Wrong X-Origin-Verify -> 403 Forbidden
    wrong_tok = ("f" if ORIGIN_VERIFY_TOKEN[0] != "f" else "0") + ORIGIN_VERIFY_TOKEN[1:]
    req_wrong = (
        f"GET / HTTP/1.1\r\nHost: {sni_host}\r\n"
        f"X-Origin-Verify: {wrong_tok}\r\n"
        f"Connection: close\r\n\r\n"
    ).encode("ascii")
    cw = switch.run_inbound_https(sni_host, req_wrong, client_ctx)
    assert cw.tls_version == "TLSv1.3"
    rw = bytes(cw.resp_buf)
    assert rw.startswith(b"HTTP/1.1 403 "), f"expected 403 for wrong token, got: {rw[:80]!r}"

    # 3. Duplicate X-Origin-Verify -> 400 Bad Request
    req_dup = (
        f"GET / HTTP/1.1\r\nHost: {sni_host}\r\n"
        f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
        f"X-Origin-Verify: {wrong_tok}\r\n"
        f"Connection: close\r\n\r\n"
    ).encode("ascii")
    cd = switch.run_inbound_https(sni_host, req_dup, client_ctx)
    assert cd.tls_version == "TLSv1.3"
    rd = bytes(cd.resp_buf)
    assert rd.startswith(b"HTTP/1.1 400 "), f"expected 400 for duplicate header, got: {rd[:80]!r}"

    # 4. Whitespace before ':' in X-Origin-Verify -> 400 Bad Request (RFC 9112 §5.1)
    req_ws_colon = (
        f"GET / HTTP/1.1\r\nHost: {sni_host}\r\n"
        f"X-Origin-Verify : {ORIGIN_VERIFY_TOKEN}\r\n"
        f"Connection: close\r\n\r\n"
    ).encode("ascii")
    cws = switch.run_inbound_https(sni_host, req_ws_colon, client_ctx)
    assert cws.tls_version == "TLSv1.3"
    rws = bytes(cws.resp_buf)
    assert rws.startswith(b"HTTP/1.1 400 "), f"expected 400 for ws-before-colon header, got: {rws[:80]!r}"

    # 5. Valid X-Origin-Verify -> 200 OK + HTML body
    req_auth = (
        f"GET / HTTP/1.1\r\nHost: {sni_host}\r\n"
        f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
        f"Connection: close\r\n\r\n"
    ).encode("ascii")
    c2 = switch.run_inbound_https(sni_host, req_auth, client_ctx)
    assert c2.tls_version == "TLSv1.3"
    r2 = bytes(c2.resp_buf)
    assert r2.startswith(b"HTTP/1.1 200 OK\r\n"), f"expected 200 OK, got: {r2[:120]!r}"
    assert b"<!doctype html>" in r2.lower(), "expected HTML body from embedded content"


def boot_and_run_scenario(
    esp_dir: Path,
    ovmf_path: Path,
    work_dir: Path,
    stub_tls_ctx: ssl.SSLContext,
    backend: StubBackend,
    during_boot_cb: Callable[[VirtualNetSwitch, QemuSession], None] | None = None,
    legacy_virtio: bool = False,
    acme_tls_ctx: ssl.SSLContext | None = None,
) -> tuple[QemuSession, VirtualNetSwitch]:
    qemu = QemuSession(esp_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio)
    qemu.start()
    assert qemu.host_sock is not None
    switch = VirtualNetSwitch(
        qemu.host_sock, stub_tls_ctx, backend, acme_tls_ctx=acme_tls_ctx
    )
    switch.start()
    try:
        if during_boot_cb is not None:
            during_boot_cb(switch, qemu)
        qemu.wait_for_log("uws: gateway ping reply received", timeout=60.0, switch=switch)
        if switch.error is not None:
            raise RuntimeError(f"VirtualNetSwitch error: {switch.error}") from switch.error
        return qemu, switch
    except Exception:
        switch.stop()
        qemu.stop()
        raise


def run_all_scenarios(
    target_dir: Path | None = None, legacy_virtio: bool = False
) -> None:
    openssl_bin = find_openssl3()
    ovmf_path = find_ovmf()
    print(f"Using OpenSSL: {openssl_bin}")
    print(f"Using OVMF:    {ovmf_path}")

    with tempfile.TemporaryDirectory(prefix="uws-e2e-sm-") as td_str:
        work_dir = Path(td_str)
        eff_target_dir = target_dir if target_dir is not None else (work_dir / "target")
        esp_dir = build_test_kernel(work_dir, eff_target_dir)

        pki_dir = work_dir / "pki"
        pki_dir.mkdir(parents=True, exist_ok=True)
        # Shared uws.test stub TLS server cert (P-384) & trusted stub Intermediate CA
        generate_self_signed_cert(
            openssl_bin,
            pki_dir,
            "stub-srv",
            "uws.test",
            "uws.test",
            days=365,
            curve="secp384r1",
        )
        stub_tls_ctx = make_server_ssl_ctx(
            pki_dir / "stub-srv.crt", pki_dir / "stub-srv.key"
        )
        # ACME mock cert chain: P-256 leaf (uws.test) <- P-384 self-signed CA (uws.test)
        # Models Let's Encrypt API (P-256 leaf <- YE2 P-384)
        acme_ca = generate_ca_cert(
            openssl_bin, pki_dir, "acme-ca", "uws.test", days=3650, curve="secp384r1"
        )
        acme_leaf = sign_leaf_cert_by_ca(
            openssl_bin,
            pki_dir,
            "acme-leaf",
            pki_dir / "acme-ca.crt",
            pki_dir / "acme-ca.key",
            "uws.test",
            "uws.test",
            days=90,
            curve="prime256v1",
        )
        acme_chain_pem = pki_dir / "acme-chain.crt"
        acme_chain_pem.write_bytes(acme_leaf.cert_pem + acme_ca.cert_pem)
        acme_p256_tls_ctx = make_server_ssl_ctx(
            acme_chain_pem, pki_dir / "acme-leaf.key"
        )
        inter_ca = generate_ca_cert(
            openssl_bin, pki_dir, "inter-ca", "UWS Stub Intermediate CA", days=3650
        )
        inter_ca_crt = pki_dir / "inter-ca.crt"
        inter_ca_key = pki_dir / "inter-ca.key"
        client_ca_ctx = make_client_ssl_ctx(inter_ca_crt)
        client_noverify_ctx = make_client_ssl_ctx(None)

        def make_valid_uwstls02_sm_body(
            name_prefix: str, ca_crt: Path, ca_key: Path, ca_der: bytes, cn: str = DOMAIN
        ) -> tuple[bytes, int]:
            leaf = sign_leaf_cert_by_ca_p384(
                openssl_bin,
                pki_dir,
                name_prefix,
                ca_crt,
                ca_key,
                cn,
                DOMAIN,
                days=90,
            )
            leaf_priv48, _ = extract_p384_key_parts(openssl_bin, leaf.key_pem)
            acct_priv48, _ = extract_p384_key_parts(openssl_bin, leaf.key_pem)
            not_after = cert_not_after_unix(openssl_bin, leaf.cert_pem)
            bundle = encode_uwstls02(leaf_priv48, acct_priv48, not_after, [leaf.cert_der, ca_der])
            sm_body = json.dumps(
                {"payload": {"data": base64.b64encode(bundle).decode("ascii")}}
            ).encode("ascii")
            return sm_body, not_after

        def run_boot_fail_scenario(
            scen_name: str,
            sm_status: int,
            sm_body: bytes,
            expected_serial: list[str],
        ) -> None:
            print(f"=== {scen_name} ===")
            backend = StubBackend(
                openssl_bin=openssl_bin,
                work_dir=work_dir,
                scenario_name=scen_name,
                sm_access_status=sm_status,
                sm_access_body=sm_body,
            )
            qemu = QemuSession(
                esp_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio
            )
            qemu.start()
            sw = VirtualNetSwitch(
                qemu.host_sock, stub_tls_ctx, backend, acme_tls_ctx=acme_p256_tls_ctx
            )
            sw.start()
            try:
                for needle in expected_serial:
                    qemu.wait_for_log(needle, timeout=60.0)
                assert qemu.proc is not None
                rc = qemu.proc.wait(timeout=15.0)
                assert rc == 0, f"{scen_name}: expected clean QEMU exit, got {rc}"
            finally:
                sw.stop()
                qemu.stop()
                assert sw.error is None, f"{scen_name}: VirtualNetSwitch error: {sw.error}"
                serial_text = "\n".join(qemu.serial_lines)
                assert "uws: PANIC" not in serial_text, f"{scen_name}: unexpected PANIC"
                assert len(backend.sm_access_calls) == 4, (
                    f"{scen_name}: expected 4 SM access attempts, got {len(backend.sm_access_calls)} "
                    f"(oauth={len(backend.oauth_calls)}, dns={len(backend.dns_queries)})\n"
                    f"--- serial ---\n{serial_text}"
                )
            print(f"[PASS] {scen_name}")

        # Scenario A: Boot from valid UWSTLS02 bundle -> metadata attrs + heartbeat + outbound ML-KEM + HTTPS 200
        print("=== Scenario A: Boot from valid UWSTLS02 bundle ===")
        sm_body_a, not_after_a = make_valid_uwstls02_sm_body(
            "scen-a", inter_ca_crt, inter_ca_key, inter_ca.cert_der
        )
        backend_a = StubBackend(
            openssl_bin=openssl_bin,
            work_dir=work_dir,
            scenario_name="A",
            sm_access_status=200,
            sm_access_body=sm_body_a,
        )
        qemu = QemuSession(esp_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio)
        qemu.start()
        sw = VirtualNetSwitch(qemu.host_sock, stub_tls_ctx, backend_a, acme_tls_ctx=acme_p256_tls_ctx)
        sw.start()
        try:
            qemu.wait_for_log("loaded Let's Encrypt certificate chain from Secret Manager", timeout=45.0)
            qemu.wait_for_log("uws: GCE guest-attribute uws/status=booted updated", timeout=15.0)
            hb_deadline = time.monotonic() + 15.0
            while "uws/heartbeat" not in backend_a.metadata_attrs and time.monotonic() < hb_deadline:
                time.sleep(0.05)
            time.sleep(0.1)
            assert backend_a.metadata_attrs.get("uws/status") == ["booting", "booted"], (
                f"unexpected uws/status transition: {backend_a.metadata_attrs.get('uws/status')!r}"
            )
            assert "uws/heartbeat" in backend_a.metadata_attrs, "missing uws/heartbeat after boot sync"
            if "tls13 client negotiated X25519MLKEM768" not in "\n".join(qemu.serial_lines):
                print("  [NOTE] outbound X25519MLKEM768 not logged (OpenSSL < 3.5 or fallback)")
            assert_origin_verify_https(sw, DOMAIN, client_ca_ctx)
            # Inbound hybrid X25519MLKEM768 e2e checks (a)-(d):
            ver_out = subprocess.check_output([openssl_bin, "version"], text=True).strip()
            ver_parts = ver_out.split()[1].split(".")[:2]
            ossl_ver = (int(ver_parts[0]), int("".join(c for c in ver_parts[1] if c.isdigit()) or "0"))
            if ossl_ver >= (3, 5):
                def run_s_client(groups: str, max_first_chunk: int = 1360) -> tuple[str, int]:
                    srv = socket.create_server(("127.0.0.1", 0))
                    port = srv.getsockname()[1]
                    rconn = sw.open_raw_inbound_tcp(timeout=20.0)
                    segs_holder = [0]
                    stop_bridge = threading.Event()

                    def bridge_fn() -> None:
                        conn, _ = srv.accept()
                        conn.settimeout(0.05)
                        srv.close()
                        first = True
                        sent_off = 0
                        try:
                            while not stop_bridge.is_set():
                                try:
                                    data = conn.recv(4096)
                                    if data:
                                        mc = max_first_chunk if first else 1360
                                        segs_holder[0] += sw.send_raw_inbound_tcp(rconn, data, max_chunk=mc)
                                        first = False
                                except socket.timeout:
                                    pass
                                with sw._lock:
                                    avail = bytes(rconn["rx_buf"][sent_off:])
                                if avail:
                                    conn.sendall(avail)
                                    sent_off += len(avail)
                                if rconn["closed_ev"].is_set() and sent_off >= len(rconn["rx_buf"]):
                                    break
                        finally:
                            conn.close()

                    bt = threading.Thread(target=bridge_fn, daemon=True)
                    bt.start()
                    req = (
                        f"GET / HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                        f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                        f"Connection: close\r\n\r\n"
                    ).encode("ascii")
                    proc = subprocess.run(
                        [
                            openssl_bin,
                            "s_client",
                            "-connect",
                            f"127.0.0.1:{port}",
                            "-servername",
                            DOMAIN,
                            "-CAfile",
                            str(inter_ca_crt),
                            "-tls1_3",
                            "-groups",
                            groups,
                            "-ign_eof",
                        ],
                        input=req,
                        capture_output=True,
                        timeout=15.0,
                    )
                    stop_bridge.set()
                    bt.join(timeout=2.0)
                    out_txt = proc.stdout.decode("utf-8", errors="replace") + proc.stderr.decode("utf-8", errors="replace")
                    assert proc.returncode == 0, f"s_client ({groups}) failed:\n{out_txt}"
                    assert "HTTP/1.1 200 OK" in out_txt, f"expected 200 OK ({groups}):\n{out_txt}"
                    return out_txt, segs_holder[0]

                # (a) Hybrid X25519MLKEM768
                out_a, _ = run_s_client("X25519MLKEM768")
                assert "X25519MLKEM768" in out_a, f"expected X25519MLKEM768 in s_client output:\n{out_a}"
                grp_line_a = next((l.strip() for l in out_a.splitlines() if "X25519MLKEM768" in l), "X25519MLKEM768")
                print(f"  [PASS] e2e (a) hybrid: {grp_line_a}")

                # (b) X25519-only fallback
                out_b, _ = run_s_client("X25519")
                assert "X25519" in out_b and "X25519MLKEM768" not in out_b, f"expected X25519 fallback:\n{out_b}"
                grp_line_b = next((l.strip() for l in out_b.splitlines() if "X25519" in l), "X25519")
                print(f"  [PASS] e2e (b) fallback: {grp_line_b}")

                # (c) Multi-segment ClientHello (<= 500 B per TCP segment)
                out_c, segs_c = run_s_client("X25519MLKEM768", max_first_chunk=500)
                assert segs_c >= 3, f"expected >= 3 TCP segments for fragmented ClientHello, got {segs_c}"
                assert "X25519MLKEM768" in out_c, f"expected X25519MLKEM768 on split CH:\n{out_c}"
                print(f"  [PASS] e2e (c) split ClientHello ({segs_c} TCP segments)")
            else:
                print(f"  [SKIP] inbound hybrid s_client checks (OpenSSL {ver_out} < 3.5)")

            # (d) Bad ML-KEM encapsulation key -> TLS fatal alert 47 (illegal_parameter)
            bad_ek = b"\xff\xff\xff" + b"\x00" * 1181
            bad_share = bad_ek + b"\x11" * 32
            ks_entry = struct.pack("!HH", 0x11EC, len(bad_share)) + bad_share
            ks_ext = struct.pack("!HH", 0x0033, 2 + len(ks_entry)) + struct.pack("!H", len(ks_entry)) + ks_entry
            sv_ext = struct.pack("!HHBH", 0x002B, 3, 2, 0x0304)
            sg_ext = struct.pack("!HHHH", 0x000A, 4, 2, 0x11EC)
            sa_ext = struct.pack("!HHHH", 0x000D, 4, 2, 0x0503)
            exts = sv_ext + sg_ext + sa_ext + ks_ext
            ch_body = struct.pack("!H32sB", 0x0303, b"\x55" * 32, 0) + struct.pack("!HH", 2, 0x1303) + struct.pack("!BB", 1, 0) + struct.pack("!H", len(exts)) + exts
            ch_hs = bytes([0x01]) + len(ch_body).to_bytes(3, "big") + ch_body
            ch_rec = bytes([0x16, 0x03, 0x01]) + struct.pack("!H", len(ch_hs)) + ch_hs
            alert_resp = sw.run_inbound_raw_tcp([ch_rec[i:i+500] for i in range(0, len(ch_rec), 500)])
            assert alert_resp == b"\x15\x03\x03\x00\x02\x02\x2f", f"expected alert 47, got {alert_resp.hex()}"
            print("  [PASS] e2e (d) bad ek -> alert 47")
            time.sleep(1.0)
        finally:
            sw.stop()
            qemu.stop()
        assert "uws/git_rev" in backend_a.metadata_attrs, "missing uws/git_rev"
        assert len(backend_a.sm_access_calls) == 1, f"expected 1 SM call, got {len(backend_a.sm_access_calls)}"
        print("[PASS] Scenario A")

        # Scenario B: Transient SM 500 -> backoff retry -> recovery
        print("=== Scenario B: Transient SM 500 -> backoff retry -> recovery ===")
        backend_b = StubBackend(
            openssl_bin=openssl_bin,
            work_dir=work_dir,
            scenario_name="B",
            sm_access_status=200,
            sm_access_body=sm_body_a,
            fail_first_sm_access=True,
        )
        qemu = QemuSession(esp_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio)
        qemu.start()
        sw = VirtualNetSwitch(qemu.host_sock, stub_tls_ctx, backend_b, acme_tls_ctx=acme_p256_tls_ctx)
        sw.start()
        try:
            qemu.wait_for_log("loaded Let's Encrypt certificate chain from Secret Manager", timeout=45.0)
            qemu.wait_for_log("uws: GCE guest-attribute uws/status=booted updated", timeout=15.0)
            hb_deadline = time.monotonic() + 15.0
            while "uws/heartbeat" not in backend_b.metadata_attrs and time.monotonic() < hb_deadline:
                time.sleep(0.05)
            time.sleep(0.1)
            assert backend_b.metadata_attrs.get("uws/status") == ["booting", "booted"], (
                f"unexpected uws/status transition: {backend_b.metadata_attrs.get('uws/status')!r}"
            )
            assert_origin_verify_https(sw, DOMAIN, client_ca_ctx)
        finally:
            sw.stop()
            qemu.stop()
        assert len(backend_b.sm_access_calls) == 2, f"expected 2 SM calls, got {len(backend_b.sm_access_calls)}"
        print("[PASS] Scenario B")

        # Scenario C: Missing bundle (SM 404) -> 4 retries -> fail closed & reset
        run_boot_fail_scenario(
            "Scenario C: Missing bundle (SM 404)",
            404,
            b'{"error":{"code":404,"message":"not found"}}',
            ["uws: FATAL: failed to load UWSTLS02 bundle"],
        )

        # Scenario D: Corrupt UWSTLS02 bundle -> 4 retries -> fail closed & reset
        corrupt_sm_body = json.dumps(
            {"payload": {"data": base64.b64encode(b"BADMAGIC" + b"\x00" * 120).decode("ascii")}}
        ).encode("ascii")
        run_boot_fail_scenario(
            "Scenario D: Corrupt UWSTLS02 bundle",
            200,
            corrupt_sm_body,
            ["payload/base64 decode failed", "uws: FATAL: failed to load UWSTLS02 bundle"],
        )

        # Scenario E: Staging-CA UWSTLS02 on prod kernel -> refused, 4 retries, reset
        staging_ca = generate_ca_cert(
            openssl_bin, pki_dir, "staging-ca", "(STAGING) Artificial Apricot R3", days=3650
        )
        staging_sm_body, _ = make_valid_uwstls02_sm_body(
            "scen-e", pki_dir / "staging-ca.crt", pki_dir / "staging-ca.key", staging_ca.cert_der
        )
        run_boot_fail_scenario(
            "Scenario E: Staging-CA UWSTLS02 on prod kernel",
            200,
            staging_sm_body,
            ["refusing to install", "uws: FATAL: failed to load UWSTLS02 bundle"],
        )

        # Scenario F: Outbound X25519-only fallback
        print("=== Scenario F: Outbound X25519-only fallback ===")
        x25519_only_ctx = make_server_ssl_ctx(pki_dir / "stub-srv.crt", pki_dir / "stub-srv.key")
        if hasattr(x25519_only_ctx, "set_groups"):
            x25519_only_ctx.set_groups("X25519")
        backend_f = StubBackend(
            openssl_bin=openssl_bin,
            work_dir=work_dir,
            scenario_name="F",
            sm_access_status=200,
            sm_access_body=sm_body_a,
        )
        qemu = QemuSession(esp_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio)
        qemu.start()
        sw = VirtualNetSwitch(qemu.host_sock, x25519_only_ctx, backend_f, acme_tls_ctx=acme_p256_tls_ctx)
        sw.start()
        try:
            qemu.wait_for_log("loaded Let's Encrypt certificate chain from Secret Manager", timeout=45.0)
            qemu.wait_for_log("uws: GCE guest-attribute uws/status=booted updated", timeout=15.0)
            hb_deadline = time.monotonic() + 15.0
            while "uws/heartbeat" not in backend_f.metadata_attrs and time.monotonic() < hb_deadline:
                time.sleep(0.05)
            time.sleep(0.1)
            assert_origin_verify_https(sw, DOMAIN, client_ca_ctx)
        finally:
            sw.stop()
            qemu.stop()
        print("[PASS] Scenario F")

        # Scenario 7 (G): Dual-stack IPv6 serving (RS -> RA, DHCPv6, NDP, Echo, TCPv6 TLS 1.3 + keep-alive)
        print("=== Scenario 7: Dual-stack IPv6 serving ===")
        backend_g = StubBackend(
            openssl_bin=openssl_bin,
            work_dir=work_dir,
            scenario_name="G",
            sm_access_status=200,
            sm_access_body=sm_body_a,
        )
        qemu = QemuSession(esp_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio)
        qemu.start()
        sw = VirtualNetSwitch(
            qemu.host_sock,
            stub_tls_ctx,
            backend_g,
            acme_tls_ctx=acme_p256_tls_ctx,
            enable_ipv6_server=True,
        )
        sw.start()
        try:
            qemu.wait_for_log("loaded Let's Encrypt certificate chain from Secret Manager", timeout=45.0)
            qemu.wait_for_log("uws: GCE guest-attribute uws/status=booted updated", timeout=15.0)
            assert sw.guest_mac is not None, "guest MAC not learned"
            guest_mac = sw.guest_mac
            guest_ll = derive_eui64_link_local(guest_mac)

            # 1. Router Solicitation -> Router Advertisement (hop_limit = 255, SLLA = ROUTER_MAC)
            assert sw.ipv6_rs_seen.wait(timeout=15.0), "timed out waiting for ICMPv6 Router Solicitation"
            with sw._lock:
                rs_frame = sw.ipv6_rs_frames[0]
            assert rs_frame[0:6] == MAC_ALL_ROUTERS_MCAST, f"RS dst_mac unexpected: {rs_frame[0:6].hex()}"
            assert rs_frame[6:12] == guest_mac, "RS src_mac mismatch"
            assert rs_frame[14 + 8 : 14 + 24] == guest_ll, "RS src_ip != EUI-64 link-local"
            ra_frame = build_ndp_ra_frame(
                guest_mac,
                ROUTER_MAC,
                ROUTER_LL_IP6,
                guest_ll,
                ROUTER_MAC,
                router_lifetime=1800,
            )
            sw.send_frame_raw(ra_frame)
            print("  [PASS] ipv6 (1) RS -> RA")

            # 2. Stateful DHCPv6 (SOLICIT -> ADVERTISE -> REQUEST -> REPLY)
            assert sw.ipv6_dhcp_bound_ev.wait(timeout=20.0), (
                f"timed out waiting for DHCPv6 BOUND (msgs={sw.ipv6_dhcp_msgs})"
            )
            with sw._lock:
                dhcp_msgs = list(sw.ipv6_dhcp_msgs)
            assert DHCPV6_SOLICIT in dhcp_msgs and DHCPV6_REQUEST in dhcp_msgs, (
                f"expected SOLICIT and REQUEST in DHCPv6 exchange, got {dhcp_msgs}"
            )
            print(f"  [PASS] ipv6 (2) DHCPv6 IA_NA lease bound (msgs={dhcp_msgs})")

            # 3. ICMPv6 Neighbor Discovery (all 3 RFC 4861 §7.1.1 / §7.2.4 cases)
            sn_ll = solicited_node_multicast(guest_ll)
            sn_ll_mac = solicited_node_mcast_mac(guest_ll)
            sn_gl = solicited_node_multicast(LEASED_IP6)
            sn_gl_mac = solicited_node_mcast_mac(LEASED_IP6)

            # (3a) DAD NS (src == ::, NO SLLA) -> NA to ff02::1 (33:33:00:00:00:01), Override ONLY (S == 0)
            with sw._lock:
                na_idx = len(sw.ipv6_na_frames)
            dad_ns = build_ndp_ns_frame(
                sn_ll_mac, ROUTER_MAC, UNSPEC_IP6, sn_ll, guest_ll, slla_mac=None
            )
            sw.send_frame_raw(dad_ns)
            na_dad = sw.wait_for_na(na_idx, timeout=5.0)
            verify_na_frame(
                na_dad,
                MAC_ALL_NODES_MCAST,
                guest_mac,
                guest_ll,
                ALL_NODES_IP6,
                guest_ll,
                NDP_FLAG_OVERRIDE,
                guest_mac,
            )

            # (3b) Multicast NS (src == fe80::1, SLLA == ROUTER_MAC) -> unicast NA, Solicited | Override
            with sw._lock:
                na_idx = len(sw.ipv6_na_frames)
            mcast_ns = build_ndp_ns_frame(
                sn_ll_mac, ROUTER_MAC, ROUTER_LL_IP6, sn_ll, guest_ll, slla_mac=ROUTER_MAC
            )
            sw.send_frame_raw(mcast_ns)
            na_mcast = sw.wait_for_na(na_idx, timeout=5.0)
            verify_na_frame(
                na_mcast,
                ROUTER_MAC,
                guest_mac,
                guest_ll,
                ROUTER_LL_IP6,
                guest_ll,
                NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE,
                guest_mac,
            )

            # (3c) Unicast NUD NS (src == fe80::1, dst == guest_ll, NO SLLA) -> unicast NA, Solicited | Override
            with sw._lock:
                na_idx = len(sw.ipv6_na_frames)
            nud_ns = build_ndp_ns_frame(
                guest_mac, ROUTER_MAC, ROUTER_LL_IP6, guest_ll, guest_ll, slla_mac=None
            )
            sw.send_frame_raw(nud_ns)
            na_nud = sw.wait_for_na(na_idx, timeout=5.0)
            verify_na_frame(
                na_nud,
                ROUTER_MAC,
                guest_mac,
                guest_ll,
                ROUTER_LL_IP6,
                guest_ll,
                NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE,
                guest_mac,
            )

            # (3d) Multicast NS for leased global unicast 2001:db8:1::10
            with sw._lock:
                na_idx = len(sw.ipv6_na_frames)
            mcast_ns_gl = build_ndp_ns_frame(
                sn_gl_mac, ROUTER_MAC, ROUTER_LL_IP6, sn_gl, LEASED_IP6, slla_mac=ROUTER_MAC
            )
            sw.send_frame_raw(mcast_ns_gl)
            na_gl = sw.wait_for_na(na_idx, timeout=5.0)
            verify_na_frame(
                na_gl,
                ROUTER_MAC,
                guest_mac,
                LEASED_IP6,
                ROUTER_LL_IP6,
                LEASED_IP6,
                NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE,
                guest_mac,
            )
            print("  [PASS] ipv6 (3) NDP (DAD Override-only, multicast NS, unicast NUD, global NS)")

            # 4. ICMPv6 Echo Request (128) -> Echo Reply (129)
            echo_payload = b"uws-ipv6-echo-check-0123456789"
            sw.send_frame_raw(
                build_icmpv6_echo_request_frame(
                    guest_mac, ROUTER_MAC, ROUTER_LL_IP6, guest_ll, 0x1234, 1, echo_payload
                )
            )
            eid, eseq, edata, esrc, edst = sw.wait_for_echo_reply(0x1234, 1, timeout=5.0)
            assert (eid, eseq, edata, esrc, edst) == (0x1234, 1, echo_payload, guest_ll, ROUTER_LL_IP6), (
                f"link-local Echo Reply mismatch: id={eid:#x} seq={eseq} data={edata!r}"
            )
            sw.send_frame_raw(
                build_icmpv6_echo_request_frame(
                    guest_mac, ROUTER_MAC, CLIENT_GLOBAL_IP6, LEASED_IP6, 0x5678, 2, echo_payload
                )
            )
            eid2, eseq2, edata2, esrc2, edst2 = sw.wait_for_echo_reply(0x5678, 2, timeout=5.0)
            assert (eid2, eseq2, edata2, esrc2, edst2) == (0x5678, 2, echo_payload, LEASED_IP6, CLIENT_GLOBAL_IP6), (
                f"global Echo Reply mismatch: id={eid2:#x} seq={eseq2} data={edata2!r}"
            )
            print("  [PASS] ipv6 (4) ICMPv6 Echo Request/Reply (link-local & global)")

            # 5. TCPv6 + TLS 1.3 + HTTP/1.1 GET / on link-local fe80::...
            req_close = (
                f"GET / HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                f"Connection: close\r\n\r\n"
            ).encode("ascii")
            cli_ll = sw.run_inbound_https_v6(
                DOMAIN,
                [req_close],
                client_ca_ctx,
                src_ip=ROUTER_LL_IP6,
                dst_ip=guest_ll,
                peer_mac=ROUTER_MAC,
            )
            assert cli_ll.tls_version == "TLSv1.3", f"unexpected LL TLS version: {cli_ll.tls_version}"
            assert len(cli_ll.http_resps) == 1 and cli_ll.http_resps[0].startswith(b"HTTP/1.1 200 OK\r\n"), (
                f"LL IPv6 HTTPS unexpected response: {cli_ll.http_resps!r}"
            )
            assert b"<!doctype html>" in cli_ll.http_resps[0].lower()
            print("  [PASS] ipv6 (5) link-local TCPv6 + TLS 1.3 + HTTP 200 OK")

            # 6. TCPv6 + TLS 1.3 + HTTP/1.1 keep-alive (2 requests on 1 connection) on leased global 2001:db8:1::10
            req_ka = (
                f"GET / HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                f"Connection: keep-alive\r\n\r\n"
            ).encode("ascii")
            cli_gl = sw.run_inbound_https_v6(
                DOMAIN,
                [req_ka, req_close],
                client_ca_ctx,
                src_ip=CLIENT_GLOBAL_IP6,
                dst_ip=LEASED_IP6,
                peer_mac=ROUTER_MAC,
            )
            assert cli_gl.tls_version == "TLSv1.3", f"unexpected global TLS version: {cli_gl.tls_version}"
            assert len(cli_gl.http_resps) == 2, (
                f"expected 2 keep-alive responses on global TCPv6, got {len(cli_gl.http_resps)}"
            )
            for idx, rbytes in enumerate(cli_gl.http_resps):
                assert rbytes.startswith(b"HTTP/1.1 200 OK\r\n"), (
                    f"global IPv6 keep-alive resp #{idx + 1} unexpected: {rbytes[:120]!r}"
                )
                assert b"<!doctype html>" in rbytes.lower()
            print("  [PASS] ipv6 (6) global unicast TCPv6 + TLS 1.3 + HTTP/1.1 keep-alive (2x 200 OK)")
        finally:
            sw.stop()
            qemu.stop()
        print("[PASS] Scenario 7")

        # Scenario 8 (H): SMP multi-core serving (-smp 2, mq=on) + CR3 isolation + TLS 1.3 resumption
        print("=== Scenario 8: SMP multi-core serving (-smp 2, mq=on) ===")
        backend_smp = StubBackend(
            openssl_bin=openssl_bin,
            work_dir=work_dir,
            scenario_name="H",
            sm_access_status=200,
            sm_access_body=sm_body_a,
        )
        qemu = QemuSession(
            esp_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio, smp=2
        )
        qemu.start()
        sw = VirtualNetSwitch(
            qemu.host_sock, stub_tls_ctx, backend_smp, acme_tls_ctx=acme_p256_tls_ctx
        )
        sw.start()
        try:
            qemu.wait_for_log(
                "loaded Let's Encrypt certificate chain from Secret Manager", timeout=45.0
            )
            smp_line = qemu.wait_for_log(
                "uws: SMP: 2 cores online", timeout=30.0, switch=sw
            )
            assert "CR3 isolation verified, ARENA locked R--" in smp_line, (
                f"unexpected SMP line: {smp_line!r}"
            )
            print(f"  [PASS] smp (1) {smp_line.strip()}")

            # Verify TLS 1.3 + X-Origin-Verify 200/403/400 and stateless SYN cookies under SMP
            assert_origin_verify_https(sw, DOMAIN, client_ca_ctx)
            print("  [PASS] smp (2) TLS 1.3 X-Origin-Verify 200/403/400 under SMP=2")

            # Exercise TLS 1.3 session-ticket issuance & resumption (deterministic 6h epoch STEK)
            sess_file = work_dir / "smp_tls_session.pem"
            if sess_file.exists():
                sess_file.unlink()

            def run_smp_s_client(extra_args: list[str]) -> str:
                srv = socket.create_server(("127.0.0.1", 0))
                port = srv.getsockname()[1]
                rconn = sw.open_raw_inbound_tcp(timeout=20.0)
                stop_bridge = threading.Event()

                def bridge_fn() -> None:
                    conn, _ = srv.accept()
                    conn.settimeout(0.05)
                    srv.close()
                    sent_off = 0
                    try:
                        while not stop_bridge.is_set():
                            try:
                                data = conn.recv(4096)
                                if data:
                                    sw.send_raw_inbound_tcp(rconn, data, max_chunk=1360)
                            except socket.timeout:
                                pass
                            with sw._lock:
                                avail = bytes(rconn["rx_buf"][sent_off:])
                            if avail:
                                conn.sendall(avail)
                                sent_off += len(avail)
                            if rconn["closed_ev"].is_set() and sent_off >= len(rconn["rx_buf"]):
                                break
                    finally:
                        conn.close()

                bt = threading.Thread(target=bridge_fn, daemon=True)
                bt.start()
                req = (
                    f"GET / HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                    f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                    f"Connection: close\r\n\r\n"
                ).encode("ascii")
                try:
                    proc = subprocess.run(
                        [
                            openssl_bin,
                            "s_client",
                            "-connect",
                            f"127.0.0.1:{port}",
                            "-servername",
                            DOMAIN,
                            "-tls1_3",
                            "-CAfile",
                            str(inter_ca_crt),
                            "-verify_return_error",
                            "-ign_eof",
                            *extra_args,
                        ],
                        input=req,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        timeout=25.0,
                        check=False,
                    )
                    return proc.stdout.decode("utf-8", errors="replace")
                finally:
                    stop_bridge.set()
                    bt.join(timeout=2.0)

            out_full = run_smp_s_client(["-sess_out", str(sess_file)])
            assert "HTTP/1.1 200 OK" in out_full, f"SMP full handshake failed:\n{out_full}"
            assert sess_file.is_file() and sess_file.stat().st_size > 0, (
                f"SMP full handshake did not issue NewSessionTicket:\n{out_full}"
            )
            out_resumed = run_smp_s_client(["-sess_in", str(sess_file)])
            assert "HTTP/1.1 200 OK" in out_resumed, f"SMP resumed handshake failed:\n{out_resumed}"
            assert "Reused, TLSv1.3" in out_resumed, (
                f"SMP session ticket not reused (expected Reused, TLSv1.3):\n{out_resumed}"
            )
            print("  [PASS] smp (3) TLS 1.3 NewSessionTicket issuance + epoch-STEK resumption OK")

            serial_text = "\n".join(qemu.serial_lines)
            assert "uws: PANIC" not in serial_text, f"Scenario 8 unexpected PANIC:\n{serial_text}"
        finally:
            sw.stop()
            qemu.stop()
        print("[PASS] Scenario 8")

        # Scenario 9 (I): --features pod-vault (-smp 2, mq=on) hardware-MMU key-vault split
        print("=== Scenario 9: --features pod-vault (-smp 2, hardware-MMU vault split) ===")
        esp_pv_dir = build_test_kernel(
            work_dir,
            target_dir,
            extra_features="pod-vault",
            esp_subdir="esp-pod-vault",
        )
        backend_pv = StubBackend(
            openssl_bin=openssl_bin,
            work_dir=work_dir,
            scenario_name="I",
            sm_access_status=200,
            sm_access_body=sm_body_a,
        )
        qemu = QemuSession(
            esp_pv_dir, ovmf_path, work_dir, legacy_virtio=legacy_virtio, smp=2
        )
        qemu.start()
        sw = VirtualNetSwitch(
            qemu.host_sock, stub_tls_ctx, backend_pv, acme_tls_ctx=acme_p256_tls_ctx
        )
        sw.start()
        try:
            qemu.wait_for_log(
                "loaded Let's Encrypt certificate chain from Secret Manager", timeout=45.0
            )
            smp_line = qemu.wait_for_log(
                "uws: SMP: 2 cores online", timeout=30.0, switch=sw
            )
            serial_so_far = "\n".join(qemu.serial_lines)
            for marker in [
                "pod-vault=1",
                "Core 0 frontend vault-unmapped",
                "Core 1 pod-vault NIC-unmapped",
                "pod-vault isolation verified",
                "CR3 isolation verified, ARENA locked R--",
            ]:
                assert marker in serial_so_far, (
                    f"Scenario 9 missing serial marker `{marker}`:\n{serial_so_far}"
                )
            print(f"  [PASS] pod-vault (1) {smp_line.strip()}")

            # Verify TLS 1.3 X25519MLKEM768 + ECDSA P-384 (REQ_KIND_TLS13_HS),
            # ClientFinished + NST (REQ_KIND_SEAL_NST), and X-Origin-Verify 200/403/400
            assert_origin_verify_https(sw, DOMAIN, client_ca_ctx)
            print("  [PASS] pod-vault (2) TLS 1.3 REQ_KIND_TLS13_HS + X-Origin-Verify 200/403/400")

            # Verify TLS 1.3 X25519MLKEM768 + ECDSA P-384 (REQ_KIND_TLS13_HS),
            # pipelined keep-alive bulk GETs (REQ_KIND_SEAL_APP_RECORD), and
            # NewSessionTicket (REQ_KIND_SEAL_NST) + session resumption
            pv_sess_file = work_dir / "pv_tls_session.pem"
            if pv_sess_file.exists():
                pv_sess_file.unlink()

            def run_pv_s_client(
                extra_args: list[str], req_bytes: bytes | None = None
            ) -> str:
                srv = socket.create_server(("127.0.0.1", 0))
                port = srv.getsockname()[1]
                rconn = sw.open_raw_inbound_tcp(timeout=20.0)
                stop_bridge = threading.Event()

                def bridge_fn() -> None:
                    conn, _ = srv.accept()
                    conn.settimeout(0.05)
                    srv.close()
                    sent_off = 0
                    try:
                        while not stop_bridge.is_set():
                            try:
                                data = conn.recv(4096)
                                if data:
                                    sw.send_raw_inbound_tcp(rconn, data, max_chunk=1360)
                            except socket.timeout:
                                pass
                            with sw._lock:
                                avail = bytes(rconn["rx_buf"][sent_off:])
                            if avail:
                                conn.sendall(avail)
                                sent_off += len(avail)
                            if rconn["closed_ev"].is_set() and sent_off >= len(rconn["rx_buf"]):
                                break
                    finally:
                        conn.close()

                bt = threading.Thread(target=bridge_fn, daemon=True)
                bt.start()
                req = (
                    req_bytes
                    if req_bytes is not None
                    else (
                        f"GET / HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                        f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                        f"Connection: close\r\n\r\n"
                    ).encode("ascii")
                )
                try:
                    proc = subprocess.run(
                        [
                            openssl_bin,
                            "s_client",
                            "-connect",
                            f"127.0.0.1:{port}",
                            "-servername",
                            DOMAIN,
                            "-tls1_3",
                            "-CAfile",
                            str(inter_ca_crt),
                            "-verify_return_error",
                            "-ign_eof",
                            *extra_args,
                        ],
                        input=req,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        timeout=25.0,
                        check=False,
                    )
                    return proc.stdout.decode("utf-8", errors="replace")
                finally:
                    stop_bridge.set()
                    bt.join(timeout=2.0)

            pv_ka_req = (
                f"GET / HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                f"Connection: keep-alive\r\n\r\n"
            ).encode("ascii")
            pv_feed_req = (
                f"GET /feed.xml HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                f"Connection: keep-alive\r\n\r\n"
            ).encode("ascii")
            pv_close_req = (
                f"GET / HTTP/1.1\r\nHost: {DOMAIN}\r\n"
                f"X-Origin-Verify: {ORIGIN_VERIFY_TOKEN}\r\n"
                f"Connection: close\r\n\r\n"
            ).encode("ascii")
            out_pv_ka = run_pv_s_client(
                ["-groups", "X25519MLKEM768:X25519"],
                req_bytes=pv_ka_req + pv_feed_req + pv_close_req,
            )
            assert "Negotiated TLS1.3 group: X25519MLKEM768" in out_pv_ka, (
                f"pod-vault keep-alive did not negotiate X25519MLKEM768:\n{out_pv_ka}"
            )
            assert out_pv_ka.count("HTTP/1.1 200 OK") == 3, (
                f"expected 3 keep-alive 200 OK responses in Scenario 9:\n{out_pv_ka}"
            )
            print("  [PASS] pod-vault (3) 3x keep-alive HTTP 200 OK (REQ_KIND_SEAL_APP_RECORD)")

            out_pv_full = run_pv_s_client(
                ["-groups", "X25519MLKEM768:X25519", "-sess_out", str(pv_sess_file)]
            )
            assert "HTTP/1.1 200 OK" in out_pv_full, (
                f"pod-vault full handshake failed:\n{out_pv_full}"
            )
            assert pv_sess_file.is_file() and pv_sess_file.stat().st_size > 0, (
                f"pod-vault full handshake did not issue NewSessionTicket:\n{out_pv_full}"
            )
            for resume_idx in range(10):
                out_pv_resumed = run_pv_s_client(
                    ["-groups", "X25519MLKEM768:X25519", "-sess_in", str(pv_sess_file)]
                )
                assert "HTTP/1.1 200 OK" in out_pv_resumed, (
                    f"pod-vault resumed handshake #{resume_idx + 1} failed:\n{out_pv_resumed}"
                )
                assert "Reused, TLSv1.3" in out_pv_resumed, (
                    f"pod-vault session ticket #{resume_idx + 1} not reused (expected Reused, TLSv1.3):\n{out_pv_resumed}"
                )
            for full_idx in range(2):
                out_pv_after = run_pv_s_client(["-groups", "X25519MLKEM768:X25519"])
                assert "HTTP/1.1 200 OK" in out_pv_after, (
                    f"pod-vault post-wrap full handshake #{full_idx + 1} failed:\n{out_pv_after}"
                )
            print(
                "  [PASS] pod-vault (4) X25519MLKEM768 + REQ_KIND_SEAL_NST + 10x TLS 1.3 resumption + 2x post-wrap full HS (>2x BUDDY_SLOTS) OK"
            )

            serial_text = "\n".join(qemu.serial_lines)
            assert "uws: PANIC" not in serial_text, (
                f"Scenario 9 unexpected PANIC:\n{serial_text}"
            )
        finally:
            sw.stop()
            qemu.stop()
        print("[PASS] Scenario 9")

def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run Secret Manager UWSTLS02 E2E tests in QEMU"
    )
    parser.add_argument(
        "--target-dir",
        type=Path,
        default=None,
        help="Optional Cargo target dir for caching the local-stub-endpoints kernel build",
    )
    parser.add_argument(
        "--legacy-virtio",
        action="store_true",
        help="Run QEMU with disable-modern=on to exercise the legacy virtio-net I/O path",
    )
    args = parser.parse_args()
    run_all_scenarios(target_dir=args.target_dir, legacy_virtio=args.legacy_virtio)
    return 0


if __name__ == "__main__":
    sys.exit(main())
