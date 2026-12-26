"""UWSTLS02 (P-384) binary bundle encoder/parser matching `crates/gcp-codecs/src/bundle.rs`."""

from __future__ import annotations

import struct

UWSTLS02_MAGIC = b"UWSTLS02"
HEADER_LEN = 114
MAX_CHAIN_LEN = 6144
MAX_BUNDLE_LEN = HEADER_LEN + MAX_CHAIN_LEN  # 6258
ABSENT_ACCT_PRIV = b"\x00" * 48


def encode_tls13_cert_chain_entries(cert_ders: list[bytes]) -> bytes:
    """Encode DER X.509 certificates into a TLS 1.3 CertificateEntry list."""
    if not cert_ders:
        raise ValueError("cert_ders must be non-empty")
    out = bytearray()
    for der in cert_ders:
        if not der or len(der) > 0xFFFFFF:
            raise ValueError(f"invalid certificate DER length: {len(der)}")
        out.extend(len(der).to_bytes(3, "big"))
        out.extend(der)
        out.extend(b"\x00\x00")  # empty extensions
    if len(out) > MAX_CHAIN_LEN:
        raise ValueError(f"encoded chain exceeds {MAX_CHAIN_LEN} bytes: {len(out)}")
    return bytes(out)


def parse_tls13_cert_chain_entries(chain_entries: bytes) -> list[bytes]:
    """Parse a TLS 1.3 CertificateEntry list back into individual DER X.509 certificates."""
    if not chain_entries or len(chain_entries) > MAX_CHAIN_LEN:
        raise ValueError(f"invalid chain_entries length: {len(chain_entries)}")
    certs: list[bytes] = []
    pos = 0
    while pos < len(chain_entries):
        if pos + 3 > len(chain_entries):
            raise ValueError("truncated CertificateEntry length")
        cert_len = int.from_bytes(chain_entries[pos : pos + 3], "big")
        pos += 3
        if cert_len == 0 or pos + cert_len + 2 > len(chain_entries):
            raise ValueError(f"invalid CertificateEntry cert_len={cert_len} at {pos}")
        certs.append(chain_entries[pos : pos + cert_len])
        pos += cert_len
        ext_len = int.from_bytes(chain_entries[pos : pos + 2], "big")
        pos += 2
        if ext_len != 0:
            raise ValueError(f"unexpected non-empty CertificateEntry extensions: {ext_len}")
    if not certs:
        raise ValueError("empty CertificateEntry list")
    return certs


def encode_uwstls02(
    cert_priv_scalar: bytes,
    acct_priv_scalar: bytes,
    not_after_unix_secs: int,
    cert_chain_entries: bytes,
) -> bytes:
    """Encode a `UWSTLS02` bundle matching `uws_gcp_codecs::encode_tls_secret_bundle_v2`."""
    if len(cert_priv_scalar) != 48:
        raise ValueError(f"cert_priv_scalar must be 48 bytes, got {len(cert_priv_scalar)}")
    if len(acct_priv_scalar) != 48:
        raise ValueError(f"acct_priv_scalar must be 48 bytes, got {len(acct_priv_scalar)}")
    if not (0 <= not_after_unix_secs < (1 << 64)):
        raise ValueError(f"not_after_unix_secs out of u64 range: {not_after_unix_secs}")
    clen = len(cert_chain_entries)
    if clen == 0 or clen > MAX_CHAIN_LEN:
        raise ValueError(f"cert_chain_entries length must be 1..={MAX_CHAIN_LEN}, got {clen}")
    return (
        UWSTLS02_MAGIC
        + cert_priv_scalar
        + acct_priv_scalar
        + struct.pack(">QH", not_after_unix_secs, clen)
        + cert_chain_entries
    )


def parse_uwstls02(buf: bytes) -> tuple[bytes, bytes, int, bytes]:
    """Parse and validate a `UWSTLS02` bundle, returning (cert_priv, acct_priv, not_after, chain)."""
    if len(buf) < HEADER_LEN + 1 or len(buf) > MAX_BUNDLE_LEN:
        raise ValueError(f"invalid UWSTLS02 length: {len(buf)}")
    if buf[:8] != UWSTLS02_MAGIC:
        raise ValueError(f"bad UWSTLS02 magic: {buf[:8]!r}")
    cert_priv = buf[8:56]
    acct_priv = buf[56:104]
    not_after, clen = struct.unpack(">QH", buf[104:114])
    if clen == 0 or clen > MAX_CHAIN_LEN or HEADER_LEN + clen != len(buf):
        raise ValueError(f"invalid cert_chain_len={clen} for total len={len(buf)}")
    return cert_priv, acct_priv, not_after, buf[114 : 114 + clen]
