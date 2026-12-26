"""Unit tests for `UWSTLS02` bundle encoder/parser against `uws_gcp_codecs` golden vectors."""

import struct
import unittest

from bundle import (
    UWSTLS02_MAGIC,
    encode_tls13_cert_chain_entries,
    encode_uwstls02,
    parse_tls13_cert_chain_entries,
    parse_uwstls02,
)


class TestUwsTls02Bundle(unittest.TestCase):
    def test_golden_vector_matches_rust_uws_gcp_codecs(self) -> None:
        # Matches `crates/gcp-codecs/src/tests.rs::uwstls02_golden_vector` byte-for-byte.
        cert_priv = bytes(range(0x11, 0x11 + 48))
        acct_priv = b"\x00" * 48
        not_after = 1_900_000_000
        chain_entries = encode_tls13_cert_chain_entries(
            [bytes([0x30, 0x82, 0x01]), bytes([0x30, 0x00])]
        )
        self.assertEqual(
            chain_entries,
            bytes([0x00, 0x00, 0x03, 0x30, 0x82, 0x01, 0x00, 0x00, 0x00, 0x00, 0x02, 0x30, 0x00, 0x00, 0x00]),
        )
        bundle = encode_uwstls02(cert_priv, acct_priv, not_after, chain_entries)
        self.assertEqual(len(bundle), 114 + len(chain_entries))
        self.assertEqual(bundle[:8], UWSTLS02_MAGIC)
        self.assertEqual(bundle[8:56], cert_priv)
        self.assertEqual(bundle[56:104], acct_priv)
        self.assertEqual(bundle[104:112], struct.pack(">Q", not_after))
        self.assertEqual(bundle[112:114], struct.pack(">H", len(chain_entries)))
        self.assertEqual(bundle[114:], chain_entries)

        p_cert, p_acct, p_na, p_chain = parse_uwstls02(bundle)
        self.assertEqual(p_cert, cert_priv)
        self.assertEqual(p_acct, acct_priv)
        self.assertEqual(p_na, not_after)
        self.assertEqual(p_chain, chain_entries)

    def test_rejects_bad_magic_and_truncated(self) -> None:
        cert_priv = b"\x22" * 48
        acct_priv = b"\x33" * 48
        chain = encode_tls13_cert_chain_entries([b"\x30\x00"])
        bundle = encode_uwstls02(cert_priv, acct_priv, 1_900_000_000, chain)
        with self.assertRaises(ValueError):
            parse_uwstls02(b"UWSTLS01" + bundle[8:])
        with self.assertRaises(ValueError):
            parse_uwstls02(bundle[:-1])

    def test_chain_entries_roundtrip_and_rejects_bad(self) -> None:
        certs = [b"\x30\x82\x01\x01", b"\x30\x02\x00"]
        encoded = encode_tls13_cert_chain_entries(certs)
        self.assertEqual(parse_tls13_cert_chain_entries(encoded), certs)
        with self.assertRaises(ValueError):
            parse_tls13_cert_chain_entries(b"")
        with self.assertRaises(ValueError):
            parse_tls13_cert_chain_entries(encoded[:-1])
        # Non-zero extensions length rejected
        bad_ext = encoded[:-1] + b"\x01"
        with self.assertRaises(ValueError):
            parse_tls13_cert_chain_entries(bad_ext)


if __name__ == "__main__":
    unittest.main()
