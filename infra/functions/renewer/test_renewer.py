"""Unit tests for the hardened off-server ACME renewer (`infra/functions/renewer/main.py`)."""

from __future__ import annotations

import base64
import datetime
import io
import json
import os
import sys
import types
import unittest
from contextlib import redirect_stdout
from typing import Any

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.x509.oid import ExtendedKeyUsageOID, NameOID

from bundle import (
    ABSENT_ACCT_PRIV,
    encode_tls13_cert_chain_entries,
    encode_uwstls02,
    parse_uwstls02,
)
import main as renewer


def _make_ca(cn: str = "Test Trust Root R1") -> tuple[ec.EllipticCurvePrivateKey, x509.Certificate]:
    key = ec.generate_private_key(ec.SECP384R1())
    now = datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc)
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, cn)])
    cert = (
        x509.CertificateBuilder()
        .subject_name(name)
        .issuer_name(name)
        .public_key(key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(now - datetime.timedelta(days=1))
        .not_valid_after(now + datetime.timedelta(days=3650))
        .add_extension(x509.BasicConstraints(ca=True, path_length=None), critical=True)
        .add_extension(
            x509.KeyUsage(
                digital_signature=False,
                content_commitment=False,
                key_encipherment=False,
                data_encipherment=False,
                key_agreement=False,
                key_cert_sign=True,
                crl_sign=True,
                encipher_only=False,
                decipher_only=False,
            ),
            critical=True,
        )
        .add_extension(
            x509.SubjectKeyIdentifier.from_public_key(key.public_key()), critical=False
        )
        .sign(key, hashes.SHA384())
    )
    return key, cert


def _make_leaf(
    ca_key: ec.EllipticCurvePrivateKey,
    ca_cert: x509.Certificate,
    domain: str = "example.com",
    *,
    san_domains: list[str] | None = None,
    not_before: datetime.datetime | None = None,
    not_after: datetime.datetime | None = None,
    leaf_key: ec.EllipticCurvePrivateKey | None = None,
) -> tuple[ec.EllipticCurvePrivateKey, x509.Certificate]:
    key = leaf_key or ec.generate_private_key(ec.SECP384R1())
    nb = not_before or datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc)
    na = not_after or (nb + datetime.timedelta(days=90))
    sans = [x509.DNSName(d) for d in (san_domains if san_domains is not None else [domain])]
    builder = (
        x509.CertificateBuilder()
        .subject_name(x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, domain)]))
        .issuer_name(ca_cert.subject)
        .public_key(key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(nb)
        .not_valid_after(na)
        .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
        .add_extension(
            x509.ExtendedKeyUsage([ExtendedKeyUsageOID.SERVER_AUTH]), critical=False
        )
        .add_extension(
            x509.AuthorityKeyIdentifier.from_issuer_public_key(ca_cert.public_key()),
            critical=False,
        )
    )
    if sans:
        builder = builder.add_extension(x509.SubjectAlternativeName(sans), critical=False)
    return key, builder.sign(ca_key, hashes.SHA384())


class _FakeResponse:
    def __init__(self, status_code: int, body: dict[str, Any] | None = None) -> None:
        self.status_code = status_code
        self._body = body or {}
        self.text = json.dumps(self._body)

    def json(self) -> dict[str, Any]:
        return self._body

    def raise_for_status(self) -> None:
        if self.status_code >= 400:
            raise RuntimeError(f"HTTP {self.status_code}: {self.text}")


class _FakeGcpSession:
    def __init__(
        self,
        *,
        tls_bundle: bytes | None = None,
        acct_secret: dict[str, Any] | None = None,
        ns_hosts: list[str] | None = None,
        guest_attrs_seq: list[dict[str, str]] | None = None,
        ari_window_start: str | None = None,
    ) -> None:
        self.tls_versions: list[tuple[str, bytes, bool]] = []
        if tls_bundle is not None:
            self.tls_versions.append(
                ("projects/p/secrets/uws-tls/versions/1", tls_bundle, True)
            )
        self.acct_secret = acct_secret
        self.ns_hosts = ns_hosts or ["ns1.example.net", "ns2.example.net"]
        self.guest_attrs_seq = list(guest_attrs_seq or [])
        self.ari_window_start = ari_window_start
        self.dns_changes: list[dict[str, Any]] = []
        self.dns_rrsets: list[dict[str, Any]] = []
        self.reset_calls = 0
        self.disabled_versions: list[str] = []
        self.acct_writes = 0

    def get(self, url: str, params: dict[str, Any] | None = None, timeout: int = 15) -> _FakeResponse:
        if "/secrets/uws-tls/versions/latest:access" in url:
            if not self.tls_versions:
                return _FakeResponse(404)
            _, raw, enabled = self.tls_versions[-1]
            if not enabled:
                return _FakeResponse(400, {"error": "FAILED_PRECONDITION: version is DISABLED"})
            return _FakeResponse(
                200, {"payload": {"data": base64.b64encode(raw).decode("ascii")}}
            )
        if "/secrets/uws-acme-account/versions/latest:access" in url:
            if self.acct_secret is None:
                return _FakeResponse(404)
            raw = json.dumps(self.acct_secret).encode("utf-8")
            return _FakeResponse(
                200, {"payload": {"data": base64.b64encode(raw).decode("ascii")}}
            )
        if url.endswith("/managedZones/zone-1"):
            return _FakeResponse(200, {"nameServers": [f"{n}." for n in self.ns_hosts]})
        if url.endswith("/rrsets"):
            return _FakeResponse(200, {"rrsets": list(self.dns_rrsets)})
        if "/changes/" in url:
            return _FakeResponse(200, {"id": "chg-1", "status": "done"})
        if url.endswith("/instances/uws-origin"):
            return _FakeResponse(200, {"status": "RUNNING"})
        if url.endswith("/getGuestAttributes"):
            attrs = self.guest_attrs_seq.pop(0) if self.guest_attrs_seq else {}
            items = [{"key": k, "value": v} for k, v in attrs.items()]
            return _FakeResponse(200, {"queryValue": {"items": items}})
        if url.endswith("/directory"):
            body: dict[str, Any] = {"newOrder": "https://acme.test/new-order"}
            if self.ari_window_start is not None:
                body["renewalInfo"] = "https://acme.test/ari"
            return _FakeResponse(200, body)
        if "/ari/" in url and self.ari_window_start is not None:
            return _FakeResponse(
                200, {"suggestedWindow": {"start": self.ari_window_start, "end": self.ari_window_start}}
            )
        return _FakeResponse(404)

    def post(self, url: str, json: dict[str, Any] | None = None, timeout: int = 15) -> _FakeResponse:
        if url.endswith("/secrets/uws-acme-account:addVersion"):
            assert json is not None
            raw = base64.b64decode(json["payload"]["data"]).decode("utf-8")
            import json as _json

            self.acct_secret = _json.loads(raw)
            self.acct_writes += 1
            return _FakeResponse(200, {"name": "projects/p/secrets/uws-acme-account/versions/1"})
        if url.endswith("/secrets/uws-tls:addVersion"):
            assert json is not None
            raw = base64.b64decode(json["payload"]["data"])
            ver = f"projects/p/secrets/uws-tls/versions/{len(self.tls_versions) + 1}"
            self.tls_versions.append((ver, raw, True))
            return _FakeResponse(200, {"name": ver})
        if url.endswith(":disable"):
            ver = url.split("/v1/", 1)[1].removesuffix(":disable")
            self.disabled_versions.append(ver)
            self.tls_versions = [
                (v, b, False if v == ver else en) for (v, b, en) in self.tls_versions
            ]
            return _FakeResponse(200, {"state": "DISABLED"})
        if url.endswith("/changes"):
            assert json is not None
            self.dns_changes.append(json)
            if json.get("additions"):
                self.dns_rrsets = list(json["additions"])
            elif json.get("deletions"):
                self.dns_rrsets = []
            return _FakeResponse(200, {"id": "chg-1", "status": "done"})
        if url.endswith("/reset"):
            self.reset_calls += 1
            return _FakeResponse(200, {"status": "DONE"})
        return _FakeResponse(404)


def _install_fake_acme_modules() -> None:
    if "acme" in sys.modules and "josepy" in sys.modules:
        return

    jose_mod = types.ModuleType("josepy")

    class _JWKEC:
        def __init__(self, key: Any) -> None:
            self.key = key

    jose_mod.JWKEC = _JWKEC  # type: ignore[attr-defined]
    sys.modules["josepy"] = jose_mod

    acme_mod = types.ModuleType("acme")
    chall_mod = types.ModuleType("acme.challenges")
    msg_mod = types.ModuleType("acme.messages")
    cli_mod = types.ModuleType("acme.client")

    class _DNS01:
        pass

    class _Reg:
        @classmethod
        def from_data(cls, **kw: Any) -> dict[str, Any]:
            return kw

    class _RegRes:
        def __init__(self, uri: str, body: Any = None) -> None:
            self.uri = uri
            self.body = body

    chall_mod.DNS01 = _DNS01  # type: ignore[attr-defined]
    msg_mod.NewRegistration = _Reg  # type: ignore[attr-defined]
    msg_mod.RegistrationResource = _RegRes  # type: ignore[attr-defined]
    msg_mod.Registration = lambda: {}  # type: ignore[attr-defined]
    sys.modules["acme"] = acme_mod
    sys.modules["acme.challenges"] = chall_mod
    sys.modules["acme.messages"] = msg_mod
    sys.modules["acme.client"] = cli_mod


class _FakeDnsChallBody:
    def __init__(self) -> None:
        from acme import challenges

        self.chall = challenges.DNS01()

    def response_and_validation(self, _jwk: Any) -> tuple[str, str]:
        return ("resp-ok", "txt-validation-token")


class _FakeAcmeClient:
    def __init__(self, ca_key: ec.EllipticCurvePrivateKey, ca_cert: x509.Certificate, domain: str) -> None:
        self.ca_key = ca_key
        self.ca_cert = ca_cert
        self.domain = domain
        self.net = types.SimpleNamespace(account=None)
        self.new_account_calls = 0
        self.answered = 0

    def new_account(self, _reg: Any) -> Any:
        from acme import messages

        self.new_account_calls += 1
        return messages.RegistrationResource(uri="https://acme.test/acct/1")

    def new_order(self, csr_pem: bytes) -> Any:
        csr = x509.load_pem_x509_csr(csr_pem)
        now = datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc)
        leaf_cert = (
            x509.CertificateBuilder()
            .subject_name(csr.subject)
            .issuer_name(self.ca_cert.subject)
            .public_key(csr.public_key())
            .serial_number(x509.random_serial_number())
            .not_valid_before(now - datetime.timedelta(minutes=5))
            .not_valid_after(now + datetime.timedelta(days=90))
            .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
            .add_extension(
                x509.SubjectAlternativeName([x509.DNSName(self.domain)]), critical=False
            )
            .add_extension(
                x509.AuthorityKeyIdentifier.from_issuer_public_key(self.ca_cert.public_key()),
                critical=False,
            )
            .sign(self.ca_key, hashes.SHA384())
        )
        self._issued_leaf = leaf_cert
        authz = types.SimpleNamespace(body=types.SimpleNamespace(challenges=[_FakeDnsChallBody()]))
        return types.SimpleNamespace(authorizations=[authz])

    def answer_challenge(self, _chall: Any, _resp: Any) -> None:
        self.answered += 1

    def poll_and_finalize(self, _order: Any, deadline: Any = None) -> Any:
        pem = (
            self._issued_leaf.public_bytes(serialization.Encoding.PEM)
            + self.ca_cert.public_bytes(serialization.Encoding.PEM)
        ).decode("ascii")
        return types.SimpleNamespace(fullchain_pem=pem)


class TestRenewer(unittest.TestCase):
    def setUp(self) -> None:
        _install_fake_acme_modules()
        self.ca_key, self.ca_cert = _make_ca()
        self.ca_pem = self.ca_cert.public_bytes(serialization.Encoding.PEM)
        self.now = int(datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc).timestamp())
        os.environ.update(
            {
                "UWS_PROJECT_ID": "p",
                "UWS_ZONE": "us-central1-a",
                "UWS_INSTANCE": "uws-origin",
                "UWS_TLS_SECRET": "uws-tls",
                "UWS_ACME_ACCOUNT_SECRET": "uws-acme-account",
                "UWS_DNS_ZONE": "zone-1",
                "UWS_ORIGIN_DOMAIN": "example.com",
                "UWS_ACME_DIRECTORY_URL": "https://acme-v02.api.letsencrypt.org/directory",
            }
        )

    def test_renewal_timing_ari_and_one_third_fallback_and_14d_warning(self) -> None:
        nb = datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc)
        _, cert_90d = _make_leaf(
            self.ca_key, self.ca_cert, not_before=nb, not_after=nb + datetime.timedelta(days=90)
        )
        # 40% remaining -> skip
        r, _ = renewer.should_renew_cert(cert_90d, int((nb + datetime.timedelta(days=54)).timestamp()))
        self.assertFalse(r)
        # 30% remaining (<= 1/3) -> renew
        r, _ = renewer.should_renew_cert(cert_90d, int((nb + datetime.timedelta(days=63)).timestamp()))
        self.assertTrue(r)
        # Short 6-day cert: 1.5 days remaining (<= 1/3) -> renew + <14d warning
        _, cert_6d = _make_leaf(
            self.ca_key, self.ca_cert, not_before=nb, not_after=nb + datetime.timedelta(days=6)
        )
        buf = io.StringIO()
        with redirect_stdout(buf):
            r_short, _ = renewer.should_renew_cert(
                cert_6d, int((nb + datetime.timedelta(days=4, hours=12)).timestamp())
            )
        self.assertTrue(r_short)
        self.assertIn("expires in under 14 days", buf.getvalue())

        # ARI suggestedWindow overrides fallback
        ari_dir = {"renewalInfo": "https://acme.test/ari"}
        r_ari_wait, _ = renewer.should_renew_cert(
            cert_90d,
            int((nb + datetime.timedelta(days=65)).timestamp()),
            directory_json=ari_dir,
            http_get=lambda _: _FakeResponse(200, {"suggestedWindow": {"start": "2026-03-20T00:00:00Z"}}),
        )
        self.assertFalse(r_ari_wait)
        r_ari_go, _ = renewer.should_renew_cert(
            cert_90d,
            int((nb + datetime.timedelta(days=10)).timestamp()),
            directory_json=ari_dir,
            http_get=lambda _: _FakeResponse(200, {"suggestedWindow": {"start": "2026-01-05T00:00:00Z"}}),
        )
        self.assertTrue(r_ari_go)

        # UWS_CERT_RENEW_DAYS overrides 1/3 threshold when smaller, but is capped at lifetime // 3
        old_renew_days = os.environ.get("UWS_CERT_RENEW_DAYS")
        try:
            os.environ["UWS_CERT_RENEW_DAYS"] = "15"
            # 90d cert with 20d remaining: > 15d -> skip (even though <= 1/3 = 30d)
            r_env_wait, _ = renewer.should_renew_cert(
                cert_90d, int((nb + datetime.timedelta(days=70)).timestamp())
            )
            self.assertFalse(r_env_wait)
            # 90d cert with 10d remaining: <= 15d -> renew
            r_env_go, _ = renewer.should_renew_cert(
                cert_90d, int((nb + datetime.timedelta(days=80)).timestamp())
            )
            self.assertTrue(r_env_go)
        finally:
            if old_renew_days is None:
                os.environ.pop("UWS_CERT_RENEW_DAYS", None)
            else:
                os.environ["UWS_CERT_RENEW_DAYS"] = old_renew_days

    def test_authoritative_dns_polling_waits_for_all_ns_and_cleans_up(self) -> None:
        calls = {"ns1": 0, "ns2": 0}

        def query_fn(ns: str, fqdn: str) -> list[str]:
            calls[ns] += 1
            if ns == "ns1":
                return ["tok"]
            return ["tok"] if calls["ns2"] >= 2 else []

        renewer._wait_for_authoritative_dns_txt(
            ["ns1", "ns2"],
            "_acme-challenge.example.com.",
            "tok",
            query_fn=query_fn,
            timeout_secs=10.0,
            poll_interval_secs=0.0,
            sleep_fn=lambda _: None,
        )
        self.assertEqual(calls["ns2"], 2)

        with self.assertRaises(TimeoutError):
            t = [0.0]

            def mono() -> float:
                t[0] += 5.0
                return t[0]

            renewer._wait_for_authoritative_dns_txt(
                ["ns1", "ns2"],
                "_acme-challenge.example.com.",
                "tok",
                query_fn=lambda ns, _: ["tok"] if ns == "ns1" else [],
                timeout_secs=10.0,
                poll_interval_secs=0.0,
                sleep_fn=lambda _: None,
                monotonic_fn=mono,
            )

    def test_pre_upload_validation_rejects_all_bad_cases_and_accepts_valid(self) -> None:
        nb = datetime.datetime.fromtimestamp(self.now - 60, tz=datetime.timezone.utc)
        na = datetime.datetime.fromtimestamp(self.now + 90 * 86400, tz=datetime.timezone.utc)
        leaf_key, leaf_cert = _make_leaf(self.ca_key, self.ca_cert, not_before=nb, not_after=na)
        prod_dir = "https://acme-v02.api.letsencrypt.org/directory"

        # Valid
        _, out_na, bundle = renewer.validate_issued_cert_and_bundle(
            leaf_key=leaf_key,
            certs=[leaf_cert, self.ca_cert],
            domain="example.com",
            directory_url=prod_dir,
            now_unix=self.now,
            trust_store_pem=self.ca_pem,
        )
        _, p_acct, _, _ = parse_uwstls02(bundle)
        self.assertEqual(p_acct, ABSENT_ACCT_PRIV)
        self.assertEqual(out_na, int(na.timestamp()))

        # 1. Wrong private key
        other_key = ec.generate_private_key(ec.SECP384R1())
        with self.assertRaises(ValueError):
            renewer.validate_issued_cert_and_bundle(
                leaf_key=other_key,
                certs=[leaf_cert, self.ca_cert],
                domain="example.com",
                directory_url=prod_dir,
                now_unix=self.now,
                trust_store_pem=self.ca_pem,
            )

        # 2. Wrong/extra SAN
        k_san, c_san = _make_leaf(
            self.ca_key,
            self.ca_cert,
            san_domains=["example.com", "evil.com"],
            not_before=nb,
            not_after=na,
        )
        with self.assertRaises(ValueError):
            renewer.validate_issued_cert_and_bundle(
                leaf_key=k_san,
                certs=[c_san, self.ca_cert],
                domain="example.com",
                directory_url=prod_dir,
                now_unix=self.now,
                trust_store_pem=self.ca_pem,
            )

        # 3. Untrusted root
        _, rogue_ca = _make_ca("Rogue CA")
        with self.assertRaises(Exception):
            renewer.validate_issued_cert_and_bundle(
                leaf_key=leaf_key,
                certs=[leaf_cert, self.ca_cert],
                domain="example.com",
                directory_url=prod_dir,
                now_unix=self.now,
                trust_store_pem=rogue_ca.public_bytes(serialization.Encoding.PEM),
            )

        # 4. Staging CA on production directory (allowed on staging directory)
        st_key, st_ca = _make_ca("(STAGING) Artificial Apricot R3")
        k_st, c_st = _make_leaf(st_key, st_ca, not_before=nb, not_after=na)
        with self.assertRaises(ValueError):
            renewer.validate_issued_cert_and_bundle(
                leaf_key=k_st,
                certs=[c_st, st_ca],
                domain="example.com",
                directory_url=prod_dir,
                now_unix=self.now,
                trust_store_pem=st_ca.public_bytes(serialization.Encoding.PEM),
            )
        renewer.validate_issued_cert_and_bundle(
            leaf_key=k_st,
            certs=[c_st, st_ca],
            domain="example.com",
            directory_url="https://acme-staging-v02.api.letsencrypt.org/directory",
            now_unix=self.now,
            trust_store_pem=st_ca.public_bytes(serialization.Encoding.PEM),
        )

        # 5. Sensible not_after (too soon)
        k_soon, c_soon = _make_leaf(
            self.ca_key,
            self.ca_cert,
            not_before=nb,
            not_after=datetime.datetime.fromtimestamp(self.now + 3600, tz=datetime.timezone.utc),
        )
        with self.assertRaises(ValueError):
            renewer.validate_issued_cert_and_bundle(
                leaf_key=k_soon,
                certs=[c_soon, self.ca_cert],
                domain="example.com",
                directory_url=prod_dir,
                now_unix=self.now,
                trust_store_pem=self.ca_pem,
            )

    def test_run_renewer_account_reuse_activation_and_rollback(self) -> None:
        expected_na = int(
            (datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc) + datetime.timedelta(days=90)).timestamp()
        )
        fake_cli = _FakeAcmeClient(self.ca_key, self.ca_cert, "example.com")
        sess = _FakeGcpSession(
            guest_attrs_seq=[
                {"heartbeat": str(self.now - 10), "tls_not_after": "0"},
                {"heartbeat": str(self.now + 5), "tls_not_after": str(expected_na)},
            ]
        )

        # Run 1: creates ACME account, issues cert, activates via guest attributes
        renewer.run_renewer(
            session=sess,
            acme_client_factory=lambda _jwk, _dir: (fake_cli, {}),
            ns_query_fn=lambda _ns, _fqdn: ["txt-validation-token"],
            trust_store_pem=self.ca_pem,
            time_fn=lambda: float(self.now),
            sleep_fn=lambda _: None,
        )
        self.assertEqual(fake_cli.new_account_calls, 1)
        self.assertEqual(sess.acct_writes, 1)
        self.assertEqual(sess.reset_calls, 1)
        self.assertEqual(sess.disabled_versions, [])
        self.assertEqual(sess.dns_rrsets, [])  # TXT record cleaned up
        _, acct_priv, _, _ = parse_uwstls02(sess.tls_versions[-1][1])
        self.assertEqual(acct_priv, ABSENT_ACCT_PRIV)

        # Run 2: force renewal via expired cert, verify ACME account reused & rollback on activation timeout
        old_nb = datetime.datetime(2025, 1, 1, tzinfo=datetime.timezone.utc)
        old_na = datetime.datetime(2025, 4, 1, tzinfo=datetime.timezone.utc)
        old_k, old_c = _make_leaf(self.ca_key, self.ca_cert, not_before=old_nb, not_after=old_na)
        old_bundle = encode_uwstls02(
            old_k.private_numbers().private_value.to_bytes(48, "big"),
            ABSENT_ACCT_PRIV,
            int(old_na.timestamp()),
            encode_tls13_cert_chain_entries([old_c.public_bytes(serialization.Encoding.DER)]),
        )
        sess.tls_versions = [("projects/p/secrets/uws-tls/versions/1", old_bundle, True)]
        sess.guest_attrs_seq = [{"heartbeat": str(self.now + 5), "tls_not_after": "12345"}]
        sess.reset_calls = 0
        mono_t = [0.0]

        def mono() -> float:
            mono_t[0] += 70.0
            return mono_t[0]

        with self.assertRaises(renewer.ActivationError):
            renewer.run_renewer(
                session=sess,
                acme_client_factory=lambda _jwk, _dir: (fake_cli, {}),
                ns_query_fn=lambda _ns, _fqdn: ["txt-validation-token"],
                trust_store_pem=self.ca_pem,
                time_fn=lambda: float(self.now),
                sleep_fn=lambda _: None,
                monotonic_fn=mono,
            )
        self.assertEqual(fake_cli.new_account_calls, 1)  # reused existing account!
        self.assertEqual(sess.disabled_versions, [])  # latest version left enabled so versions/latest stays readable
        self.assertEqual(sess.reset_calls, 1)  # initial reset only; ERROR logged + ActivationError raised
        self.assertEqual(sess.dns_rrsets, [])  # TXT record cleaned up

    def test_force_recovers_from_disabled_400_and_corrupt_bundle(self) -> None:
        expected_na = int(
            (datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc) + datetime.timedelta(days=90)).timestamp()
        )
        fake_cli = _FakeAcmeClient(self.ca_key, self.ca_cert, "example.com")

        # 1. Disabled latest version (HTTP 400 FAILED_PRECONDITION): fails when force=False, recovers when force=True
        sess_disabled = _FakeGcpSession(
            guest_attrs_seq=[{"heartbeat": str(self.now + 5), "tls_not_after": str(expected_na)}]
        )
        sess_disabled.tls_versions = [("projects/p/secrets/uws-tls/versions/1", b"ignored", False)]
        with self.assertRaises(RuntimeError):
            renewer.run_renewer(
                force=False,
                session=sess_disabled,
                acme_client_factory=lambda _jwk, _dir: (fake_cli, {}),
                ns_query_fn=lambda _ns, _fqdn: ["txt-validation-token"],
                trust_store_pem=self.ca_pem,
                time_fn=lambda: float(self.now),
                sleep_fn=lambda _: None,
            )

        buf_400 = io.StringIO()
        with redirect_stdout(buf_400):
            renewer.run_renewer(
                force=True,
                session=sess_disabled,
                acme_client_factory=lambda _jwk, _dir: (fake_cli, {}),
                ns_query_fn=lambda _ns, _fqdn: ["txt-validation-token"],
                trust_store_pem=self.ca_pem,
                time_fn=lambda: float(self.now),
                sleep_fn=lambda _: None,
            )
        self.assertIn("HTTP 400", buf_400.getvalue())
        self.assertEqual(len(sess_disabled.tls_versions), 2)
        self.assertEqual(sess_disabled.reset_calls, 1)

        # 2. Corrupt UWSTLS02 payload: fails when force=False, recovers when force=True
        sess_corrupt = _FakeGcpSession(
            tls_bundle=b"BADMAGIC" + b"\x00" * 120,
            guest_attrs_seq=[{"heartbeat": str(self.now + 5), "tls_not_after": str(expected_na)}],
        )
        with self.assertRaises(ValueError):
            renewer.run_renewer(
                force=False,
                session=sess_corrupt,
                acme_client_factory=lambda _jwk, _dir: (fake_cli, {}),
                ns_query_fn=lambda _ns, _fqdn: ["txt-validation-token"],
                trust_store_pem=self.ca_pem,
                time_fn=lambda: float(self.now),
                sleep_fn=lambda _: None,
            )

        buf_corrupt = io.StringIO()
        with redirect_stdout(buf_corrupt):
            renewer.run_renewer(
                force=True,
                session=sess_corrupt,
                acme_client_factory=lambda _jwk, _dir: (fake_cli, {}),
                ns_query_fn=lambda _ns, _fqdn: ["txt-validation-token"],
                trust_store_pem=self.ca_pem,
                time_fn=lambda: float(self.now),
                sleep_fn=lambda _: None,
            )
        self.assertIn("corrupt", buf_corrupt.getvalue())
        self.assertEqual(len(sess_corrupt.tls_versions), 2)
        self.assertEqual(sess_corrupt.reset_calls, 1)


if __name__ == "__main__":
    unittest.main()
