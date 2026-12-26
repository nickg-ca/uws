"""Off-server ACME v2 DNS-01 certificate renewer for `uws-origin`."""

from __future__ import annotations

import argparse
import base64
import datetime
import json
import os
import time
from typing import Any, Callable

try:
    import functions_framework
except ImportError:  # pragma: no cover - optional for offline unit tests
    functions_framework = None  # type: ignore[assignment]

try:
    import google.auth
    from google.auth.transport.requests import AuthorizedSession
except ImportError:  # pragma: no cover - optional for offline unit tests
    google = None  # type: ignore[assignment]
    AuthorizedSession = None  # type: ignore[assignment,misc]

try:
    import requests as _requests
except ImportError:  # pragma: no cover - optional for offline unit tests
    _requests = None  # type: ignore[assignment]

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.x509.oid import NameOID
from cryptography.x509.verification import PolicyBuilder, Store

from bundle import (
    ABSENT_ACCT_PRIV,
    encode_tls13_cert_chain_entries,
    encode_uwstls02,
    parse_tls13_cert_chain_entries,
    parse_uwstls02,
)

DNS_POLL_TIMEOUT_SECS = 120.0
DNS_POLL_INTERVAL_SECS = 3.0
ACTIVATION_TIMEOUT_SECS = 120.0
ACTIVATION_POLL_INTERVAL_SECS = 5.0
CERT_EXPIRY_ALERT_SECS = 14 * 86400
MAX_CERT_VALIDITY_SECS = 180 * 86400
MIN_CERT_VALIDITY_SECS = 86400
MAX_CLOCK_SKEW_SECS = 300


class ActivationError(RuntimeError):
    """Raised when post-upload origin activation fails.

    Secret Manager's `versions/latest` alias always resolves to the highest version
    number even if that version is disabled, so this does not roll back to a previous
    version; the uploaded version stays enabled and an ERROR is logged to trigger alerting.
    """


def log(severity: str, msg: str, **fields: object) -> None:
    print(json.dumps({"severity": severity, "message": f"[renewer] {msg}", **fields}), flush=True)


def _b64url_nopad(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def is_production_directory(directory_url: str) -> bool:
    return "staging" not in directory_url.lower()


def _dns01_record_name(domain: str) -> str:
    return f"_acme-challenge.{domain.rstrip('.')}."


def compute_ari_cert_id(cert: x509.Certificate) -> str:
    """Compute RFC 9773 ACME Renewal Information (ARI) CertID: `b64url(AKI) || '.' || b64url(serial)`."""
    aki = cert.extensions.get_extension_for_class(x509.AuthorityKeyIdentifier).value
    if aki.key_identifier is None:
        raise ValueError("certificate AuthorityKeyIdentifier missing key_identifier")
    serial = cert.serial_number
    nbytes = max(1, (serial.bit_length() + 7) // 8)
    serial_bytes = serial.to_bytes(nbytes, "big")
    if serial_bytes[0] & 0x80:
        serial_bytes = b"\x00" + serial_bytes
    return f"{_b64url_nopad(aki.key_identifier)}.{_b64url_nopad(serial_bytes)}"


def check_ari_renewal(
    http_get: Callable[[str], Any],
    directory_json: dict[str, Any],
    leaf_cert: x509.Certificate,
    now_unix: int,
) -> tuple[bool, str] | None:
    """Query ACME ARI `renewalInfo` if advertised; return `(should_renew, reason)` or `None` on fallback."""
    ari_base = directory_json.get("renewalInfo")
    if not ari_base:
        return None
    try:
        cert_id = compute_ari_cert_id(leaf_cert)
        url = f"{str(ari_base).rstrip('/')}/{cert_id}"
        resp = http_get(url)
        if getattr(resp, "status_code", 0) != 200:
            return None
        data = resp.json()
        start_str = data["suggestedWindow"]["start"]
        start_dt = datetime.datetime.fromisoformat(start_str.replace("Z", "+00:00"))
        start_unix = int(start_dt.timestamp())
        return (now_unix >= start_unix, f"ari window start={start_str}")
    except Exception:
        return None


def should_renew_cert(
    leaf_cert: x509.Certificate,
    now_unix: int,
    *,
    directory_json: dict[str, Any] | None = None,
    http_get: Callable[[str], Any] | None = None,
) -> tuple[bool, str]:
    """Decide whether to renew: ARI `suggestedWindow` first, else `< 1/3` lifetime remaining."""
    not_before = int(leaf_cert.not_valid_before_utc.timestamp())
    not_after = int(leaf_cert.not_valid_after_utc.timestamp())
    remaining = not_after - now_unix
    lifetime = max(1, not_after - not_before)

    if remaining < CERT_EXPIRY_ALERT_SECS:
        log(
            "WARNING",
            "certificate expires in under 14 days",
            remaining_days=round(remaining / 86400.0, 2),
            not_after=not_after,
        )

    if directory_json is not None and http_get is not None:
        ari_res = check_ari_renewal(http_get, directory_json, leaf_cert, now_unix)
        if ari_res is not None:
            return ari_res

    # Fallback: renew once within `UWS_CERT_RENEW_DAYS` (capped at 1/3 of lifetime for
    # short-lived certs) or when <= 1/3 of certificate lifetime remains.
    renew_days_raw = os.environ.get("UWS_CERT_RENEW_DAYS", "").strip()
    if renew_days_raw:
        try:
            renew_days = int(renew_days_raw)
        except ValueError:
            renew_days = 0
        if renew_days > 0:
            threshold = min(renew_days * 86400, lifetime // 3)
            if remaining <= threshold:
                return True, f"remaining {remaining}s <= {threshold}s (UWS_CERT_RENEW_DAYS={renew_days})"
            return False, f"remaining {remaining}s > {threshold}s (UWS_CERT_RENEW_DAYS={renew_days})"

    if remaining <= 0 or remaining * 3 <= lifetime:
        return True, f"remaining {remaining}s <= 1/3 of lifetime {lifetime}s"
    return False, f"remaining {remaining}s > 1/3 of lifetime {lifetime}s"


def _load_or_create_acme_account(
    session: Any,
    project: str,
    acct_secret_id: str,
    directory_url: str,
    email: str,
    acme_client_factory: Callable[[Any, str], tuple[Any, dict[str, Any]]] | None = None,
) -> tuple[ec.EllipticCurvePrivateKey, Any, dict[str, Any], Any]:
    """Load persistent P-384 ACME account from Secret Manager or register once and persist."""
    from acme import client, messages
    import josepy as jose

    sm_acct_base = (
        f"https://secretmanager.googleapis.com/v1/projects/{project}/secrets/{acct_secret_id}"
    )
    acc = session.get(f"{sm_acct_base}/versions/latest:access", timeout=15)
    stored: dict[str, Any] | None = None
    if acc.status_code == 200:
        raw = base64.b64decode(acc.json()["payload"]["data"]).decode("utf-8")
        stored = json.loads(raw)
        acct_key = serialization.load_pem_private_key(
            stored["key_pem"].encode("ascii"), password=None
        )
        if not isinstance(acct_key, ec.EllipticCurvePrivateKey):
            raise ValueError("stored ACME account key is not EC")
    elif acc.status_code == 404:
        acct_key = ec.generate_private_key(ec.SECP384R1())
    else:
        acc.raise_for_status()
        raise RuntimeError(f"unexpected status {acc.status_code} reading {acct_secret_id}")

    acct_jwk = jose.JWKEC(key=acct_key)
    if acme_client_factory is not None:
        acme_cli, dir_json = acme_client_factory(acct_jwk, directory_url)
    else:
        net = client.ClientNetwork(acct_jwk, alg=jose.ES384, user_agent="uws-cert-renewer/2.0")
        dir_json = net.get(directory_url).json()
        directory = messages.Directory.from_json(dir_json)
        acme_cli = client.ClientV2(directory, net=net)

    if (
        stored is not None
        and stored.get("uri")
        and stored.get("directory_url") == directory_url
    ):
        regr = messages.RegistrationResource(
            uri=stored["uri"],
            body=messages.Registration(),
        )
        acme_cli.net.account = regr
        return acct_key, acct_jwk, dir_json, acme_cli

    reg = messages.NewRegistration.from_data(
        email=email or None, terms_of_service_agreed=True
    )
    regr = acme_cli.new_account(reg)
    key_pem = acct_key.private_bytes(
        encoding=serialization.Encoding.PEM,
        format=serialization.PrivateFormat.PKCS8,
        encryption_algorithm=serialization.NoEncryption(),
    ).decode("ascii")
    payload = json.dumps(
        {
            "key_pem": key_pem,
            "uri": regr.uri,
            "directory_url": directory_url,
        }
    ).encode("utf-8")
    session.post(
        f"{sm_acct_base}:addVersion",
        json={"payload": {"data": base64.b64encode(payload).decode("ascii")}},
        timeout=15,
    ).raise_for_status()
    log("INFO", "persisted ACME account registration", secret=acct_secret_id, uri=regr.uri)
    return acct_key, acct_jwk, dir_json, acme_cli


def _cloud_dns_upsert_txt(
    session: Any, project: str, zone: str, fqdn: str, txt_val: str
) -> None:
    base = f"https://dns.googleapis.com/dns/v1/projects/{project}/managedZones/{zone}"
    rrsets_url = f"{base}/rrsets"
    resp = session.get(rrsets_url, params={"name": fqdn, "type": "TXT"}, timeout=15)
    resp.raise_for_status()
    deletions = resp.json().get("rrsets", [])
    change = {
        "deletions": deletions,
        "additions": [
            {
                "name": fqdn,
                "type": "TXT",
                "ttl": 60,
                "rrdatas": [f'"{txt_val}"'],
            }
        ],
    }
    ch_resp = session.post(f"{base}/changes", json=change, timeout=15)
    ch_resp.raise_for_status()
    ch_id = ch_resp.json()["id"]
    for _ in range(30):
        st = session.get(f"{base}/changes/{ch_id}", timeout=15)
        st.raise_for_status()
        if st.json().get("status") == "done":
            return
        time.sleep(2)
    raise TimeoutError(f"Cloud DNS change {ch_id} did not finish")


def _cloud_dns_delete_txt(session: Any, project: str, zone: str, fqdn: str) -> None:
    base = f"https://dns.googleapis.com/dns/v1/projects/{project}/managedZones/{zone}"
    resp = session.get(f"{base}/rrsets", params={"name": fqdn, "type": "TXT"}, timeout=15)
    resp.raise_for_status()
    deletions = resp.json().get("rrsets", [])
    if deletions:
        session.post(f"{base}/changes", json={"deletions": deletions}, timeout=15).raise_for_status()


def _get_zone_authoritative_ns(session: Any, project: str, dns_zone: str) -> list[str]:
    url = f"https://dns.googleapis.com/dns/v1/projects/{project}/managedZones/{dns_zone}"
    resp = session.get(url, timeout=15)
    resp.raise_for_status()
    ns_list = [str(ns).rstrip(".") for ns in (resp.json().get("nameServers") or []) if ns]
    if not ns_list:
        raise RuntimeError(f"managed zone {dns_zone} returned no nameServers")
    return ns_list


def _default_query_ns_txt(ns_host: str, fqdn: str) -> list[str]:  # pragma: no cover
    import dns.resolver

    sys_res = dns.resolver.Resolver()
    ns_ips = [r.address for r in sys_res.resolve(ns_host, "A", lifetime=5.0)]
    auth_res = dns.resolver.Resolver(configure=False)
    auth_res.nameservers = ns_ips
    auth_res.lifetime = 5.0
    ans = auth_res.resolve(fqdn, "TXT")
    out: list[str] = []
    for rdata in ans:
        out.append(b"".join(rdata.strings).decode("utf-8", errors="replace"))
    return out


def _wait_for_authoritative_dns_txt(
    ns_hosts: list[str],
    fqdn: str,
    expected_txt: str,
    *,
    query_fn: Callable[[str, str], list[str]] | None = None,
    timeout_secs: float = DNS_POLL_TIMEOUT_SECS,
    poll_interval_secs: float = DNS_POLL_INTERVAL_SECS,
    sleep_fn: Callable[[float], None] = time.sleep,
    monotonic_fn: Callable[[], float] = time.monotonic,
) -> None:
    """Poll every authoritative nameserver until all return `expected_txt` for `fqdn`."""
    if not ns_hosts:
        raise ValueError("ns_hosts must be non-empty")
    qfn = query_fn or _default_query_ns_txt
    deadline = monotonic_fn() + timeout_secs
    while True:
        missing: list[str] = []
        for ns in ns_hosts:
            try:
                vals = qfn(ns, fqdn)
                if expected_txt not in vals:
                    missing.append(ns)
            except Exception:
                missing.append(ns)
        if not missing:
            return
        if monotonic_fn() >= deadline:
            raise TimeoutError(
                f"authoritative DNS-01 TXT {fqdn} not visible on {missing} within {timeout_secs}s"
            )
        sleep_fn(poll_interval_secs)


def _load_trust_store(trust_store_pem: bytes | None = None) -> Store:
    if trust_store_pem is not None:
        certs = x509.load_pem_x509_certificates(trust_store_pem)
        return Store(certs)
    pem_file = os.environ.get("UWS_TRUST_STORE_PEM_FILE", "").strip()
    if pem_file:
        with open(pem_file, "rb") as f:
            return Store(x509.load_pem_x509_certificates(f.read()))
    import certifi  # pragma: no cover

    with open(certifi.where(), "rb") as f:  # pragma: no cover
        return Store(x509.load_pem_x509_certificates(f.read()))


def validate_issued_cert_and_bundle(
    *,
    leaf_key: ec.EllipticCurvePrivateKey,
    certs: list[x509.Certificate],
    domain: str,
    directory_url: str,
    now_unix: int,
    trust_store_pem: bytes | None = None,
) -> tuple[bytes, int, bytes]:
    """Validate all 6 pre-upload invariants and return `(leaf_scalar, not_after, bundle)`."""
    if not certs:
        raise ValueError("empty certificate chain")
    leaf = certs[0]
    intermediates = certs[1:]

    # 1. Leaf public key matches private key (SECP384R1).
    leaf_pub = leaf.public_key()
    expected_pub = leaf_key.public_key()
    if not isinstance(leaf_pub, ec.EllipticCurvePublicKey) or not isinstance(
        leaf_pub.curve, ec.SECP384R1
    ):
        raise ValueError("leaf certificate public key is not ECDSA P-384")
    if leaf_pub.public_numbers() != expected_pub.public_numbers():
        raise ValueError("leaf certificate public key does not match private key")

    # 2. SAN is exact configured domain (no extra or wildcard SANs).
    try:
        san_ext = leaf.extensions.get_extension_for_class(x509.SubjectAlternativeName).value
    except x509.ExtensionNotFound as exc:
        raise ValueError("leaf certificate missing SubjectAlternativeName extension") from exc
    dns_names = san_ext.get_values_for_type(x509.DNSName)
    if len(san_ext) != 1 or dns_names != [domain]:
        raise ValueError(f"leaf SAN mismatch: expected [{domain!r}], got {list(san_ext)!r}")

    # 3. Chain verifies to a trusted root.
    store = _load_trust_store(trust_store_pem)
    verify_time = datetime.datetime.fromtimestamp(now_unix, tz=datetime.timezone.utc)
    verifier = PolicyBuilder().store(store).time(verify_time).build_server_verifier(
        x509.DNSName(domain)
    )
    verifier.verify(leaf, intermediates)

    # 4. Reject staging/test issuers when targeting production ACME directory.
    if is_production_directory(directory_url):
        for cert in certs:
            issuer_s = cert.issuer.rfc4514_string()
            subject_s = cert.subject.rfc4514_string()
            for marker in ("(STAGING)", "Fake LE", "Pebble"):
                if marker in issuer_s or marker in subject_s:
                    raise ValueError(
                        f"refusing staging/test certificate ({marker!r}) on production directory"
                    )

    # 5. Sensible validity window.
    not_before = int(leaf.not_valid_before_utc.timestamp())
    not_after = int(leaf.not_valid_after_utc.timestamp())
    if not_before > now_unix + MAX_CLOCK_SKEW_SECS:
        raise ValueError(f"certificate not_before {not_before} is in the future (now={now_unix})")
    if not_after <= now_unix + MIN_CERT_VALIDITY_SECS:
        raise ValueError(f"certificate not_after {not_after} expires too soon (now={now_unix})")
    if not_after - now_unix > MAX_CERT_VALIDITY_SECS:
        raise ValueError(
            f"certificate lifetime {not_after - now_unix}s exceeds {MAX_CERT_VALIDITY_SECS}s"
        )

    # 6. Encode UWSTLS02 (zero account key) and round-trip through kernel-matching parser.
    cert_ders = [c.public_bytes(serialization.Encoding.DER) for c in certs]
    chain_entries = encode_tls13_cert_chain_entries(cert_ders)
    leaf_scalar = leaf_key.private_numbers().private_value.to_bytes(48, "big")
    bundle = encode_uwstls02(leaf_scalar, ABSENT_ACCT_PRIV, not_after, chain_entries)

    p_leaf, p_acct, p_na, p_chain = parse_uwstls02(bundle)
    if p_leaf != leaf_scalar or p_acct != ABSENT_ACCT_PRIV or p_na != not_after:
        raise ValueError("UWSTLS02 bundle round-trip header mismatch")
    if parse_tls13_cert_chain_entries(p_chain) != cert_ders:
        raise ValueError("UWSTLS02 bundle round-trip chain mismatch")

    return leaf_scalar, not_after, bundle


def _parse_guest_attributes(data: dict[str, Any]) -> dict[str, str]:
    attrs: dict[str, str] = {}
    for item in (data.get("queryValue") or {}).get("items") or []:
        key = item.get("key")
        val = item.get("value")
        if key is not None and val is not None:
            attrs[str(key)] = str(val)
    return attrs


def activate_and_verify(
    *,
    session: Any,
    project: str,
    zone: str,
    instance: str,
    new_version_name: str,
    expected_not_after: int,
    timeout_secs: float = ACTIVATION_TIMEOUT_SECS,
    poll_interval_secs: float = ACTIVATION_POLL_INTERVAL_SECS,
    sleep_fn: Callable[[float], None] = time.sleep,
    time_fn: Callable[[], float] = time.time,
    monotonic_fn: Callable[[], float] = time.monotonic,
) -> None:
    """Reset RUNNING origin and poll guest attributes for new `tls_not_after`."""
    if not instance:
        log("INFO", "origin instance unset; skipping reset", version=new_version_name)
        return
    inst_url = (
        f"https://compute.googleapis.com/compute/v1/projects/{project}"
        f"/zones/{zone}/instances/{instance}"
    )
    inst = session.get(inst_url, timeout=15)
    if inst.status_code == 404:
        log("INFO", "origin instance not found; skipping reset", instance=instance)
        return
    inst.raise_for_status()
    if inst.json().get("status") != "RUNNING":
        log("INFO", "origin instance not RUNNING; skipping reset", instance=instance)
        return

    reset_started = int(time_fn())
    session.post(f"{inst_url}/reset", timeout=15).raise_for_status()
    log("INFO", "reset RUNNING origin instance to activate UWSTLS02", instance=instance)

    deadline = monotonic_fn() + timeout_secs
    while True:
        ga = session.get(
            f"{inst_url}/getGuestAttributes",
            params={"queryPath": "uws/"},
            timeout=15,
        )
        if ga.status_code == 200:
            attrs = _parse_guest_attributes(ga.json())
            hb_raw = attrs.get("heartbeat", "")
            na_raw = attrs.get("tls_not_after", "")
            try:
                hb_ok = int(hb_raw) >= reset_started
            except ValueError:
                hb_ok = False
            if na_raw == str(expected_not_after) and hb_ok:
                log(
                    "INFO",
                    "origin activated new certificate",
                    instance=instance,
                    not_after=expected_not_after,
                    heartbeat=hb_raw,
                )
                return
        if monotonic_fn() >= deadline:
            break
        sleep_fn(poll_interval_secs)

    # Do NOT disable `new_version_name`: in Secret Manager `versions/latest` always points
    # to the highest version number even when disabled, so disabling it would cause
    # `FAILED_PRECONDITION` on `versions/latest:access`. Log ERROR + alert instead.
    log(
        "ERROR",
        "activation verification timed out; leaving new secret version enabled so versions/latest stays readable",
        instance=instance,
        version=new_version_name,
        expected_not_after=expected_not_after,
    )
    raise ActivationError(
        f"origin did not report tls_not_after={expected_not_after} within {timeout_secs}s"
    )


def _issue_p384_cert(
    session: Any,
    project: str,
    dns_zone: str,
    domain: str,
    directory_url: str,
    email: str,
    acct_secret_id: str,
    *,
    acme_client_factory: Callable[[Any, str], tuple[Any, dict[str, Any]]] | None = None,
    ns_query_fn: Callable[[str, str], list[str]] | None = None,
) -> tuple[ec.EllipticCurvePrivateKey, list[x509.Certificate]]:
    from acme import challenges

    _, acct_jwk, _, acme_cli = _load_or_create_acme_account(
        session, project, acct_secret_id, directory_url, email, acme_client_factory
    )
    ns_hosts = _get_zone_authoritative_ns(session, project, dns_zone)

    leaf_key = ec.generate_private_key(ec.SECP384R1())
    csr = (
        x509.CertificateSigningRequestBuilder()
        .subject_name(x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, domain)]))
        .add_extension(
            x509.SubjectAlternativeName([x509.DNSName(domain)]),
            critical=False,
        )
        .sign(leaf_key, hashes.SHA384())
    )
    csr_pem = csr.public_bytes(serialization.Encoding.PEM)
    order = acme_cli.new_order(csr_pem)

    fqdn = _dns01_record_name(domain)
    try:
        for authz in order.authorizations:
            dns_chall = next(
                c for c in authz.body.challenges if isinstance(c.chall, challenges.DNS01)
            )
            resp, validation = dns_chall.response_and_validation(acct_jwk)
            _cloud_dns_upsert_txt(session, project, dns_zone, fqdn, validation)
            _wait_for_authoritative_dns_txt(ns_hosts, fqdn, validation, query_fn=ns_query_fn)
            acme_cli.answer_challenge(dns_chall, resp)
        # `acme.client.ClientV2.poll_authorizations` compares against naive `datetime.now()`.
        deadline = datetime.datetime.now() + datetime.timedelta(minutes=3)
        finalized = acme_cli.poll_and_finalize(order, deadline=deadline)
    finally:
        try:
            _cloud_dns_delete_txt(session, project, dns_zone, fqdn)
        except Exception as exc:
            log("WARNING", "failed to clean up _acme-challenge TXT", error=str(exc))

    certs = x509.load_pem_x509_certificates(finalized.fullchain_pem.encode("ascii"))
    return leaf_key, certs


def run_renewer(
    dry_run: bool = False,
    *,
    force: bool = False,
    session: Any = None,
    public_http_get: Callable[[str], Any] | None = None,
    acme_client_factory: Callable[[Any, str], tuple[Any, dict[str, Any]]] | None = None,
    ns_query_fn: Callable[[str, str], list[str]] | None = None,
    trust_store_pem: bytes | None = None,
    time_fn: Callable[[], float] = time.time,
    sleep_fn: Callable[[float], None] = time.sleep,
    monotonic_fn: Callable[[], float] = time.monotonic,
) -> None:
    project = os.environ["UWS_PROJECT_ID"]
    zone = os.environ.get("UWS_ZONE", "us-central1-a")
    instance = os.environ.get("UWS_INSTANCE", "uws-origin")
    secret_id = os.environ.get("UWS_TLS_SECRET", "uws-tls")
    acct_secret_id = os.environ.get("UWS_ACME_ACCOUNT_SECRET", "uws-acme-account")
    dns_zone = os.environ["UWS_DNS_ZONE"]
    domain = os.environ["UWS_ORIGIN_DOMAIN"]
    directory_url = os.environ.get(
        "UWS_ACME_DIRECTORY_URL", "https://acme-v02.api.letsencrypt.org/directory"
    )
    email = os.environ.get("UWS_ACME_EMAIL", "")

    injected_session = session is not None
    if session is None:
        creds, _ = google.auth.default(scopes=["https://www.googleapis.com/auth/cloud-platform"])
        session = AuthorizedSession(creds)
    if public_http_get is None:
        if injected_session or _requests is None:
            public_http_get = lambda u: session.get(u, timeout=10)
        else:
            # Never send GCP `AuthorizedSession` OAuth2 bearer tokens to external ACME endpoints.
            public_http_get = lambda u: _requests.get(u, timeout=10)

    sm_base = f"https://secretmanager.googleapis.com/v1/projects/{project}/secrets/{secret_id}"
    acc = session.get(f"{sm_base}/versions/latest:access", timeout=15)
    now_unix = int(time_fn())
    if acc.status_code == 200:
        try:
            raw = base64.b64decode(acc.json()["payload"]["data"])
            _, _, _, chain_entries = parse_uwstls02(raw)
            leaf_der = parse_tls13_cert_chain_entries(chain_entries)[0]
            leaf_cert = x509.load_der_x509_certificate(leaf_der)
        except Exception as exc:
            if not force:
                raise
            log(
                "WARNING",
                "existing UWSTLS02 bundle is corrupt; proceeding with forced renewal",
                error=str(exc),
            )
        else:
            dir_json: dict[str, Any] | None = None
            try:
                dir_resp = public_http_get(directory_url)
                if getattr(dir_resp, "status_code", 0) == 200:
                    dir_json = dir_resp.json()
            except Exception:
                dir_json = None
            renew, reason = should_renew_cert(
                leaf_cert,
                now_unix,
                directory_json=dir_json,
                http_get=public_http_get,
            )
            if force and not renew:
                log("INFO", "forced renewal requested", previous_status=reason)
            elif not renew:
                log("INFO", "certificate still valid; skipping renewal", reason=reason)
                return
            else:
                log("INFO", "certificate due for renewal", reason=reason)
    elif acc.status_code == 400 and force:
        log(
            "WARNING",
            "versions/latest:access returned HTTP 400 (disabled/destroyed); proceeding with forced renewal",
            status_code=acc.status_code,
        )
    elif acc.status_code != 404:
        acc.raise_for_status()

    if dry_run:
        log("INFO", "dry-run: would issue new P-384 cert and upload UWSTLS02", domain=domain)
        return

    leaf_key, certs = _issue_p384_cert(
        session,
        project,
        dns_zone,
        domain,
        directory_url,
        email,
        acct_secret_id,
        acme_client_factory=acme_client_factory,
        ns_query_fn=ns_query_fn,
    )
    _, not_after, bundle = validate_issued_cert_and_bundle(
        leaf_key=leaf_key,
        certs=certs,
        domain=domain,
        directory_url=directory_url,
        now_unix=int(time_fn()),
        trust_store_pem=trust_store_pem,
    )

    add_resp = session.post(
        f"{sm_base}:addVersion",
        json={"payload": {"data": base64.b64encode(bundle).decode("ascii")}},
        timeout=15,
    )
    add_resp.raise_for_status()
    new_version_name = add_resp.json()["name"]
    log(
        "INFO",
        "uploaded new UWSTLS02 bundle",
        version=new_version_name,
        not_after=not_after,
        bytes=len(bundle),
    )

    activate_and_verify(
        session=session,
        project=project,
        zone=zone,
        instance=instance,
        new_version_name=new_version_name,
        expected_not_after=not_after,
        sleep_fn=sleep_fn,
        time_fn=time_fn,
        monotonic_fn=monotonic_fn,
    )


if functions_framework is not None:  # pragma: no cover

    @functions_framework.cloud_event
    def on_renewer_tick(cloud_event: Any) -> None:
        force = False
        try:
            msg = (getattr(cloud_event, "data", None) or {}).get("message") or {}
            attrs = msg.get("attributes") or {}
            force = attrs.get("uws-force-renew") == "1"
        except Exception:
            force = False
        try:
            run_renewer(dry_run=False, force=force)
        except Exception as exc:
            log("ERROR", "renewer run failed", error=str(exc))
            raise


if __name__ == "__main__":  # pragma: no cover
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--force", action="store_true")
    args = ap.parse_args()
    run_renewer(dry_run=args.dry_run, force=args.force)
