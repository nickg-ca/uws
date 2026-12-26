"""Unit tests for the vendor-neutral watchdog Cloud Function (`infra/functions/watchdog/main.py`)."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
import sys
import time
import types
import unittest
from unittest.mock import patch
import urllib.error

os.environ.setdefault("UWS_PROJECT_ID", "test-project")

# Allow running with bare stdlib Python when functions_framework / google-auth / requests
# are not installed in the local interpreter.
if "functions_framework" not in sys.modules:
    ff = types.ModuleType("functions_framework")
    ff.cloud_event = lambda fn: fn
    sys.modules["functions_framework"] = ff

if "requests" not in sys.modules:
    req_mod = types.ModuleType("requests")

    class _RequestException(Exception):
        pass

    req_mod.RequestException = _RequestException
    sys.modules["requests"] = req_mod

if "google.auth" not in sys.modules:
    google_pkg = sys.modules.setdefault("google", types.ModuleType("google"))
    auth_mod = types.ModuleType("google.auth")
    auth_mod.default = lambda scopes=None: (object(), "test-project")
    exc_mod = types.ModuleType("google.auth.exceptions")

    class _GoogleAuthError(Exception):
        pass

    exc_mod.GoogleAuthError = _GoogleAuthError
    tr_pkg = types.ModuleType("google.auth.transport")
    tr_req_mod = types.ModuleType("google.auth.transport.requests")

    class _GoogleAuthRequest:
        def __call__(self, *args, **kwargs):
            return None

    class _AuthorizedSession:
        def __init__(self, credentials, auth_request=None):
            self.credentials = credentials
            self.auth_request = auth_request

    tr_req_mod.Request = _GoogleAuthRequest
    tr_req_mod.AuthorizedSession = _AuthorizedSession
    google_pkg.auth = auth_mod
    sys.modules["google.auth"] = auth_mod
    sys.modules["google.auth.exceptions"] = exc_mod
    sys.modules["google.auth.transport"] = tr_pkg
    sys.modules["google.auth.transport.requests"] = tr_req_mod

import main as watchdog  # noqa: E402


class _FakeCloudEvent:
    def __init__(self, attributes=None):
        self.data = {"message": {"attributes": attributes or {}}}


class _FakeHttpResp:
    def __init__(self, status: int):
        self.status = status

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        return False


class TestWatchdog(unittest.TestCase):
    def setUp(self):
        watchdog._soft_resets = 0
        watchdog._last_soft_reset_time = 0
        watchdog.PROBE_HOSTNAME = ""

    def test_probe_https_origin_accepts_200_and_404(self):
        deadline = time.monotonic() + 30.0
        with patch("urllib.request.OpenerDirector.open", return_value=_FakeHttpResp(200)):
            ok, detail = watchdog.probe_https_origin("example.com", 1700000000, deadline)
            self.assertTrue(ok)
            self.assertEqual(detail["status"], 200)

        err_404 = urllib.error.HTTPError("https://example.com/x", 404, "Not Found", {}, None)
        with patch("urllib.request.OpenerDirector.open", side_effect=err_404):
            ok, detail = watchdog.probe_https_origin("example.com", 1700000000, deadline)
            self.assertTrue(ok)
            self.assertEqual(detail["status"], 404)

    def test_probe_https_origin_rejects_403_and_502_with_retry(self):
        deadline = time.monotonic() + 30.0
        err_403 = urllib.error.HTTPError("https://example.com/x", 403, "Forbidden", {}, None)
        with patch("time.sleep"), patch("urllib.request.OpenerDirector.open", side_effect=[err_403, err_403]):
            ok, detail = watchdog.probe_https_origin("example.com", 1700000000, deadline)
            self.assertFalse(ok)
            self.assertEqual(detail["first"]["status"], 403)
            self.assertEqual(detail["second"]["status"], 403)

        err_502 = urllib.error.HTTPError("https://example.com/x", 502, "Bad Gateway", {}, None)
        err_404 = urllib.error.HTTPError("https://example.com/x", 404, "Not Found", {}, None)
        with patch("time.sleep"), patch("urllib.request.OpenerDirector.open", side_effect=[err_502, err_404]):
            ok, detail = watchdog.probe_https_origin("example.com", 1700000000, deadline)
            self.assertTrue(ok)
            self.assertEqual(detail["attempt"], 2)
            self.assertEqual(detail["status"], 404)

    def test_probe_https_origin_does_not_follow_redirects(self):
        handler = watchdog._NoRedirectHandler()
        self.assertIsNone(
            handler.redirect_request(None, None, 302, "Found", {}, "https://evil.example/")
        )
        deadline = time.monotonic() + 30.0
        err_302 = urllib.error.HTTPError("https://example.com/x", 302, "Found", {}, None)
        with patch("time.sleep"), patch("urllib.request.OpenerDirector.open", side_effect=[err_302, err_302]):
            ok, detail = watchdog.probe_https_origin("example.com", 1700000000, deadline)
            self.assertFalse(ok)
            self.assertEqual(detail["first"]["status"], 302)
            self.assertEqual(detail["second"]["status"], 302)

    def test_soft_reset_backoff_on_failed_probe_with_fresh_heartbeat(self):
        watchdog.PROBE_HOSTNAME = "example.com"
        now = 1_800_000_000
        resets = []

        with (
            patch.object(watchdog, "_init_session", return_value=object()),
            patch.object(watchdog, "find_disabled_https_firewall", return_value=None),
            patch.object(
                watchdog,
                "get_instance",
                return_value={"status": "RUNNING", "lastStartTimestamp": "2026-01-01T00:00:00+00:00"},
            ),
            patch.object(
                watchdog,
                "get_guest_attributes",
                return_value={
                    "status": "booted",
                    "heartbeat": str(now - 30),
                    "tls_not_after": str(now + 30 * 86400),
                    "git_rev": "deadbeef",
                },
            ),
            patch.object(watchdog, "probe_https_origin", return_value=(False, {"status": 502})),
            patch.object(watchdog, "_gcp_reset_instance", side_effect=lambda s, d: resets.append(1)),
            patch("time.time", return_value=now),
        ):
            buf1 = io.StringIO()
            with redirect_stdout(buf1):
                watchdog.on_watchdog_tick(_FakeCloudEvent())
            self.assertEqual(len(resets), 1)
            msg1 = json.loads(buf1.getvalue().strip())
            self.assertEqual(msg1["severity"], "WARNING")
            self.assertIn("HTTPS origin probe failed", msg1["message"])

            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                watchdog.on_watchdog_tick(_FakeCloudEvent())
            self.assertEqual(len(resets), 1)
            msg2 = json.loads(buf2.getvalue().strip())
            self.assertEqual(msg2["severity"], "ERROR")
            self.assertIn("reset suppressed", msg2["message"])

    def test_booting_status_waits_during_grace_then_resets_after_grace(self):
        now = 1_800_000_000
        resets = []

        # Within boot grace window: status="booting" is allowed while Secret Manager sync runs.
        with (
            patch.object(watchdog, "_init_session", return_value=object()),
            patch.object(watchdog, "find_disabled_https_firewall", return_value=None),
            patch.object(
                watchdog,
                "get_instance",
                return_value={
                    "status": "RUNNING",
                    "lastStartTimestamp": "2027-01-15T07:59:00+00:00",
                },
            ),
            patch.object(
                watchdog,
                "get_guest_attributes",
                return_value={"status": "booting", "git_rev": "deadbeef"},
            ),
            patch.object(watchdog, "_gcp_reset_instance", side_effect=lambda s, d: resets.append(1)),
            patch("time.time", return_value=now),
        ):
            buf = io.StringIO()
            with redirect_stdout(buf):
                watchdog.on_watchdog_tick(_FakeCloudEvent())
            self.assertEqual(len(resets), 0)
            msg = json.loads(buf.getvalue().strip())
            self.assertEqual(msg["severity"], "INFO")
            self.assertIn("boot grace", msg["message"])

        # Past boot grace window: status="booting" (even with fresh heartbeat) must reset.
        with (
            patch.object(watchdog, "_init_session", return_value=object()),
            patch.object(watchdog, "find_disabled_https_firewall", return_value=None),
            patch.object(
                watchdog,
                "get_instance",
                return_value={
                    "status": "RUNNING",
                    "lastStartTimestamp": "2026-01-01T00:00:00+00:00",
                },
            ),
            patch.object(
                watchdog,
                "get_guest_attributes",
                return_value={
                    "status": "booting",
                    "heartbeat": str(now - 10),
                    "tls_not_after": str(now + 30 * 86400),
                    "git_rev": "deadbeef",
                },
            ),
            patch.object(watchdog, "_gcp_reset_instance", side_effect=lambda s, d: resets.append(1)),
            patch("time.time", return_value=now),
        ):
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                watchdog.on_watchdog_tick(_FakeCloudEvent())
            self.assertEqual(len(resets), 1)
            msg2 = json.loads(buf2.getvalue().strip())
            self.assertEqual(msg2["severity"], "WARNING")
            self.assertIn("booting", msg2["message"])

        # Missing status past boot grace window must also reset even if heartbeat is fresh.
        with (
            patch.object(watchdog, "_init_session", return_value=object()),
            patch.object(watchdog, "find_disabled_https_firewall", return_value=None),
            patch.object(
                watchdog,
                "get_instance",
                return_value={
                    "status": "RUNNING",
                    "lastStartTimestamp": "2026-01-01T00:00:00+00:00",
                },
            ),
            patch.object(
                watchdog,
                "get_guest_attributes",
                return_value={"heartbeat": str(now - 10)},
            ),
            patch.object(watchdog, "_gcp_reset_instance", side_effect=lambda s, d: resets.append(1)),
            patch("time.time", return_value=now),
        ):
            buf3 = io.StringIO()
            with redirect_stdout(buf3):
                watchdog.on_watchdog_tick(_FakeCloudEvent())
            self.assertEqual(len(resets), 2)
            msg3 = json.loads(buf3.getvalue().strip())
            self.assertEqual(msg3["severity"], "WARNING")
            self.assertIn("uws/status", msg3["message"])


if __name__ == "__main__":
    unittest.main()
