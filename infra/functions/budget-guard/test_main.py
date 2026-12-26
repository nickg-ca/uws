"""Unit tests for the budget-guard Cloud Function (`infra/functions/budget-guard/main.py`)."""

from __future__ import annotations

import base64
from contextlib import redirect_stdout
import io
import json
import os
import sys
import types
import unittest
from unittest.mock import patch

os.environ.setdefault("UWS_PROJECT_ID", "test-project")

# Allow running with bare stdlib Python when functions_framework / google-cloud-*
# are not installed in the local interpreter.
if "functions_framework" not in sys.modules:
    ff = types.ModuleType("functions_framework")
    ff.cloud_event = lambda fn: fn
    sys.modules["functions_framework"] = ff

if "google.auth" not in sys.modules:
    google_pkg = sys.modules.setdefault("google", types.ModuleType("google"))
    auth_mod = types.ModuleType("google.auth")
    auth_mod.default = lambda scopes=None: (object(), "test-project")
    tr_pkg = sys.modules.setdefault("google.auth.transport", types.ModuleType("google.auth.transport"))
    tr_req_mod = types.ModuleType("google.auth.transport.requests")

    class _AuthorizedSession:
        def __init__(self, credentials):
            self.credentials = credentials

    tr_req_mod.AuthorizedSession = _AuthorizedSession
    google_pkg.auth = auth_mod
    sys.modules["google.auth"] = auth_mod
    sys.modules["google.auth.transport.requests"] = tr_req_mod

if "google.cloud.billing_v1" not in sys.modules or "google.cloud.compute_v1" not in sys.modules:
    google_pkg = sys.modules.setdefault("google", types.ModuleType("google"))
    cloud_pkg = sys.modules.setdefault("google.cloud", types.ModuleType("google.cloud"))
    billing_mod = sys.modules.setdefault("google.cloud.billing_v1", types.ModuleType("google.cloud.billing_v1"))
    compute_mod = sys.modules.setdefault("google.cloud.compute_v1", types.ModuleType("google.cloud.compute_v1"))
    cloud_pkg.billing_v1 = billing_mod
    cloud_pkg.compute_v1 = compute_mod
    google_pkg.cloud = cloud_pkg

import main as guard  # noqa: E402


class _FakeCloudEvent:
    def __init__(self, payload: dict, attributes: dict | None = None):
        raw = base64.b64encode(json.dumps(payload).encode("utf-8")).decode("ascii")
        self.data = {"message": {"data": raw, "attributes": attributes or {}}}


class TestBudgetGuard(unittest.TestCase):
    def setUp(self):
        guard.STOP_RATIO = 1.0
        guard.UNLINK_RATIO = 1.5
        guard.UNLINK_ENABLED = True
        guard.EXPECTED_BILLING_ACCOUNT_ID = ""
        guard.EXPECTED_BUDGET_ID = ""

    def test_below_stop_ratio_takes_no_action(self):
        ev = _FakeCloudEvent({"costAmount": 5.0, "budgetAmount": 10.0})
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            buf = io.StringIO()
            with redirect_stdout(buf):
                guard.on_budget_alert(ev)
            mock_fw.assert_not_called()
            mock_stop.assert_not_called()
            mock_unlink.assert_not_called()

    def test_stop_and_unlink_ratios_escalate(self):
        ev_stop = _FakeCloudEvent({"costAmount": 10.0, "budgetAmount": 10.0})
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            with redirect_stdout(io.StringIO()):
                guard.on_budget_alert(ev_stop)
            mock_fw.assert_called_once()
            mock_stop.assert_called_once()
            mock_unlink.assert_not_called()

        ev_unlink = _FakeCloudEvent({"costAmount": 16.0, "budgetAmount": 10.0})
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            with redirect_stdout(io.StringIO()):
                guard.on_budget_alert(ev_unlink)
            mock_fw.assert_called_once()
            mock_stop.assert_called_once()
            mock_unlink.assert_called_once()

    def test_rejects_mismatched_billing_account_id(self):
        guard.EXPECTED_BILLING_ACCOUNT_ID = "012345-6789AB-CDEF01"
        ev = _FakeCloudEvent(
            {"costAmount": 99.0, "budgetAmount": 10.0},
            attributes={"billingAccountId": "AAAAAA-BBBBBB-CCCCCC"},
        )
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            buf = io.StringIO()
            with redirect_stdout(buf):
                guard.on_budget_alert(ev)
            mock_fw.assert_not_called()
            mock_stop.assert_not_called()
            mock_unlink.assert_not_called()
            msg = json.loads(buf.getvalue().strip())
            self.assertEqual(msg["severity"], "ERROR")
            self.assertIn("billingAccountId", msg["message"])

    def test_rejects_mismatched_or_missing_budget_id(self):
        guard.EXPECTED_BUDGET_ID = "budget-123"
        ev_missing = _FakeCloudEvent({"costAmount": 99.0, "budgetAmount": 10.0})
        ev_wrong = _FakeCloudEvent(
            {"costAmount": 99.0, "budgetAmount": 10.0},
            attributes={"budgetId": "forged-budget"},
        )
        for ev in (ev_missing, ev_wrong):
            with (
                patch.object(guard, "disable_ingress_firewalls") as mock_fw,
                patch.object(guard, "stop_instances") as mock_stop,
                patch.object(guard, "unlink_billing") as mock_unlink,
            ):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    guard.on_budget_alert(ev)
                mock_fw.assert_not_called()
                mock_stop.assert_not_called()
                mock_unlink.assert_not_called()
                msg = json.loads(buf.getvalue().strip())
                self.assertEqual(msg["severity"], "ERROR")
                self.assertIn("budgetId", msg["message"])

    def test_accepts_matching_expected_attributes(self):
        guard.EXPECTED_BILLING_ACCOUNT_ID = "012345-6789AB-CDEF01"
        guard.EXPECTED_BUDGET_ID = "budget-123"
        ev = _FakeCloudEvent(
            {"costAmount": 20.0, "budgetAmount": 10.0},
            attributes={
                "billingAccountId": "012345-6789AB-CDEF01",
                "budgetId": "budget-123",
            },
        )
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            with redirect_stdout(io.StringIO()):
                guard.on_budget_alert(ev)
            mock_fw.assert_called_once()
            mock_stop.assert_called_once()
            mock_unlink.assert_called_once()

    def test_accepts_full_or_bare_budget_id(self):
        guard.EXPECTED_BILLING_ACCOUNT_ID = "012345-6789AB-CDEF01"
        guard.EXPECTED_BUDGET_ID = "billingAccounts/012345-6789AB-CDEF01/budgets/budget-123"
        ev_bare = _FakeCloudEvent(
            {"costAmount": 10.0, "budgetAmount": 10.0},
            attributes={
                "billingAccountId": "012345-6789AB-CDEF01",
                "budgetId": "budget-123",
            },
        )
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            with redirect_stdout(io.StringIO()):
                guard.on_budget_alert(ev_bare)
            mock_fw.assert_called_once()
            mock_stop.assert_called_once()
            mock_unlink.assert_not_called()

        guard.EXPECTED_BUDGET_ID = "budget-123"
        ev_full = _FakeCloudEvent(
            {"costAmount": 10.0, "budgetAmount": 10.0},
            attributes={
                "billingAccountId": "012345-6789AB-CDEF01",
                "budgetId": "billingAccounts/012345-6789AB-CDEF01/budgets/budget-123",
            },
        )
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            with redirect_stdout(io.StringIO()):
                guard.on_budget_alert(ev_full)
            mock_fw.assert_called_once()
            mock_stop.assert_called_once()
            mock_unlink.assert_not_called()

    def test_zero_or_negative_budget_with_positive_cost_logs_error_and_fails_closed(self):
        ev = _FakeCloudEvent({"costAmount": 5.0, "budgetAmount": 0.0})
        with (
            patch.object(guard, "disable_ingress_firewalls") as mock_fw,
            patch.object(guard, "stop_instances") as mock_stop,
            patch.object(guard, "unlink_billing") as mock_unlink,
        ):
            buf = io.StringIO()
            with redirect_stdout(buf):
                guard.on_budget_alert(ev)
            mock_fw.assert_not_called()
            mock_stop.assert_not_called()
            mock_unlink.assert_not_called()
            msg = json.loads(buf.getvalue().strip())
            self.assertEqual(msg["severity"], "ERROR")
            self.assertIn("budgetAmount", msg["message"])

    def test_selftest_bypasses_attribute_check(self):
        guard.EXPECTED_BILLING_ACCOUNT_ID = "012345-6789AB-CDEF01"
        ev = _FakeCloudEvent({}, attributes={"uws-selftest": "1"})
        with patch.object(guard, "selftest") as mock_st:
            guard.on_budget_alert(ev)
            mock_st.assert_called_once()


if __name__ == "__main__":
    unittest.main()
