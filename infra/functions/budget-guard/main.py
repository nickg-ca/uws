"""uws budget guard: turns a Cloud Billing budget alert into an enforced ceiling.

Triggered by the budget's Pub/Sub topic. Every notification carries the
month-to-date cost and the budget amount; the guard computes
ratio = cost / budget and escalates:

  ratio >= UWS_STOP_RATIO   (default 1.0)  reversible:
      disable every INGRESS firewall rule whose name starts with "uws-",
      then stop every instance labelled uws-guard=stop. Billable egress and
      CPU stop within seconds; disks, IPs, secrets survive. Recover with
      `tofu apply` (re-enables rules) and `gcloud compute instances start`.

  ratio >= UWS_UNLINK_RATIO (default 1.5)  nuclear, if UWS_UNLINK_ENABLED=1:
      unlink the project from its billing account. This is the only true
      hard cap on GCP and it covers *everything* in the project (including
      Firebase). Recovery: re-link billing in the console.

Native "spend cap budgets" only cover Gemini API, Vertex AI, Cloud Run and
Cloud Run functions, and never stop persistent resources such as VMs, so
they complement this guard but cannot replace it.

A message with attribute `uws-selftest=1` performs no action; it only
checks (via testIamPermissions) that the guard holds every permission it
needs and logs the result. `cargo xtask`-free check:

  gcloud pubsub topics publish uws-budget-alerts --attribute=uws-selftest=1 --message='{}'

Idempotent and best-effort per step: one failing step never skips the next.
"""

import base64
import json
import os
import time

import functions_framework
import google.auth
from google.auth.transport.requests import AuthorizedSession
from google.cloud import billing_v1, compute_v1

PROJECT = os.environ["UWS_PROJECT_ID"]
STOP_RATIO = float(os.environ.get("UWS_STOP_RATIO", "1.0"))
UNLINK_RATIO = float(os.environ.get("UWS_UNLINK_RATIO", "1.5"))
UNLINK_ENABLED = os.environ.get("UWS_UNLINK_ENABLED", "0") == "1"
EXPECTED_BILLING_ACCOUNT_ID = os.environ.get("UWS_EXPECTED_BILLING_ACCOUNT_ID", "").strip()
EXPECTED_BUDGET_ID = os.environ.get("UWS_EXPECTED_BUDGET_ID", "").strip()
FIREWALL_PREFIX = "uws-"
LABEL_KEY, LABEL_VALUE = "uws-guard", "stop"
RETRY_ATTEMPTS = 3
RETRY_BASE_DELAY_SECS = 1.0

REQUIRED_PERMISSIONS = [
    "compute.firewalls.list",
    "compute.firewalls.update",
    "compute.networks.updatePolicy",
    "compute.instances.list",
    "compute.instances.stop",
    "resourcemanager.projects.deleteBillingAssignment",
]


def log(severity, msg, **fields):
    print(json.dumps({"severity": severity, "message": f"[budget-guard] {msg}", **fields}), flush=True)


def _call_with_retry(op_name, fn, *, attempts=RETRY_ATTEMPTS, base_delay=RETRY_BASE_DELAY_SECS):
    """Run an idempotent GCP API call with bounded exponential backoff."""
    last_exc = None
    for attempt in range(1, attempts + 1):
        try:
            return fn()
        except Exception as exc:  # noqa: BLE001 - best effort, keep escalating
            last_exc = exc
            if attempt < attempts:
                delay = base_delay * (2 ** (attempt - 1))
                log(
                    "WARNING",
                    f"{op_name} attempt {attempt}/{attempts} failed: {exc}; retrying in {delay:.1f}s",
                )
                time.sleep(delay)
    raise last_exc


@functions_framework.cloud_event
def on_budget_alert(cloud_event):
    message = (cloud_event.data or {}).get("message", {})
    attrs = message.get("attributes") or {}
    if attrs.get("uws-selftest") == "1":
        selftest()
        return

    if EXPECTED_BILLING_ACCOUNT_ID:
        actual_billing = (attrs.get("billingAccountId") or "").strip()
        if actual_billing != EXPECTED_BILLING_ACCOUNT_ID:
            log(
                "ERROR",
                "ignoring budget alert with mismatched billingAccountId",
                expected_billing_account_id=EXPECTED_BILLING_ACCOUNT_ID,
                actual_billing_account_id=actual_billing,
            )
            return

    if EXPECTED_BUDGET_ID:
        actual_budget = (attrs.get("budgetId") or "").strip()
        expected_norm = EXPECTED_BUDGET_ID.rsplit("budgets/", 1)[-1]
        actual_norm = actual_budget.rsplit("budgets/", 1)[-1]
        if not actual_norm or actual_norm != expected_norm:
            log(
                "ERROR",
                "ignoring budget alert with mismatched budgetId",
                expected_budget_id=EXPECTED_BUDGET_ID,
                actual_budget_id=actual_budget,
            )
            return

    raw = base64.b64decode(message.get("data", "") or b"").decode("utf-8") or "{}"
    budget = json.loads(raw)
    cost = float(budget.get("costAmount") or 0.0)
    amount = float(budget.get("budgetAmount") or 0.0)
    if amount <= 0.0:
        if cost > 0.0:
            log(
                "ERROR",
                f"invalid budgetAmount={amount} with positive costAmount={cost}; failing closed",
                cost_amount=cost,
                budget_amount=amount,
                budget_name=budget.get("budgetDisplayName"),
            )
            return
        ratio = 0.0
    else:
        ratio = cost / amount
    log(
        "INFO",
        f"cost={cost} budget={amount} ratio={ratio:.3f}",
        stop_ratio=STOP_RATIO,
        unlink_ratio=UNLINK_RATIO,
        unlink_enabled=UNLINK_ENABLED,
        budget_name=budget.get("budgetDisplayName"),
    )
    if ratio < STOP_RATIO:
        return

    disable_ingress_firewalls()
    stop_instances()
    if ratio >= UNLINK_RATIO:
        if UNLINK_ENABLED:
            unlink_billing()
        else:
            log("WARNING", "past unlink threshold but unlink is disabled")


def disable_ingress_firewalls():
    try:
        client = compute_v1.FirewallsClient()
        rules = _call_with_retry("listing firewall rules", lambda: list(client.list(project=PROJECT)))
    except Exception as e:  # noqa: BLE001 - best effort, keep escalating
        log("ERROR", f"listing firewall rules failed: {e}")
        return
    for rule in rules:
        if not rule.name.startswith(FIREWALL_PREFIX) or rule.direction != "INGRESS" or rule.disabled:
            continue
        try:
            _call_with_retry(
                f"disabling firewall rule {rule.name}",
                lambda rule_name=rule.name: client.patch(
                    project=PROJECT,
                    firewall=rule_name,
                    firewall_resource=compute_v1.Firewall(disabled=True),
                ),
            )
            log("WARNING", f"disabled firewall rule {rule.name}")
        except Exception as e:  # noqa: BLE001
            log("ERROR", f"disabling firewall rule {rule.name} failed: {e}")


def stop_instances():
    request = compute_v1.AggregatedListInstancesRequest(
        project=PROJECT, filter=f"labels.{LABEL_KEY}={LABEL_VALUE}"
    )
    try:
        client = compute_v1.InstancesClient()
        pages = _call_with_retry(
            "listing instances",
            lambda: list(client.aggregated_list(request=request)),
        )
    except Exception as e:  # noqa: BLE001
        log("ERROR", f"listing instances failed: {e}")
        return
    for zone, scoped in pages:
        for inst in scoped.instances or []:
            if inst.status in ("STOPPING", "STOPPED", "TERMINATED", "SUSPENDED"):
                continue
            zone_name = zone.rsplit("/", 1)[-1]
            try:
                _call_with_retry(
                    f"stopping {inst.name} in {zone_name}",
                    lambda z=zone_name, name=inst.name: client.stop(
                        project=PROJECT, zone=z, instance=name
                    ),
                )
                log("WARNING", f"stop requested for {inst.name} in {zone_name}")
            except Exception as e:  # noqa: BLE001
                log("ERROR", f"stopping {inst.name} failed: {e}")


def unlink_billing():
    try:
        _call_with_retry(
            f"unlinking billing for projects/{PROJECT}",
            lambda: billing_v1.CloudBillingClient().update_project_billing_info(
                name=f"projects/{PROJECT}",
                project_billing_info=billing_v1.ProjectBillingInfo(billing_account_name=""),
            ),
        )
        log("CRITICAL", f"BILLING UNLINKED for projects/{PROJECT}")
    except Exception as e:  # noqa: BLE001
        log("CRITICAL", f"unlinking billing FAILED: {e}")


def selftest():
    credentials, _ = google.auth.default(scopes=["https://www.googleapis.com/auth/cloud-platform"])
    session = AuthorizedSession(credentials)
    resp = session.post(
        f"https://cloudresourcemanager.googleapis.com/v3/projects/{PROJECT}:testIamPermissions",
        json={"permissions": REQUIRED_PERMISSIONS},
        timeout=30,
    )
    granted = set(resp.json().get("permissions", [])) if resp.ok else set()
    missing = [p for p in REQUIRED_PERMISSIONS if p not in granted]
    if missing:
        log("ERROR", "selftest FAILED: missing permissions", missing=missing, http_status=resp.status_code)
    else:
        log("INFO", "selftest OK: all permissions present", unlink_enabled=UNLINK_ENABLED)
