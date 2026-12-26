"""uws watchdog v2: guest-attribute + end-to-end HTTPS origin health monitor.

Triggered every 15 minutes via Cloud Scheduler -> Pub/Sub (`uws-watchdog-ticks`).
Combines two orthogonal health checks:
1. GCE Guest Attributes (`uws/*`) published by the unikernel over the internal GCE Metadata
   Server (`169.254.169.254:80`): `uws/status`, `uws/heartbeat`, `uws/tls_not_after`, `uws/git_rev`.
2. When `UWS_PROBE_HOSTNAME` is configured, a cache-bypassing HTTPS GET to
   `https://<UWS_PROBE_HOSTNAME>/__uws_watchdog_<ts>_<attempt>` verifying TLS/X.509 certificate
   validity and origin reachability (`HTTP 404` or `200`, never `403` or `5xx`).

Safety invariants:
1. Never starts a STOPPED/TERMINATED instance (respecting `uws-budget-guard`).
2. Never resets `uws-origin` if `uws-allow-https*` ingress rules are disabled.
3. Resets `uws-origin` when it is `RUNNING` (past the 180s initial-boot grace window) and:
   - `uws/status` is not `"booted"` or `uws/heartbeat` is missing, non-integer, or stale (> 600s), OR
   - `uws/tls_not_after` is present and expired (`now >= tls_not_after`), OR
   - the cache-bypassing HTTPS origin probe fails twice in a row.
4. **Reset backoff by cause**:
   - Stale/missing heartbeat means the kernel is hung — a reset fixes this, so always reset.
   - Expired certificate or failed probe with a fresh heartbeat is rarely fixed by a reboot,
     so reset once then suppress further resets (logging ERROR so the alert policy fires).
   - After BACKOFF_RETRY_INTERVAL_SECS of continuous suppression, allow one more reset
     attempt ("slow down, don't stop").
5. **Bounded deadlines & idempotent retries**:
   - The entire tick shares a 90s monotonic deadline inside the 120s Cloud Function timeout.
   - Read-only GCP API calls use a 10s timeout and retry once (2s backoff) on transient errors;
     if both attempts fail, a structured WARNING is logged without paging (4 consecutive misses
     trigger the 1-hour absence alert).
   - `instances.reset` is never auto-retried (a timed-out reset may still execute) and logs ERROR
     matching the alert filter if the call fails.
"""

from datetime import datetime
import json
import os
import ssl
import time
import urllib.error
import urllib.request

import functions_framework
import google.auth
from google.auth.exceptions import GoogleAuthError
from google.auth.transport.requests import AuthorizedSession, Request as GoogleAuthRequest
import requests

PROJECT = os.environ["UWS_PROJECT_ID"]
ZONE = os.environ.get("UWS_ZONE", "us-central1-a")
INSTANCE = os.environ.get("UWS_INSTANCE", "uws-origin")
PROBE_HOSTNAME = os.environ.get("UWS_PROBE_HOSTNAME", "").strip()
MAX_HEARTBEAT_AGE_SECS = 600
BOOT_GRACE_SECS = 180
CERT_EXPIRY_WARN_SECS = 14 * 86400
PROBE_TIMEOUT_SECS = 10.0
COMPUTE_READ_TIMEOUT_SECS = 10.0
COMPUTE_RESET_TIMEOUT_SECS = 15.0
COMPUTE_RETRY_BACKOFF_SECS = 2.0
TICK_BUDGET_SECS = 90.0
# After this many consecutive non-heartbeat resets without a healthy interval,
# suppress further resets and alert instead. Allow one retry every 2 hours.
MAX_SOFT_RESETS = 1
BACKOFF_RETRY_INTERVAL_SECS = 7200

REQUIRED_PROJECT_PERMISSIONS = [
    "compute.firewalls.list",
]
REQUIRED_INSTANCE_PERMISSIONS = [
    "compute.instances.get",
    "compute.instances.getGuestAttributes",
    "compute.instances.reset",
]
REQUIRED_PERMISSIONS = REQUIRED_PROJECT_PERMISSIONS + REQUIRED_INSTANCE_PERMISSIONS

# Module-level state: survives across invocations on the same Cloud Run container
# instance (Cloud Run keeps warm containers for ~15 min between 15-min ticks).
# On cold start, resets to 0 — allowing a fresh reset, which is the safe default.
_soft_resets = 0
_last_soft_reset_time = 0


class ComputeReadError(Exception):
    """Raised when a read-only GCP API call fails after retry or hits the tick deadline."""


class ComputeResetError(Exception):
    """Raised when the single-attempt GCE `instances.reset` call fails."""


def log(severity, msg, **fields):
    print(json.dumps({"severity": severity, "message": f"[watchdog] {msg}", **fields}), flush=True)


def _remaining_timeout(deadline, max_read_secs, label):
    rem = deadline - time.monotonic()
    if rem <= 1.0:
        raise TimeoutError(f"watchdog tick budget ({TICK_BUDGET_SECS:.0f}s) exhausted before {label}")
    read_t = min(float(max_read_secs), rem)
    conn_t = min(5.0, read_t)
    return (conn_t, read_t)


class _BoundedAuthRequest(GoogleAuthRequest):
    """Bounds OAuth2 metadata token refreshes to both `COMPUTE_READ_TIMEOUT_SECS` and `deadline`."""

    def __init__(self, deadline):
        super().__init__()
        self._deadline = deadline

    def __call__(self, url, method="GET", body=None, headers=None, timeout=None, **kwargs):
        base = COMPUTE_READ_TIMEOUT_SECS if timeout is None else timeout
        if isinstance(base, tuple):
            base = max(base)
        eff_timeout = _remaining_timeout(self._deadline, base, "oauth-token-refresh")
        return super().__call__(
            url,
            method=method,
            body=body,
            headers=headers,
            timeout=eff_timeout,
            **kwargs,
        )


def _init_session(deadline):
    last_err = None
    for attempt in (1, 2):
        if deadline - time.monotonic() <= 1.0:
            raise ComputeReadError("watchdog tick budget exhausted during credential discovery")
        try:
            credentials, _ = google.auth.default(
                scopes=["https://www.googleapis.com/auth/cloud-platform"]
            )
            return AuthorizedSession(credentials, auth_request=_BoundedAuthRequest(deadline))
        except (
            GoogleAuthError,
            requests.RequestException,
            TimeoutError,
            OSError,
        ) as exc:
            last_err = f"{type(exc).__name__}: {exc}"
            if attempt == 1 and deadline - time.monotonic() > 2.5:
                time.sleep(min(COMPUTE_RETRY_BACKOFF_SECS, deadline - time.monotonic() - 1.5))
                continue
            raise ComputeReadError(
                f"auth discovery failed after {attempt} attempt(s): {last_err}"
            ) from exc
    raise ComputeReadError(f"auth discovery failed: {last_err}")


def _gcp_read_json(
    session,
    deadline,
    op_name,
    url,
    *,
    method="GET",
    json_body=None,
    params=None,
    allow_404=False,
):
    last_err = None
    for attempt in (1, 2):
        try:
            timeout = _remaining_timeout(deadline, COMPUTE_READ_TIMEOUT_SECS, op_name)
            resp = session.request(method, url, json=json_body, params=params, timeout=timeout)
            if allow_404 and resp.status_code == 404:
                return {}
            if 200 <= resp.status_code < 300:
                return resp.json()
            body_snip = (resp.text or "")[:200]
            if resp.status_code == 429 or resp.status_code >= 500:
                last_err = f"HTTP {resp.status_code}: {body_snip}"
            else:
                raise ComputeReadError(f"{op_name} returned HTTP {resp.status_code}: {body_snip}")
        except ComputeReadError:
            raise
        except (
            requests.RequestException,
            GoogleAuthError,
            TimeoutError,
            ValueError,
            OSError,
        ) as exc:
            last_err = f"{type(exc).__name__}: {exc}"

        if attempt == 1 and deadline - time.monotonic() > 2.5:
            time.sleep(min(COMPUTE_RETRY_BACKOFF_SECS, deadline - time.monotonic() - 1.5))
            continue
        raise ComputeReadError(f"{op_name} failed after {attempt} attempt(s): {last_err}")
    raise ComputeReadError(f"{op_name} failed: {last_err}")


def _gcp_reset_instance(session, deadline):
    """Issue a single-attempt GCE `instances.reset` call (never auto-retried)."""
    url = (
        f"https://compute.googleapis.com/compute/v1/projects/{PROJECT}"
        f"/zones/{ZONE}/instances/{INSTANCE}/reset"
    )
    try:
        timeout = _remaining_timeout(deadline, COMPUTE_RESET_TIMEOUT_SECS, "instances.reset")
        resp = session.post(url, timeout=timeout)
        if not (200 <= resp.status_code < 300):
            body_snip = (resp.text or "")[:200]
            raise ComputeResetError(f"HTTP {resp.status_code}: {body_snip}")
    except ComputeResetError:
        raise
    except (
        requests.RequestException,
        GoogleAuthError,
        TimeoutError,
        OSError,
    ) as exc:
        raise ComputeResetError(f"{type(exc).__name__}: {exc}") from exc


def find_disabled_https_firewall(session, deadline):
    url = f"https://compute.googleapis.com/compute/v1/projects/{PROJECT}/global/firewalls"
    page_token = None
    for _ in range(20):
        params = {"pageToken": page_token} if page_token else None
        data = _gcp_read_json(session, deadline, "firewalls.list", url, params=params)
        for rule in data.get("items") or []:
            name = rule.get("name") or ""
            if name.startswith("uws-allow-https") and bool(rule.get("disabled")):
                return name
        page_token = data.get("nextPageToken")
        if not page_token:
            break
    return None


def get_instance(session, deadline):
    url = (
        f"https://compute.googleapis.com/compute/v1/projects/{PROJECT}"
        f"/zones/{ZONE}/instances/{INSTANCE}"
    )
    return _gcp_read_json(session, deadline, "instances.get", url)


def get_guest_attributes(session, deadline):
    url = (
        f"https://compute.googleapis.com/compute/v1/projects/{PROJECT}"
        f"/zones/{ZONE}/instances/{INSTANCE}/getGuestAttributes"
    )
    data = _gcp_read_json(
        session,
        deadline,
        "instances.getGuestAttributes",
        url,
        params={"queryPath": "uws/"},
        allow_404=True,
    )
    items = (data.get("queryValue") or {}).get("items") or []
    return {item.get("key"): item.get("value") for item in items if item.get("key")}


def _reset_vm(session, deadline, reason, **log_fields):
    """Unconditionally reset the VM (single attempt). Used for heartbeat failures (kernel hung)."""
    log(
        "WARNING",
        f"{INSTANCE} unhealthy ({reason}); requesting reset",
        **log_fields,
    )
    try:
        _gcp_reset_instance(session, deadline)
    except ComputeResetError as exc:
        log(
            "ERROR",
            f"{INSTANCE} unhealthy ({reason}); reset failed: {exc}",
            reset_error=str(exc),
            **log_fields,
        )


def _try_soft_reset(session, deadline, reason, now, **log_fields):
    """Reset the VM with backoff for causes a reboot rarely fixes (expired cert,
    failed probe with fresh heartbeat). Resets once, then suppresses and alerts.
    After BACKOFF_RETRY_INTERVAL_SECS of suppression, allows one more attempt.
    """
    global _soft_resets, _last_soft_reset_time  # noqa: PLW0603
    if _soft_resets >= MAX_SOFT_RESETS:
        elapsed = now - _last_soft_reset_time if _last_soft_reset_time else 0
        if elapsed >= BACKOFF_RETRY_INTERVAL_SECS:
            log(
                "WARNING",
                f"{INSTANCE} unhealthy ({reason}); retrying reset after "
                f"{elapsed}s backoff ({_soft_resets} prior resets)",
                soft_resets=_soft_resets,
                **log_fields,
            )
            try:
                _gcp_reset_instance(session, deadline)
            except ComputeResetError as exc:
                log(
                    "ERROR",
                    f"{INSTANCE} unhealthy ({reason}); reset failed: {exc}",
                    reset_error=str(exc),
                    soft_resets=_soft_resets,
                    **log_fields,
                )
                return
            _soft_resets += 1
            _last_soft_reset_time = now
        else:
            log(
                "ERROR",
                f"{INSTANCE} unhealthy ({reason}); reset suppressed "
                f"({_soft_resets} consecutive resets, next retry in "
                f"{BACKOFF_RETRY_INTERVAL_SECS - elapsed}s) — "
                f"manual intervention likely required",
                soft_resets=_soft_resets,
                **log_fields,
            )
        return
    log(
        "WARNING",
        f"{INSTANCE} unhealthy ({reason}); requesting reset (1/{MAX_SOFT_RESETS + 1})",
        soft_resets=_soft_resets,
        **log_fields,
    )
    try:
        _gcp_reset_instance(session, deadline)
    except ComputeResetError as exc:
        log(
            "ERROR",
            f"{INSTANCE} unhealthy ({reason}); reset failed: {exc}",
            reset_error=str(exc),
            soft_resets=_soft_resets,
            **log_fields,
        )
        return
    _soft_resets += 1
    _last_soft_reset_time = now


class _NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Never follow 3xx redirects so unexpected origin redirects fail the probe."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _single_https_probe(hostname, now, attempt, deadline):
    rem = deadline - time.monotonic()
    if rem <= 1.0:
        return False, {"attempt": attempt, "error": "TimeoutError: watchdog tick budget exhausted"}
    eff_timeout = min(PROBE_TIMEOUT_SECS, rem)
    url = f"https://{hostname}/__uws_watchdog_{now}_{attempt}"
    req = urllib.request.Request(url, method="GET", headers={"User-Agent": "uws-watchdog/2.0"})
    ctx = ssl.create_default_context()
    opener = urllib.request.build_opener(
        urllib.request.HTTPSHandler(context=ctx),
        _NoRedirectHandler(),
    )
    status = None
    try:
        with opener.open(req, timeout=eff_timeout) as resp:
            status = resp.status
    except urllib.error.HTTPError as err:
        status = err.code
    except Exception as exc:  # noqa: BLE001
        return False, {"attempt": attempt, "error": f"{type(exc).__name__}: {exc}"}

    status_ok = status in (200, 404)
    return status_ok, {
        "attempt": attempt,
        "status": status,
    }


def probe_https_origin(hostname, now, deadline):
    ok, detail = _single_https_probe(hostname, now, 1, deadline)
    if ok:
        return True, detail
    if deadline - time.monotonic() > 4.5:
        time.sleep(3)
    ok2, detail2 = _single_https_probe(hostname, now, 2, deadline)
    if ok2:
        return True, detail2
    return False, {"first": detail, "second": detail2}


@functions_framework.cloud_event
def on_watchdog_tick(cloud_event):
    global _soft_resets, _last_soft_reset_time  # noqa: PLW0603
    deadline = time.monotonic() + TICK_BUDGET_SECS
    message = (cloud_event.data or {}).get("message", {})
    attrs_msg = message.get("attributes") or {}
    is_selftest = attrs_msg.get("uws-selftest") == "1"
    is_test_alert = attrs_msg.get("uws-test-alert") == "1"

    if is_test_alert:
        log(
            "WARNING",
            "test-alert: this is a synthetic WARNING to verify the alert pipeline",
            test_alert=True,
        )
        return

    try:
        session = _init_session(deadline)

        if is_selftest:
            proj_iam = _gcp_read_json(
                session,
                deadline,
                "projects.testIamPermissions",
                f"https://cloudresourcemanager.googleapis.com/v3/projects/{PROJECT}:testIamPermissions",
                method="POST",
                json_body={"permissions": REQUIRED_PROJECT_PERMISSIONS},
            )
            inst_iam = _gcp_read_json(
                session,
                deadline,
                "instances.testIamPermissions",
                (
                    f"https://compute.googleapis.com/compute/v1/projects/{PROJECT}"
                    f"/zones/{ZONE}/instances/{INSTANCE}/testIamPermissions"
                ),
                method="POST",
                json_body={"permissions": REQUIRED_INSTANCE_PERMISSIONS},
            )
            granted_proj = set(proj_iam.get("permissions") or [])
            granted_inst = set(inst_iam.get("permissions") or [])
            missing = [p for p in REQUIRED_PROJECT_PERMISSIONS if p not in granted_proj] + [
                p for p in REQUIRED_INSTANCE_PERMISSIONS if p not in granted_inst
            ]
            attrs = get_guest_attributes(session, deadline)
            probe_info = None
            if PROBE_HOSTNAME:
                probe_ok, probe_detail = probe_https_origin(
                    PROBE_HOSTNAME, int(time.time()), deadline
                )
                probe_info = {"ok": probe_ok, **probe_detail}
            if missing:
                log(
                    "ERROR",
                    "selftest FAILED: missing permissions",
                    missing=missing,
                    guest_attrs=attrs,
                    probe=probe_info,
                )
            else:
                log("INFO", "selftest OK", guest_attrs=attrs, probe=probe_info)
            return

        # 1. Check if budget-guard disabled uws-allow-https* rules
        disabled_fw = find_disabled_https_firewall(session, deadline)
        if disabled_fw:
            log(
                "WARNING",
                f"firewall {disabled_fw} is disabled by budget-guard; skipping watchdog",
                firewall=disabled_fw,
            )
            return

        # 2. Check instance status (never start a stopped VM)
        inst = get_instance(session, deadline)
        inst_status = inst.get("status")
        if inst_status != "RUNNING":
            log("INFO", f"{INSTANCE} is {inst_status}; not resetting", status=inst_status)
            return

        now = int(time.time())
        in_boot_grace = False
        start_ts = None
        uptime_secs = None
        last_start_ts = inst.get("lastStartTimestamp")
        if last_start_ts:
            try:
                start_ts = int(datetime.fromisoformat(last_start_ts).timestamp())
                uptime_secs = now - start_ts
                if 0 <= uptime_secs < BOOT_GRACE_SECS:
                    in_boot_grace = True
            except ValueError:
                pass

        # 3. Read uws/ guest attributes and verify fresh Unix-timestamp heartbeat
        attrs = get_guest_attributes(session, deadline)
        status_val = attrs.get("status")
        hb_val = attrs.get("heartbeat")
        git_rev = attrs.get("git_rev")
        not_after_raw = attrs.get("tls_not_after")

        hb_ts = None
        if hb_val is not None:
            try:
                hb_ts = int(str(hb_val).strip())
            except ValueError:
                hb_ts = None

        heartbeat_fresh = (
            status_val == "booted"
            and hb_ts is not None
            and (start_ts is None or hb_ts >= start_ts)
            and abs(now - hb_ts) <= MAX_HEARTBEAT_AGE_SECS
        )

        if not heartbeat_fresh:
            if in_boot_grace and (
                status_val != "booted"
                or hb_ts is None
                or (start_ts is not None and hb_ts < start_ts)
            ):
                log(
                    "INFO",
                    f"{INSTANCE} within initial boot grace window; waiting for uws/status=booted and uws/heartbeat",
                    uws_status=status_val,
                    uptime_secs=uptime_secs,
                )
                return
            # Missing/non-booted status or stale/missing heartbeat = kernel hung or boot-sync loop.
            # Always reset (no backoff).
            reason = (
                f"uws/status is {status_val!r} (expected 'booted')"
                if status_val != "booted"
                else "missing or stale uws/heartbeat"
            )
            _reset_vm(
                session,
                deadline,
                reason,
                uws_status=status_val,
                uws_heartbeat=hb_val,
                git_rev=git_rev,
                now=now,
            )
            return

        # 4. Check TLS leaf certificate expiry advertised in uws/tls_not_after
        tls_not_after = None
        if not_after_raw is not None:
            try:
                tls_not_after = int(str(not_after_raw).strip())
            except ValueError:
                tls_not_after = -1

            if tls_not_after <= now:
                if in_boot_grace:
                    log(
                        "INFO",
                        f"{INSTANCE} within initial boot grace window; waiting for boot certificate load",
                        tls_not_after=tls_not_after,
                        uptime_secs=uptime_secs,
                    )
                    return
                # Expired cert with fresh heartbeat: reboot rarely fixes this.
                _try_soft_reset(
                    session,
                    deadline,
                    "expired or invalid uws/tls_not_after",
                    now,
                    tls_not_after=tls_not_after,
                    git_rev=git_rev,
                )
                return

            remaining_secs = tls_not_after - now
            if remaining_secs < CERT_EXPIRY_WARN_SECS:
                log(
                    "WARNING",
                    f"{INSTANCE} TLS certificate within 14 days of expiry",
                    tls_not_after=tls_not_after,
                    days_remaining=round(remaining_secs / 86400.0, 2),
                    git_rev=git_rev,
                )

        # 5. End-to-end cache-bypassing HTTPS + X.509 origin probe
        probe_detail = None
        if PROBE_HOSTNAME:
            probe_ok, probe_detail = probe_https_origin(PROBE_HOSTNAME, now, deadline)
            if not probe_ok:
                if in_boot_grace:
                    log(
                        "INFO",
                        f"{INSTANCE} within initial boot grace window; waiting for HTTPS origin probe",
                        uptime_secs=uptime_secs,
                        probe=probe_detail,
                    )
                    return
                # Probe failed but heartbeat is fresh: external cause. Backoff.
                _try_soft_reset(
                    session,
                    deadline,
                    "HTTPS origin probe failed",
                    now,
                    git_rev=git_rev,
                    tls_not_after=tls_not_after,
                    probe=probe_detail,
                )
                return

        # 6. All checks passed — instance is healthy
        _soft_resets = 0
        _last_soft_reset_time = 0
        log(
            "INFO",
            f"{INSTANCE} healthy",
            uws_status=status_val,
            uws_heartbeat=hb_ts,
            age_secs=now - hb_ts,
            git_rev=git_rev,
            tls_not_after=tls_not_after,
            probe_ok=(True if PROBE_HOSTNAME else None),
            probe_status=(probe_detail.get("status") if probe_detail else None),
        )
    except ComputeReadError as exc:
        log(
            "WARNING",
            "Compute API read failed after retry; skipping tick",
            error=str(exc),
        )
    except Exception as exc:  # noqa: BLE001
        log(
            "ERROR",
            f"{INSTANCE} unhealthy (unexpected watchdog exception): {type(exc).__name__}: {exc}",
            error=str(exc),
        )
