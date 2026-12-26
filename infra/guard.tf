# Budget + guard: the project-wide spending ceiling.
# See functions/budget-guard/main.py for the escalation policy.

data "google_project" "this" {}

locals {
  guard_apis = [
    "artifactregistry.googleapis.com",
    "billingbudgets.googleapis.com",
    "cloudbilling.googleapis.com",
    "cloudbuild.googleapis.com",
    "cloudfunctions.googleapis.com",
    "cloudresourcemanager.googleapis.com",
    "cloudscheduler.googleapis.com",
    "compute.googleapis.com",
    "dns.googleapis.com",
    "eventarc.googleapis.com",
    "monitoring.googleapis.com",
    "pubsub.googleapis.com",
    "run.googleapis.com",
    "secretmanager.googleapis.com",
  ]
}

resource "google_project_service" "guard" {
  for_each           = toset(local.guard_apis)
  service            = each.value
  disable_on_destroy = false
}

# --- artifacts bucket (function sources now, kernel images later) ----------

resource "google_storage_bucket" "artifacts" {
  name                        = "${var.project_id}-uws-artifacts"
  location                    = upper(var.region)
  storage_class               = "STANDARD"
  uniform_bucket_level_access = true
  public_access_prevention    = "enforced"

  lifecycle_rule {
    condition {
      age = 30
    }
    action {
      type = "Delete"
    }
  }
}

data "archive_file" "budget_guard" {
  type        = "zip"
  source_dir  = "${path.module}/functions/budget-guard"
  output_path = "${path.module}/.build/budget-guard.zip"
  excludes    = ["__pycache__", "test_main.py", "requirements.in"]
}

resource "google_storage_bucket_object" "budget_guard" {
  name   = "functions/budget-guard-${data.archive_file.budget_guard.output_md5}.zip"
  bucket = google_storage_bucket.artifacts.name
  source = data.archive_file.budget_guard.output_path
}

# --- least-privilege Cloud Build service account for Gen 2 functions --------

resource "google_service_account" "functions_builder" {
  account_id   = "uws-functions-builder"
  display_name = "uws Cloud Functions builder"
  description  = "Least-privilege Cloud Build service account for Gen 2 Cloud Functions."
}

resource "google_project_iam_member" "functions_builder_project" {
  for_each = toset([
    "roles/logging.logWriter",
    "roles/artifactregistry.writer",
  ])
  project = var.project_id
  role    = each.value
  member  = "serviceAccount:${google_service_account.functions_builder.email}"
}

resource "google_storage_bucket_iam_member" "functions_builder_artifacts" {
  bucket = google_storage_bucket.artifacts.name
  role   = "roles/storage.objectViewer"
  member = "serviceAccount:${google_service_account.functions_builder.email}"
}

resource "google_storage_bucket_iam_member" "functions_builder_gcf_sources" {
  bucket = "gcf-v2-sources-${data.google_project.this.number}-${var.region}"
  role   = "roles/storage.objectViewer"
  member = "serviceAccount:${google_service_account.functions_builder.email}"
}

# --- identity & least-privilege permissions ---------------------------------

resource "google_service_account" "budget_guard" {
  account_id   = "uws-budget-guard"
  display_name = "uws budget guard"
  description  = "Disables uws ingress, stops labelled VMs, and can unlink billing when the budget is exceeded."
}

resource "google_project_iam_custom_role" "budget_guard" {
  role_id     = "uwsBudgetGuard"
  title       = "uws budget guard"
  description = "Disable firewall rules and stop instances."
  permissions = [
    "compute.firewalls.list",
    "compute.firewalls.update",
    "compute.networks.updatePolicy",
    "compute.instances.list",
    "compute.instances.stop",
  ]
}

resource "google_project_iam_member" "budget_guard_compute" {
  project = var.project_id
  role    = google_project_iam_custom_role.budget_guard.id
  member  = "serviceAccount:${google_service_account.budget_guard.email}"
}

resource "google_project_iam_member" "budget_guard" {
  for_each = toset([
    # Unlinking needs only resourcemanager.projects.deleteBillingAssignment on
    # the project -- not Billing Account Administrator on the whole account.
    "roles/billing.projectManager",
    "roles/eventarc.eventReceiver",
  ])
  project = var.project_id
  role    = each.value
  member  = "serviceAccount:${google_service_account.budget_guard.email}"
}

# --- budget -> Pub/Sub -> function ------------------------------------------

resource "google_pubsub_topic" "budget_alerts" {
  name = "uws-budget-alerts"
}

resource "google_billing_budget" "monthly" {
  billing_account = var.billing_account
  display_name    = "uws-monthly-cap"

  budget_filter {
    projects               = ["projects/${data.google_project.this.number}"]
    calendar_period        = "MONTH"
    credit_types_treatment = "INCLUDE_ALL_CREDITS"
  }

  amount {
    specified_amount {
      currency_code = var.budget_currency
      units         = tostring(var.monthly_budget)
    }
  }

  dynamic "threshold_rules" {
    for_each = [0.5, 0.9, var.guard_stop_ratio, var.guard_unlink_ratio]
    content {
      threshold_percent = threshold_rules.value
      spend_basis       = "CURRENT_SPEND"
    }
  }

  all_updates_rule {
    pubsub_topic   = google_pubsub_topic.budget_alerts.id
    schema_version = "1.0"
  }

  depends_on = [google_project_service.guard]
}

resource "google_cloudfunctions2_function" "budget_guard" {
  name     = "uws-budget-guard"
  location = var.region

  build_config {
    runtime         = "python313"
    entry_point     = "on_budget_alert"
    service_account = google_service_account.functions_builder.id
    source {
      storage_source {
        bucket = google_storage_bucket.artifacts.name
        object = google_storage_bucket_object.budget_guard.name
      }
    }
  }

  service_config {
    max_instance_count             = 1
    min_instance_count             = 0
    available_memory               = "512M"
    timeout_seconds                = 120
    ingress_settings               = "ALLOW_INTERNAL_ONLY"
    all_traffic_on_latest_revision = true
    service_account_email          = google_service_account.budget_guard.email
    environment_variables = {
      UWS_PROJECT_ID                  = var.project_id
      UWS_STOP_RATIO                  = tostring(var.guard_stop_ratio)
      UWS_UNLINK_RATIO                = tostring(var.guard_unlink_ratio)
      UWS_UNLINK_ENABLED              = var.guard_unlink_enabled ? "1" : "0"
      UWS_EXPECTED_BILLING_ACCOUNT_ID = var.billing_account
      UWS_EXPECTED_BUDGET_ID          = element(split("/", google_billing_budget.monthly.name), length(split("/", google_billing_budget.monthly.name)) - 1)
    }
  }

  event_trigger {
    trigger_region        = var.region
    event_type            = "google.cloud.pubsub.topic.v1.messagePublished"
    pubsub_topic          = google_pubsub_topic.budget_alerts.id
    retry_policy          = "RETRY_POLICY_DO_NOT_RETRY"
    service_account_email = google_service_account.budget_guard.email
  }

  depends_on = [
    google_project_service.guard,
    google_project_iam_member.budget_guard,
    google_project_iam_member.budget_guard_compute,
    google_project_iam_member.functions_builder_project,
    google_storage_bucket_iam_member.functions_builder_artifacts,
    google_storage_bucket_iam_member.functions_builder_gcf_sources,
  ]
}

resource "google_cloud_run_service_iam_member" "budget_guard_invoker" {
  location = google_cloudfunctions2_function.budget_guard.location
  service  = google_cloudfunctions2_function.budget_guard.name
  role     = "roles/run.invoker"
  member   = "serviceAccount:${google_service_account.budget_guard.email}"
}
