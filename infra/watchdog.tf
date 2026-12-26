# Watchdog v2: zero-ingress health monitor via GCE Guest Attributes (`uws/*`).

data "archive_file" "watchdog" {
  type        = "zip"
  source_dir  = "${path.module}/functions/watchdog"
  output_path = "${path.module}/.build/watchdog.zip"
  excludes    = ["__pycache__", "test_watchdog.py", "requirements.in"]
}

resource "google_storage_bucket_object" "watchdog" {
  name   = "functions/watchdog-${data.archive_file.watchdog.output_md5}.zip"
  bucket = google_storage_bucket.artifacts.name
  source = data.archive_file.watchdog.output_path
}

resource "google_service_account" "watchdog" {
  account_id   = "uws-watchdog"
  display_name = "uws watchdog"
  description  = "Reads uws/* guest attributes on uws-origin and resets if unhealthy while RUNNING."
}

resource "google_project_iam_custom_role" "watchdog" {
  role_id     = "uwsWatchdog"
  title       = "uws watchdog firewalls"
  description = "List VPC firewall rules so watchdog respects uws-budget-guard ingress disables."
  permissions = [
    "compute.firewalls.list",
  ]
}

resource "google_project_iam_member" "watchdog_compute" {
  project = var.project_id
  role    = google_project_iam_custom_role.watchdog.id
  member  = "serviceAccount:${google_service_account.watchdog.email}"
}

resource "google_project_iam_custom_role" "watchdog_instance" {
  role_id     = "uwsWatchdogInstance"
  title       = "uws watchdog origin instance"
  description = "Read guest attributes and reset RUNNING uws-origin instance."
  permissions = [
    "compute.instances.get",
    "compute.instances.getGuestAttributes",
    "compute.instances.reset",
  ]
}

resource "google_compute_instance_iam_member" "watchdog_origin" {
  project       = var.project_id
  zone          = var.zone
  instance_name = google_compute_instance.origin.name
  role          = google_project_iam_custom_role.watchdog_instance.id
  member        = "serviceAccount:${google_service_account.watchdog.email}"

  lifecycle {
    replace_triggered_by = [google_compute_instance.origin.id]
  }
}

resource "google_project_iam_member" "watchdog_eventarc" {
  project = var.project_id
  role    = "roles/eventarc.eventReceiver"
  member  = "serviceAccount:${google_service_account.watchdog.email}"
}

resource "google_pubsub_topic" "watchdog_ticks" {
  name = "uws-watchdog-ticks"
}

resource "google_cloudfunctions2_function" "watchdog" {
  name     = "uws-watchdog"
  location = var.region

  build_config {
    runtime         = "python313"
    entry_point     = "on_watchdog_tick"
    service_account = google_service_account.functions_builder.id
    source {
      storage_source {
        bucket = google_storage_bucket.artifacts.name
        object = google_storage_bucket_object.watchdog.name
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
    service_account_email          = google_service_account.watchdog.email
    environment_variables = {
      UWS_PROJECT_ID     = var.project_id
      UWS_ZONE           = var.zone
      UWS_INSTANCE       = google_compute_instance.origin.name
      UWS_PROBE_HOSTNAME = var.watchdog_probe_hostname
    }
  }

  event_trigger {
    trigger_region        = var.region
    event_type            = "google.cloud.pubsub.topic.v1.messagePublished"
    pubsub_topic          = google_pubsub_topic.watchdog_ticks.id
    retry_policy          = "RETRY_POLICY_DO_NOT_RETRY"
    service_account_email = google_service_account.watchdog.email
  }

  depends_on = [
    google_project_service.guard,
    google_project_iam_member.watchdog_compute,
    google_compute_instance_iam_member.watchdog_origin,
    google_project_iam_member.watchdog_eventarc,
    google_project_iam_member.functions_builder_project,
    google_storage_bucket_iam_member.functions_builder_artifacts,
    google_storage_bucket_iam_member.functions_builder_gcf_sources,
  ]
}

resource "google_cloud_run_service_iam_member" "watchdog_invoker" {
  location = google_cloudfunctions2_function.watchdog.location
  service  = google_cloudfunctions2_function.watchdog.name
  role     = "roles/run.invoker"
  member   = "serviceAccount:${google_service_account.watchdog.email}"
}

resource "google_cloud_scheduler_job" "watchdog" {
  name        = "uws-watchdog-schedule"
  description = "Trigger uws-watchdog guest-attribute health check every 15 minutes."
  region      = var.region
  schedule    = "*/15 * * * *"
  time_zone   = "Etc/UTC"

  pubsub_target {
    topic_name = google_pubsub_topic.watchdog_ticks.id
    data       = base64encode("{}")
  }

  depends_on = [
    google_project_service.guard,
    google_cloudfunctions2_function.watchdog,
  ]
}


# --- Alerting: email on watchdog WARNING and ERROR log entries ---

resource "google_monitoring_notification_channel" "watchdog_email" {
  count        = var.alert_email != "" ? 1 : 0
  display_name = "uws watchdog alerts"
  type         = "email"
  labels = {
    email_address = var.alert_email
  }
  depends_on = [google_project_service.guard]
}

resource "google_logging_metric" "watchdog_unhealthy" {
  count  = var.alert_email != "" ? 1 : 0
  name   = "uws-watchdog-unhealthy"
  filter = <<-EOT
    resource.type="cloud_run_revision"
    resource.labels.service_name="uws-watchdog"
    severity>=WARNING
    (jsonPayload.message=~"unhealthy|reset suppressed|reset failed|expired|expiry|test-alert" OR textPayload=~"unhealthy|reset suppressed|reset failed|expired|expiry|test-alert")
  EOT
  metric_descriptor {
    metric_kind = "DELTA"
    value_type  = "INT64"
  }
  depends_on = [google_project_service.guard]
}

resource "google_logging_metric" "watchdog_healthy" {
  count  = var.alert_email != "" ? 1 : 0
  name   = "uws-watchdog-healthy"
  filter = <<-EOT
    resource.type="cloud_run_revision"
    resource.labels.service_name="uws-watchdog"
    (jsonPayload.message=~"healthy" OR textPayload=~"healthy")
    -(jsonPayload.message=~"unhealthy" OR textPayload=~"unhealthy")
  EOT
  metric_descriptor {
    metric_kind = "DELTA"
    value_type  = "INT64"
  }
  depends_on = [google_project_service.guard]
}

resource "google_monitoring_alert_policy" "watchdog_unhealthy" {
  count        = var.alert_email != "" ? 1 : 0
  display_name = "uws-watchdog unhealthy or silent"
  combiner     = "OR"

  conditions {
    display_name = "Watchdog logged WARNING or ERROR"
    condition_threshold {
      filter          = "metric.type=\"logging.googleapis.com/user/${google_logging_metric.watchdog_unhealthy[0].name}\" AND resource.type=\"cloud_run_revision\""
      comparison      = "COMPARISON_GT"
      threshold_value = 0
      duration        = "0s"
      aggregations {
        alignment_period     = "900s"
        per_series_aligner   = "ALIGN_SUM"
        cross_series_reducer = "REDUCE_SUM"
      }
    }
  }

  conditions {
    display_name = "No healthy watchdog entry for 1 hour"
    condition_absent {
      filter   = "metric.type=\"logging.googleapis.com/user/${google_logging_metric.watchdog_healthy[0].name}\" AND resource.type=\"cloud_run_revision\""
      duration = "3600s"
      aggregations {
        alignment_period     = "900s"
        per_series_aligner   = "ALIGN_SUM"
        cross_series_reducer = "REDUCE_SUM"
      }
    }
  }

  notification_channels = [google_monitoring_notification_channel.watchdog_email[0].name]

  alert_strategy {
    auto_close = "1800s"
  }

  documentation {
    content   = "The uws-watchdog Cloud Function detected an unhealthy condition on uws-origin, or has not logged a healthy check for over 1 hour. Check Cloud Logging for `[watchdog]` entries."
    mime_type = "text/markdown"
  }

  depends_on = [google_project_service.guard]
}
