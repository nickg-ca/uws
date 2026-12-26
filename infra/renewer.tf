# Off-server ACME v2 DNS-01 certificate renewer: writes UWSTLS02 bundles to Secret Manager
# and resets uws-origin when a new certificate is issued.

data "archive_file" "renewer" {
  type        = "zip"
  source_dir  = "${path.module}/functions/renewer"
  output_path = "${path.module}/.build/renewer.zip"
  excludes    = ["__pycache__", "test_bundle.py", "test_renewer.py", "requirements.in"]
}

resource "google_storage_bucket_object" "renewer" {
  name   = "functions/renewer-${data.archive_file.renewer.output_md5}.zip"
  bucket = google_storage_bucket.artifacts.name
  source = data.archive_file.renewer.output_path
}

resource "google_service_account" "renewer" {
  account_id   = "uws-cert-renewer"
  display_name = "uws certificate renewer"
  description  = "Off-server ACME DNS-01 renewer: manages _acme-challenge TXT records, writes UWSTLS02 to uws-tls, and resets uws-origin."
}

resource "google_dns_managed_zone_iam_member" "renewer_acme_dns" {
  project      = var.project_id
  managed_zone = var.acme_dns_zone
  role         = "roles/dns.admin"
  member       = "serviceAccount:${google_service_account.renewer.email}"
}

resource "google_secret_manager_secret" "acme_account" {
  secret_id = var.acme_account_secret_id

  replication {
    user_managed {
      replicas {
        location = var.region
      }
    }
  }

  depends_on = [google_project_service.guard]
}

resource "google_secret_manager_secret_iam_member" "renewer_acme_account" {
  for_each = toset([
    "roles/secretmanager.secretAccessor",
    "roles/secretmanager.secretVersionAdder",
  ])
  project   = var.project_id
  secret_id = google_secret_manager_secret.acme_account.secret_id
  role      = each.value
  member    = "serviceAccount:${google_service_account.renewer.email}"
}

resource "google_secret_manager_secret_iam_member" "renewer_tls" {
  for_each = toset([
    "roles/secretmanager.secretAccessor",
    "roles/secretmanager.secretVersionAdder",
  ])
  project   = var.project_id
  secret_id = google_secret_manager_secret.tls.secret_id
  role      = each.value
  member    = "serviceAccount:${google_service_account.renewer.email}"
}

resource "google_project_iam_custom_role" "renewer_compute" {
  role_id     = "uwsCertRenewer"
  title       = "uws certificate renewer"
  description = "Read uws-origin status/guest-attributes and reset it after uploading a new UWSTLS02 bundle."
  permissions = [
    "compute.instances.get",
    "compute.instances.getGuestAttributes",
    "compute.instances.reset",
  ]
}

resource "google_compute_instance_iam_member" "renewer_origin" {
  project       = var.project_id
  zone          = var.zone
  instance_name = google_compute_instance.origin.name
  role          = google_project_iam_custom_role.renewer_compute.id
  member        = "serviceAccount:${google_service_account.renewer.email}"

  lifecycle {
    replace_triggered_by = [google_compute_instance.origin.id]
  }
}

resource "google_project_iam_member" "renewer_eventarc" {
  project = var.project_id
  role    = "roles/eventarc.eventReceiver"
  member  = "serviceAccount:${google_service_account.renewer.email}"
}

resource "google_pubsub_topic" "renewer_ticks" {
  name = "uws-renewer-ticks"
}

resource "google_cloudfunctions2_function" "renewer" {
  name     = "uws-cert-renewer"
  location = var.region

  build_config {
    runtime         = "python313"
    entry_point     = "on_renewer_tick"
    service_account = google_service_account.functions_builder.id
    source {
      storage_source {
        bucket = google_storage_bucket.artifacts.name
        object = google_storage_bucket_object.renewer.name
      }
    }
  }

  service_config {
    max_instance_count             = 1
    min_instance_count             = 0
    available_memory               = "512M"
    timeout_seconds                = 540
    ingress_settings               = "ALLOW_INTERNAL_ONLY"
    all_traffic_on_latest_revision = true
    service_account_email          = google_service_account.renewer.email
    environment_variables = {
      UWS_PROJECT_ID          = var.project_id
      UWS_ZONE                = var.zone
      UWS_INSTANCE            = google_compute_instance.origin.name
      UWS_TLS_SECRET          = var.tls_secret_id
      UWS_ACME_ACCOUNT_SECRET = google_secret_manager_secret.acme_account.secret_id
      UWS_DNS_ZONE            = var.acme_dns_zone
      UWS_ORIGIN_DOMAIN       = var.origin_domain
      UWS_ACME_DIRECTORY_URL  = var.acme_directory_url
      UWS_ACME_EMAIL          = var.acme_email
      UWS_CERT_RENEW_DAYS     = tostring(var.cert_renew_days)
    }
  }

  event_trigger {
    trigger_region        = var.region
    event_type            = "google.cloud.pubsub.topic.v1.messagePublished"
    pubsub_topic          = google_pubsub_topic.renewer_ticks.id
    retry_policy          = "RETRY_POLICY_DO_NOT_RETRY"
    service_account_email = google_service_account.renewer.email
  }

  depends_on = [
    google_project_service.guard,
    google_compute_instance_iam_member.renewer_origin,
    google_project_iam_member.renewer_eventarc,
    google_project_iam_member.functions_builder_project,
    google_storage_bucket_iam_member.functions_builder_artifacts,
    google_storage_bucket_iam_member.functions_builder_gcf_sources,
  ]
}

resource "google_cloud_run_service_iam_member" "renewer_invoker" {
  location = google_cloudfunctions2_function.renewer.location
  service  = google_cloudfunctions2_function.renewer.name
  role     = "roles/run.invoker"
  member   = "serviceAccount:${google_service_account.renewer.email}"
}

resource "google_cloud_scheduler_job" "renewer" {
  name        = "uws-renewer-schedule"
  description = "Trigger uws-cert-renewer daily at 06:07 UTC (staggered away from 15-min watchdog ticks)."
  region      = var.region
  schedule    = "7 6 * * *"
  time_zone   = "Etc/UTC"

  pubsub_target {
    topic_name = google_pubsub_topic.renewer_ticks.id
    data       = base64encode("{}")
  }

  depends_on = [
    google_project_service.guard,
    google_cloudfunctions2_function.renewer,
  ]
}

# --- Alerting: consecutive renewer failures & certificate expiring < 14 days ---

locals {
  renewer_notification_channels = (
    var.renewer_notification_channel != ""
    ? [var.renewer_notification_channel]
    : (var.alert_email != "" ? [google_monitoring_notification_channel.watchdog_email[0].name] : [])
  )
}

resource "google_logging_metric" "renewer_errors" {
  count  = length(local.renewer_notification_channels) > 0 ? 1 : 0
  name   = "uws-renewer-errors"
  filter = <<-EOT
    resource.type="cloud_run_revision"
    resource.labels.service_name="uws-cert-renewer"
    severity>=ERROR
  EOT
  metric_descriptor {
    metric_kind = "DELTA"
    value_type  = "INT64"
  }
  depends_on = [google_project_service.guard]
}

resource "google_monitoring_alert_policy" "renewer_consecutive_errors" {
  count        = length(local.renewer_notification_channels) > 0 ? 1 : 0
  display_name = "uws-cert-renewer failed on 2 consecutive runs"
  combiner     = "OR"

  conditions {
    display_name = "Renewer logged ERROR >= 2 times in 25 hours (2 consecutive daily runs)"
    condition_threshold {
      filter          = "metric.type=\"logging.googleapis.com/user/${google_logging_metric.renewer_errors[0].name}\" AND resource.type=\"cloud_run_revision\""
      comparison      = "COMPARISON_GT"
      threshold_value = 1
      duration        = "0s"
      aggregations {
        alignment_period     = "90000s"
        per_series_aligner   = "ALIGN_SUM"
        cross_series_reducer = "REDUCE_SUM"
      }
    }
  }

  notification_channels = local.renewer_notification_channels

  alert_strategy {
    auto_close = "86400s"
  }

  documentation {
    content   = "uws-cert-renewer logged ERROR on 2 consecutive daily runs. Check Cloud Logging for `[renewer]` entries."
    mime_type = "text/markdown"
  }

  depends_on = [google_project_service.guard]
}

resource "google_logging_metric" "cert_expiring_soon" {
  count  = length(local.renewer_notification_channels) > 0 ? 1 : 0
  name   = "uws-cert-expiring-soon"
  filter = <<-EOT
    resource.type="cloud_run_revision"
    (
      (resource.labels.service_name="uws-cert-renewer" AND (jsonPayload.message=~"expires in under 14 days|test-alert" OR textPayload=~"expires in under 14 days|test-alert"))
      OR
      (resource.labels.service_name="uws-watchdog" AND (jsonPayload.message=~"within 14 days of expiry|expires in|expired" OR textPayload=~"within 14 days of expiry|expires in|expired"))
    )
  EOT
  metric_descriptor {
    metric_kind = "DELTA"
    value_type  = "INT64"
  }
  depends_on = [google_project_service.guard]
}

resource "google_monitoring_alert_policy" "cert_expiring_soon" {
  count        = length(local.renewer_notification_channels) > 0 ? 1 : 0
  display_name = "uws-origin TLS certificate expiring in under 14 days"
  combiner     = "OR"

  conditions {
    display_name = "Certificate expiry < 14 days logged"
    condition_threshold {
      filter          = "metric.type=\"logging.googleapis.com/user/${google_logging_metric.cert_expiring_soon[0].name}\" AND resource.type=\"cloud_run_revision\""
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

  notification_channels = local.renewer_notification_channels

  alert_strategy {
    auto_close = "86400s"
  }

  documentation {
    content   = "The active uws-origin TLS certificate expires in under 14 days (reported by uws-cert-renewer or uws-watchdog)."
    mime_type = "text/markdown"
  }

  depends_on = [google_project_service.guard]
}
