output "budget_guard_service_account" {
  value = google_service_account.budget_guard.email
}

output "budget_alerts_topic" {
  value = google_pubsub_topic.budget_alerts.id
}

output "artifacts_bucket" {
  value = google_storage_bucket.artifacts.name
}

output "origin_external_ip" {
  value = google_compute_instance.origin.network_interface[0].access_config[0].nat_ip
}

output "origin_image" {
  value = google_compute_image.uws.name
}
