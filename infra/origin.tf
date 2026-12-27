# Origin network, least-privilege service account, custom UEFI image, and
# free-tier e2-micro instance in us-central1.

resource "google_compute_network" "uws" {
  name                    = "uws-net"
  auto_create_subnetworks = false
  routing_mode            = "REGIONAL"
}

resource "google_compute_subnetwork" "uws" {
  name                     = "uws-us-central1"
  ip_cidr_range            = "10.240.0.0/24"
  region                   = var.region
  network                  = google_compute_network.uws.id
  private_ip_google_access = true
  stack_type               = var.enable_ipv6 ? "IPV4_IPV6" : "IPV4_ONLY"
  ipv6_access_type         = var.enable_ipv6 ? "EXTERNAL" : null
}

locals {
  ping_cidrs_v4        = [for c in distinct(var.ping_source_cidrs) : c if !can(regex(":", c))]
  ping_cidrs_v6        = [for c in distinct(var.ping_source_cidrs) : c if can(regex(":", c))]
  https_cidrs_v4       = [for c in distinct(var.https_source_cidrs) : c if !can(regex(":", c))]
  https_cidrs_v6       = [for c in distinct(var.https_source_cidrs) : c if can(regex(":", c))]
  https_cidr_chunks_v4 = var.enable_public_ipv4 ? chunklist(local.https_cidrs_v4, 250) : []
  https_cidr_chunks_v6 = var.enable_ipv6 ? chunklist(local.https_cidrs_v6, 250) : []
}

# All ingress rules on uws-net are prefixed with "uws-" so uws-budget-guard
# disables them automatically if the monthly budget is reached.
moved {
  from = google_compute_firewall.allow_icmp
  to   = google_compute_firewall.allow_icmp[0]
}

resource "google_compute_firewall" "allow_icmp" {
  count         = var.enable_public_ipv4 && length(local.ping_cidrs_v4) > 0 ? 1 : 0
  name          = "uws-allow-icmp"
  network       = google_compute_network.uws.name
  direction     = "INGRESS"
  source_ranges = local.ping_cidrs_v4

  allow {
    protocol = "icmp"
  }
}

resource "google_compute_firewall" "allow_icmpv6" {
  count         = var.enable_ipv6 && length(local.ping_cidrs_v6) > 0 ? 1 : 0
  name          = "uws-allow-icmpv6"
  network       = google_compute_network.uws.name
  direction     = "INGRESS"
  source_ranges = local.ping_cidrs_v6

  allow {
    protocol = "58"
  }
}

resource "google_compute_firewall" "allow_https" {
  for_each = {
    for idx, cidrs in local.https_cidr_chunks_v4 : tostring(idx) => cidrs
  }
  name          = "uws-allow-https-${each.key}"
  network       = google_compute_network.uws.name
  direction     = "INGRESS"
  source_ranges = each.value

  allow {
    protocol = "tcp"
    ports    = ["443"]
  }
}

resource "google_compute_firewall" "allow_https_v6" {
  for_each = {
    for idx, cidrs in local.https_cidr_chunks_v6 : tostring(idx) => cidrs
  }
  name          = "uws-allow-https-v6-${each.key}"
  network       = google_compute_network.uws.name
  direction     = "INGRESS"
  source_ranges = each.value

  allow {
    protocol = "tcp"
    ports    = ["443"]
  }
}

resource "google_service_account" "origin" {
  account_id   = "uws-origin"
  display_name = "uws origin VM"
  description  = "Zero project-wide roles; read-only accessor on the uws-tls secret."
}

resource "google_secret_manager_secret" "tls" {
  secret_id = var.tls_secret_id

  replication {
    user_managed {
      replicas {
        location = var.region
      }
    }
  }

  depends_on = [google_project_service.guard]
}

resource "google_secret_manager_secret_iam_member" "origin_tls" {
  for_each = toset([
    "roles/secretmanager.secretAccessor",
  ])
  project   = var.project_id
  secret_id = google_secret_manager_secret.tls.secret_id
  role      = each.value
  member    = "serviceAccount:${google_service_account.origin.email}"
}

resource "google_storage_bucket_object" "kernel_image" {
  name   = "images/uws-${filemd5("${path.module}/../build/uws-gce-image.tar.gz")}.tar.gz"
  bucket = google_storage_bucket.artifacts.name
  source = "${path.module}/../build/uws-gce-image.tar.gz"
}

# Default destroy-then-create lifecycle ensures we never have >1 VM, >1 disk,
# or >1 custom image simultaneously during redeployments, staying strictly
# within the GCE Always Free allowance (1 e2-micro in us-central1).
resource "google_compute_image" "uws" {
  name   = "uws-${substr(filemd5("${path.module}/../build/uws-gce-image.tar.gz"), 0, 12)}"
  family = "uws"

  raw_disk {
    source = "https://storage.googleapis.com/${google_storage_bucket.artifacts.name}/${google_storage_bucket_object.kernel_image.name}"
  }

  guest_os_features {
    type = "UEFI_COMPATIBLE"
  }

  shielded_instance_initial_state {
    dbs {
      content   = filebase64("${path.module}/../build/uws-secure-boot-db.der")
      file_type = "X509"
    }
  }
}

resource "google_compute_instance" "origin" {
  name                      = "uws-origin"
  machine_type              = "e2-micro"
  zone                      = var.zone
  allow_stopping_for_update = true

  # Picked up by uws-budget-guard when spend >= UWS_STOP_RATIO.
  labels = {
    uws-guard = "stop"
  }

  boot_disk {
    auto_delete = true
    initialize_params {
      image = google_compute_image.uws.self_link
      # Always Free tier covers 30 GB-months of pd-standard (NOT pd-balanced/pd-ssd).
      type = "pd-standard"
      size = 10
    }
  }

  network_interface {
    subnetwork = google_compute_subnetwork.uws.id
    nic_type   = "VIRTIO_NET"
    stack_type = var.enable_ipv6 ? "IPV4_IPV6" : "IPV4_ONLY"

    dynamic "access_config" {
      for_each = var.enable_public_ipv4 ? [1] : []
      content {
        network_tier = "PREMIUM"
      }
    }

    dynamic "ipv6_access_config" {
      for_each = var.enable_ipv6 ? [1] : []
      content {
        network_tier = "PREMIUM"
      }
    }
  }

  lifecycle {
    precondition {
      condition     = var.enable_ipv6 || var.enable_public_ipv4
      error_message = "At least one of enable_ipv6 or enable_public_ipv4 must be true."
    }
    precondition {
      condition     = !var.enable_public_ipv4 || length(local.https_cidrs_v4) > 0
      error_message = "https_source_cidrs must contain at least one IPv4 CIDR when enable_public_ipv4 is true."
    }
    precondition {
      condition     = var.enable_public_ipv4 || length(local.https_cidrs_v6) > 0
      error_message = "https_source_cidrs must contain at least one IPv6 CIDR when enable_public_ipv4 is false (IPv6-only mode)."
    }
  }

  metadata = {
    serial-port-enable      = var.enable_serial_port ? "TRUE" : "FALSE"
    enable-guest-attributes = "TRUE"
  }

  service_account {
    email  = google_service_account.origin.email
    scopes = ["cloud-platform"]
  }

  shielded_instance_config {
    enable_secure_boot          = true
    enable_vtpm                 = true
    enable_integrity_monitoring = true
  }
}
