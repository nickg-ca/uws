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
}

# All ingress rules on uws-net are prefixed with "uws-" so uws-budget-guard
# disables them automatically if the monthly budget is reached.
resource "google_compute_firewall" "allow_icmp" {
  name          = "uws-allow-icmp"
  network       = google_compute_network.uws.name
  direction     = "INGRESS"
  source_ranges = var.ping_source_cidrs

  allow {
    protocol = "icmp"
  }
}

locals {
  https_cidr_chunks = chunklist(distinct(var.https_source_cidrs), 250)
}

resource "google_compute_firewall" "allow_https" {
  for_each = {
    for idx, cidrs in local.https_cidr_chunks : tostring(idx) => cidrs
  }
  name          = "uws-allow-https-${each.key}"
  network       = google_compute_network.uws.name
  direction     = "INGRESS"
  source_ranges = each.value

  allow {
    protocol = "tcp"
    ports    = ["443"]
  }

  lifecycle {
    precondition {
      condition     = length(var.https_source_cidrs) > 0
      error_message = "https_source_cidrs must contain at least one CIDR."
    }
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
    access_config {
      network_tier = "PREMIUM"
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
