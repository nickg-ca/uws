terraform {
  required_version = ">= 1.10"

  required_providers {
    google = {
      source  = "hashicorp/google"
      version = "~> 8.10"
    }
    archive = {
      source  = "hashicorp/archive"
      version = "~> 2.8"
    }
  }

  # State lives in GCS and is encrypted client-side (OpenTofu-native), so it
  # is safe even though it can contain sensitive values. The bucket name is
  # passed from .uws.env via ./tofu.sh init, and the passphrase is read from
  # UWS_STATE_PASSPHRASE (or macOS Keychain on Darwin).
  backend "gcs" {
    prefix = "uws"
  }

  encryption {
    key_provider "pbkdf2" "main" {
      passphrase = var.state_passphrase
    }
    method "aes_gcm" "main" {
      keys = key_provider.pbkdf2.main
    }
    state {
      method   = method.aes_gcm.main
      enforced = true
    }
    plan {
      method   = method.aes_gcm.main
      enforced = true
    }
  }
}

provider "google" {
  project               = var.project_id
  region                = var.region
  billing_project       = var.project_id
  user_project_override = true
}
