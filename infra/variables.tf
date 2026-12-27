variable "state_passphrase" {
  description = "Passphrase for OpenTofu state/plan encryption (from UWS_STATE_PASSPHRASE or macOS Keychain via ./tofu.sh)."
  type        = string
  sensitive   = true
}

variable "project_id" {
  description = "GCP project ID (set via UWS_GCP_PROJECT in .uws.env)."
  type        = string
}

variable "region" {
  type    = string
  default = "us-central1"
}

variable "zone" {
  type    = string
  default = "us-central1-a"
}

variable "acme_dns_zone" {
  description = "Cloud DNS managed zone name delegated for _acme-challenge.<domain>."
  type        = string
}

variable "tls_secret_id" {
  description = "Secret Manager secret ID storing the UWSTLS02 certificate bundle."
  type        = string
  default     = "uws-tls"
}

variable "ping_source_cidrs" {
  description = "IPv4 and/or IPv6 CIDRs allowed to send ICMP/ICMPv6 Echo Requests to uws-origin for diagnostics (automatically partitioned into separate GCE firewall rules)."
  type        = list(string)
  default     = ["127.0.0.1/32"]
}

variable "https_source_cidrs" {
  description = "IPv4 and/or IPv6 CIDRs allowed to reach uws-origin on TCP 443 (defaults to 0.0.0.0/0 and ::/0 for direct serving; automatically partitioned into separate GCE firewall rules. Override via *.auto.tfvars.json for reverse-proxy/CDN edge CIDRs)."
  type        = list(string)
  default     = ["0.0.0.0/0", "::/0"]
}

variable "enable_ipv6" {
  description = "Enable dual-stack external IPv6 on uws-us-central1 and uws-origin. Note: upgrading the subnetwork to IPV4_IPV6 is one-way in-place; reverting to IPV4_ONLY requires subnetwork recreation."
  type        = bool
  default     = true
}

variable "enable_public_ipv4" {
  description = "Attach an external IPv4 access_config to uws-origin. Setting false with enable_ipv6 = true runs a $0/mo external-IP IPv6-only public origin using Private Google Access over internal IPv4 for boot and Secret Manager."
  type        = bool
  default     = true
}

variable "enable_serial_port" {
  description = "Enable interactive GCE serial port access (disabled by default in production)."
  type        = bool
  default     = false
}

variable "billing_account" {
  description = "Billing account the budget is created on (set via UWS_BILLING_ACCOUNT in .uws.env)."
  type        = string
}

variable "budget_currency" {
  description = "Must match the billing account currency."
  type        = string
  default     = "CAD"
}

variable "monthly_budget" {
  description = "Monthly budget for the whole project, in budget_currency."
  type        = number
  default     = 10

  validation {
    condition     = var.monthly_budget > 0
    error_message = "monthly_budget must be strictly positive (> 0)."
  }
}

variable "guard_stop_ratio" {
  description = "Spend/budget ratio at which the guard disables uws-* ingress rules and stops labelled VMs."
  type        = number
  default     = 1.0
}

variable "guard_unlink_ratio" {
  description = "Spend/budget ratio at which the guard unlinks billing from the project."
  type        = number
  default     = 1.5
}

variable "guard_unlink_enabled" {
  description = "Allow the guard to unlink billing (the only true hard cap)."
  type        = bool
  default     = true
}

variable "watchdog_probe_hostname" {
  description = "Optional hostname for end-to-end cache-bypassing HTTPS + X.509 health checks by uws-watchdog."
  type        = string
  default     = ""
}

variable "alert_email" {
  description = "Email address for watchdog WARNING/ERROR alert notifications."
  type        = string
  default     = ""
}

variable "origin_domain" {
  description = "TLS certificate SAN domain for off-server ACME renewal (e.g., example.com)."
  type        = string
  default     = ""
}

variable "acme_directory_url" {
  description = "ACME v2 directory URL."
  type        = string
  default     = "https://acme-v02.api.letsencrypt.org/directory"
}

variable "acme_email" {
  description = "Optional ACME registration contact email."
  type        = string
  default     = ""
}

variable "cert_renew_days" {
  description = "Renew certificate when remaining validity is <= this many days."
  type        = number
  default     = 30
}

variable "acme_account_secret_id" {
  description = "Secret Manager secret ID storing the persistent ACME account key/URI (readable only by uws-cert-renewer)."
  type        = string
  default     = "uws-acme-account"
}

variable "renewer_notification_channel" {
  description = "Optional full Cloud Monitoring notification channel resource name (projects/<project>/notificationChannels/<id>) for renewer and cert-expiry alerts; falls back to alert_email channel if empty."
  type        = string
  default     = ""
}
