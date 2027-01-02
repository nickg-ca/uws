pub(super) extern crate std;

mod buddy;
mod ipv6;
mod l2_l3_udp;
mod security_hardening;
mod sm_install;
mod tcp_http;
mod tls_pool;
mod virtio;
mod wscale_cc;

pub(super) fn test_build_server_handshake_flight(
    client_hello_hs: &[u8],
    ch: &uws_tls::ClientHelloParsed,
    server_random: &[u8; 32],
    server_x25519_priv: &[u8; 32],
    cert_der: &[u8],
    cert_p384_priv: &[u8; 48],
    out_flight: &mut [u8],
) -> (usize, uws_tls::Tls13SessionKeys) {
    let mut keys = uws_tls::Tls13ResumableSessionKeys::zeroed();
    let mlkem_m = [0u8; 32];
    let server_x25519_pub = uws_tls::x25519::x25519_basepoint(server_x25519_priv);
    let r = uws_tls::build_server_handshake_flight_resumable_into(
        client_hello_hs,
        ch,
        server_random,
        server_x25519_priv,
        &server_x25519_pub,
        &mlkem_m,
        cert_der,
        uws_tls::TLS_CERT_KEY_P384,
        cert_p384_priv,
        None,
        0,
        &mut keys,
        out_flight,
    );
    (r.flight_len, keys.into_session_keys())
}

pub(super) fn run_big_stack<F: FnOnce() + Send + 'static>(f: F) {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}
