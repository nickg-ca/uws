//! Verus-verified `#![no_std]` L2–L4 network stack for `uws`.
//!
//! Covers Ethernet II, ARP, IPv4, ICMPv4, UDP, DHCPv4, DNS, Virtio ring/MMIO
//! validation, TCP (including stateless SYN cookies and keep-alive pools),
//! TLS 1.3 HTTPS serving, and the fixed `.bss` `NetState` connection pool.
//!
//! Every parser, builder, checksum routine, and state-machine transition is
//! proved free of panics, integer overflow/underflow, and out-of-bounds
//! accesses.

#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_braces)]
#![allow(
    clippy::too_many_arguments,
    clippy::question_mark,
    clippy::manual_range_contains,
    clippy::manual_clamp,
    clippy::implicit_saturating_add,
    clippy::len_zero,
    clippy::needless_lifetimes,
    clippy::assign_op_pattern,
    clippy::collapsible_if,
    clippy::new_without_default
)]

use vstd::prelude::*;

verus! {

global size_of usize == 8;

} // verus!

mod l2_l3;
mod pool;
mod sm_install;
mod tcp;
mod tls_conn;
mod udp;
mod virtio;
mod wire;

pub use wire::{
    ARP_FRAME_LEN, ARP_HTYPE_ETHERNET, ARP_OP_REPLY, ARP_OP_REQUEST, ARP_PKT_LEN, DHCP_ACK,
    DHCP_CLIENT_PORT, DHCP_DISCOVER, DHCP_MAGIC_COOKIE, DHCP_MIN_LEN, DHCP_OFFER, DHCP_REQUEST,
    DHCP_SERVER_PORT, ETH_HDR_LEN, ETHERTYPE_ARP, ETHERTYPE_IPV4, HTTP_PORT, HTTPS_PORT,
    ICMP_HDR_LEN, ICMP_TYPE_ECHO_REPLY, ICMP_TYPE_ECHO_REQUEST, IPV4_HDR_LEN, IPV4_PROTO_ICMP,
    IPV4_PROTO_TCP, IPV4_PROTO_UDP, TCP_ACK, TCP_CLOSED, TCP_ESTABLISHED, TCP_FIN, TCP_FIN_WAIT_1,
    TCP_FIN_WAIT_2, TCP_LAST_ACK, TCP_MIN_HDR_LEN, TCP_MSS, TCP_PSH, TCP_RST, TCP_SYN,
    TCP_SYN_RCVD, UDP_HDR_LEN, checksum_accumulate, fold_checksum, internet_checksum, ipv4_eq,
    mac_eq, read_ipv4_addr, read_mac, read_u16_be, read_u32_be, write_ipv4_addr, write_mac,
    write_u16_be, write_u32_be,
};
#[cfg(verus_only)]
pub use wire::{
    lemma_u16_be_roundtrip, lemma_u32_be_roundtrip, spec_sum_be16_pairs, spec_u16_be, spec_u32_be,
};

pub use virtio::{
    VIRTIO_BUF_CAPACITY, VIRTIO_MAX_AVAIL_OFF, VIRTIO_MAX_HDR_LEN, VIRTIO_MAX_NOTIFY_MULT,
    VIRTIO_MAX_QUEUE_SIZE, VIRTIO_MAX_USED_OFF, VIRTIO_MIN_HDR_LEN, VIRTIO_NOTIFY_MAP_BYTES,
    VIRTIO_NUM_RX_BUFFERS, VIRTIO_QUEUE_MEM_BYTES, VIRTIO_RX_POOL_BYTES, VRING_DESC_F_NEXT,
    VRING_DESC_F_WRITE, VerifiedDescPlan, VerifiedVirtqDesc, build_rx_desc_plan,
    build_tx_desc_plan, compute_virtio_queue_offsets, ring_slot, validate_virtio_hdr_len,
    validate_virtio_modern_notify, validate_virtio_pci_mmio_cap, validate_virtio_queue_layout,
    virtio_avail_ring_offsets, virtio_desc_byte_offset, virtio_used_ring_offsets,
};
#[cfg(verus_only)]
pub use virtio::{spec_clamp_mmio_len, spec_virtio_queue_layout_valid, virtio_notify_limit};

pub use l2_l3::{
    ArpPacket, EthFrame, IcmpEcho, Ipv4Packet, write_arp_frame, write_arp_reply_into,
    write_eth_header, write_icmp_echo_reply_frame, write_icmp_echo_request_frame,
    write_ipv4_header,
};
#[cfg(verus_only)]
pub use l2_l3::{arp_valid, eth_valid, ipv4_shape_valid};

pub use udp::{
    DHCP_TX_FRAME_LEN, DNS_PORT, DhcpLease, UdpPacket, dns_question_matches_hostname,
    encode_dns_qname, parse_dhcp_reply, parse_dns_a_response, skip_dns_name, udp_ipv4_checksum,
    udp_ipv4_checksum_valid, write_dhcp_client_frame, write_dhcp_renew_frame,
    write_dns_a_query_frame,
};

pub use tcp::{
    CLIENT_OOO_MTU, CLIENT_OOO_SLOTS, CLIENT_OOO_WINDOW, ClientTcpAssembler, MAX_TLS_CONNS,
    OooSlot, TCP_ADV_WND, TCP_RCV_WND, TCP_SEND_WND, TLS_POOL_SIZE, TcpConn, TcpSegment,
    compute_syn_cookie, is_valid_unicast_ipv4, seq_add, seq_in_rcv_window, seq_sub,
    tcp_ipv4_checksum, tcp_ipv4_checksum_valid, verify_syn_cookie, write_closed_rst_reply,
    write_tcp_ipv4_frame,
};
#[cfg(verus_only)]
pub use tcp::{spec_seq_add, spec_seq_sub};

pub use tls_conn::{
    MAX_CYCLE_AGE_TICKS, TLS_APP_RECORD_MAX_ENC, TLS_APP_RECORD_MAX_PT, TLS_CH_MAX_RECORD,
    TLS_HS_CAP, TLS_RX_CAP, TLS_STAGE_APP_DATA, TLS_STAGE_FATAL_ALERT,
    TLS_STAGE_WAIT_CLIENT_FINISHED, TLS_STAGE_WAIT_CLIENT_HELLO, TcpSegHdr, TlsServerConfig,
    TlsTcpConn,
};

pub use sm_install::{
    cert_entries_contain_staging_ca_net, parse_cert_entries_framing,
    validate_and_install_p384_sm_bundle,
};
#[cfg(verus_only)]
pub use sm_install::{
    spec_cert_entries_contain_staging_ca, spec_tls13_cert_entries_well_formed,
    spec_tls13_cert_entries_well_formed_from, spec_u16_be_net, spec_u24_be_net,
};

pub use pool::{
    MAX_FAIR_SHARE_SLOTS_PER_IP, MAX_HANDSHAKE_SLOTS_PER_IP, MIN_TX_BUF_LEN, NetState, PHASE_BOUND,
    PHASE_DISCOVERING, PHASE_REQUESTING,
};

#[cfg(test)]
mod tests;
