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

mod buddy;
mod ipv6;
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
    DHCP_SERVER_PORT, DHCPV6_ADVERTISE, DHCPV6_CLIENT_PORT, DHCPV6_OPT_CLIENTID,
    DHCPV6_OPT_ELAPSED_TIME, DHCPV6_OPT_IA_NA, DHCPV6_OPT_IAADDR, DHCPV6_OPT_SERVERID,
    DHCPV6_OPT_STATUS_CODE, DHCPV6_REBIND, DHCPV6_RENEW, DHCPV6_REPLY, DHCPV6_REQUEST,
    DHCPV6_SERVER_PORT, DHCPV6_SOLICIT, ETH_HDR_LEN, ETHERTYPE_ARP, ETHERTYPE_IPV4, ETHERTYPE_IPV6,
    HTTP_PORT, HTTPS_PORT, ICMP_HDR_LEN, ICMP_TYPE_ECHO_REPLY, ICMP_TYPE_ECHO_REQUEST,
    ICMPV6_TYPE_ECHO_REPLY, ICMPV6_TYPE_ECHO_REQUEST, ICMPV6_TYPE_NA, ICMPV6_TYPE_NS,
    ICMPV6_TYPE_RA, ICMPV6_TYPE_RS, IPV4_HDR_LEN, IPV4_PROTO_ICMP, IPV4_PROTO_TCP, IPV4_PROTO_UDP,
    IPV6_HDR_LEN, IPV6_PROTO_ICMPV6, NDP_OPT_SLLA, NDP_OPT_TLLA, TCP_ACK, TCP_CLOSED,
    TCP_ESTABLISHED, TCP_FIN, TCP_FIN_WAIT_1, TCP_FIN_WAIT_2, TCP_LAST_ACK, TCP_MIN_HDR_LEN,
    TCP_MSS, TCP_MSS_V4, TCP_PSH, TCP_RST, TCP_SYN, TCP_SYN_RCVD, UDP_HDR_LEN, checksum_accumulate,
    fold_checksum, fold_checksum_uninverted, internet_checksum, ipv4_eq, ipv6_eq, mac_eq,
    read_ipv4_addr, read_ipv6_addr, read_mac, read_u16_be, read_u32_be, write_ipv4_addr,
    write_ipv6_addr, write_mac, write_u16_be, write_u32_be,
};
#[cfg(verus_only)]
pub use wire::{
    lemma_u16_be_roundtrip, lemma_u32_be_roundtrip, spec_fold_checksum_uninverted,
    spec_sum_be16_pairs, spec_u16_be, spec_u32_be,
};

pub use buddy::{
    BUDDY_ACK_FREE_SEQ_OFF, BUDDY_CH_WIRE_CAP, BUDDY_CT_OFFSET, BUDDY_CT_SLOT_BYTES,
    BUDDY_CT_ZONE_BYTES, BUDDY_HS_SLOTS, BUDDY_NST_SECRET_BYTES, BUDDY_PUB_HS_CH_WIRE_OFF,
    BUDDY_PUB_IN_ACKS_OFF, BUDDY_PUB_OFFSET, BUDDY_PUB_OUT_REQS_OFF, BUDDY_PUB_OUT_RESPS_OFF,
    BUDDY_PUB_TX_IDLE_HINT_OFF, BUDDY_PUB_TX_LOAD_BUSY_OFF, BUDDY_PUB_ZONE_MAX_BYTES,
    BUDDY_REQ_SEQ_OFF, BUDDY_RESP_DONE_SEQ_OFF, BUDDY_SEC_AEAD_KEYS_OFF, BUDDY_SEC_HS_SECRETS_OFF,
    BUDDY_SEC_NST_SECRETS_OFF, BUDDY_SEC_OFFSET, BUDDY_SEC_ZONE_MAX_BYTES, BUDDY_SLOTS,
    BUDDY_STATUS_ERR_BAD_KEY, BUDDY_STATUS_ERR_BAD_REQ, BUDDY_STATUS_ERR_BAD_RESP,
    BUDDY_STATUS_ERR_HS, BUDDY_STATUS_OK, BuddyAckPub, BuddyAeadKeyIv, BuddyCtZone, BuddyHsResult,
    BuddyHsSecrets, BuddyNstReqSecrets, BuddyPubZone, BuddyReqPub, BuddyRespPub, BuddySecZone,
    REQ_KIND_NONE, REQ_KIND_SEAL_APP_RECORD, REQ_KIND_SEAL_NST, REQ_KIND_TLS13_HS,
    buddy_process_tls13_client_hello, buddy_seal_app_record, buddy_seal_app_record_raw,
    buddy_verify_client_finished_and_seal_nst,
};
pub use virtio::{
    MODERN_QUEUE_CAP, SG2_CT_STRIDE, SG2_DESC_BASE, SG2_DESC_END, SG2_HDR_STRIDE, SG2_SLOT_COUNT,
    TX_META_GSO, TX_META_IS_IPV6, TX_META_NEEDS_CSUM, TX_OFFLOAD_CSUM, TX_OFFLOAD_TSO4,
    TX_OFFLOAD_TSO6, TxDescPlanSg2, TxMeta, TxUsedKind, VIRTIO_BUF_CAPACITY, VIRTIO_MAX_AVAIL_OFF,
    VIRTIO_MAX_HDR_LEN, VIRTIO_MAX_NOTIFY_MULT, VIRTIO_MAX_NOTIFY_MULT_MQ, VIRTIO_MAX_QUEUE_PAIRS,
    VIRTIO_MAX_QUEUE_SIZE, VIRTIO_MAX_USED_OFF, VIRTIO_MIN_HDR_LEN, VIRTIO_MSI_NO_VECTOR,
    VIRTIO_MSIX_MAX_TABLE_SIZE, VIRTIO_NET_CTRL_MQ, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET,
    VIRTIO_NET_ERR, VIRTIO_NET_F_CSUM, VIRTIO_NET_F_CTRL_VQ, VIRTIO_NET_F_HOST_TSO4,
    VIRTIO_NET_F_HOST_TSO6, VIRTIO_NET_F_MQ, VIRTIO_NET_HDR_F_NEEDS_CSUM, VIRTIO_NET_HDR_GSO_NONE,
    VIRTIO_NET_HDR_GSO_TCPV4, VIRTIO_NET_HDR_GSO_TCPV6, VIRTIO_NET_OK, VIRTIO_NOTIFY_MAP_BYTES,
    VIRTIO_NUM_RX_BUFFERS, VIRTIO_NUM_TX_BUFFERS, VIRTIO_QUEUE_MEM_BYTES, VIRTIO_RING_F_EVENT_IDX,
    VIRTIO_RX_POOL_BYTES, VIRTIO_TX_BUF_CAPACITY, VIRTIO_TX_POOL_BYTES, VRING_DESC_F_NEXT,
    VRING_DESC_F_WRITE, VerifiedDescPlan, VerifiedVirtqDesc, build_rx_desc_plan,
    build_tx_desc_plan, build_tx_desc_plan_sg2, build_tx_desc_plan_slot, classify_tx_used_id,
    compute_virtio_queue_offsets, msix_table_entry_offset, negotiate_tx_offloads, ring_slot,
    validate_pci_msix_cap, validate_virtio_hdr_len, validate_virtio_modern_notify,
    validate_virtio_pci_mmio_cap, validate_virtio_pci_notify_cap_mq, validate_virtio_queue_layout,
    virtio_avail_ring_offsets, virtio_avail_used_event_offset, virtio_desc_byte_offset,
    virtio_legacy_dev_cfg_offset, virtio_modern_notify_page_and_offset, virtio_need_event,
    virtio_net_ctrlq_idx, virtio_net_pair_queue_indices, virtio_used_avail_event_offset,
    virtio_used_ring_offsets, write_virtio_tx_hdr,
};
#[cfg(verus_only)]
pub use virtio::{
    lemma_sg2_disjoint_from_inline_and_peers, spec_clamp_mmio_len, spec_pci_msix_cap_valid,
    spec_virtio_queue_layout_valid, virtio_notify_limit,
};

pub use ipv6::{
    DHCPV6_DUID_LL_LEN, DHCPV6_IAID, DHCPV6_REQUEST_FRAME_MAX_LEN, DHCPV6_SOLICIT_FRAME_LEN,
    Dhcpv6Lease, IPV6_ALL_DHCP_RELAY_LL, IPV6_ALL_NODES_LL, IPV6_ALL_ROUTERS_LL,
    IPV6_ICMP_ECHO_MAX_DATA, IPV6_PHASE_BOUND, IPV6_PHASE_DISCOVERING, IPV6_PHASE_REQUESTING,
    Icmpv6Echo, Ipv6NetState, Ipv6Packet, MAC_ALL_DHCP_MCAST, MAC_ALL_NODES_MCAST,
    MAC_ALL_ROUTERS_MCAST, NDP_FLAG_OVERRIDE, NDP_FLAG_SOLICITED, NDP_NA_FRAME_LEN,
    NDP_RS_FRAME_LEN, NdpRa, apply_icmpv6_ra, derive_eui64_link_local, handle_icmpv6_ns,
    ipv6_prefix_eq, ipv6_pseudo_header_sum, ipv6_upper_checksum, is_link_local_ipv6,
    is_multicast_ipv6, is_unspecified_ipv6, is_valid_unicast_ipv6, mac_is_valid_unicast,
    parse_dhcpv6_reply, parse_dhcpv6_reply_into, parse_icmpv6_ra, parse_icmpv6_ra_into,
    solicited_node_mcast_mac, solicited_node_multicast, udp_ipv6_checksum, udp_ipv6_checksum_valid,
    write_dhcpv6_client_frame, write_icmpv6_echo_reply_frame, write_icmpv6_na_frame,
    write_icmpv6_rs_frame, write_ipv6_header,
};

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
    MAX_TX_FRAME_LEN, OooSlot, SYN_COOKIE_WSCALE_NONE, TCP_ADV_WND, TCP_INIT_CWND, TCP_MAX_WSCALE,
    TCP_MIN_MSS, TCP_RCV_WND, TCP_SEND_WND, TLS_POOL_SIZE, TcpConn, TcpSegment,
    build_gso_segment_from_superframe, clamp_peer_mss, compute_syn_cookie, compute_syn_cookie_v6,
    decode_syn_cookie_data6, encode_syn_cookie_data6, finalize_tcp_sw_csum, is_valid_unicast_ipv4,
    seq_add, seq_in_rcv_window, seq_sub, tcp_ipv4_checksum, tcp_ipv4_checksum_valid,
    tcp_ipv4_pseudo_sum, tcp_ipv6_checksum, tcp_ipv6_checksum_valid, tcp_ipv6_pseudo_sum,
    verify_syn_cookie, verify_syn_cookie_v6, write_closed_rst_reply, write_closed_rst_reply_v6,
    write_tcp_ipv4_frame, write_tcp_ipv4_frame_ex, write_tcp_ipv4_frame_syn_opts,
    write_tcp_ipv4_hdr_sg2, write_tcp_ipv6_frame, write_tcp_ipv6_frame_ex,
    write_tcp_ipv6_frame_syn_opts, write_tcp_ipv6_hdr_sg2,
};
#[cfg(verus_only)]
pub use tcp::{spec_seq_add, spec_seq_sub};

pub use tls_conn::{
    AppTxMeta, MAX_CYCLE_AGE_TICKS, TLS_APP_RECORD_MAX_ENC, TLS_APP_RECORD_MAX_PT,
    TLS_CFG_PUB_PAD_LEN, TLS_CFG_SEC_PAD_LEN, TLS_CH_MAX_RECORD, TLS_HS_CAP, TLS_RX_CAP,
    TLS_STAGE_APP_DATA, TLS_STAGE_FATAL_ALERT, TLS_STAGE_WAIT_CLIENT_FINISHED,
    TLS_STAGE_WAIT_CLIENT_HELLO, TcpSegHdr, TlsServerConfig, TlsTcpConn,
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
    CONN_FLAG_FIN_ACKED, CONN_FLAG_FIN_SENT, CONN_FLAG_HTTP_REQ_NZ, CONN_FLAG_IS_V6,
    CONN_FLAG_RESP_READY, CONN_FLAG_RX_LEN_NZ, CONN_FLAG_TX_LEN_NZ, CONN_FLAG_TX_PENDING, ConnMeta,
    MAX_FAIR_SHARE_SLOTS_PER_IP, MAX_HANDSHAKE_SLOTS_PER_IP, MIN_TX_BUF_LEN, NetState, PHASE_BOUND,
    PHASE_DISCOVERING, PHASE_REQUESTING, TX_RR_QUANTUM_MAX,
};

#[cfg(test)]
mod tests;
