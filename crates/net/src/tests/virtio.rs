use crate::*;

#[test]
fn virtio_rx_desc_plan_modern_and_legacy_chained() {
    let pool = 0x1_4020_0000u64;

    // Non-chained RX (modern or legacy with ANY_LAYOUT) across all 256 slots.
    for buf_idx in 0..VIRTIO_NUM_RX_BUFFERS {
        let plan = build_rx_desc_plan(pool, 512, VIRTIO_MAX_HDR_LEN, false, buf_idx).unwrap();
        assert_eq!(plan.count, 1);
        assert_eq!(plan.d0_idx, buf_idx);
        assert_eq!(plan.head as usize, buf_idx);
        assert_eq!(plan.d0.flags, VRING_DESC_F_WRITE);
        assert_eq!(plan.d0.flags & VRING_DESC_F_NEXT, 0);
        assert_eq!(plan.d0.addr, pool + (buf_idx * VIRTIO_BUF_CAPACITY) as u64);
        assert_eq!(plan.d0.len, VIRTIO_BUF_CAPACITY as u32);
        assert_eq!(plan.d0.next, 0);
    }

    // Chained RX (legacy without ANY_LAYOUT) partitions each 2048 B slot into [hdr_len, 2048 - hdr_len].
    for hdr_len in VIRTIO_MIN_HDR_LEN..=VIRTIO_MAX_HDR_LEN {
        for buf_idx in 0..VIRTIO_NUM_RX_BUFFERS {
            let plan = build_rx_desc_plan(pool, 512, hdr_len, true, buf_idx).unwrap();
            let slot_start = pool + (buf_idx * VIRTIO_BUF_CAPACITY) as u64;
            let slot_end = slot_start + VIRTIO_BUF_CAPACITY as u64;
            assert_eq!(plan.count, 2);
            assert_eq!(plan.d0_idx, 2 * buf_idx);
            assert_eq!(plan.d1_idx, 2 * buf_idx + 1);
            assert_eq!(plan.head as usize, plan.d0_idx);
            assert_eq!(plan.d0.flags, VRING_DESC_F_WRITE | VRING_DESC_F_NEXT);
            assert_eq!(plan.d0.next as usize, plan.d1_idx);
            assert_eq!(plan.d0.addr, slot_start);
            assert_eq!(plan.d0.len, hdr_len as u32);
            assert_eq!(plan.d1.flags, VRING_DESC_F_WRITE);
            assert_eq!(plan.d1.next, 0);
            assert_eq!(plan.d1.addr, slot_start + hdr_len as u64);
            assert_eq!(plan.d1.len, (VIRTIO_BUF_CAPACITY - hdr_len) as u32);
            assert_eq!(plan.d0.addr + plan.d0.len as u64, plan.d1.addr);
            assert_eq!(plan.d1.addr + plan.d1.len as u64, slot_end);
        }
    }

    // Boundary rejections.
    assert_eq!(VIRTIO_NUM_RX_BUFFERS, 256);
    assert_eq!(VIRTIO_RX_POOL_BYTES, 524_288);
    assert_eq!(build_rx_desc_plan(pool, 512, 12, false, 256), None);
    assert!(build_rx_desc_plan(pool, 256, 12, false, 255).is_some());
    assert!(build_rx_desc_plan(pool, 256, 12, true, 127).is_some());
    assert_eq!(build_rx_desc_plan(pool, 256, 12, true, 128), None);
    assert_eq!(build_rx_desc_plan(pool, 1, 12, false, 0), None);
    assert_eq!(
        build_rx_desc_plan(pool, VIRTIO_MAX_QUEUE_SIZE + 1, 12, false, 0),
        None
    );
    assert_eq!(build_rx_desc_plan(pool, 64, 9, false, 0), None);
    assert_eq!(build_rx_desc_plan(pool, 64, 13, false, 0), None);
    assert_eq!(
        build_rx_desc_plan(
            u64::MAX - (VIRTIO_RX_POOL_BYTES as u64) + 1,
            512,
            12,
            false,
            0
        ),
        None
    );
    assert!(
        build_rx_desc_plan(
            u64::MAX - (VIRTIO_RX_POOL_BYTES as u64),
            512,
            12,
            false,
            VIRTIO_NUM_RX_BUFFERS - 1
        )
        .is_some()
    );
    assert_eq!(build_rx_desc_plan(pool, 6, 10, true, 3), None); // 2*3+1 == 7 >= 6
    assert_eq!(build_rx_desc_plan(pool, 6, 10, false, 6), None);
    assert!(build_rx_desc_plan(pool, 6, 10, false, 5).is_some());
}

#[test]
fn virtio_tx_desc_plan_read_only_and_prefix_bound() {
    let tx_base = 0x1_4021_0000u64;

    // Non-chained TX.
    let plan = build_tx_desc_plan(tx_base, 256, 12, false, 1514).unwrap();
    assert_eq!(plan.count, 1);
    assert_eq!(plan.d0_idx, 0);
    assert_eq!(plan.head, 0);
    assert_eq!(plan.d0.flags, 0);
    assert_eq!(plan.d0.addr, tx_base);
    assert_eq!(plan.d0.len, 1526);
    assert_eq!(plan.d0.next, 0);

    // Chained TX partitions [0, hdr_len + frame_len) read-only.
    let plan = build_tx_desc_plan(tx_base, 2, 10, true, 2038).unwrap();
    assert_eq!(plan.count, 2);
    assert_eq!(plan.d0_idx, 0);
    assert_eq!(plan.d1_idx, 1);
    assert_eq!(plan.head, 0);
    assert_eq!(plan.d0.flags, VRING_DESC_F_NEXT);
    assert_eq!(plan.d0.flags & VRING_DESC_F_WRITE, 0);
    assert_eq!(plan.d0.next, 1);
    assert_eq!(plan.d0.addr, tx_base);
    assert_eq!(plan.d0.len, 10);
    assert_eq!(plan.d1.flags, 0);
    assert_eq!(plan.d1.addr, tx_base + 10);
    assert_eq!(plan.d1.len, 2038);
    assert_eq!(plan.d1.next, 0);

    // Rejections: empty frame, overflow past 2048, bad qsize/hdr_len, address overflow.
    assert_eq!(build_tx_desc_plan(tx_base, 2, 10, false, 0), None);
    assert_eq!(build_tx_desc_plan(tx_base, 2, 10, false, 2039), None);
    assert_eq!(build_tx_desc_plan(tx_base, 2, 12, true, 2037), None);
    assert_eq!(build_tx_desc_plan(tx_base, 1, 10, false, 60), None);
    assert_eq!(
        build_tx_desc_plan(tx_base, VIRTIO_MAX_QUEUE_SIZE + 1, 10, false, 60),
        None
    );
    assert_eq!(build_tx_desc_plan(tx_base, 2, 9, false, 60), None);
    assert_eq!(build_tx_desc_plan(tx_base, 2, 13, false, 60), None);
    assert_eq!(
        build_tx_desc_plan(
            u64::MAX - (VIRTIO_BUF_CAPACITY as u64) + 1,
            2,
            10,
            false,
            60
        ),
        None
    );
    assert!(
        build_tx_desc_plan(u64::MAX - (VIRTIO_BUF_CAPACITY as u64), 2, 10, false, 60).is_some()
    );
}

#[test]
fn virtio_queue_offsets_and_pci_mmio_cap_validation() {
    assert_eq!(compute_virtio_queue_offsets(1, 2), None);
    assert_eq!(compute_virtio_queue_offsets(0, 0), None);
    assert_eq!(
        compute_virtio_queue_offsets(VIRTIO_MAX_QUEUE_SIZE + 1, 2),
        None
    );

    for &size in &[2usize, 16, 256, 1024, VIRTIO_MAX_QUEUE_SIZE] {
        let (avail_off, used_off) = compute_virtio_queue_offsets(size, 2).unwrap();
        assert!(validate_virtio_queue_layout(size, avail_off, used_off, 2));
        assert_eq!(used_off % 4096, 0);
        assert!(used_off + 6 + 8 * size <= VIRTIO_QUEUE_MEM_BYTES);

        assert_eq!(virtio_desc_byte_offset(size, 0), 0);
        assert_eq!(virtio_desc_byte_offset(size, size - 1), (size - 1) * 16);
        assert!(virtio_desc_byte_offset(size, size - 1) + 16 <= 16 * size);

        let (a_idx, a_ring) = virtio_avail_ring_offsets(size, avail_off, used_off, u16::MAX);
        assert_eq!(a_idx, avail_off + 2);
        assert_eq!(a_ring, avail_off + 4 + ((u16::MAX as usize) % size) * 2);
        assert!(a_idx + 2 <= used_off);
        assert!(a_ring + 2 <= used_off);

        let (u_idx, u_elem) = virtio_used_ring_offsets(size, avail_off, used_off, u16::MAX);
        assert_eq!(u_idx, used_off + 2);
        assert_eq!(u_elem, used_off + 4 + ((u16::MAX as usize) % size) * 8);
        assert!(u_idx >= avail_off + 6 + 2 * size);
        assert!(u_elem + 8 <= VIRTIO_QUEUE_MEM_BYTES);
    }

    // common_cfg (type 1): clamps mapping length to [4096, 65536], requires 4B align and cap_len >= 0x38.
    assert_eq!(
        validate_virtio_pci_mmio_cap(1, 16, 0xfe00_0000, 0x100, 0x38, 0),
        Some((0xfe00_0100, 4096))
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(1, 16, 0xfe00_0000, 0x100, 0x2_0000, 0),
        Some((0xfe00_0100, 65_536))
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(1, 16, 0xfe00_0000, 0x102, 0x38, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(1, 16, 0xfe00_0000, 0x100, 0x37, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(1, 15, 0xfe00_0000, 0x100, 0x38, 0),
        None
    );

    // notify_cfg (type 2): requires pci_cap_len >= 20, 4 KiB align, even mult <= 16, cap_len >= 2.
    assert_eq!(
        validate_virtio_pci_mmio_cap(2, 20, 0xfe00_0000, 0x4000, 2, 4),
        Some((0xfe00_4000, VIRTIO_NOTIFY_MAP_BYTES))
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(2, 19, 0xfe00_0000, 0x4000, 2, 4),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(2, 20, 0xfe00_0000, 0x4100, 2, 4),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(2, 20, 0xfe00_0000, 0x4000, 2, 3),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(2, 20, 0xfe00_0000, 0x4000, 2, VIRTIO_MAX_NOTIFY_MULT + 2),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(2, 20, 0xfe00_0000, 0x4000, 1, 4),
        None
    );

    // isr_cfg (type 3): requires cap_len >= 1 and clamps map_len to [4096, 65536].
    assert_eq!(
        validate_virtio_pci_mmio_cap(3, 16, 0xfe00_0000, 0x1000, 1, 0),
        Some((0xfe00_1000, 4096))
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(3, 16, 0xfe00_0000, 0x1000, 0x2_0000, 0),
        Some((0xfe00_1000, 65_536))
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(3, 16, 0xfe00_0000, 0x1000, 0, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(3, 15, 0xfe00_0000, 0x1000, 1, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(3, 16, u64::MAX - 0x100, 0x200, 1, 0),
        None
    );

    // device_cfg (type 4): requires cap_len >= 6 and clamps map_len to [4096, 65536].
    assert_eq!(
        validate_virtio_pci_mmio_cap(4, 16, 0xfe00_0000, 0x8000, 6, 0),
        Some((0xfe00_8000, 4096))
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(4, 16, 0xfe00_0000, 0x8000, 5, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(4, 16, u64::MAX - 0x100, 0x200, 6, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(4, 16, u64::MAX - 0xfff, 0, 6, 0),
        None
    );

    // Unknown cfg_type rejected.
    assert_eq!(
        validate_virtio_pci_mmio_cap(5, 16, 0xfe00_0000, 0x1000, 0x100, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(6, 16, 0xfe00_0000, 0x1000, 0x100, 0),
        None
    );
}

#[test]
fn virtio_tx_desc_plan_slot_multi_buffer_and_bounds() {
    let tx_pool = 0x1_4028_0000u64;
    assert_eq!(VIRTIO_NUM_TX_BUFFERS, 128);
    assert_eq!(VIRTIO_TX_BUF_CAPACITY, 16_384);
    assert_eq!(VIRTIO_TX_POOL_BYTES, 2_097_152);

    // Non-chained TX across all 128 slots (including GSO super-frames up to 16,352 B).
    for buf_idx in 0..VIRTIO_NUM_TX_BUFFERS {
        let plan = build_tx_desc_plan_slot(
            tx_pool,
            128,
            VIRTIO_MAX_HDR_LEN,
            false,
            buf_idx,
            MAX_TX_FRAME_LEN,
        )
        .unwrap();
        let slot_start = tx_pool + (buf_idx * VIRTIO_TX_BUF_CAPACITY) as u64;
        assert_eq!(plan.count, 1);
        assert_eq!(plan.d0_idx, buf_idx);
        assert_eq!(plan.head as usize, buf_idx);
        assert_eq!(plan.d0.flags, 0);
        assert_eq!(plan.d0.flags & VRING_DESC_F_WRITE, 0);
        assert_eq!(plan.d0.flags & VRING_DESC_F_NEXT, 0);
        assert_eq!(plan.d0.addr, slot_start);
        assert_eq!(plan.d0.len, (VIRTIO_MAX_HDR_LEN + MAX_TX_FRAME_LEN) as u32);
        assert_eq!(plan.d0.next, 0);
    }

    // Chained TX across all 128 slots with every valid hdr_len.
    for hdr_len in VIRTIO_MIN_HDR_LEN..=VIRTIO_MAX_HDR_LEN {
        let frame_len = VIRTIO_TX_BUF_CAPACITY - hdr_len;
        for buf_idx in 0..VIRTIO_NUM_TX_BUFFERS {
            let plan =
                build_tx_desc_plan_slot(tx_pool, 256, hdr_len, true, buf_idx, frame_len).unwrap();
            let slot_start = tx_pool + (buf_idx * VIRTIO_TX_BUF_CAPACITY) as u64;
            let init_end = slot_start + (hdr_len + frame_len) as u64;
            assert_eq!(plan.count, 2);
            assert_eq!(plan.d0_idx, 2 * buf_idx);
            assert_eq!(plan.d1_idx, 2 * buf_idx + 1);
            assert_eq!(plan.head as usize, plan.d0_idx);
            assert_eq!(plan.d0.flags, VRING_DESC_F_NEXT);
            assert_eq!(plan.d0.flags & VRING_DESC_F_WRITE, 0);
            assert_eq!(plan.d0.next as usize, plan.d1_idx);
            assert_eq!(plan.d0.addr, slot_start);
            assert_eq!(plan.d0.len, hdr_len as u32);
            assert_eq!(plan.d1.flags, 0);
            assert_eq!(plan.d1.flags & VRING_DESC_F_WRITE, 0);
            assert_eq!(plan.d1.next, 0);
            assert_eq!(plan.d1.addr, slot_start + hdr_len as u64);
            assert_eq!(plan.d1.len, frame_len as u32);
            assert_eq!(plan.d0.addr + plan.d0.len as u64, plan.d1.addr);
            assert_eq!(plan.d1.addr + plan.d1.len as u64, init_end);
        }
    }

    // Boundary rejections: OOB buf_idx, qsize bounds, hdr_len, frame_len, address overflow.
    assert_eq!(
        build_tx_desc_plan_slot(tx_pool, 256, 12, false, VIRTIO_NUM_TX_BUFFERS, 60),
        None
    );
    assert_eq!(build_tx_desc_plan_slot(tx_pool, 64, 10, true, 32, 60), None);
    assert!(build_tx_desc_plan_slot(tx_pool, 64, 10, true, 31, 60).is_some());
    assert_eq!(
        build_tx_desc_plan_slot(tx_pool, 16, 10, false, 16, 60),
        None
    );
    assert!(build_tx_desc_plan_slot(tx_pool, 16, 10, false, 15, 60).is_some());
    assert_eq!(build_tx_desc_plan_slot(tx_pool, 1, 10, false, 0, 60), None);
    assert_eq!(
        build_tx_desc_plan_slot(tx_pool, VIRTIO_MAX_QUEUE_SIZE + 1, 10, false, 0, 60),
        None
    );
    assert_eq!(build_tx_desc_plan_slot(tx_pool, 64, 9, false, 0, 60), None);
    assert_eq!(build_tx_desc_plan_slot(tx_pool, 64, 13, false, 0, 60), None);
    assert_eq!(build_tx_desc_plan_slot(tx_pool, 64, 10, false, 0, 0), None);
    assert_eq!(
        build_tx_desc_plan_slot(tx_pool, 64, 10, false, 0, VIRTIO_TX_BUF_CAPACITY - 9),
        None
    );
    assert_eq!(
        build_tx_desc_plan_slot(tx_pool, 64, 12, true, 0, VIRTIO_TX_BUF_CAPACITY - 11),
        None
    );
    assert_eq!(
        build_tx_desc_plan_slot(
            u64::MAX - (VIRTIO_TX_POOL_BYTES as u64) + 1,
            128,
            12,
            false,
            0,
            60
        ),
        None
    );
    assert!(
        build_tx_desc_plan_slot(
            u64::MAX - (VIRTIO_TX_POOL_BYTES as u64),
            128,
            12,
            false,
            VIRTIO_NUM_TX_BUFFERS - 1,
            60
        )
        .is_some()
    );
}

#[test]
fn virtio_offload_negotiation_and_hdr_encoding() {
    // TSO4/TSO6 require CSUM; deprecated bit 6 (GSO) is ignored.
    assert_eq!(negotiate_tx_offloads(0), 0);
    assert_eq!(negotiate_tx_offloads(1 << 6), 0);
    assert_eq!(
        negotiate_tx_offloads(VIRTIO_NET_F_HOST_TSO4 | VIRTIO_NET_F_HOST_TSO6 | (1 << 6)),
        0
    );
    assert_eq!(negotiate_tx_offloads(VIRTIO_NET_F_CSUM), TX_OFFLOAD_CSUM);
    assert_eq!(
        negotiate_tx_offloads(VIRTIO_NET_F_CSUM | VIRTIO_NET_F_HOST_TSO4),
        TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4
    );
    assert_eq!(
        negotiate_tx_offloads(VIRTIO_NET_F_CSUM | VIRTIO_NET_F_HOST_TSO6),
        TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO6
    );
    assert_eq!(
        negotiate_tx_offloads(
            VIRTIO_NET_F_CSUM | VIRTIO_NET_F_HOST_TSO4 | VIRTIO_NET_F_HOST_TSO6 | (1 << 6)
        ),
        TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6
    );

    // 10-byte and 12-byte VirtioNetHdr for plain, CSUM-only, TSO4, TSO6, and SW fallback.
    let mut hdr12 = [0xffu8; 12];
    write_virtio_tx_hdr(
        &mut hdr12,
        12,
        TxMeta::plain(),
        TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4,
    );
    assert_eq!(hdr12, [0u8; 12]);

    // CSUM-only IPv4 (GSO_NONE).
    let meta_csum4 = TxMeta::tcp_offload(0, 34, false, true);
    let mut hdr10 = [0xffu8; 10];
    write_virtio_tx_hdr(&mut hdr10, 10, meta_csum4, TX_OFFLOAD_CSUM);
    assert_eq!(hdr10[0], VIRTIO_NET_HDR_F_NEEDS_CSUM);
    assert_eq!(hdr10[1], VIRTIO_NET_HDR_GSO_NONE);
    assert_eq!(u16::from_le_bytes([hdr10[2], hdr10[3]]), 54);
    assert_eq!(u16::from_le_bytes([hdr10[4], hdr10[5]]), 0);
    assert_eq!(u16::from_le_bytes([hdr10[6], hdr10[7]]), 34);
    assert_eq!(u16::from_le_bytes([hdr10[8], hdr10[9]]), 16);

    // TSO4 with 12-byte header (num_buffers MUST be 0).
    let meta_tso4 = TxMeta::tcp_offload(1420, 34, false, true);
    hdr12 = [0xffu8; 12];
    write_virtio_tx_hdr(&mut hdr12, 12, meta_tso4, TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4);
    assert_eq!(hdr12[0], VIRTIO_NET_HDR_F_NEEDS_CSUM);
    assert_eq!(hdr12[1], VIRTIO_NET_HDR_GSO_TCPV4);
    assert_eq!(u16::from_le_bytes([hdr12[2], hdr12[3]]), 54);
    assert_eq!(u16::from_le_bytes([hdr12[4], hdr12[5]]), 1420);
    assert_eq!(u16::from_le_bytes([hdr12[6], hdr12[7]]), 34);
    assert_eq!(u16::from_le_bytes([hdr12[8], hdr12[9]]), 16);
    assert_eq!(hdr12[10..12], [0, 0]);

    // TSO6 with 12-byte header.
    let meta_tso6 = TxMeta::tcp_offload(1220, 54, true, true);
    hdr12 = [0xffu8; 12];
    write_virtio_tx_hdr(&mut hdr12, 12, meta_tso6, TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO6);
    assert_eq!(hdr12[0], VIRTIO_NET_HDR_F_NEEDS_CSUM);
    assert_eq!(hdr12[1], VIRTIO_NET_HDR_GSO_TCPV6);
    assert_eq!(u16::from_le_bytes([hdr12[2], hdr12[3]]), 74);
    assert_eq!(u16::from_le_bytes([hdr12[4], hdr12[5]]), 1220);
    assert_eq!(u16::from_le_bytes([hdr12[6], hdr12[7]]), 54);
    assert_eq!(u16::from_le_bytes([hdr12[8], hdr12[9]]), 16);
    assert_eq!(hdr12[10..12], [0, 0]);

    // When HW offloads are absent, header stays all-zero for SW fallback.
    hdr12 = [0xffu8; 12];
    write_virtio_tx_hdr(&mut hdr12, 12, meta_tso4, 0);
    assert_eq!(hdr12, [0u8; 12]);
}

#[test]
fn fold_checksum_uninverted_and_tcp_offload_sw_gso() {
    for &sum in &[
        0u32,
        1,
        0xffff,
        0x1_0000,
        0x1_ffff,
        0x1234_5678,
        0xffff_ffff,
    ] {
        assert_eq!(fold_checksum(sum), !fold_checksum_uninverted(sum));
    }

    let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
    let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
    let my_ip4 = [10, 0, 2, 15];
    let peer_ip4 = [10, 0, 2, 100];
    let my_ip6 = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1];
    let peer_ip6 = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2];

    // Parse MSS option tests (EOL/NOP/unknown/clamp/omitted).
    assert_eq!(TcpSegment::parse_mss(&[], false), TCP_MSS as u16);
    let bare = [0u8; 20];
    assert_eq!(TcpSegment::parse_mss(&bare, false), TCP_MSS as u16);
    let mut syn_opts = [0u8; 28];
    syn_opts[12] = 0x70; // 28 bytes
    syn_opts[20] = 1; // NOP
    syn_opts[21] = 2; // MSS kind
    syn_opts[22] = 4; // MSS len
    syn_opts[23] = (1460u16 >> 8) as u8;
    syn_opts[24] = (1460u16 & 0xff) as u8;
    syn_opts[25] = 0; // EOL
    assert_eq!(TcpSegment::parse_mss(&syn_opts, false), TCP_MSS_V4 as u16);
    assert_eq!(TcpSegment::parse_mss(&syn_opts, true), TCP_MSS as u16);
    syn_opts[23] = (200u16 >> 8) as u8;
    syn_opts[24] = (200u16 & 0xff) as u8;
    assert_eq!(TcpSegment::parse_mss(&syn_opts, false), 536);

    // IPv4 HW CSUM-only writes pseudo-sum including tcp_total_len.
    let mut frame = [0u8; MAX_TX_FRAME_LEN];
    let mut meta = TxMeta::plain();
    let payload_small = [0x42u8; 500];
    let n4c = write_tcp_ipv4_frame_ex(
        &mut frame,
        &peer_mac,
        &my_mac,
        &my_ip4,
        &peer_ip4,
        7,
        443,
        50000,
        1000,
        2000,
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &payload_small,
        0,
        TX_OFFLOAD_CSUM,
        &mut meta,
    );
    assert_eq!(n4c, 54 + 500);
    assert_eq!(meta, TxMeta::tcp_offload(0, 34, false, true));
    assert_eq!(
        read_u16_be(&frame[..n4c], 34 + 16),
        tcp_ipv4_pseudo_sum(&my_ip4, &peer_ip4, 520)
    );

    // IPv4 HW TSO writes pseudo-sum with tcp_len = 0 and valid IPv4 header checksum.
    let payload_big = [0x5au8; 3200];
    let n4t = write_tcp_ipv4_frame_ex(
        &mut frame,
        &peer_mac,
        &my_mac,
        &my_ip4,
        &peer_ip4,
        100,
        443,
        50000,
        10000,
        2000,
        TCP_FIN | TCP_PSH | TCP_ACK,
        65535,
        false,
        &payload_big,
        TCP_MSS_V4 as u16,
        TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4,
        &mut meta,
    );
    assert_eq!(n4t, 54 + 3200);
    assert_eq!(
        meta,
        TxMeta::tcp_offload(TCP_MSS_V4 as u16, 34, false, true)
    );
    assert_eq!(internet_checksum(&frame[14..34]), 0);
    assert_eq!(
        read_u16_be(&frame[..n4t], 34 + 16),
        tcp_ipv4_pseudo_sum(&my_ip4, &peer_ip4, 0)
    );

    // SW GSO over IPv4 super-frame (3 segments: 1420, 1420, 360).
    let n4sw = write_tcp_ipv4_frame_ex(
        &mut frame,
        &peer_mac,
        &my_mac,
        &my_ip4,
        &peer_ip4,
        100,
        443,
        50000,
        10000,
        2000,
        TCP_FIN | TCP_PSH | TCP_ACK,
        65535,
        false,
        &payload_big,
        TCP_MSS_V4 as u16,
        0,
        &mut meta,
    );
    assert_eq!(read_u16_be(&frame[..n4sw], 34 + 16), 0);
    let mut seg_buf = [0u8; 2048];
    let mut off = 0usize;
    let mut idx = 0usize;
    while off < payload_big.len() {
        let chunk = (payload_big.len() - off).min(TCP_MSS_V4);
        let is_last = off + chunk == payload_big.len();
        let sn = build_gso_segment_from_superframe(
            &frame[..n4sw],
            34,
            false,
            idx,
            off,
            chunk,
            is_last,
            &mut seg_buf,
        )
        .unwrap();
        assert_eq!(sn, 54 + chunk);
        assert_eq!(internet_checksum(&seg_buf[14..34]), 0);
        assert_eq!(read_u16_be(&seg_buf[..sn], 14 + 4), 100 + idx as u16);
        let ip = Ipv4Packet::parse(EthFrame::parse(&seg_buf[..sn]).unwrap().payload).unwrap();
        assert!(tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload));
        let seg = TcpSegment::parse(ip.payload).unwrap();
        assert_eq!(seg.seq, 10000 + off as u32);
        assert_eq!(seg.payload.len(), chunk);
        if is_last {
            assert_eq!(seg.flags, TCP_FIN | TCP_PSH | TCP_ACK);
        } else {
            assert_eq!(seg.flags, TCP_ACK);
        }
        off += chunk;
        idx += 1;
    }
    assert_eq!(idx, 3);

    // SW GSO over IPv6 super-frame (3 segments: 1220, 1220, 760).
    let n6t = write_tcp_ipv6_frame_ex(
        &mut frame,
        &peer_mac,
        &my_mac,
        &my_ip6,
        &peer_ip6,
        443,
        50001,
        20000,
        3000,
        TCP_FIN | TCP_PSH | TCP_ACK,
        65535,
        false,
        &payload_big,
        TCP_MSS as u16,
        TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO6,
        &mut meta,
    );
    assert_eq!(n6t, 74 + 3200);
    assert_eq!(meta, TxMeta::tcp_offload(TCP_MSS as u16, 54, true, true));
    assert_eq!(
        read_u16_be(&frame[..n6t], 54 + 16),
        tcp_ipv6_pseudo_sum(&my_ip6, &peer_ip6, 0)
    );
    let mut off6 = 0usize;
    let mut idx6 = 0usize;
    while off6 < payload_big.len() {
        let chunk = (payload_big.len() - off6).min(TCP_MSS);
        let is_last = off6 + chunk == payload_big.len();
        let sn = build_gso_segment_from_superframe(
            &frame[..n6t],
            54,
            true,
            idx6,
            off6,
            chunk,
            is_last,
            &mut seg_buf,
        )
        .unwrap();
        assert_eq!(sn, 74 + chunk);
        let ip = Ipv6Packet::parse(EthFrame::parse(&seg_buf[..sn]).unwrap().payload).unwrap();
        assert!(tcp_ipv6_checksum_valid(&ip.src, &ip.dst, ip.payload));
        let seg = TcpSegment::parse(ip.payload).unwrap();
        assert_eq!(seg.seq, 20000 + off6 as u32);
        assert_eq!(seg.payload.len(), chunk);
        if is_last {
            assert_eq!(seg.flags, TCP_FIN | TCP_PSH | TCP_ACK);
        } else {
            assert_eq!(seg.flags, TCP_ACK);
        }
        off6 += chunk;
        idx6 += 1;
    }
    assert_eq!(idx6, 3);
}

#[test]
fn virtio_event_idx_offsets_and_wrapping() {
    assert_eq!(VIRTIO_RING_F_EVENT_IDX, 1u32 << 29);

    for &size in &[2usize, 16, 128, 256, 1024, VIRTIO_MAX_QUEUE_SIZE] {
        let (avail_off, used_off) = compute_virtio_queue_offsets(size, 2).unwrap();
        let used_event_off = virtio_avail_used_event_offset(size, avail_off, used_off);
        let avail_event_off = virtio_used_avail_event_offset(size, avail_off, used_off);
        assert_eq!(used_event_off, avail_off + 4 + 2 * size);
        assert!(used_event_off + 2 <= used_off);
        assert_eq!(avail_event_off, used_off + 4 + 8 * size);
        assert!(avail_event_off >= avail_off + 6 + 2 * size);
        assert!(avail_event_off + 2 <= VIRTIO_QUEUE_MEM_BYTES);
    }

    // Normal progression without wrapping.
    assert!(virtio_need_event(0, 1, 0));
    assert!(virtio_need_event(5, 6, 5));
    assert!(virtio_need_event(5, 10, 0));
    assert!(!virtio_need_event(5, 5, 0));
    assert!(!virtio_need_event(5, 4, 0));
    assert!(!virtio_need_event(5, 6, 6));
    assert!(!virtio_need_event(10, 8, 5));

    // Wraparound across u16::MAX -> 0.
    assert!(virtio_need_event(0xFFFF, 0x0000, 0xFFFF));
    assert!(virtio_need_event(0xFFFF, 0x0001, 0xFFFE));
    assert!(virtio_need_event(0x0000, 0x0001, 0xFFFF));
    assert!(!virtio_need_event(0xFFFF, 0xFFFF, 0xFFFC));
    assert!(!virtio_need_event(0x0002, 0x0001, 0xFFFF));
}

#[test]
fn pci_msix_cap_validation_and_entry_offsets() {
    // Valid minimal (1 vector) and maximal (2048 vectors) caps.
    assert!(validate_pci_msix_cap(1, 1, 0, 4096, 1, 0x800, 4096));
    assert!(validate_pci_msix_cap(3, 1, 0, 4096, 1, 0x800, 4096));
    assert!(validate_pci_msix_cap(65, 4, 0, 4096, 4, 0x800, 4096));
    assert!(validate_pci_msix_cap(
        VIRTIO_MSIX_MAX_TABLE_SIZE,
        5,
        0x1000,
        0x1000 + 2048 * 16,
        0,
        0,
        256
    ));

    // Reject table_size out of 1..=2048.
    assert!(!validate_pci_msix_cap(0, 1, 0, 4096, 1, 0x800, 4096));
    assert!(!validate_pci_msix_cap(2049, 1, 0, 65536, 1, 0x8000, 65536));

    // Reject invalid BIR (> 5).
    assert!(!validate_pci_msix_cap(4, 6, 0, 4096, 1, 0x800, 4096));
    assert!(!validate_pci_msix_cap(4, 1, 0, 4096, 6, 0x800, 4096));

    // Reject unaligned offsets.
    assert!(!validate_pci_msix_cap(4, 1, 4, 4096, 1, 0x800, 4096));
    assert!(!validate_pci_msix_cap(4, 1, 0, 4096, 1, 0x804, 4096));

    // Reject table or PBA overflowing their BAR size.
    assert!(!validate_pci_msix_cap(4, 1, 0, 63, 1, 0, 4096));
    assert!(validate_pci_msix_cap(4, 1, 0, 64, 1, 0, 8));
    assert!(!validate_pci_msix_cap(4, 1, 0, 64, 1, 0, 7));
    // 65 vectors needs 2 qwords = 16 bytes for PBA.
    assert!(validate_pci_msix_cap(65, 1, 0, 65 * 16, 2, 0, 16));
    assert!(!validate_pci_msix_cap(65, 1, 0, 65 * 16, 2, 0, 15));

    // Safe entry offset arithmetic.
    assert_eq!(msix_table_entry_offset(0x100, 3, 0), Some(0x100));
    assert_eq!(msix_table_entry_offset(0x100, 3, 2), Some(0x120));
    assert_eq!(msix_table_entry_offset(0x100, 3, 3), None);
    assert_eq!(msix_table_entry_offset(0x104, 3, 0), None);
    assert_eq!(msix_table_entry_offset(0, 0, 0), None);
    assert_eq!(msix_table_entry_offset(0, 2049, 0), None);
    assert_eq!(
        msix_table_entry_offset(0x1000, VIRTIO_MSIX_MAX_TABLE_SIZE, 2047),
        Some(0x1000 + 2047 * 16)
    );
}

#[test]
fn virtio_mq_ctrlq_legacy_cfg_and_notify_page_split() {
    // Virtio 1.2 §5.1.6.5.5: ctrlq_idx uses max_virtqueue_pairs when MQ is negotiated.
    for &pairs in &[1u16, 2, 4, 8, 64, 100] {
        assert_eq!(virtio_net_ctrlq_idx(false, pairs), 2);
        assert_eq!(virtio_net_ctrlq_idx(true, pairs), 2 * pairs);
    }
    assert_eq!(virtio_net_pair_queue_indices(0), (0, 1));
    assert_eq!(virtio_net_pair_queue_indices(1), (2, 3));
    assert_eq!(virtio_net_pair_queue_indices(63), (126, 127));

    // Legacy 0.9.5 device config shift with/without MSI-X.
    assert_eq!(virtio_legacy_dev_cfg_offset(false), 0x14);
    assert_eq!(virtio_legacy_dev_cfg_offset(false) + 0x08, 0x1c);
    assert_eq!(virtio_legacy_dev_cfg_offset(true), 0x18);
    assert_eq!(virtio_legacy_dev_cfg_offset(true) + 0x08, 0x20);

    // Modern notify capability with mult = 4096 (cloud hypervisor with 129+ queues).
    let notify_bar = 0xfebd_0000u64;
    let cap_len = 129u32 * 4096u32;
    assert_eq!(
        validate_virtio_pci_notify_cap_mq(20, notify_bar, 0, cap_len, 4096),
        Some((notify_bar, cap_len))
    );
    assert_eq!(
        validate_virtio_pci_notify_cap_mq(20, notify_bar, 0, cap_len, 4098),
        None
    );
    assert_eq!(
        validate_virtio_pci_notify_cap_mq(20, notify_bar, 0, cap_len, 3),
        None
    );
    assert_eq!(
        validate_virtio_pci_notify_cap_mq(19, notify_bar, 0, cap_len, 4096),
        None
    );

    // Queue 0, 1, and 128 (ctrlq for 64 pairs) with mult = 4096.
    assert_eq!(
        virtio_modern_notify_page_and_offset(notify_bar, 0, 4096, cap_len),
        Some((notify_bar, 0))
    );
    assert_eq!(
        virtio_modern_notify_page_and_offset(notify_bar, 1, 4096, cap_len),
        Some((notify_bar + 4096, 0))
    );
    assert_eq!(
        virtio_modern_notify_page_and_offset(notify_bar, 128, 4096, cap_len),
        Some((notify_bar + 128 * 4096, 0))
    );
    assert_eq!(
        virtio_modern_notify_page_and_offset(notify_bar, 129, 4096, cap_len),
        None
    );

    // QEMU-style mult = 4 (shared page).
    assert_eq!(
        virtio_modern_notify_page_and_offset(notify_bar, 0, 4, 4096),
        Some((notify_bar, 0))
    );
    assert_eq!(
        virtio_modern_notify_page_and_offset(notify_bar, 1, 4, 4096),
        Some((notify_bar, 4))
    );
    // Crossing a 4 KiB page boundary rejected.
    assert_eq!(
        virtio_modern_notify_page_and_offset(notify_bar, 2047, 2, 8192),
        Some((notify_bar, 4094))
    );
}

#[test]
fn sg2_bijective_desc_plans_and_used_id_classification() {
    assert_eq!(MODERN_QUEUE_CAP, 256);
    assert_eq!(SG2_SLOT_COUNT, 16);
    assert_eq!(SG2_DESC_BASE, 128);
    assert_eq!(SG2_DESC_END, 160);
    assert_eq!(SG2_HDR_STRIDE, 128);
    assert_eq!(SG2_CT_STRIDE, 16_384);

    let hdrs_pa = 0x1_0000_0000u64;
    let ct_pa = 0x1_0010_0000u64;
    let mut seen = [false; MODERN_QUEUE_CAP];

    for slot in 0..SG2_SLOT_COUNT {
        let plan = build_tx_desc_plan_sg2(slot, hdrs_pa, ct_pa, 66, 16_260).unwrap();
        assert_eq!(plan.slot, slot);
        assert_eq!(plan.d0_idx, 128 + 2 * slot);
        assert_eq!(plan.d1_idx, 129 + 2 * slot);
        assert!(plan.d0_idx >= SG2_DESC_BASE && plan.d0_idx < SG2_DESC_END);
        assert!(plan.d1_idx >= SG2_DESC_BASE && plan.d1_idx < SG2_DESC_END);
        assert!(!seen[plan.d0_idx]);
        assert!(!seen[plan.d1_idx]);
        seen[plan.d0_idx] = true;
        seen[plan.d1_idx] = true;

        assert_eq!(plan.d0.flags, VRING_DESC_F_NEXT);
        assert_eq!(plan.d0.flags & VRING_DESC_F_WRITE, 0);
        assert_eq!(plan.d0.next as usize, plan.d1_idx);
        assert_eq!(plan.d0.addr, hdrs_pa + (slot * SG2_HDR_STRIDE) as u64);
        assert_eq!(plan.d0.len, 66);

        assert_eq!(plan.d1.flags, 0);
        assert_eq!(plan.d1.next, 0);
        assert_eq!(plan.d1.addr, ct_pa + (slot * SG2_CT_STRIDE) as u64);
        assert_eq!(plan.d1.len, 16_260);

        assert_eq!(
            classify_tx_used_id(plan.d0_idx as u32),
            TxUsedKind::Sg2(slot)
        );
        assert_eq!(classify_tx_used_id(plan.d1_idx as u32), TxUsedKind::Invalid);
    }

    // Inline descriptors 0..128 are completely disjoint from SG-2 descriptors 128..160.
    for (id, &used) in seen.iter().enumerate().take(SG2_DESC_BASE) {
        assert!(!used);
        assert_eq!(classify_tx_used_id(id as u32), TxUsedKind::Inline(id));
    }
    // Unused tail and OOB IDs are rejected.
    for id in [160u32, 161, 255, 256, u32::MAX] {
        assert_eq!(classify_tx_used_id(id), TxUsedKind::Invalid);
    }

    // Boundary rejections.
    assert_eq!(build_tx_desc_plan_sg2(16, hdrs_pa, ct_pa, 66, 100), None);
    assert_eq!(build_tx_desc_plan_sg2(0, hdrs_pa, ct_pa, 0, 100), None);
    assert_eq!(build_tx_desc_plan_sg2(0, hdrs_pa, ct_pa, 129, 100), None);
    assert_eq!(build_tx_desc_plan_sg2(0, hdrs_pa, ct_pa, 66, 0), None);
    assert_eq!(build_tx_desc_plan_sg2(0, hdrs_pa, ct_pa, 66, 16_385), None);
    assert_eq!(
        build_tx_desc_plan_sg2(
            0,
            u64::MAX - (SG2_SLOT_COUNT * SG2_HDR_STRIDE) as u64 + 1,
            ct_pa,
            66,
            100
        ),
        None
    );
    assert_eq!(
        build_tx_desc_plan_sg2(
            0,
            hdrs_pa,
            u64::MAX - (SG2_SLOT_COUNT * SG2_CT_STRIDE) as u64 + 1,
            66,
            100
        ),
        None
    );
    assert!(
        build_tx_desc_plan_sg2(
            15,
            u64::MAX - (SG2_SLOT_COUNT * SG2_HDR_STRIDE) as u64,
            u64::MAX - (SG2_SLOT_COUNT * SG2_CT_STRIDE) as u64,
            SG2_HDR_STRIDE as u32,
            SG2_CT_STRIDE as u32
        )
        .is_some()
    );
}
