use crate::*;

#[test]
fn virtio_rx_desc_plan_modern_and_legacy_chained() {
    let pool = 0x1_4020_0000u64;

    // Non-chained RX (modern or legacy with ANY_LAYOUT) across all 32 slots.
    for buf_idx in 0..VIRTIO_NUM_RX_BUFFERS {
        let plan = build_rx_desc_plan(pool, 64, VIRTIO_MAX_HDR_LEN, false, buf_idx).unwrap();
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
            let plan = build_rx_desc_plan(pool, 64, hdr_len, true, buf_idx).unwrap();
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
    assert_eq!(build_rx_desc_plan(pool, 64, 12, false, 32), None);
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
            64,
            12,
            false,
            0
        ),
        None
    );
    assert!(
        build_rx_desc_plan(u64::MAX - (VIRTIO_RX_POOL_BYTES as u64), 64, 12, false, 31).is_some()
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
        validate_virtio_pci_mmio_cap(3, 16, 0xfe00_0000, 0x1000, 0x100, 0),
        None
    );
    assert_eq!(
        validate_virtio_pci_mmio_cap(5, 16, 0xfe00_0000, 0x1000, 0x100, 0),
        None
    );
}
