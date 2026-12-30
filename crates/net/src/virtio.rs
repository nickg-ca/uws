use vstd::prelude::*;

verus! {

/// Verified ring index calculation for virtqueues (`size > 0`).
pub fn ring_slot(idx: u16, size: usize) -> (s: usize)
    requires
        size > 0,
    ensures
        s < size,
        s == (idx as usize) % size,
{
    (idx as usize) % size
}

pub const VIRTIO_MAX_QUEUE_SIZE: usize = 4096;
pub const VIRTIO_QUEUE_MEM_BYTES: usize = 131_072;
pub const VIRTIO_MAX_AVAIL_OFF: usize = 65_536;
pub const VIRTIO_MAX_USED_OFF: usize = 81_920;
pub const VIRTIO_MAX_NOTIFY_MULT: u32 = 16;
pub const VIRTIO_NOTIFY_MAP_BYTES: usize = 4096;
pub const VIRTIO_MIN_HDR_LEN: usize = 10;
pub const VIRTIO_MAX_HDR_LEN: usize = 12;
pub const VIRTIO_NUM_RX_BUFFERS: usize = 256;
pub const VIRTIO_BUF_CAPACITY: usize = 2048;
pub const VIRTIO_RX_POOL_BYTES: usize = VIRTIO_NUM_RX_BUFFERS * VIRTIO_BUF_CAPACITY;
pub const VIRTIO_NUM_TX_BUFFERS: usize = 128;
pub const VIRTIO_TX_BUF_CAPACITY: usize = 16_384;
pub const VIRTIO_TX_POOL_BYTES: usize = VIRTIO_NUM_TX_BUFFERS * VIRTIO_TX_BUF_CAPACITY;
pub const VRING_DESC_F_NEXT: u16 = 1;
pub const VRING_DESC_F_WRITE: u16 = 2;

// Virtio ring feature bits (Virtio 1.2 §6).
pub const VIRTIO_RING_F_EVENT_IDX: u32 = 1u32 << 29;

// Virtio-net feature bits (Virtio 1.2 §5.1.3; deprecated bit 6 `GSO` intentionally ignored).
pub const VIRTIO_NET_F_CSUM: u32 = 1u32 << 0;
pub const VIRTIO_NET_F_HOST_TSO4: u32 = 1u32 << 11;
pub const VIRTIO_NET_F_HOST_TSO6: u32 = 1u32 << 12;
pub const VIRTIO_NET_F_CTRL_VQ: u32 = 1u32 << 17;
pub const VIRTIO_NET_F_MQ: u32 = 1u32 << 22;

// Virtio-net control virtqueue constants (Virtio 1.2 §5.1.6.5).
pub const VIRTIO_NET_OK: u8 = 0;
pub const VIRTIO_NET_ERR: u8 = 1;
pub const VIRTIO_NET_CTRL_MQ: u8 = 4;
pub const VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET: u8 = 0;

// Multi-queue & MSI-X constants.
pub const VIRTIO_MAX_QUEUE_PAIRS: u16 = 64;
pub const VIRTIO_MSI_NO_VECTOR: u16 = 0xffff;
pub const VIRTIO_MSIX_MAX_TABLE_SIZE: u16 = 2048;
pub const VIRTIO_MAX_NOTIFY_MULT_MQ: u32 = 4096;

// Virtio-net header flags & GSO types (Virtio 1.0 §5.1.6.2).
pub const VIRTIO_NET_HDR_F_NEEDS_CSUM: u8 = 1;
pub const VIRTIO_NET_HDR_GSO_NONE: u8 = 0;
pub const VIRTIO_NET_HDR_GSO_TCPV4: u8 = 1;
pub const VIRTIO_NET_HDR_GSO_TCPV6: u8 = 4;

// Compact negotiated TX offload flags bitmask stored in `NetState` & `VirtioNet`.
pub const TX_OFFLOAD_CSUM: u8 = 1u8 << 0;
pub const TX_OFFLOAD_TSO4: u8 = 1u8 << 1;
pub const TX_OFFLOAD_TSO6: u8 = 1u8 << 2;

// Per-frame TX offload metadata flags stored in `TxMeta.flags`.
pub const TX_META_NEEDS_CSUM: u8 = 1u8 << 0;
pub const TX_META_IS_IPV6: u8 = 1u8 << 1;
pub const TX_META_GSO: u8 = 1u8 << 2;

/// Compact 8-byte per-frame TX offload metadata recorded in `NetState::last_tx_meta`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TxMeta {
    pub gso_size: u16,
    pub tcp_off: u16,
    pub flags: u8,
    pub _pad: [u8; 3],
}

impl TxMeta {
    #[inline]
    pub const fn plain() -> (m: TxMeta) {
        TxMeta {
            gso_size: 0,
            tcp_off: 0,
            flags: 0,
            _pad: [0u8; 3],
        }
    }

    #[inline]
    pub const fn tcp_offload(gso_size: u16, tcp_off: u16, is_ipv6: bool, needs_csum: bool) -> (m: TxMeta) {
        let f_csum = if needs_csum { TX_META_NEEDS_CSUM } else { 0u8 };
        let f_v6 = if is_ipv6 { TX_META_IS_IPV6 } else { 0u8 };
        let f_gso = if gso_size > 0 { TX_META_GSO } else { 0u8 };
        TxMeta {
            gso_size,
            tcp_off,
            flags: f_csum | f_v6 | f_gso,
            _pad: [0u8; 3],
        }
    }

    #[inline]
    pub fn needs_csum(&self) -> bool {
        (self.flags & TX_META_NEEDS_CSUM) != 0
    }

    #[inline]
    pub fn is_ipv6(&self) -> bool {
        (self.flags & TX_META_IS_IPV6) != 0
    }

    #[inline]
    pub fn is_gso(&self) -> bool {
        self.gso_size > 0 && (self.flags & TX_META_GSO) != 0
    }
}

/// Negotiate supported TX offloads from `host_features` (Virtio 1.0 §5.1.3).
///
/// Only enables `TSO4`/`TSO6` when `VIRTIO_NET_F_CSUM` is also advertised, and
/// intentionally ignores deprecated bit 6 (`VIRTIO_NET_F_GSO`).
#[inline]
pub fn negotiate_tx_offloads(host_features: u32) -> (flags: u8)
    ensures
        ((flags & TX_OFFLOAD_CSUM) == 0) ==> (flags == 0),
        ((flags & !(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6)) == 0),
        ((flags & TX_OFFLOAD_CSUM) != 0) <==> ((host_features & VIRTIO_NET_F_CSUM) != 0),
        ((flags & TX_OFFLOAD_TSO4) != 0)
            <==> ((host_features & VIRTIO_NET_F_CSUM) != 0
                && (host_features & VIRTIO_NET_F_HOST_TSO4) != 0),
        ((flags & TX_OFFLOAD_TSO6) != 0)
            <==> ((host_features & VIRTIO_NET_F_CSUM) != 0
                && (host_features & VIRTIO_NET_F_HOST_TSO6) != 0),
{
    if (host_features & VIRTIO_NET_F_CSUM) == 0 {
        proof {
            assert((0u8 & TX_OFFLOAD_CSUM) == 0u8) by (bit_vector);
            assert((0u8 & TX_OFFLOAD_TSO4) == 0u8) by (bit_vector);
            assert((0u8 & TX_OFFLOAD_TSO6) == 0u8) by (bit_vector);
            assert((0u8 & !(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6)) == 0u8)
                by (bit_vector);
        }
        return 0;
    }
    let has_tso4 = (host_features & VIRTIO_NET_F_HOST_TSO4) != 0;
    let has_tso6 = (host_features & VIRTIO_NET_F_HOST_TSO6) != 0;
    if has_tso4 {
        if has_tso6 {
            let flags: u8 = TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6;
            proof {
                assert(((flags & TX_OFFLOAD_CSUM) != 0u8)
                    && ((flags & TX_OFFLOAD_TSO4) != 0u8)
                    && ((flags & TX_OFFLOAD_TSO6) != 0u8)
                    && ((flags & !(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6)) == 0u8))
                    by (bit_vector)
                    requires
                        flags == (TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6),
                ;
            }
            flags
        } else {
            let flags: u8 = TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4;
            proof {
                assert(((flags & TX_OFFLOAD_CSUM) != 0u8)
                    && ((flags & TX_OFFLOAD_TSO4) != 0u8)
                    && ((flags & TX_OFFLOAD_TSO6) == 0u8)
                    && ((flags & !(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6)) == 0u8))
                    by (bit_vector)
                    requires
                        flags == (TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4),
                ;
            }
            flags
        }
    } else if has_tso6 {
        let flags: u8 = TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO6;
        proof {
            assert(((flags & TX_OFFLOAD_CSUM) != 0u8)
                && ((flags & TX_OFFLOAD_TSO4) == 0u8)
                && ((flags & TX_OFFLOAD_TSO6) != 0u8)
                && ((flags & !(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6)) == 0u8))
                by (bit_vector)
                requires
                    flags == (TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO6),
            ;
        }
        flags
    } else {
        let flags: u8 = TX_OFFLOAD_CSUM;
        proof {
            assert(((flags & TX_OFFLOAD_CSUM) != 0u8)
                && ((flags & TX_OFFLOAD_TSO4) == 0u8)
                && ((flags & TX_OFFLOAD_TSO6) == 0u8)
                && ((flags & !(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6)) == 0u8))
                by (bit_vector)
                requires
                    flags == TX_OFFLOAD_CSUM,
            ;
        }
        flags
    }
}

/// Write a 10- or 12-byte little-endian `virtio_net_hdr` (Virtio 1.0 §5.1.6.2) into
/// `hdr_buf[0..hdr_len]`, setting `num_buffers = 0` when `hdr_len == 12`.
#[inline]
pub fn write_virtio_tx_hdr(
    hdr_buf: &mut [u8],
    hdr_len: usize,
    meta: TxMeta,
    hw_offloads: u8,
)
    requires
        old(hdr_buf)@.len() >= hdr_len,
        VIRTIO_MIN_HDR_LEN <= hdr_len && hdr_len <= VIRTIO_MAX_HDR_LEN,
    ensures
        final(hdr_buf)@.len() == old(hdr_buf)@.len(),
        hdr_len == VIRTIO_MAX_HDR_LEN ==> (final(hdr_buf)@[10] == 0u8 && final(hdr_buf)@[11] == 0u8),
        forall|k: int| hdr_len <= k < final(hdr_buf)@.len() ==> final(hdr_buf)@[k] == old(hdr_buf)@[k],
{
    let mut i: usize = 0;
    while i < hdr_len
        invariant
            0 <= i <= hdr_len,
            VIRTIO_MIN_HDR_LEN <= hdr_len && hdr_len <= VIRTIO_MAX_HDR_LEN,
            hdr_buf@.len() == old(hdr_buf)@.len(),
            hdr_buf@.len() >= hdr_len,
            forall|k: int| 0 <= k < i ==> hdr_buf@[k] == 0u8,
            forall|k: int| hdr_len <= k < hdr_buf@.len() ==> hdr_buf@[k] == old(hdr_buf)@[k],
        decreases hdr_len - i,
    {
        hdr_buf[i] = 0;
        i += 1;
    }

    let is_v6 = (meta.flags & TX_META_IS_IPV6) != 0;
    let wants_csum = (meta.flags & TX_META_NEEDS_CSUM) != 0;
    let wants_gso = meta.gso_size > 0 && (meta.flags & TX_META_GSO) != 0;
    let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
    let hw_tso = if is_v6 {
        (hw_offloads & TX_OFFLOAD_TSO6) != 0
    } else {
        (hw_offloads & TX_OFFLOAD_TSO4) != 0
    };
    let use_gso = wants_gso && hw_csum && hw_tso;
    let use_csum = wants_csum && hw_csum;

    if use_gso || use_csum {
        hdr_buf[0] = VIRTIO_NET_HDR_F_NEEDS_CSUM;
        hdr_buf[1] = if use_gso {
            if is_v6 {
                VIRTIO_NET_HDR_GSO_TCPV6
            } else {
                VIRTIO_NET_HDR_GSO_TCPV4
            }
        } else {
            VIRTIO_NET_HDR_GSO_NONE
        };
        let total_hdr_len: u16 = if meta.tcp_off <= 0xffffu16 - 20u16 {
            meta.tcp_off + 20u16
        } else {
            meta.tcp_off
        };
        let gso_sz: u16 = if use_gso { meta.gso_size } else { 0u16 };
        let csum_start: u16 = meta.tcp_off;
        let csum_off: u16 = 16u16;

        hdr_buf[2] = (total_hdr_len & 0xffu16) as u8;
        hdr_buf[3] = (total_hdr_len >> 8u16) as u8;
        hdr_buf[4] = (gso_sz & 0xffu16) as u8;
        hdr_buf[5] = (gso_sz >> 8u16) as u8;
        hdr_buf[6] = (csum_start & 0xffu16) as u8;
        hdr_buf[7] = (csum_start >> 8u16) as u8;
        hdr_buf[8] = (csum_off & 0xffu16) as u8;
        hdr_buf[9] = (csum_off >> 8u16) as u8;
    }
}

/// Verified `virtq_desc` layout matching the Virtio 1.0 split-virtqueue specification (`16 B`).
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedVirtqDesc {
    pub addr: u64,
    pub len: u32,
    pub flags: u16,
    pub next: u16,
}

/// Verified 1- or 2-descriptor plan produced for a single RX or TX submission.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedDescPlan {
    pub count: u8,
    pub head: u16,
    pub d0_idx: usize,
    pub d0: VerifiedVirtqDesc,
    pub d1_idx: usize,
    pub d1: VerifiedVirtqDesc,
}

/// Specification of a valid virtqueue ring layout inside `VIRTIO_QUEUE_MEM_BYTES` (`128 KiB`).
pub open spec fn spec_virtio_queue_layout_valid(
    size: usize,
    avail_off: usize,
    used_off: usize,
    min_size: usize,
) -> bool {
    &&& min_size >= 1
    &&& min_size <= size
    &&& size <= VIRTIO_MAX_QUEUE_SIZE
    &&& avail_off == 16 * size
    &&& avail_off <= VIRTIO_MAX_AVAIL_OFF
    &&& avail_off + 6 + 2 * size <= used_off
    &&& used_off <= VIRTIO_MAX_USED_OFF
    &&& used_off % 4096 == 0
    &&& used_off + 6 + 8 * size <= VIRTIO_QUEUE_MEM_BYTES
}

/// Specification of clamped MMIO mapping length (`[4096, 65536]`) for `common_cfg` / `device_cfg`.
pub open spec fn spec_clamp_mmio_len(cap_len: usize) -> usize {
    if cap_len < 4096 {
        4096
    } else if cap_len > 65_536 {
        65_536
    } else {
        cap_len
    }
}

/// Verified check that a negotiated `virtio-net` header length is within `[10, 12]`.
pub fn validate_virtio_hdr_len(hdr_len: usize) -> (ok: bool)
    ensures
        ok <==> (VIRTIO_MIN_HDR_LEN <= hdr_len && hdr_len <= VIRTIO_MAX_HDR_LEN),
{
    hdr_len >= VIRTIO_MIN_HDR_LEN && hdr_len <= VIRTIO_MAX_HDR_LEN
}

/// Verified check that a virtqueue ring layout fits inside `VIRTIO_QUEUE_MEM_BYTES` (`128 KiB`)
/// with non-overlapping descriptor, avail, and 4 KiB-aligned used regions.
#[allow(clippy::manual_is_multiple_of)]
pub fn validate_virtio_queue_layout(
    size: usize,
    avail_off: usize,
    used_off: usize,
    min_size: usize,
) -> (ok: bool)
    ensures
        ok <==> spec_virtio_queue_layout_valid(size, avail_off, used_off, min_size),
{
    if min_size < 1 || size < min_size || size > VIRTIO_MAX_QUEUE_SIZE {
        return false;
    }
    if avail_off != 16 * size || avail_off > VIRTIO_MAX_AVAIL_OFF {
        return false;
    }
    if used_off > VIRTIO_MAX_USED_OFF || used_off % 4096 != 0 {
        return false;
    }
    if avail_off + 6 + 2 * size > used_off {
        return false;
    }
    used_off + 6 + 8 * size <= VIRTIO_QUEUE_MEM_BYTES
}

/// Compute verified split-virtqueue `(avail_off, used_off)` offsets for `size`.
#[inline]
pub fn compute_virtio_queue_offsets(size: usize, min_size: usize) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() <==> (min_size >= 1 && min_size <= size && size <= VIRTIO_MAX_QUEUE_SIZE),
        match res {
            Some((avail_off, used_off)) => spec_virtio_queue_layout_valid(
                size,
                avail_off,
                used_off,
                min_size,
            ),
            None => true,
        },
{
    if min_size < 1 || size < min_size || size > VIRTIO_MAX_QUEUE_SIZE {
        return None;
    }
    let avail_off = 16 * size;
    let raw_used = avail_off + 6 + 2 * size + 4095;
    let raw_used_u64 = raw_used as u64;
    let used_off_u64 = raw_used_u64 & !4095u64;
    let used_off = used_off_u64 as usize;
    proof {
        assert((raw_used_u64 & !4095u64) % 4096u64 == 0u64) by (bit_vector);
        assert((raw_used_u64 & !4095u64) <= raw_used_u64) by (bit_vector);
        assert(raw_used_u64 == (raw_used_u64 & !4095u64) + (raw_used_u64 & 4095u64)) by (bit_vector);
        assert((raw_used_u64 & 4095u64) <= 4095u64) by (bit_vector);
    }
    Some((avail_off, used_off))
}

/// Verified byte offset of descriptor `idx` inside a `128 KiB` `QueueMem` buffer.
#[inline]
#[allow(unused_variables)]
pub fn virtio_desc_byte_offset(size: usize, idx: usize) -> (off: usize)
    requires
        idx < size,
        size <= VIRTIO_MAX_QUEUE_SIZE,
    ensures
        off == idx * 16,
        off + 16 <= 16 * size,
        16 * size <= VIRTIO_QUEUE_MEM_BYTES,
{
    idx * 16
}

/// Verified `(idx_off, ring_off)` byte offsets in the avail ring for `next_avail_idx`.
#[inline]
#[allow(unused_variables)]
pub fn virtio_avail_ring_offsets(
    size: usize,
    avail_off: usize,
    used_off: usize,
    next_avail_idx: u16,
) -> (offs: (usize, usize))
    requires
        spec_virtio_queue_layout_valid(size, avail_off, used_off, 1),
    ensures
        offs.0 == avail_off + 2,
        offs.1 == avail_off + 4 + ((next_avail_idx as usize) % size) * 2,
        offs.0 + 2 <= used_off,
        offs.1 + 2 <= used_off,
        used_off <= VIRTIO_QUEUE_MEM_BYTES,
{
    let slot = ring_slot(next_avail_idx, size);
    (avail_off + 2, avail_off + 4 + slot * 2)
}

/// Verified `(idx_off, elem_off)` byte offsets in the used ring for `last_used_idx`.
#[inline]
#[allow(unused_variables)]
pub fn virtio_used_ring_offsets(
    size: usize,
    avail_off: usize,
    used_off: usize,
    last_used_idx: u16,
) -> (offs: (usize, usize))
    requires
        spec_virtio_queue_layout_valid(size, avail_off, used_off, 1),
    ensures
        offs.0 == used_off + 2,
        offs.1 == used_off + 4 + ((last_used_idx as usize) % size) * 8,
        offs.0 >= avail_off + 6 + 2 * size,
        offs.0 + 2 <= VIRTIO_QUEUE_MEM_BYTES,
        offs.1 >= avail_off + 6 + 2 * size,
        offs.1 + 8 <= VIRTIO_QUEUE_MEM_BYTES,
{
    let slot = ring_slot(last_used_idx, size);
    (used_off + 2, used_off + 4 + slot * 8)
}

/// Verified byte offset of the `used_event` trailer inside the avail ring (`VIRTIO_RING_F_EVENT_IDX`).
#[inline]
#[allow(unused_variables)]
pub fn virtio_avail_used_event_offset(size: usize, avail_off: usize, used_off: usize) -> (off: usize)
    requires
        spec_virtio_queue_layout_valid(size, avail_off, used_off, 1),
    ensures
        off == avail_off + 4 + 2 * size,
        off + 2 <= used_off,
        used_off <= VIRTIO_QUEUE_MEM_BYTES,
{
    avail_off + 4 + 2 * size
}

/// Verified byte offset of the `avail_event` trailer inside the used ring (`VIRTIO_RING_F_EVENT_IDX`).
#[inline]
#[allow(unused_variables)]
pub fn virtio_used_avail_event_offset(size: usize, avail_off: usize, used_off: usize) -> (off: usize)
    requires
        spec_virtio_queue_layout_valid(size, avail_off, used_off, 1),
    ensures
        off == used_off + 4 + 8 * size,
        off >= avail_off + 6 + 2 * size,
        off + 2 <= VIRTIO_QUEUE_MEM_BYTES,
{
    used_off + 4 + 8 * size
}

/// Virtio 1.2 §2.7.7.2 `vring_need_event(event_idx, new_idx, old_idx)` check.
#[inline]
pub fn virtio_need_event(event_idx: u16, new_idx: u16, old_idx: u16) -> (need: bool)
    ensures
        need <==> (new_idx.wrapping_sub(event_idx).wrapping_sub(1u16) < new_idx.wrapping_sub(old_idx)),
{
    new_idx.wrapping_sub(event_idx).wrapping_sub(1u16) < new_idx.wrapping_sub(old_idx)
}

/// Build a verified RX descriptor plan (`H-VIRTIO-DESC`).
///
/// Guarantees device-writable (`VRING_DESC_F_WRITE`) descriptors whose byte spans stay
/// strictly inside slot `buf_idx` of `[rx_pool_base, rx_pool_base + VIRTIO_RX_POOL_BYTES)`
/// with zero 64-bit address overflow. When `chain_hdr` is true, `d0` and `d1` are disjoint
/// and partition the `2048`-byte slot into `[hdr_len, 2048 - hdr_len]`.
#[inline]
pub fn build_rx_desc_plan(
    rx_pool_base: u64,
    qsize: usize,
    hdr_len: usize,
    chain_hdr: bool,
    buf_idx: usize,
) -> (res: Option<VerifiedDescPlan>)
    ensures
        res.is_some() <==> (
            buf_idx < VIRTIO_NUM_RX_BUFFERS
            && 2 <= qsize && qsize <= VIRTIO_MAX_QUEUE_SIZE
            && VIRTIO_MIN_HDR_LEN <= hdr_len && hdr_len <= VIRTIO_MAX_HDR_LEN
            && rx_pool_base <= u64::MAX - (VIRTIO_RX_POOL_BYTES as u64)
            && (if chain_hdr { 2 * buf_idx + 1 < qsize } else { buf_idx < qsize })
        ),
        match res {
            None => true,
            Some(plan) => {
                let slot_start = (rx_pool_base as int) + (buf_idx as int) * (VIRTIO_BUF_CAPACITY as int);
                let slot_end = slot_start + (VIRTIO_BUF_CAPACITY as int);
                let pool_end = (rx_pool_base as int) + (VIRTIO_RX_POOL_BYTES as int);
                &&& 1 <= plan.count && plan.count <= 2
                &&& plan.d0_idx < qsize
                &&& plan.head as usize == plan.d0_idx
                &&& plan.d0.len > 0
                &&& (plan.d0.flags & VRING_DESC_F_WRITE) != 0
                &&& slot_start >= rx_pool_base as int
                &&& slot_end <= pool_end
                &&& pool_end <= u64::MAX as int
                &&& plan.d0.addr as int >= slot_start
                &&& (plan.d0.addr as int) + (plan.d0.len as int) <= slot_end
                &&& (plan.d0.addr as int) + (plan.d0.len as int) <= u64::MAX as int
                &&& if !chain_hdr {
                    &&& plan.count == 1
                    &&& plan.d0_idx == buf_idx
                    &&& plan.d0.flags == VRING_DESC_F_WRITE
                    &&& (plan.d0.flags & VRING_DESC_F_NEXT) == 0
                    &&& plan.d0.addr as int == slot_start
                    &&& plan.d0.len as int == VIRTIO_BUF_CAPACITY as int
                    &&& plan.d0.next == 0
                } else {
                    &&& plan.count == 2
                    &&& plan.d0_idx == 2 * buf_idx
                    &&& plan.d1_idx == plan.d0_idx + 1
                    &&& plan.d1_idx < qsize
                    &&& plan.d0.flags == (VRING_DESC_F_WRITE | VRING_DESC_F_NEXT)
                    &&& (plan.d0.flags & VRING_DESC_F_NEXT) != 0
                    &&& plan.d0.next as usize == plan.d1_idx
                    &&& plan.d0.addr as int == slot_start
                    &&& plan.d0.len as int == hdr_len as int
                    &&& plan.d1.flags == VRING_DESC_F_WRITE
                    &&& (plan.d1.flags & VRING_DESC_F_NEXT) == 0
                    &&& plan.d1.next == 0
                    &&& plan.d1.len > 0
                    &&& plan.d1.addr as int == slot_start + (hdr_len as int)
                    &&& (plan.d0.addr as int) + (plan.d0.len as int) == plan.d1.addr as int
                    &&& plan.d1.addr as int >= slot_start
                    &&& (plan.d1.addr as int) + (plan.d1.len as int) == slot_end
                    &&& (plan.d1.addr as int) + (plan.d1.len as int) <= u64::MAX as int
                    &&& plan.d1.len as int == (VIRTIO_BUF_CAPACITY as int) - (hdr_len as int)
                }
            }
        },
{
    if buf_idx >= VIRTIO_NUM_RX_BUFFERS
        || qsize < 2
        || qsize > VIRTIO_MAX_QUEUE_SIZE
        || hdr_len < VIRTIO_MIN_HDR_LEN
        || hdr_len > VIRTIO_MAX_HDR_LEN
        || rx_pool_base > u64::MAX - (VIRTIO_RX_POOL_BYTES as u64)
    {
        return None;
    }
    if chain_hdr {
        if 2 * buf_idx + 1 >= qsize {
            return None;
        }
    } else if buf_idx >= qsize {
        return None;
    }
    let slot_off = (buf_idx * VIRTIO_BUF_CAPACITY) as u64;
    let buf_addr = rx_pool_base + slot_off;
    proof {
        assert(((VRING_DESC_F_WRITE | VRING_DESC_F_NEXT) & VRING_DESC_F_WRITE) != 0)
            by (bit_vector);
        assert(((VRING_DESC_F_WRITE | VRING_DESC_F_NEXT) & VRING_DESC_F_NEXT) != 0)
            by (bit_vector);
        assert((VRING_DESC_F_WRITE & VRING_DESC_F_NEXT) == 0) by (bit_vector);
        assert((VRING_DESC_F_WRITE & VRING_DESC_F_WRITE) != 0) by (bit_vector);
    }
    if chain_hdr {
        let d0_idx = 2 * buf_idx;
        let d1_idx = d0_idx + 1;
        Some(VerifiedDescPlan {
            count: 2,
            head: d0_idx as u16,
            d0_idx,
            d0: VerifiedVirtqDesc {
                addr: buf_addr,
                len: hdr_len as u32,
                flags: VRING_DESC_F_WRITE | VRING_DESC_F_NEXT,
                next: d1_idx as u16,
            },
            d1_idx,
            d1: VerifiedVirtqDesc {
                addr: buf_addr + hdr_len as u64,
                len: (VIRTIO_BUF_CAPACITY - hdr_len) as u32,
                flags: VRING_DESC_F_WRITE,
                next: 0,
            },
        })
    } else {
        Some(VerifiedDescPlan {
            count: 1,
            head: buf_idx as u16,
            d0_idx: buf_idx,
            d0: VerifiedVirtqDesc {
                addr: buf_addr,
                len: VIRTIO_BUF_CAPACITY as u32,
                flags: VRING_DESC_F_WRITE,
                next: 0,
            },
            d1_idx: 0,
            d1: VerifiedVirtqDesc {
                addr: 0,
                len: 0,
                flags: 0,
                next: 0,
            },
        })
    }
}

/// Build a verified TX descriptor plan (`H-VIRTIO-DESC`).
///
/// Guarantees device read-only (`VRING_DESC_F_WRITE == 0`) descriptors covering strictly
/// the initialized prefix `[tx_buf_base, tx_buf_base + hdr_len + frame_len)` inside
/// `[tx_buf_base, tx_buf_base + VIRTIO_BUF_CAPACITY)` with zero 64-bit address overflow.
#[inline]
pub fn build_tx_desc_plan(
    tx_buf_base: u64,
    qsize: usize,
    hdr_len: usize,
    chain_hdr: bool,
    frame_len: usize,
) -> (res: Option<VerifiedDescPlan>)
    ensures
        res.is_some() <==> (
            2 <= qsize && qsize <= VIRTIO_MAX_QUEUE_SIZE
            && VIRTIO_MIN_HDR_LEN <= hdr_len && hdr_len <= VIRTIO_MAX_HDR_LEN
            && 1 <= frame_len
            && hdr_len + frame_len <= VIRTIO_BUF_CAPACITY
            && tx_buf_base <= u64::MAX - (VIRTIO_BUF_CAPACITY as u64)
        ),
        match res {
            None => true,
            Some(plan) => {
                let total = (hdr_len as int) + (frame_len as int);
                let init_end = (tx_buf_base as int) + total;
                let buf_end = (tx_buf_base as int) + (VIRTIO_BUF_CAPACITY as int);
                &&& 1 <= plan.count && plan.count <= 2
                &&& plan.d0_idx == 0
                &&& plan.head == 0
                &&& plan.d0.len > 0
                &&& (plan.d0.flags & VRING_DESC_F_WRITE) == 0
                &&& plan.d0.addr as int == tx_buf_base as int
                &&& (plan.d0.addr as int) + (plan.d0.len as int) <= init_end
                &&& init_end <= buf_end
                &&& buf_end <= u64::MAX as int
                &&& if !chain_hdr {
                    &&& plan.count == 1
                    &&& plan.d0.flags == 0
                    &&& (plan.d0.flags & VRING_DESC_F_NEXT) == 0
                    &&& plan.d0.len as int == total
                    &&& plan.d0.next == 0
                } else {
                    &&& plan.count == 2
                    &&& plan.d1_idx == 1
                    &&& plan.d1_idx < qsize
                    &&& plan.d0.flags == VRING_DESC_F_NEXT
                    &&& (plan.d0.flags & VRING_DESC_F_NEXT) != 0
                    &&& plan.d0.next == 1
                    &&& plan.d0.len as int == hdr_len as int
                    &&& plan.d1.flags == 0
                    &&& (plan.d1.flags & VRING_DESC_F_WRITE) == 0
                    &&& (plan.d1.flags & VRING_DESC_F_NEXT) == 0
                    &&& plan.d1.next == 0
                    &&& plan.d1.addr as int == (tx_buf_base as int) + (hdr_len as int)
                    &&& plan.d1.len as int == frame_len as int
                    &&& (plan.d0.addr as int) + (plan.d0.len as int) == plan.d1.addr as int
                    &&& (plan.d1.addr as int) + (plan.d1.len as int) == init_end
                    &&& init_end <= buf_end
                    &&& buf_end <= u64::MAX as int
                }
            }
        },
{
    if qsize < 2
        || qsize > VIRTIO_MAX_QUEUE_SIZE
        || hdr_len < VIRTIO_MIN_HDR_LEN
        || hdr_len > VIRTIO_MAX_HDR_LEN
        || frame_len == 0
        || frame_len > VIRTIO_BUF_CAPACITY - hdr_len
        || tx_buf_base > u64::MAX - (VIRTIO_BUF_CAPACITY as u64)
    {
        return None;
    }
    proof {
        assert((VRING_DESC_F_NEXT & VRING_DESC_F_WRITE) == 0) by (bit_vector);
        assert((VRING_DESC_F_NEXT & VRING_DESC_F_NEXT) != 0) by (bit_vector);
        assert((0u16 & VRING_DESC_F_WRITE) == 0) by (bit_vector);
        assert((0u16 & VRING_DESC_F_NEXT) == 0) by (bit_vector);
    }
    if chain_hdr {
        Some(VerifiedDescPlan {
            count: 2,
            head: 0,
            d0_idx: 0,
            d0: VerifiedVirtqDesc {
                addr: tx_buf_base,
                len: hdr_len as u32,
                flags: VRING_DESC_F_NEXT,
                next: 1,
            },
            d1_idx: 1,
            d1: VerifiedVirtqDesc {
                addr: tx_buf_base + hdr_len as u64,
                len: frame_len as u32,
                flags: 0,
                next: 0,
            },
        })
    } else {
        Some(VerifiedDescPlan {
            count: 1,
            head: 0,
            d0_idx: 0,
            d0: VerifiedVirtqDesc {
                addr: tx_buf_base,
                len: (hdr_len + frame_len) as u32,
                flags: 0,
                next: 0,
            },
            d1_idx: 0,
            d1: VerifiedVirtqDesc {
                addr: 0,
                len: 0,
                flags: 0,
                next: 0,
            },
        })
    }
}

/// Build a verified multi-buffer TX descriptor plan (`H-VIRTIO-DESC`).
///
/// Guarantees device read-only (`VRING_DESC_F_WRITE == 0`) descriptors covering strictly
/// the initialized prefix `[slot_start, slot_start + hdr_len + frame_len)` inside slot
/// `buf_idx` of `[tx_pool_base, tx_pool_base + VIRTIO_TX_POOL_BYTES)` with zero 64-bit
/// address overflow.
#[inline]
pub fn build_tx_desc_plan_slot(
    tx_pool_base: u64,
    qsize: usize,
    hdr_len: usize,
    chain_hdr: bool,
    buf_idx: usize,
    frame_len: usize,
) -> (res: Option<VerifiedDescPlan>)
    ensures
        res.is_some() <==> (
            buf_idx < VIRTIO_NUM_TX_BUFFERS
            && 2 <= qsize && qsize <= VIRTIO_MAX_QUEUE_SIZE
            && VIRTIO_MIN_HDR_LEN <= hdr_len && hdr_len <= VIRTIO_MAX_HDR_LEN
            && 1 <= frame_len
            && hdr_len + frame_len <= VIRTIO_TX_BUF_CAPACITY
            && tx_pool_base <= u64::MAX - (VIRTIO_TX_POOL_BYTES as u64)
            && (if chain_hdr { 2 * buf_idx + 1 < qsize } else { buf_idx < qsize })
        ),
        match res {
            None => true,
            Some(plan) => {
                let slot_start =
                    (tx_pool_base as int) + (buf_idx as int) * (VIRTIO_TX_BUF_CAPACITY as int);
                let slot_end = slot_start + (VIRTIO_TX_BUF_CAPACITY as int);
                let pool_end = (tx_pool_base as int) + (VIRTIO_TX_POOL_BYTES as int);
                let total = (hdr_len as int) + (frame_len as int);
                let init_end = slot_start + total;
                &&& 1 <= plan.count && plan.count <= 2
                &&& plan.d0_idx < qsize
                &&& plan.head as usize == plan.d0_idx
                &&& plan.d0.len > 0
                &&& (plan.d0.flags & VRING_DESC_F_WRITE) == 0
                &&& slot_start >= tx_pool_base as int
                &&& slot_end <= pool_end
                &&& pool_end <= u64::MAX as int
                &&& plan.d0.addr as int == slot_start
                &&& (plan.d0.addr as int) + (plan.d0.len as int) <= init_end
                &&& init_end <= slot_end
                &&& slot_end <= u64::MAX as int
                &&& if !chain_hdr {
                    &&& plan.count == 1
                    &&& plan.d0_idx == buf_idx
                    &&& plan.d0.flags == 0
                    &&& (plan.d0.flags & VRING_DESC_F_NEXT) == 0
                    &&& plan.d0.len as int == total
                    &&& plan.d0.next == 0
                } else {
                    &&& plan.count == 2
                    &&& plan.d0_idx == 2 * buf_idx
                    &&& plan.d1_idx == plan.d0_idx + 1
                    &&& plan.d1_idx < qsize
                    &&& plan.d0.flags == VRING_DESC_F_NEXT
                    &&& (plan.d0.flags & VRING_DESC_F_NEXT) != 0
                    &&& plan.d0.next as usize == plan.d1_idx
                    &&& plan.d0.len as int == hdr_len as int
                    &&& plan.d1.flags == 0
                    &&& (plan.d1.flags & VRING_DESC_F_WRITE) == 0
                    &&& (plan.d1.flags & VRING_DESC_F_NEXT) == 0
                    &&& plan.d1.next == 0
                    &&& plan.d1.addr as int == slot_start + (hdr_len as int)
                    &&& plan.d1.len as int == frame_len as int
                    &&& (plan.d0.addr as int) + (plan.d0.len as int) == plan.d1.addr as int
                    &&& (plan.d1.addr as int) + (plan.d1.len as int) == init_end
                    &&& init_end <= slot_end
                    &&& slot_end <= u64::MAX as int
                }
            }
        },
{
    if buf_idx >= VIRTIO_NUM_TX_BUFFERS
        || qsize < 2
        || qsize > VIRTIO_MAX_QUEUE_SIZE
        || hdr_len < VIRTIO_MIN_HDR_LEN
        || hdr_len > VIRTIO_MAX_HDR_LEN
        || frame_len == 0
        || frame_len > VIRTIO_TX_BUF_CAPACITY - hdr_len
        || tx_pool_base > u64::MAX - (VIRTIO_TX_POOL_BYTES as u64)
    {
        return None;
    }
    if chain_hdr {
        if 2 * buf_idx + 1 >= qsize {
            return None;
        }
    } else if buf_idx >= qsize {
        return None;
    }
    let slot_off = (buf_idx * VIRTIO_TX_BUF_CAPACITY) as u64;
    let buf_addr = tx_pool_base + slot_off;
    proof {
        assert((VRING_DESC_F_NEXT & VRING_DESC_F_WRITE) == 0) by (bit_vector);
        assert((VRING_DESC_F_NEXT & VRING_DESC_F_NEXT) != 0) by (bit_vector);
        assert((0u16 & VRING_DESC_F_WRITE) == 0) by (bit_vector);
        assert((0u16 & VRING_DESC_F_NEXT) == 0) by (bit_vector);
    }
    if chain_hdr {
        let d0_idx = 2 * buf_idx;
        let d1_idx = d0_idx + 1;
        Some(VerifiedDescPlan {
            count: 2,
            head: d0_idx as u16,
            d0_idx,
            d0: VerifiedVirtqDesc {
                addr: buf_addr,
                len: hdr_len as u32,
                flags: VRING_DESC_F_NEXT,
                next: d1_idx as u16,
            },
            d1_idx,
            d1: VerifiedVirtqDesc {
                addr: buf_addr + hdr_len as u64,
                len: frame_len as u32,
                flags: 0,
                next: 0,
            },
        })
    } else {
        Some(VerifiedDescPlan {
            count: 1,
            head: buf_idx as u16,
            d0_idx: buf_idx,
            d0: VerifiedVirtqDesc {
                addr: buf_addr,
                len: (hdr_len + frame_len) as u32,
                flags: 0,
                next: 0,
            },
            d1_idx: 0,
            d1: VerifiedVirtqDesc {
                addr: 0,
                len: 0,
                flags: 0,
                next: 0,
            },
        })
    }
}

/// Validate a Modern Virtio 1.0 PCI MMIO vendor capability (`common_cfg = 1`, `notify_cfg = 2`,
/// `isr_cfg = 3`, `device_cfg = 4`), returning overflow-free `(addr, map_len)`.
#[inline]
pub fn validate_virtio_pci_mmio_cap(
    cfg_type: u8,
    pci_cap_len: u8,
    bar_base: u64,
    offset: u32,
    cap_len: u32,
    mult: u32,
) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() <==> (
            pci_cap_len >= 16
            && (bar_base as int) + (offset as int) <= u64::MAX as int
            && (bar_base as int) + (offset as int) >= 4096
            && (
                (cfg_type == 1
                    && ((((bar_base as int) + (offset as int)) as u64) & 0x3u64) == 0u64
                    && cap_len >= 0x38
                    && (bar_base as int) + (offset as int) + (spec_clamp_mmio_len(cap_len as usize) as int)
                        <= usize::MAX as int)
                || (cfg_type == 2
                    && pci_cap_len >= 20
                    && ((((bar_base as int) + (offset as int)) as u64) & 0xfffu64) == 0u64
                    && (mult & 0x1) == 0
                    && cap_len >= 2
                    && mult <= VIRTIO_MAX_NOTIFY_MULT
                    && (bar_base as int) + (offset as int) + (VIRTIO_NOTIFY_MAP_BYTES as int)
                        <= usize::MAX as int)
                || (cfg_type == 3
                    && cap_len >= 1
                    && (bar_base as int) + (offset as int) + (spec_clamp_mmio_len(cap_len as usize) as int)
                        <= usize::MAX as int)
                || (cfg_type == 4
                    && cap_len >= 6
                    && (bar_base as int) + (offset as int) + (spec_clamp_mmio_len(cap_len as usize) as int)
                        <= usize::MAX as int)
            )
        ),
        match res {
            None => true,
            Some((addr, map_len)) => {
                &&& addr as int == (bar_base as int) + (offset as int)
                &&& addr >= 4096
                &&& map_len >= 4096 && map_len <= 65_536
                &&& (addr as int) + (map_len as int) <= usize::MAX as int
                &&& (cfg_type == 1 || cfg_type == 2 || cfg_type == 3 || cfg_type == 4)
                &&& cfg_type == 1 ==> (
                    pci_cap_len >= 16
                    && ((addr as u64) & 0x3u64) == 0u64
                    && cap_len >= 0x38
                    && map_len == spec_clamp_mmio_len(cap_len as usize)
                )
                &&& cfg_type == 2 ==> (
                    pci_cap_len >= 20
                    && ((addr as u64) & 0xfffu64) == 0u64
                    && (mult & 0x1) == 0
                    && cap_len >= 2
                    && mult <= VIRTIO_MAX_NOTIFY_MULT
                    && map_len == VIRTIO_NOTIFY_MAP_BYTES
                )
                &&& cfg_type == 3 ==> (
                    pci_cap_len >= 16
                    && cap_len >= 1
                    && map_len == spec_clamp_mmio_len(cap_len as usize)
                )
                &&& cfg_type == 4 ==> (
                    pci_cap_len >= 16
                    && cap_len >= 6
                    && map_len == spec_clamp_mmio_len(cap_len as usize)
                )
            }
        },
{
    if pci_cap_len < 16 || bar_base > u64::MAX - (offset as u64) {
        return None;
    }
    let addr_u64 = bar_base + (offset as u64);
    let addr = addr_u64 as usize;
    if addr < 4096 {
        return None;
    }
    let clen = cap_len as usize;
    if cfg_type == 1 {
        let map_len = if clen < 4096 {
            4096
        } else if clen > 65_536 {
            65_536
        } else {
            clen
        };
        if (addr_u64 & 0x3u64) != 0 || cap_len < 0x38 || addr > usize::MAX - map_len {
            return None;
        }
        Some((addr, map_len))
    } else if cfg_type == 2 {
        if pci_cap_len < 20
            || (addr_u64 & 0xfffu64) != 0
            || (mult & 0x1) != 0
            || cap_len < 2
            || mult > VIRTIO_MAX_NOTIFY_MULT
            || addr > usize::MAX - VIRTIO_NOTIFY_MAP_BYTES
        {
            return None;
        }
        Some((addr, VIRTIO_NOTIFY_MAP_BYTES))
    } else if cfg_type == 3 {
        let map_len = if clen < 4096 {
            4096
        } else if clen > 65_536 {
            65_536
        } else {
            clen
        };
        if cap_len < 1 || addr > usize::MAX - map_len {
            return None;
        }
        Some((addr, map_len))
    } else if cfg_type == 4 {
        let map_len = if clen < 4096 {
            4096
        } else if clen > 65_536 {
            65_536
        } else {
            clen
        };
        if cap_len < 6 || addr > usize::MAX - map_len {
            return None;
        }
        Some((addr, map_len))
    } else {
        None
    }
}

pub open spec fn virtio_notify_limit(notify_cap_len: usize, notify_mapped_len: usize) -> int {
    if notify_cap_len < notify_mapped_len {
        notify_cap_len as int
    } else {
        notify_mapped_len as int
    }
}

/// Verified check that a Modern Virtio 1.0 PCI notify BAR mapping and RX/TX queue notification
/// offsets stay strictly within the mapped MMIO notify window and capability length.
pub fn validate_virtio_modern_notify(
    notify_base: usize,
    notify_cap_len: usize,
    notify_mapped_len: usize,
    notify_mult: u32,
    rx_notify_off: u16,
    tx_notify_off: u16,
) -> (ok: bool)
    ensures
        ok <==> (
            notify_base >= 4096
            && notify_mapped_len == VIRTIO_NOTIFY_MAP_BYTES
            && notify_cap_len >= 2
            && (notify_base as int) + (notify_mapped_len as int) <= usize::MAX as int
            && notify_mult <= VIRTIO_MAX_NOTIFY_MULT
            && (rx_notify_off as int) * (notify_mult as int) + 2
                <= virtio_notify_limit(notify_cap_len, notify_mapped_len)
            && (tx_notify_off as int) * (notify_mult as int) + 2
                <= virtio_notify_limit(notify_cap_len, notify_mapped_len)
        ),
{
    if notify_base < 4096
        || notify_mapped_len != VIRTIO_NOTIFY_MAP_BYTES
        || notify_cap_len < 2
        || notify_mult > VIRTIO_MAX_NOTIFY_MULT
    {
        return false;
    }
    if notify_base > usize::MAX - notify_mapped_len {
        return false;
    }
    let limit = if notify_cap_len < notify_mapped_len {
        notify_cap_len
    } else {
        notify_mapped_len
    };
    let rx_u = rx_notify_off as usize;
    let tx_u = tx_notify_off as usize;
    let mult_u = notify_mult as usize;
    proof {
        assert((rx_u as int) * (mult_u as int) <= 65_535 * 16) by (nonlinear_arith)
            requires
                0 <= rx_u <= 65_535,
                0 <= mult_u <= 16;
        assert((tx_u as int) * (mult_u as int) <= 65_535 * 16) by (nonlinear_arith)
            requires
                0 <= tx_u <= 65_535,
                0 <= mult_u <= 16;
    }
    let rx_off = rx_u * mult_u + 2;
    let tx_off = tx_u * mult_u + 2;
    rx_off <= limit && tx_off <= limit
}

// ---------------------------------------------------------------------------
// PCI MSI-X, Virtio-MQ / CTRL_VQ & Legacy BAR0 verified helpers (S1.5)
// ---------------------------------------------------------------------------

/// Specification of a valid PCI MSI-X capability table and PBA layout (PCIe Base Spec §6.8.2).
pub open spec fn spec_pci_msix_cap_valid(
    table_size: u16,
    table_bir: u8,
    table_offset: u32,
    table_bar_size: u64,
    pba_bir: u8,
    pba_offset: u32,
    pba_bar_size: u64,
) -> bool {
    let table_bytes = (table_size as int) * 16;
    let pba_qwords = ((table_size as int) + 63) / 64;
    let pba_bytes = pba_qwords * 8;
    &&& 1 <= table_size && table_size <= VIRTIO_MSIX_MAX_TABLE_SIZE
    &&& table_bir <= 5
    &&& pba_bir <= 5
    &&& (table_offset & 0x7u32) == 0u32
    &&& (pba_offset & 0x7u32) == 0u32
    &&& (table_offset as int) + table_bytes <= (table_bar_size as int)
    &&& (pba_offset as int) + pba_bytes <= (pba_bar_size as int)
}

/// Validate PCI MSI-X capability (`Cap ID 0x11`) parameters:
/// table size in `1..=2048`, BIRs in `0..=5`, 8-byte aligned offsets, and overflow-free
/// containment of the MSI-X table (`table_size * 16`) and PBA (`((table_size + 63) / 64) * 8`)
/// within their respective BAR sizes.
#[allow(clippy::manual_div_ceil)]
pub fn validate_pci_msix_cap(
    table_size: u16,
    table_bir: u8,
    table_offset: u32,
    table_bar_size: u64,
    pba_bir: u8,
    pba_offset: u32,
    pba_bar_size: u64,
) -> (ok: bool)
    ensures
        ok <==> spec_pci_msix_cap_valid(
            table_size,
            table_bir,
            table_offset,
            table_bar_size,
            pba_bir,
            pba_offset,
            pba_bar_size,
        ),
{
    if table_size < 1 || table_size > VIRTIO_MSIX_MAX_TABLE_SIZE {
        return false;
    }
    if table_bir > 5 || pba_bir > 5 {
        return false;
    }
    if (table_offset & 0x7u32) != 0 || (pba_offset & 0x7u32) != 0 {
        return false;
    }
    let table_bytes = (table_size as u64) * 16u64;
    let pba_qwords = ((table_size as u64) + 63u64) / 64u64;
    let pba_bytes = pba_qwords * 8u64;
    let table_end = (table_offset as u64) + table_bytes;
    let pba_end = (pba_offset as u64) + pba_bytes;
    table_end <= table_bar_size && pba_end <= pba_bar_size
}

/// Verified byte offset of MSI-X table entry `vec_idx` relative to its BAR base:
/// `table_offset + vec_idx * 16`, guaranteed 8-byte aligned, overflow-free, and within
/// `[table_offset, table_offset + table_size * 16)`.
#[inline]
pub fn msix_table_entry_offset(
    table_offset: u32,
    table_size: u16,
    vec_idx: u16,
) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (
            1 <= table_size && table_size <= VIRTIO_MSIX_MAX_TABLE_SIZE
            && vec_idx < table_size
            && (table_offset & 0x7u32) == 0u32
        ),
        match res {
            Some(off) => {
                &&& off == (table_offset as u64) + (vec_idx as u64) * 16u64
                &&& off + 16u64 <= (table_offset as u64) + (table_size as u64) * 16u64
                &&& off + 16u64 <= u64::MAX
                &&& (off & 0x7u64) == 0u64
            },
            None => true,
        },
{
    if table_size < 1
        || table_size > VIRTIO_MSIX_MAX_TABLE_SIZE
        || vec_idx >= table_size
        || (table_offset & 0x7u32) != 0
    {
        return None;
    }
    let base = table_offset as u64;
    let entry_off = (vec_idx as u64) * 16u64;
    let off = base + entry_off;
    proof {
        let v_u = vec_idx as u64;
        assert((mul(v_u, 16u64) & 0x7u64) == 0u64) by (bit_vector)
            requires
                v_u < 2048u64;
        assert((base & 0x7u64) == 0u64 && (entry_off & 0x7u64) == 0u64
            ==> (add(base, entry_off) & 0x7u64) == 0u64) by (bit_vector)
            requires
                base <= u32::MAX as u64,
                entry_off <= 2048u64 * 16u64;
    }
    Some(off)
}

/// Verified Virtio 1.2 §5.1.6.5.5 control virtqueue index.
///
/// MUST be passed the device's `max_virtqueue_pairs` (NOT `active_pairs`!):
/// returns `2 * max_virtqueue_pairs` when `VIRTIO_NET_F_MQ` is negotiated, or `2` otherwise.
#[inline]
pub fn virtio_net_ctrlq_idx(mq_negotiated: bool, max_virtqueue_pairs: u16) -> (idx: u16)
    requires
        1 <= max_virtqueue_pairs && max_virtqueue_pairs <= 0x7fffu16,
    ensures
        idx == (if mq_negotiated { (2 * (max_virtqueue_pairs as int)) } else { 2int }),
        2u16 <= idx && idx <= 0xfffeu16,
{
    if mq_negotiated {
        2u16 * max_virtqueue_pairs
    } else {
        2u16
    }
}

/// Verified `(rx_q_idx, tx_q_idx)` indices for Virtio-net queue pair `pair_idx`.
#[inline]
pub fn virtio_net_pair_queue_indices(pair_idx: u16) -> (qs: (u16, u16))
    requires
        pair_idx <= 0x7fffu16,
    ensures
        qs.0 == 2 * pair_idx,
        qs.1 == 2 * pair_idx + 1,
{
    (2u16 * pair_idx, 2u16 * pair_idx + 1u16)
}

/// Verified Legacy Virtio 0.9.5 BAR0 device-specific config offset:
/// `0x18` when MSI-X is enabled (4-byte config/queue MSI-X vector header precedes config),
/// or `0x14` when MSI-X is disabled.
/// Consequently `max_virtqueue_pairs` sits at `offset + 0x08` (`+0x20` with MSI-X, `+0x1C` without).
#[inline]
pub fn virtio_legacy_dev_cfg_offset(msix_enabled: bool) -> (off: u16)
    ensures
        off == (if msix_enabled { 0x18u16 } else { 0x14u16 }),
        off + 0x08u16 == (if msix_enabled { 0x20u16 } else { 0x1cu16 }),
{
    if msix_enabled {
        0x18u16
    } else {
        0x14u16
    }
}

/// Validate a Modern Virtio 1.0 PCI notify capability (`cfg_type == 2`) allowing
/// `notify_off_multiplier` up to `VIRTIO_MAX_NOTIFY_MULT_MQ` (`4096`) for cloud hypervisors
/// with page-isolated queue doorbells.
#[inline]
pub fn validate_virtio_pci_notify_cap_mq(
    pci_cap_len: u8,
    bar_base: u64,
    offset: u32,
    cap_len: u32,
    mult: u32,
) -> (res: Option<(u64, u32)>)
    ensures
        res.is_some() <==> (
            pci_cap_len >= 20
            && (bar_base as int) + (offset as int) <= u64::MAX as int
            && (bar_base as int) + (offset as int) >= 4096
            && ((((bar_base as int) + (offset as int)) as u64) & 0xfffu64) == 0u64
            && (mult & 0x1u32) == 0u32
            && mult <= VIRTIO_MAX_NOTIFY_MULT_MQ
            && cap_len >= 2
            && (bar_base as int) + (offset as int) + (cap_len as int) <= u64::MAX as int
        ),
        match res {
            None => true,
            Some((addr, clen)) => {
                &&& addr as int == (bar_base as int) + (offset as int)
                &&& clen == cap_len
                &&& (addr & 0xfffu64) == 0u64
                &&& addr >= 4096
                &&& clen >= 2
                &&& (addr as int) + (clen as int) <= u64::MAX as int
            },
        },
{
    if pci_cap_len < 20 || bar_base > u64::MAX - (offset as u64) {
        return None;
    }
    let addr = bar_base + (offset as u64);
    if addr < 4096
        || (addr & 0xfffu64) != 0
        || (mult & 0x1u32) != 0
        || mult > VIRTIO_MAX_NOTIFY_MULT_MQ
        || cap_len < 2
        || addr > u64::MAX - (cap_len as u64)
    {
        return None;
    }
    Some((addr, cap_len))
}

/// Split a Modern Virtio notify doorbell address for `queue_notify_off` into
/// `(page_pa, within_page_off)` where `page_pa` is 4 KiB-aligned and `within_page_off <= 4094`.
/// Supports arbitrary `notify_off_multiplier` (including `4096` across 129+ queues).
#[inline]
pub fn virtio_modern_notify_page_and_offset(
    notify_bar_phys: u64,
    queue_notify_off: u16,
    notify_mult: u32,
    cap_len: u32,
) -> (res: Option<(u64, u16)>)
    ensures
        res.is_some() <==> (
            notify_bar_phys >= 4096
            && (notify_bar_phys & 0xfffu64) == 0u64
            && notify_mult <= VIRTIO_MAX_NOTIFY_MULT_MQ
            && cap_len >= 2
            && (queue_notify_off as u64) * (notify_mult as u64) + 2u64 <= (cap_len as u64)
            && notify_bar_phys <= u64::MAX - (cap_len as u64)
            && ((((queue_notify_off as u64) * (notify_mult as u64)) as u64) & 0xfffu64) <= 4094u64
        ),
        match res {
            None => true,
            Some((page_pa, in_page_off)) => {
                &&& (page_pa & 0xfffu64) == 0u64
                &&& page_pa >= 4096
                &&& in_page_off <= 4094u16
                &&& page_pa + (in_page_off as u64)
                    == notify_bar_phys + (queue_notify_off as u64) * (notify_mult as u64)
                &&& page_pa + (in_page_off as u64) + 2u64 <= notify_bar_phys + (cap_len as u64)
            },
        },
{
    if notify_bar_phys < 4096
        || (notify_bar_phys & 0xfffu64) != 0
        || notify_mult > VIRTIO_MAX_NOTIFY_MULT_MQ
        || cap_len < 2
        || notify_bar_phys > u64::MAX - (cap_len as u64)
    {
        return None;
    }
    let q_u = queue_notify_off as u64;
    let m_u = notify_mult as u64;
    proof {
        assert((q_u as int) * (m_u as int) <= 65_535 * 4096) by (nonlinear_arith)
            requires
                0 <= q_u <= 65_535,
                0 <= m_u <= 4096;
    }
    let rel = q_u * m_u;
    if rel > (cap_len as u64) - 2u64 {
        return None;
    }
    let in_page = rel & 0xfffu64;
    if in_page > 4094u64 {
        return None;
    }
    let page_rel = rel & !0xfffu64;
    proof {
        assert((rel & !0xfffu64) <= rel) by (bit_vector);
    }
    let page_pa = notify_bar_phys + page_rel;
    proof {
        assert(rel == page_rel + in_page) by (bit_vector)
            requires
                page_rel == rel & !0xfffu64,
                in_page == rel & 0xfffu64;
        assert((add(notify_bar_phys, page_rel) & 0xfffu64) == 0u64) by (bit_vector)
            requires
                (notify_bar_phys & 0xfffu64) == 0u64,
                page_rel == rel & !0xfffu64,
                notify_bar_phys <= u64::MAX - (cap_len as u64),
                page_rel <= rel,
                rel <= (cap_len as u64) - 2u64;
    }
    Some((page_pa, in_page as u16))
}

pub const SG2_SLOT_COUNT: usize = 16;
pub const SG2_DESC_BASE: usize = 128;
pub const SG2_DESC_END: usize = 160;
pub const SG2_HDR_STRIDE: usize = 128;
pub const SG2_CT_STRIDE: usize = 16_384;
pub const MODERN_QUEUE_CAP: usize = 256;

/// Verified 2-descriptor scatter-gather TX plan (`d0`: inline Virtio+L2-L4 header,
/// `d1`: zero-copy ciphertext slice inside the peer's read-only `BuddyCtZone`).
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TxDescPlanSg2 {
    pub slot: usize,
    pub d0_idx: usize,
    pub d1_idx: usize,
    pub d0: VerifiedVirtqDesc,
    pub d1: VerifiedVirtqDesc,
}

/// Classification of a Virtio TX used-ring descriptor head ID under the bijective
/// `0..128` inline / `128..160` SG-2 partition of a 256-entry Modern TX virtqueue.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TxUsedKind {
    Inline(usize),
    Sg2(usize),
    Invalid,
}

/// Build a verified bijective `SG-2` scatter-gather TX descriptor pair for buddy slot `slot`.
///
/// Maps `slot in 0..16 <-> (d0 = 128 + 2*slot, d1 = 129 + 2*slot)` strictly inside
/// `[128, 160) ⊂ [0, 256)`, disjoint from inline TX descriptors `0..128` and from all
/// other SG-2 slots. Both descriptors are device-read-only (`VRING_DESC_F_WRITE == 0`)
/// and overflow-free within their respective DMA slices.
#[inline]
pub fn build_tx_desc_plan_sg2(
    slot: usize,
    sg_hdrs_dma_phys: u64,
    buddy_rx_ct_dma_phys: u64,
    hdr_len: u32,
    ct_len: u32,
) -> (res: Option<TxDescPlanSg2>)
    ensures
        res.is_some() <==> (
            slot < SG2_SLOT_COUNT
            && 1 <= hdr_len && (hdr_len as usize) <= SG2_HDR_STRIDE
            && 1 <= ct_len && (ct_len as usize) <= SG2_CT_STRIDE
            && sg_hdrs_dma_phys <= u64::MAX - ((SG2_SLOT_COUNT * SG2_HDR_STRIDE) as u64)
            && buddy_rx_ct_dma_phys <= u64::MAX - ((SG2_SLOT_COUNT * SG2_CT_STRIDE) as u64)
        ),
        match res {
            None => true,
            Some(plan) => {
                let hdr_slot_start =
                    (sg_hdrs_dma_phys as int) + (slot as int) * (SG2_HDR_STRIDE as int);
                let hdr_slot_end = hdr_slot_start + (SG2_HDR_STRIDE as int);
                let ct_slot_start =
                    (buddy_rx_ct_dma_phys as int) + (slot as int) * (SG2_CT_STRIDE as int);
                let ct_slot_end = ct_slot_start + (SG2_CT_STRIDE as int);
                &&& plan.slot == slot
                &&& plan.d0_idx == SG2_DESC_BASE + 2 * slot
                &&& plan.d1_idx == SG2_DESC_BASE + 2 * slot + 1
                &&& SG2_DESC_BASE <= plan.d0_idx && plan.d0_idx < SG2_DESC_END
                &&& SG2_DESC_BASE <= plan.d1_idx && plan.d1_idx < SG2_DESC_END
                &&& plan.d1_idx < MODERN_QUEUE_CAP
                &&& plan.d0_idx != plan.d1_idx
                &&& plan.d0.flags == VRING_DESC_F_NEXT
                &&& (plan.d0.flags & VRING_DESC_F_WRITE) == 0
                &&& (plan.d0.flags & VRING_DESC_F_NEXT) != 0
                &&& plan.d0.next as usize == plan.d1_idx
                &&& plan.d0.addr as int == hdr_slot_start
                &&& plan.d0.len == hdr_len
                &&& (plan.d0.addr as int) + (plan.d0.len as int) <= hdr_slot_end
                &&& hdr_slot_end
                    <= (sg_hdrs_dma_phys as int) + ((SG2_SLOT_COUNT * SG2_HDR_STRIDE) as int)
                &&& hdr_slot_end <= u64::MAX as int
                &&& plan.d1.flags == 0
                &&& (plan.d1.flags & VRING_DESC_F_WRITE) == 0
                &&& (plan.d1.flags & VRING_DESC_F_NEXT) == 0
                &&& plan.d1.next == 0
                &&& plan.d1.addr as int == ct_slot_start
                &&& plan.d1.len == ct_len
                &&& (plan.d1.addr as int) + (plan.d1.len as int) <= ct_slot_end
                &&& ct_slot_end
                    <= (buddy_rx_ct_dma_phys as int) + ((SG2_SLOT_COUNT * SG2_CT_STRIDE) as int)
                &&& ct_slot_end <= u64::MAX as int
            },
        },
{
    if slot >= SG2_SLOT_COUNT
        || hdr_len == 0
        || (hdr_len as usize) > SG2_HDR_STRIDE
        || ct_len == 0
        || (ct_len as usize) > SG2_CT_STRIDE
        || sg_hdrs_dma_phys > u64::MAX - ((SG2_SLOT_COUNT * SG2_HDR_STRIDE) as u64)
        || buddy_rx_ct_dma_phys > u64::MAX - ((SG2_SLOT_COUNT * SG2_CT_STRIDE) as u64)
    {
        return None;
    }
    let d0_idx = SG2_DESC_BASE + 2 * slot;
    let d1_idx = d0_idx + 1;
    let hdr_addr = sg_hdrs_dma_phys + (slot * SG2_HDR_STRIDE) as u64;
    let ct_addr = buddy_rx_ct_dma_phys + (slot * SG2_CT_STRIDE) as u64;
    proof {
        assert((VRING_DESC_F_NEXT & VRING_DESC_F_WRITE) == 0) by (bit_vector);
        assert((VRING_DESC_F_NEXT & VRING_DESC_F_NEXT) != 0) by (bit_vector);
        assert((0u16 & VRING_DESC_F_WRITE) == 0) by (bit_vector);
        assert((0u16 & VRING_DESC_F_NEXT) == 0) by (bit_vector);
    }
    Some(TxDescPlanSg2 {
        slot,
        d0_idx,
        d1_idx,
        d0: VerifiedVirtqDesc {
            addr: hdr_addr,
            len: hdr_len,
            flags: VRING_DESC_F_NEXT,
            next: d1_idx as u16,
        },
        d1: VerifiedVirtqDesc {
            addr: ct_addr,
            len: ct_len,
            flags: 0,
            next: 0,
        },
    })
}

/// Predicate identifying an inline `BUFFERS.tx[0..128]` descriptor index.
pub open spec fn spec_is_inline_tx_desc(id: usize) -> bool {
    id < SG2_DESC_BASE
}

/// Prove that the SG-2 descriptor pair `(128 + 2*s1, 129 + 2*s1)` lies in `[128, 160)`,
/// is disjoint from inline TX descriptors `[0, 128)`, and is pairwise disjoint from any
/// distinct peer slot `s2 != s1` in `[0, 16)`.
pub proof fn lemma_sg2_disjoint_from_inline_and_peers(s1: usize, s2: usize)
    requires
        s1 < SG2_SLOT_COUNT,
        s2 < SG2_SLOT_COUNT,
    ensures
        SG2_DESC_BASE <= SG2_DESC_BASE + 2 * s1,
        SG2_DESC_BASE + 2 * s1 < SG2_DESC_END,
        SG2_DESC_BASE <= SG2_DESC_BASE + 2 * s1 + 1,
        SG2_DESC_BASE + 2 * s1 + 1 < SG2_DESC_END,
        SG2_DESC_BASE + 2 * s1 + 1 < MODERN_QUEUE_CAP,
        SG2_DESC_BASE + 2 * s1 != SG2_DESC_BASE + 2 * s1 + 1,
        forall|inline_id: usize|
            #[trigger] spec_is_inline_tx_desc(inline_id) ==> (
                inline_id != SG2_DESC_BASE + 2 * s1
                && inline_id != SG2_DESC_BASE + 2 * s1 + 1
            ),
        s1 != s2 ==> (
            SG2_DESC_BASE + 2 * s1 != SG2_DESC_BASE + 2 * s2
            && SG2_DESC_BASE + 2 * s1 != SG2_DESC_BASE + 2 * s2 + 1
            && SG2_DESC_BASE + 2 * s1 + 1 != SG2_DESC_BASE + 2 * s2
            && SG2_DESC_BASE + 2 * s1 + 1 != SG2_DESC_BASE + 2 * s2 + 1
        ),
{
}

/// Classify a TX used-ring descriptor head ID returned by the device, rejecting
/// odd IDs in `[128, 160)` and all out-of-bounds IDs `>= 160`.
#[inline]
#[allow(clippy::manual_is_multiple_of)]
pub fn classify_tx_used_id(id: u32) -> (kind: TxUsedKind)
    ensures
        match kind {
            TxUsedKind::Inline(i) => (id as usize) < SG2_DESC_BASE && i == (id as usize),
            TxUsedKind::Sg2(s) => (
                SG2_DESC_BASE <= (id as usize)
                && (id as usize) < SG2_DESC_END
                && ((id as usize) - SG2_DESC_BASE) % 2 == 0
                && s == ((id as usize) - SG2_DESC_BASE) / 2
                && s < SG2_SLOT_COUNT
                && SG2_DESC_BASE + 2 * s == (id as usize)
            ),
            TxUsedKind::Invalid => (
                (id as usize) >= SG2_DESC_END
                || (SG2_DESC_BASE <= (id as usize)
                    && (id as usize) < SG2_DESC_END
                    && ((id as usize) - SG2_DESC_BASE) % 2 != 0)
            ),
        },
{
    if id < SG2_DESC_BASE as u32 {
        TxUsedKind::Inline(id as usize)
    } else if id < SG2_DESC_END as u32 {
        let rel = id - (SG2_DESC_BASE as u32);
        if rel % 2 == 0 {
            TxUsedKind::Sg2((rel / 2) as usize)
        } else {
            TxUsedKind::Invalid
        }
    } else {
        TxUsedKind::Invalid
    }
}

} // verus!
