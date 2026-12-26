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
pub const VIRTIO_NUM_RX_BUFFERS: usize = 32;
pub const VIRTIO_BUF_CAPACITY: usize = 2048;
pub const VIRTIO_RX_POOL_BYTES: usize = 65_536;
pub const VRING_DESC_F_NEXT: u16 = 1;
pub const VRING_DESC_F_WRITE: u16 = 2;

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

/// Validate a Modern Virtio 1.0 PCI MMIO vendor capability (`common_cfg = 1`, `notify_cfg = 2`,
/// `device_cfg = 4`), returning overflow-free `(addr, map_len)`.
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
                &&& (cfg_type == 1 || cfg_type == 2 || cfg_type == 4)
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

} // verus!
