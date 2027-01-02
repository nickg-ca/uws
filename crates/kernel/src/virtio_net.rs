//! Virtio network device driver (`virtio-net`), supporting both:
//! * Modern Virtio 1.0+ PCI (MMIO vendor capabilities), and
//! * Legacy / Transitional Virtio 0.9.5 PCI (I/O port BAR0, used by GCE `e2-micro`).
//!
//! All memory (virtqueues, RX buffers, TX buffer) is statically allocated in `.bss`:
//! there is no heap allocation at any point.

use core::ptr::{addr_of, addr_of_mut, read_volatile, write_volatile};
use core::sync::atomic::{Ordering, fence};

use uws_net::{
    MAX_TX_FRAME_LEN, SG2_CT_STRIDE, SG2_DESC_END, SG2_HDR_STRIDE, SG2_SLOT_COUNT, TCP_MIN_HDR_LEN,
    TX_OFFLOAD_CSUM, TX_OFFLOAD_TSO4, TX_OFFLOAD_TSO6, TxMeta, TxUsedKind, VIRTIO_BUF_CAPACITY,
    VIRTIO_MAX_HDR_LEN, VIRTIO_MAX_QUEUE_PAIRS, VIRTIO_MAX_QUEUE_SIZE, VIRTIO_MIN_HDR_LEN,
    VIRTIO_MSI_NO_VECTOR, VIRTIO_NET_CTRL_MQ, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, VIRTIO_NET_F_CSUM,
    VIRTIO_NET_F_CTRL_VQ, VIRTIO_NET_F_HOST_TSO4, VIRTIO_NET_F_HOST_TSO6, VIRTIO_NET_F_MQ,
    VIRTIO_NET_OK, VIRTIO_NOTIFY_MAP_BYTES, VIRTIO_NUM_RX_BUFFERS, VIRTIO_NUM_TX_BUFFERS,
    VIRTIO_QUEUE_MEM_BYTES, VIRTIO_RING_F_EVENT_IDX, VIRTIO_RX_POOL_BYTES, VIRTIO_TX_BUF_CAPACITY,
    VIRTIO_TX_POOL_BYTES, VRING_DESC_F_NEXT, VRING_DESC_F_WRITE, VerifiedVirtqDesc,
    build_gso_segment_from_superframe, build_rx_desc_plan, build_tx_desc_plan_sg2,
    build_tx_desc_plan_slot, classify_tx_used_id, compute_virtio_queue_offsets,
    msix_table_entry_offset, negotiate_tx_offloads, validate_virtio_hdr_len,
    validate_virtio_pci_mmio_cap, validate_virtio_pci_notify_cap_mq, validate_virtio_queue_layout,
    virtio_avail_ring_offsets, virtio_avail_used_event_offset, virtio_desc_byte_offset,
    virtio_legacy_dev_cfg_offset, virtio_modern_notify_page_and_offset, virtio_need_event,
    virtio_net_ctrlq_idx, virtio_net_pair_queue_indices, virtio_used_avail_event_offset,
    virtio_used_ring_offsets, write_virtio_tx_hdr,
};

use crate::arch::{inb, inl, inw, outb, outl, outw};
use crate::pci::{PciAddr, PciMsixCap, find_virtio_net};
use crate::println;

const MAX_QUEUE_SIZE: usize = VIRTIO_MAX_QUEUE_SIZE;
const MODERN_QUEUE_CAP: usize = 256;
const QUEUE_MEM_BYTES: usize = VIRTIO_QUEUE_MEM_BYTES;
const NUM_RX_BUFFERS: usize = VIRTIO_NUM_RX_BUFFERS;
const NUM_TX_BUFFERS: usize = VIRTIO_NUM_TX_BUFFERS;
const BUF_CAPACITY: usize = VIRTIO_BUF_CAPACITY;
const TX_BUF_CAPACITY: usize = VIRTIO_TX_BUF_CAPACITY;
const RX_NOTIFY_BATCH_THRESHOLD: u8 = 64;

// Virtio device status bits
const STATUS_ACKNOWLEDGE: u8 = 1;
const STATUS_DRIVER: u8 = 2;
const STATUS_DRIVER_OK: u8 = 4;
const STATUS_FEATURES_OK: u8 = 8;

// Feature bits (word 0)
const VIRTIO_NET_F_MAC: u32 = 1 << 5;
const VIRTIO_F_ANY_LAYOUT: u32 = 1 << 27;
// Feature bits (word 1, i.e. bit 32)
const VIRTIO_F_VERSION_1_HI: u32 = 1 << 0;

// Priority-Class-3 LAPIC IDT vectors (installed in `arch::init_timer_interrupt`).
const LAPIC_VEC_VIRTIO_QUEUE: u8 = 0x31;
const LAPIC_VEC_VIRTIO_CONFIG: u8 = 0x32;
const MSIX_VEC_CONFIG: u16 = 0;
const MSIX_VEC_QP0: u16 = 1;

type VirtqDesc = VerifiedVirtqDesc;

#[repr(C)]
#[derive(Clone, Copy)]
struct VirtqUsedElem {
    id: u32,
    len: u32,
}

/// 128 KiB per queue is enough for `MAX_QUEUE_SIZE = 4096` in both legacy
/// (contiguous PFN layout: 64 KiB desc + 12 KiB avail/pad + 36 KiB used)
/// and modern split-queue layouts.
#[repr(C, align(4096))]
struct QueueMem([u8; QUEUE_MEM_BYTES]);

#[repr(C, align(4096))]
struct PacketBuffers {
    rx: [[u8; BUF_CAPACITY]; NUM_RX_BUFFERS],
    tx: [[u8; TX_BUF_CAPACITY]; NUM_TX_BUFFERS],
}

#[repr(C, align(4096))]
struct DummyNotifyPage([u8; VIRTIO_NOTIFY_MAP_BYTES]);

static mut RX_QUEUE_MEM: QueueMem = QueueMem([0; QUEUE_MEM_BYTES]);
static mut TX_QUEUE_MEM: QueueMem = QueueMem([0; QUEUE_MEM_BYTES]);
/// Boot-only control virtqueue (`CTRL_VQ`) ring memory (never touched in `serve_loop`).
static mut CTRL_QUEUE_MEM: QueueMem = QueueMem([0; QUEUE_MEM_BYTES]);
/// Boot-only control virtqueue command/data/status buffer (never touched in `serve_loop`).
#[repr(C, align(16))]
struct CtrlCmdBuf {
    hdr: [u8; 2],
    data: [u8; 2],
    status: u8,
    _pad: [u8; 11],
}
static mut CTRL_CMD_BUF: CtrlCmdBuf = CtrlCmdBuf {
    hdr: [0; 2],
    data: [0; 2],
    status: 0xff,
    _pad: [0; 11],
};
#[repr(C, align(4096))]
struct SgTxHdrs([[u8; SG2_HDR_STRIDE]; SG2_SLOT_COUNT]);

static mut SG_TX_HDRS: SgTxHdrs = SgTxHdrs([[0; SG2_HDR_STRIDE]; SG2_SLOT_COUNT]);

static mut BUFFERS: PacketBuffers = PacketBuffers {
    rx: [[0; BUF_CAPACITY]; NUM_RX_BUFFERS],
    tx: [[0; TX_BUF_CAPACITY]; NUM_TX_BUFFERS],
};
/// Dedicated 4 KiB dummy page (`RW- | NX` in `.bss`, never written) backing `notify_base`
/// on `LegacyIo` boots so `LIVE_NIC + 0x10` satisfies M2/M3's 4 KiB `PtrInRegion` invariant
/// identically on both Modern MMIO and Legacy I/O boots.
static mut LEGACY_DUMMY_NOTIFY: DummyNotifyPage = DummyNotifyPage([0; VIRTIO_NOTIFY_MAP_BYTES]);
/// Dedicated 4 KiB read-only dummy page (`R-- | NX` in `.rdata`) backing `isr_base`
/// on `LegacyIo` boots so `LIVE_NIC + 0x18` satisfies M2/M3's 4 KiB `PtrInRegion` invariant
/// identically on both Modern MMIO and Legacy I/O boots.
static LEGACY_DUMMY_ISR: DummyNotifyPage = DummyNotifyPage([0; VIRTIO_NOTIFY_MAP_BYTES]);

// M3-B compile-time sink region pins — MUST match `crates/ct-contracts/src/secrecy_policy.rs`
// (`M3_SINK_REGIONS`).
const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(size_of::<QueueMem>() == 131_072);
    assert!(size_of::<PacketBuffers>() == 2_621_440);
    assert!(offset_of!(PacketBuffers, rx) == 0);
    assert!(offset_of!(PacketBuffers, tx) == 524_288);
    assert!(size_of::<[u8; BUF_CAPACITY]>() == 2_048);
    assert!(size_of::<[u8; TX_BUF_CAPACITY]>() == 16_384);
    assert!(size_of::<[[u8; BUF_CAPACITY]; NUM_RX_BUFFERS]>() == VIRTIO_RX_POOL_BYTES);
    assert!(size_of::<[[u8; TX_BUF_CAPACITY]; NUM_TX_BUFFERS]>() == VIRTIO_TX_POOL_BYTES);
    assert!(size_of::<VirtqDesc>() == 16);
    assert!(size_of::<SgTxHdrs>() == 4096);
    assert!(SG2_SLOT_COUNT * SG2_HDR_STRIDE == 2048);
    assert!(SG2_SLOT_COUNT * SG2_CT_STRIDE == 262_144);
};

#[repr(C)]
#[derive(Clone, Copy)]
struct Transport {
    is_modern: bool,
    chain_hdr: bool,
    io_base: u16,
    /// Within-page RX doorbell byte offset (`0..=4094`) on page 0 of `MMIO_NOTIFY_BASE`.
    rx_notify_off: u16,
    /// Within-page TX doorbell byte offset (`0..=4094`) on page 1 of `MMIO_NOTIFY_BASE`.
    tx_notify_off: u16,
    notify_mult: u32,
    irq_line: u8,
    tx_offload_flags: u8,
    isr_off: u16,
    notify_base: usize,
    isr_base: usize,
    /// Guest-physical base address of the RX packet DMA buffer pool.
    rx_dma_phys: u64,
    /// Guest-physical base address of the TX packet DMA buffer pool.
    tx_dma_phys: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct QueueState {
    base: usize,
    size: usize,
    avail_off: usize,
    used_off: usize,
    last_used_idx: u16,
    next_avail_idx: u16,
}

impl QueueState {
    const fn empty() -> Self {
        Self {
            base: 0,
            size: 0,
            avail_off: 0,
            used_off: 0,
            last_used_idx: 0,
            next_avail_idx: 0,
        }
    }

    fn from_mem(base: usize, size: usize) -> Option<Self> {
        let (avail_off, used_off) = compute_virtio_queue_offsets(size, 2)?;
        Some(Self {
            base,
            size,
            avail_off,
            used_off,
            last_used_idx: 0,
            next_avail_idx: 0,
        })
    }

    fn write_desc(&self, idx: usize, desc: VirtqDesc) {
        if idx >= self.size || self.size > VIRTIO_MAX_QUEUE_SIZE {
            return;
        }
        let off = virtio_desc_byte_offset(self.size, idx);
        let ptr = (self.base + off) as *mut VirtqDesc;
        // SAFETY: verified `off + 16 <= 16 * self.size <= VIRTIO_QUEUE_MEM_BYTES`, within `QueueMem`.
        unsafe { write_volatile(ptr, desc) };
    }

    fn push_avail_nofence(&mut self, desc_head: u16) -> bool {
        if !validate_virtio_queue_layout(self.size, self.avail_off, self.used_off, 1) {
            return false;
        }
        let (idx_off, ring_off) = virtio_avail_ring_offsets(
            self.size,
            self.avail_off,
            self.used_off,
            self.next_avail_idx,
        );
        let ring_ptr = (self.base + ring_off) as *mut u16;
        let idx_ptr = (self.base + idx_off) as *mut u16;
        // SAFETY: verified `idx_off + 2 <= used_off` and `ring_off + 2 <= used_off <= QUEUE_MEM_BYTES`.
        unsafe {
            write_volatile(ring_ptr, desc_head);
            fence(Ordering::Release);
            self.next_avail_idx = self.next_avail_idx.wrapping_add(1);
            write_volatile(idx_ptr, self.next_avail_idx);
        }
        true
    }

    fn push_avail(&mut self, desc_head: u16) {
        if self.push_avail_nofence(desc_head) {
            fence(Ordering::SeqCst);
        }
    }

    fn pop_used(&mut self) -> Option<VirtqUsedElem> {
        if !validate_virtio_queue_layout(self.size, self.avail_off, self.used_off, 1) {
            return None;
        }
        let (idx_off, elem_off) =
            virtio_used_ring_offsets(self.size, self.avail_off, self.used_off, self.last_used_idx);
        let idx_ptr = (self.base + idx_off) as *const u16;
        // SAFETY: verified `idx_off + 2 <= QUEUE_MEM_BYTES`.
        let used_idx = unsafe { read_volatile(idx_ptr) };
        if used_idx == self.last_used_idx {
            return None;
        }
        fence(Ordering::Acquire);
        let elem_ptr = (self.base + elem_off) as *const VirtqUsedElem;
        // SAFETY: verified `elem_off + 8 <= QUEUE_MEM_BYTES`.
        let elem = unsafe { read_volatile(elem_ptr) };
        self.last_used_idx = self.last_used_idx.wrapping_add(1);
        Some(elem)
    }

    #[inline(always)]
    fn has_used(&self) -> bool {
        if !validate_virtio_queue_layout(self.size, self.avail_off, self.used_off, 1) {
            return false;
        }
        let (idx_off, _) =
            virtio_used_ring_offsets(self.size, self.avail_off, self.used_off, self.last_used_idx);
        let idx_ptr = (self.base + idx_off) as *const u16;
        // SAFETY: verified `idx_off + 2 <= QUEUE_MEM_BYTES`.
        let used_idx = unsafe { read_volatile(idx_ptr) };
        used_idx != self.last_used_idx
    }

    #[inline(always)]
    fn write_used_event(&self, event_idx: u16) {
        if !validate_virtio_queue_layout(self.size, self.avail_off, self.used_off, 1) {
            return;
        }
        let off = virtio_avail_used_event_offset(self.size, self.avail_off, self.used_off);
        let ptr = (self.base + off) as *mut u16;
        // SAFETY: verified `off + 2 <= used_off <= VIRTIO_QUEUE_MEM_BYTES`, within `QueueMem`.
        unsafe { write_volatile(ptr, event_idx) };
    }

    #[inline(always)]
    fn read_avail_event(&self) -> Option<u16> {
        if !validate_virtio_queue_layout(self.size, self.avail_off, self.used_off, 1) {
            return None;
        }
        let off = virtio_used_avail_event_offset(self.size, self.avail_off, self.used_off);
        let ptr = (self.base + off) as *const u16;
        // SAFETY: verified `off + 2 <= VIRTIO_QUEUE_MEM_BYTES`, within `QueueMem`.
        Some(unsafe { read_volatile(ptr) })
    }

    #[inline(always)]
    fn pop_used_prechecked(
        &mut self,
        q_base: usize,
        q_size: usize,
        q_avail: usize,
        q_used: usize,
    ) -> Option<VirtqUsedElem> {
        let (idx_off, elem_off) =
            virtio_used_ring_offsets(q_size, q_avail, q_used, self.last_used_idx);
        let idx_ptr = (q_base + idx_off) as *const u16;
        // SAFETY: caller verified `validate_virtio_queue_layout(q_size, q_avail, q_used, 2)`,
        // and `virtio_used_ring_offsets` proved `idx_off + 2 <= QUEUE_MEM_BYTES`.
        let used_idx = unsafe { read_volatile(idx_ptr) };
        if used_idx == self.last_used_idx {
            return None;
        }
        fence(Ordering::Acquire);
        let elem_ptr = (q_base + elem_off) as *const VirtqUsedElem;
        // SAFETY: verified `elem_off + 8 <= QUEUE_MEM_BYTES`.
        let elem = unsafe { read_volatile(elem_ptr) };
        self.last_used_idx = self.last_used_idx.wrapping_add(1);
        Some(elem)
    }
}

/// Per-AP queue-pair configuration returned by [`VirtioNet::configure_ap_queue_pair`] for S1.6.
#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
pub struct ApQueueConfig {
    pub pair_idx: u16,
    pub rx_q_idx: u16,
    pub tx_q_idx: u16,
    pub rx_q_size: usize,
    pub rx_avail_off: usize,
    pub rx_used_off: usize,
    pub tx_q_size: usize,
    pub tx_avail_off: usize,
    pub tx_used_off: usize,
    pub rx_notify_page_pa: u64,
    pub tx_notify_page_pa: u64,
    pub rx_notify_off: u16,
    pub tx_notify_off: u16,
    pub rx_dma_phys: u64,
    pub tx_dma_phys: u64,
    pub msix_vec: u16,
}

#[repr(C)]
pub struct VirtioNet {
    transport: Transport,
    hdr_len: usize,
    rxq: QueueState,
    txq: QueueState,
    pub mac: [u8; 6],
    tx_next_slot: u8,
    tx_in_flight: u8,
    rx_notify_pending: u8,
    tx_notify_pending: u8,
    event_idx_enabled: u8,
    _pad_93: u8,
    tx_last_notified: u16,
    queue_pair_idx: u16,
    tx_in_use: [u8; NUM_TX_BUFFERS],
    // --- Boot-only / MQ / MSI-X metadata (never touched in `serve_loop`) ---
    ctrlq: QueueState,
    common_cfg: usize,
    notify_bar_phys: u64,
    ctrlq_notify_addr: usize,
    msix_table_vaddr: usize,
    notify_cap_len: u32,
    max_virtqueue_pairs: u16,
    ctrlq_idx: u16,
    msix_table_size: u16,
    active_pairs: u16,
    msix_enabled: bool,
    mq_negotiated: bool,
    ctrlq_ready: bool,
    _pad_16f: u8,
    pci_bus: u8,
    pci_dev: u8,
    pci_func: u8,
    msix_cap_ptr: u8,
    _pad_end: [u8; 4],
    // --- Stage 2 SG-2 zero-copy buddy TX state (offset 0x178..0x190) ---
    sg_hdrs_dma_phys: u64,
    buddy_rx_ct_dma_phys: u64,
    sg_tx_enabled: u8,
    _sg_pad0: u8,
    sg2_in_flight: u16,
    sg2_reclaimed_pending: u16,
    _sg_pad1: [u8; 2],
}

// M2/M3 `LIVE_NIC` layout pins — MUST match `crates/ct-contracts/src/steady_state.rs` (`NIC_STRUCT_LEN`
// and `RegionValInv` offsets on `nic_ro_hdr` / `nic_ro_txq`).
const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(size_of::<Transport>() == 0x30);
    assert!(offset_of!(Transport, rx_notify_off) == 0x04);
    assert!(offset_of!(Transport, tx_notify_off) == 0x06);
    assert!(offset_of!(Transport, notify_mult) == 0x08);
    assert!(offset_of!(Transport, irq_line) == 0x0c);
    assert!(offset_of!(Transport, tx_offload_flags) == 0x0d);
    assert!(offset_of!(Transport, isr_off) == 0x0e);
    assert!(offset_of!(Transport, notify_base) == 0x10);
    assert!(offset_of!(Transport, isr_base) == 0x18);
    assert!(offset_of!(Transport, rx_dma_phys) == 0x20);
    assert!(offset_of!(Transport, tx_dma_phys) == 0x28);
    assert!(size_of::<QueueState>() == 0x28);
    assert!(offset_of!(QueueState, base) == 0x00);
    assert!(offset_of!(QueueState, size) == 0x08);
    assert!(offset_of!(QueueState, avail_off) == 0x10);
    assert!(offset_of!(QueueState, used_off) == 0x18);
    assert!(offset_of!(QueueState, last_used_idx) == 0x20);
    assert!(offset_of!(QueueState, next_avail_idx) == 0x22);
    assert!(size_of::<VirtioNet>() == 0x190);
    assert!(offset_of!(VirtioNet, transport) == 0x00);
    assert!(offset_of!(VirtioNet, hdr_len) == 0x30);
    assert!(offset_of!(VirtioNet, rxq) == 0x38);
    assert!(offset_of!(VirtioNet, txq) == 0x60);
    assert!(offset_of!(VirtioNet, mac) == 0x88);
    assert!(offset_of!(VirtioNet, tx_next_slot) == 0x8e);
    assert!(offset_of!(VirtioNet, tx_in_flight) == 0x8f);
    assert!(offset_of!(VirtioNet, rx_notify_pending) == 0x90);
    assert!(offset_of!(VirtioNet, tx_notify_pending) == 0x91);
    assert!(offset_of!(VirtioNet, event_idx_enabled) == 0x92);
    assert!(offset_of!(VirtioNet, tx_last_notified) == 0x94);
    assert!(offset_of!(VirtioNet, tx_in_use) == 0x98);
    assert!(offset_of!(VirtioNet, ctrlq) == 0x118);
    assert!(offset_of!(VirtioNet, sg_hdrs_dma_phys) == 0x178);
    assert!(offset_of!(VirtioNet, buddy_rx_ct_dma_phys) == 0x180);
    assert!(offset_of!(VirtioNet, sg_tx_enabled) == 0x188);
    assert!(offset_of!(VirtioNet, sg2_in_flight) == 0x18a);
    assert!(offset_of!(VirtioNet, sg2_reclaimed_pending) == 0x18c);
};

/// Unaligned volatile 64-bit load from DMA-shared memory (`mov {out}, qword ptr [{ptr}]`).
/// Avoids Rust UB from `core::ptr::read_volatile::<u64>` when `hdr_len` is 10 or 12 bytes
/// (2-byte aligned, not 8-byte aligned).
#[inline(always)]
unsafe fn read_volatile_u64_unaligned(src: *const u8) -> u64 {
    let val: u64;
    // SAFETY: caller guarantees `src..src + 8` is mapped readable DMA memory.
    unsafe {
        core::arch::asm!(
            "mov {out}, qword ptr [{ptr}]",
            ptr = in(reg) src,
            out = out(reg) val,
            options(nostack, preserves_flags)
        );
    }
    val
}

fn read_pci_irq_line(pci: PciAddr) -> u8 {
    let pin = pci.read_u8(0x3d);
    let line = pci.read_u8(0x3c);
    if pin != 0 && (1..=15).contains(&line) {
        line
    } else {
        0
    }
}

impl VirtioNet {
    /// Return the negotiated TX hardware offload bitmask (`TX_OFFLOAD_{CSUM,TSO4,TSO6}`).
    #[inline]
    pub fn tx_offload_flags(&self) -> u8 {
        self.transport.tx_offload_flags
    }

    fn log_tx_offloads(offloads: u8) {
        if (offloads & TX_OFFLOAD_CSUM) == 0 {
            println!("uws: virtio-net TX offloads=sw");
        } else {
            println!(
                "uws: virtio-net TX offloads=csum",
                if (offloads & TX_OFFLOAD_TSO4) != 0 {
                    "+tso4"
                } else {
                    ""
                },
                if (offloads & TX_OFFLOAD_TSO6) != 0 {
                    "+tso6"
                } else {
                    ""
                }
            );
        }
    }

    /// Return the active notify page virtual base address (must equal `mmu::MMIO_NOTIFY_BASE`).
    #[inline]
    pub fn notify_base(&self) -> usize {
        self.transport.notify_base
    }

    /// Return the active ISR status page virtual base address (must equal `mmu::MMIO_ISR_BASE`).
    #[inline]
    pub fn isr_base(&self) -> usize {
        self.transport.isr_base
    }

    /// Scrub all `VIRTIO_RX_POOL_BYTES` (`524_288` B) of `BUFFERS.rx` once at the
    /// `boot_phase -> serve_loop` handoff so no stale boot-phase DMA bytes can survive
    /// into steady-state serving.
    #[inline(never)]
    pub fn scrub_rx_buffers() {
        // SAFETY: called once at the single-threaded `boot_phase -> serve_loop` boundary.
        unsafe {
            let rx_ptr = addr_of_mut!(BUFFERS.rx).cast::<u8>();
            let mut i = 0usize;
            while i < VIRTIO_RX_POOL_BYTES {
                write_volatile(rx_ptr.add(i), 0);
                i += 1;
            }
        }
        core::sync::atomic::compiler_fence(Ordering::SeqCst);
    }

    /// Return the negotiated maximum virtqueue pair count advertised by the device (clamped to `1..=64`).
    #[inline]
    pub fn max_virtqueue_pairs(&self) -> u16 {
        self.max_virtqueue_pairs
    }

    /// Return `true` iff PCI MSI-X interrupts are enabled for this device.
    #[inline]
    pub fn msix_enabled(&self) -> bool {
        self.msix_enabled
    }

    /// Return `true` iff `VIRTIO_NET_F_MQ` was negotiated.
    #[inline]
    pub fn mq_negotiated(&self) -> bool {
        self.mq_negotiated
    }

    /// Return `true` iff this device uses Modern Virtio 1.0 MMIO transport.
    #[inline]
    pub fn is_modern(&self) -> bool {
        self.transport.is_modern
    }

    /// Return the physical address of the `.rdata` `LEGACY_DUMMY_ISR` 4 KiB page.
    #[inline]
    pub fn legacy_dummy_isr_pa() -> u64 {
        addr_of!(LEGACY_DUMMY_ISR) as u64
    }

    /// Return the fixed VMA of the 4 KiB `SG_TX_HDRS` DMA buffer page in `.bss`.
    #[inline]
    pub fn sg_tx_hdrs_vma() -> u64 {
        addr_of!(SG_TX_HDRS) as u64
    }

    /// Return `true` iff `SG-2` zero-copy buddy TX is enabled on this handle.
    #[inline]
    pub fn sg_tx_enabled(&self) -> bool {
        self.sg_tx_enabled != 0
    }

    /// Return `true` iff this AP handle has no hardware Virtio-MQ queue pair (idle/helper AP).
    #[inline]
    #[allow(dead_code)]
    pub fn is_idle_ap(&self) -> bool {
        self.queue_pair_idx == 0 && self.active_pairs == 0
    }

    /// Enable Stage 2 `SG-2` zero-copy TX when the Modern TX ring has `>= SG2_DESC_END` (`160`)
    /// descriptors and both guest-physical DMA bases are non-zero.
    pub fn enable_buddy_sg2(&mut self, sg_hdrs_dma_phys: u64, buddy_rx_ct_dma_phys: u64) {
        self.sg_hdrs_dma_phys = sg_hdrs_dma_phys;
        self.buddy_rx_ct_dma_phys = buddy_rx_ct_dma_phys;
        let ok = self.transport.is_modern
            && !self.transport.chain_hdr
            && self.txq.size >= SG2_DESC_END
            && sg_hdrs_dma_phys != 0
            && buddy_rx_ct_dma_phys != 0
            && sg_hdrs_dma_phys <= u64::MAX - (SG2_SLOT_COUNT * SG2_HDR_STRIDE) as u64
            && buddy_rx_ct_dma_phys <= u64::MAX - (SG2_SLOT_COUNT * SG2_CT_STRIDE) as u64;
        self.sg_tx_enabled = ok as u8;
        self.sg2_in_flight = 0;
        self.sg2_reclaimed_pending = 0;
    }

    /// Return the fixed VMAs of the 4 DMA buffer regions in `.bss`.
    #[inline]
    pub fn dma_vmas() -> (u64, u64, u64, u64) {
        // SAFETY: taking raw addresses of static `.bss` DMA regions (no reference created).
        unsafe {
            (
                addr_of!(RX_QUEUE_MEM) as u64,
                addr_of!(TX_QUEUE_MEM) as u64,
                addr_of!(BUFFERS.rx) as u64,
                addr_of!(BUFFERS.tx) as u64,
            )
        }
    }

    /// Boot-only helper for S1.6: patch a cloned `VirtioNet` handle for an AP owning hardware
    /// Virtio-MQ queue pair `cfg.pair_idx` (`>= 1`).
    pub fn apply_ap_queue_config(&mut self, cfg: &ApQueueConfig) {
        self.transport.rx_notify_off = cfg.rx_notify_off;
        self.transport.tx_notify_off = cfg.tx_notify_off;
        self.transport.notify_base = uws_mmu::MMIO_NOTIFY_BASE;
        self.transport.isr_base = uws_mmu::MMIO_ISR_BASE;
        self.transport.rx_dma_phys = cfg.rx_dma_phys;
        self.transport.tx_dma_phys = cfg.tx_dma_phys;
        self.rxq = QueueState {
            base: addr_of!(RX_QUEUE_MEM) as usize,
            size: cfg.rx_q_size,
            avail_off: cfg.rx_avail_off,
            used_off: cfg.rx_used_off,
            last_used_idx: 0,
            next_avail_idx: 0,
        };
        self.txq = QueueState {
            base: addr_of!(TX_QUEUE_MEM) as usize,
            size: cfg.tx_q_size,
            avail_off: cfg.tx_avail_off,
            used_off: cfg.tx_used_off,
            last_used_idx: 0,
            next_avail_idx: 0,
        };
        self.tx_next_slot = 0;
        self.tx_in_flight = 0;
        self.rx_notify_pending = 0;
        self.tx_notify_pending = 0;
        self.tx_last_notified = 0;
        self.queue_pair_idx = cfg.pair_idx;
        self.tx_in_use = [0; NUM_TX_BUFFERS];
        self.ctrlq = QueueState::empty();
        self.ctrlq_ready = false;
        self.active_pairs = 1; // signals AP owns a live hardware MQ pair
        self.sg_hdrs_dma_phys = 0;
        self.buddy_rx_ct_dma_phys = 0;
        self.sg_tx_enabled = 0;
        self.sg2_in_flight = 0;
        self.sg2_reclaimed_pending = 0;
    }

    /// Boot-only helper for S1.6: configure a cloned `VirtioNet` handle for an online AP
    /// running on a single-queue NIC (`c >= active_pairs`), backed by private zeroed rings and
    /// private dummy notify/ISR pages so it never touches Core 0's NIC or I/O ports while
    /// satisfying every M2/M3 `LIVE_NIC` `RegionValInv`.
    pub fn configure_idle_ap(&mut self, rx_dma_phys: u64, tx_dma_phys: u64) {
        self.transport.is_modern = true;
        self.transport.chain_hdr = false;
        self.transport.io_base = 0;
        self.transport.rx_notify_off = 0;
        self.transport.tx_notify_off = 0;
        self.transport.notify_mult = 0;
        self.transport.isr_off = 0;
        self.transport.notify_base = uws_mmu::MMIO_NOTIFY_BASE;
        self.transport.isr_base = uws_mmu::MMIO_ISR_BASE;
        self.transport.rx_dma_phys = rx_dma_phys;
        self.transport.tx_dma_phys = tx_dma_phys;
        let rxq = QueueState::from_mem(addr_of!(RX_QUEUE_MEM) as usize, MODERN_QUEUE_CAP)
            .unwrap_or_else(QueueState::empty);
        let txq = QueueState::from_mem(addr_of!(TX_QUEUE_MEM) as usize, MODERN_QUEUE_CAP)
            .unwrap_or_else(QueueState::empty);
        self.rxq = rxq;
        self.txq = txq;
        self.tx_next_slot = 0;
        self.tx_in_flight = 0;
        self.rx_notify_pending = 0;
        self.tx_notify_pending = 0;
        self.event_idx_enabled = 0;
        self.tx_last_notified = 0;
        self.queue_pair_idx = 0;
        self.tx_in_use = [0; NUM_TX_BUFFERS];
        self.ctrlq = QueueState::empty();
        self.ctrlq_ready = false;
        self.active_pairs = 0; // signals AP has no hardware MQ pair (idle/helper AP)
        self.sg_hdrs_dma_phys = 0;
        self.buddy_rx_ct_dma_phys = 0;
        self.sg_tx_enabled = 0;
        self.sg2_in_flight = 0;
        self.sg2_reclaimed_pending = 0;
    }

    /// Return `true` iff this AP's `VirtioNet` owns an active hardware Virtio-MQ queue pair.
    #[inline]
    pub fn is_active_mq_ap(&self) -> bool {
        self.queue_pair_idx > 0 && self.active_pairs > 0
    }

    /// Boot-only AP helper: populate this AP's hardware RX descriptor ring before Core 0
    /// activates `active_pairs` via `VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET`.
    pub fn populate_ap_rx_ring(&mut self) {
        if self.is_active_mq_ap() {
            self.populate_rx_ring();
        }
    }

    /// Return the Virtio control virtqueue index (`2 * raw_max_virtqueue_pairs` when MQ is
    /// negotiated per Virtio 1.2 §5.1.6.5.5, else `2`).
    #[inline]
    pub fn ctrlq_idx(&self) -> u16 {
        self.ctrlq_idx
    }

    /// Discover and initialize the PCI `virtio-net` device.
    pub fn init(bsp_apic_id: u32) -> Option<Self> {
        let (pci, device_id) = find_virtio_net()?;
        pci.enable_bus_master();
        let irq_line = read_pci_irq_line(pci);
        println!(
            "uws: virtio-net at PCI ",
            crate::serial::Hex02(pci.bus),
            ":",
            crate::serial::Hex02(pci.dev),
            ".",
            pci.func,
            " (device ",
            crate::serial::Hex04(device_id),
            ", irq=",
            irq_line,
            ")"
        );

        // Prefer Modern Virtio 1.0 MMIO when PCI vendor capabilities are present;
        // do not fall back to legacy if modern capabilities or layout checks fail.
        match find_modern_caps(pci) {
            ModernCapsProbe::Valid(caps) => {
                Self::init_modern_with_caps(pci, caps, irq_line, bsp_apic_id)
            }
            ModernCapsProbe::Invalid => {
                println!("uws: virtio-net modern PCI capabilities failed layout validation");
                None
            }
            ModernCapsProbe::None => Self::init_legacy(pci, irq_line, bsp_apic_id),
        }
    }

    fn init_legacy(pci: PciAddr, irq_line: u8, bsp_apic_id: u32) -> Option<Self> {
        let raw_bar0 = pci.read_u32(0x10);
        let Some(io_base) = pci.bar_io_base(0) else {
            println!(
                "uws: virtio-net legacy BAR0 not I/O (",
                crate::serial::Hex(raw_bar0 as u64),
                ")"
            );
            return None;
        };
        // 1. Reset device.
        outb(io_base + 0x12, 0);
        // 2. Acknowledge + Driver.
        outb(io_base + 0x12, STATUS_ACKNOWLEDGE | STATUS_DRIVER);
        // 3. Negotiate features (including CTRL_VQ + MQ when offered; MQ requires CTRL_VQ).
        let dev_features = inl(io_base);
        let tx_offload_flags = negotiate_tx_offloads(dev_features);
        let mut offload_feature_bits = 0u32;
        if (tx_offload_flags & TX_OFFLOAD_CSUM) != 0 {
            offload_feature_bits |= VIRTIO_NET_F_CSUM;
            if (tx_offload_flags & TX_OFFLOAD_TSO4) != 0 {
                offload_feature_bits |= VIRTIO_NET_F_HOST_TSO4;
            }
            if (tx_offload_flags & TX_OFFLOAD_TSO6) != 0 {
                offload_feature_bits |= VIRTIO_NET_F_HOST_TSO6;
            }
        }
        let offer_ctrl_vq = (dev_features & VIRTIO_NET_F_CTRL_VQ) != 0;
        let offer_mq = offer_ctrl_vq && (dev_features & VIRTIO_NET_F_MQ) != 0;
        let mut mq_feature_bits = 0u32;
        if offer_ctrl_vq {
            mq_feature_bits |= VIRTIO_NET_F_CTRL_VQ;
            if offer_mq {
                mq_feature_bits |= VIRTIO_NET_F_MQ;
            }
        }
        let guest_features = dev_features
            & (VIRTIO_NET_F_MAC
                | VIRTIO_F_ANY_LAYOUT
                | VIRTIO_RING_F_EVENT_IDX
                | offload_feature_bits
                | mq_feature_bits);
        outl(io_base + 0x04, guest_features);
        let chain_hdr = (guest_features & VIRTIO_F_ANY_LAYOUT) == 0;
        let event_idx_enabled = ((guest_features & VIRTIO_RING_F_EVENT_IDX) != 0) as u8;
        let ctrl_vq_negotiated = (guest_features & VIRTIO_NET_F_CTRL_VQ) != 0;
        let mut mq_negotiated = (guest_features & VIRTIO_NET_F_MQ) != 0;

        // 3b. Attempt PCI MSI-X BEFORE reading Legacy BAR0 device config (since MSI-X shifts
        // device-specific config from +0x14 to +0x18!).
        let mut msix_info: Option<(PciMsixCap, usize)> = None;
        if let Some((cap, table_vaddr)) = setup_msix_for_boot(pci, bsp_apic_id) {
            outw(io_base + 0x14, MSIX_VEC_CONFIG);
            if inw(io_base + 0x14) == MSIX_VEC_CONFIG {
                msix_info = Some((cap, table_vaddr));
            } else {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
        }
        let msix_enabled = msix_info.is_some();
        let dev_cfg_off = virtio_legacy_dev_cfg_offset(msix_enabled);

        let mut mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        if (dev_features & VIRTIO_NET_F_MAC) != 0 {
            for (i, b) in mac.iter_mut().enumerate() {
                *b = inb(io_base + dev_cfg_off + i as u16);
            }
        }

        let mut raw_max_pairs = 1u16;
        if mq_negotiated {
            let advertised = inw(io_base + dev_cfg_off + 0x08);
            if (1..=0x7fff).contains(&advertised) {
                raw_max_pairs = advertised;
            } else {
                mq_negotiated = false;
            }
        }
        let ctrlq_idx = virtio_net_ctrlq_idx(mq_negotiated, raw_max_pairs);
        let max_virtqueue_pairs = raw_max_pairs.clamp(1, VIRTIO_MAX_QUEUE_PAIRS);

        // 4. Configure RX queue (0) and TX queue (1).
        let rx_base = addr_of_mut!(RX_QUEUE_MEM) as u64;
        let tx_base = addr_of_mut!(TX_QUEUE_MEM) as u64;
        let qp0_vec = if msix_enabled {
            MSIX_VEC_QP0
        } else {
            VIRTIO_MSI_NO_VECTOR
        };
        let Some(rxq) = Self::setup_legacy_queue(io_base, 0, rx_base, rx_base, qp0_vec, true)
        else {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            outb(io_base + 0x12, 0);
            return None;
        };
        let Some(txq) = Self::setup_legacy_queue(io_base, 1, tx_base, tx_base, qp0_vec, true)
        else {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            outb(io_base + 0x12, 0);
            return None;
        };

        // 4b. Optionally configure CTRL_VQ (non-fatal if absent/unsupported).
        let (ctrlq, ctrlq_ready) = if ctrl_vq_negotiated {
            let ctrl_base = addr_of_mut!(CTRL_QUEUE_MEM) as u64;
            match Self::setup_legacy_queue(
                io_base,
                ctrlq_idx,
                ctrl_base,
                ctrl_base,
                VIRTIO_MSI_NO_VECTOR,
                true,
            ) {
                Some(q) => (q, true),
                None => (QueueState::empty(), false),
            }
        } else {
            (QueueState::empty(), false)
        };

        let hdr_len = VIRTIO_MIN_HDR_LEN;
        let min_size = 2usize;
        if !validate_virtio_hdr_len(hdr_len)
            || !rxq.size.is_power_of_two()
            || !txq.size.is_power_of_two()
            || !validate_virtio_queue_layout(rxq.size, rxq.avail_off, rxq.used_off, min_size)
            || !validate_virtio_queue_layout(txq.size, txq.avail_off, txq.used_off, min_size)
            || rxq.base != addr_of!(RX_QUEUE_MEM) as usize
            || txq.base != addr_of!(TX_QUEUE_MEM) as usize
        {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            outb(io_base + 0x12, 0);
            println!(
                "uws: virtio-net legacy layout validation failed (qsize ",
                rxq.size, "/", txq.size, ", chain_hdr=", chain_hdr as u8, ")"
            );
            return None;
        }

        // 5. Driver OK.
        outb(
            io_base + 0x12,
            STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_DRIVER_OK,
        );
        println!(
            "uws: virtio-net initialized (legacy I/O ",
            crate::serial::Hex(io_base as u64),
            ", features ",
            crate::serial::Hex(dev_features as u64),
            ", qsize ",
            rxq.size,
            "/",
            txq.size,
            ", msix=",
            msix_enabled as u8,
            ")"
        );
        Self::log_tx_offloads(tx_offload_flags);

        let notify_base = crate::mmu::map_notify_page_fixed(
            addr_of!(LEGACY_DUMMY_NOTIFY) as usize,
            VIRTIO_NOTIFY_MAP_BYTES,
            false,
        );
        let isr_base = crate::mmu::map_isr_page_fixed(
            addr_of!(LEGACY_DUMMY_ISR) as usize,
            VIRTIO_NOTIFY_MAP_BYTES,
            false,
        );
        // SAFETY: taking raw base addresses of static `.bss` DMA pools (no reference created).
        let rx_dma_phys = unsafe { addr_of!(BUFFERS.rx) as u64 };
        let tx_dma_phys = unsafe { addr_of!(BUFFERS.tx) as u64 };
        let (msix_cap_ptr, msix_table_size, msix_table_vaddr) = match msix_info {
            Some((cap, tv)) => (cap.cap_ptr, cap.table_size, tv),
            None => (0, 0, 0),
        };
        let mut nic = Self {
            transport: Transport {
                is_modern: false,
                chain_hdr,
                io_base,
                rx_notify_off: 0,
                tx_notify_off: 0,
                notify_mult: 0,
                irq_line,
                tx_offload_flags,
                isr_off: 0,
                notify_base,
                isr_base,
                rx_dma_phys,
                tx_dma_phys,
            },
            hdr_len,
            rxq,
            txq,
            mac,
            tx_next_slot: 0,
            tx_in_flight: 0,
            rx_notify_pending: 0,
            tx_notify_pending: 0,
            event_idx_enabled,
            _pad_93: 0,
            tx_last_notified: 0,
            queue_pair_idx: 0,
            tx_in_use: [0; NUM_TX_BUFFERS],
            ctrlq,
            common_cfg: 0,
            notify_bar_phys: 0,
            ctrlq_notify_addr: 0,
            msix_table_vaddr,
            notify_cap_len: 0,
            max_virtqueue_pairs,
            ctrlq_idx,
            msix_table_size,
            active_pairs: 1,
            msix_enabled,
            mq_negotiated,
            ctrlq_ready,
            _pad_16f: 0,
            pci_bus: pci.bus,
            pci_dev: pci.dev,
            pci_func: pci.func,
            msix_cap_ptr,
            _pad_end: [0; 4],
            sg_hdrs_dma_phys: 0,
            buddy_rx_ct_dma_phys: 0,
            sg_tx_enabled: 0,
            _sg_pad0: 0,
            sg2_in_flight: 0,
            sg2_reclaimed_pending: 0,
            _sg_pad1: [0; 2],
        };
        nic.ack_isr();
        nic.populate_rx_ring();
        Some(nic)
    }

    fn setup_legacy_queue(
        io_base: u16,
        q_idx: u16,
        q_vma: u64,
        q_phys: u64,
        msix_vec: u16,
        zero_mem: bool,
    ) -> Option<QueueState> {
        outw(io_base + 0x0e, q_idx);
        let qsize = inw(io_base + 0x0c) as usize;
        if !(2..=MAX_QUEUE_SIZE).contains(&qsize) || !qsize.is_power_of_two() {
            println!(
                "uws: virtio-net legacy queue ",
                q_idx, " unsupported size ", qsize, " (max ", MAX_QUEUE_SIZE, ")"
            );
            return None;
        }
        let q = QueueState::from_mem(q_vma as usize, qsize)?;
        if zero_mem {
            // SAFETY: caller guarantees `q_vma` points to a mapped 128 KiB `QueueMem` buffer.
            unsafe { core::ptr::write_bytes(q_vma as *mut u8, 0, QUEUE_MEM_BYTES) };
        }
        outl(io_base + 0x08, (q_phys >> 12) as u32);
        if msix_vec != VIRTIO_MSI_NO_VECTOR {
            outw(io_base + 0x16, msix_vec);
            if inw(io_base + 0x16) != msix_vec {
                return None;
            }
        }
        Some(q)
    }

    fn init_modern_with_caps(
        pci: PciAddr,
        caps: ModernCaps,
        irq_line: u8,
        bsp_apic_id: u32,
    ) -> Option<Self> {
        let common = caps.common_cfg;

        // 1. Reset device and wait for status == 0 (bounded spin to fail closed on hung device).
        mmio_write_u8(common + 0x14, 0);
        let mut reset_spins: u32 = 0;
        while mmio_read_u8(common + 0x14) != 0 {
            if reset_spins >= 1_000_000 {
                println!("uws: virtio-net modern reset timed out");
                return None;
            }
            reset_spins += 1;
            crate::arch::pause();
        }

        // 2. Acknowledge + Driver.
        mmio_write_u8(common + 0x14, STATUS_ACKNOWLEDGE);
        mmio_write_u8(common + 0x14, STATUS_ACKNOWLEDGE | STATUS_DRIVER);

        // 3. Negotiate features: word 0 (MAC + CSUM/TSO4/TSO6 + CTRL_VQ/MQ) + word 1 (VERSION_1).
        mmio_write_u32(common, 0);
        let dev_f0 = mmio_read_u32(common + 0x04);
        mmio_write_u32(common, 1);
        let dev_f1 = mmio_read_u32(common + 0x04);
        if (dev_f1 & VIRTIO_F_VERSION_1_HI) == 0 {
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern device missing VIRTIO_F_VERSION_1");
            return None;
        }
        let tx_offload_flags = negotiate_tx_offloads(dev_f0);
        let mut offload_feature_bits = 0u32;
        if (tx_offload_flags & TX_OFFLOAD_CSUM) != 0 {
            offload_feature_bits |= VIRTIO_NET_F_CSUM;
            if (tx_offload_flags & TX_OFFLOAD_TSO4) != 0 {
                offload_feature_bits |= VIRTIO_NET_F_HOST_TSO4;
            }
            if (tx_offload_flags & TX_OFFLOAD_TSO6) != 0 {
                offload_feature_bits |= VIRTIO_NET_F_HOST_TSO6;
            }
        }
        let offer_ctrl_vq = (dev_f0 & VIRTIO_NET_F_CTRL_VQ) != 0;
        let offer_mq = offer_ctrl_vq && (dev_f0 & VIRTIO_NET_F_MQ) != 0;
        let mut mq_feature_bits = 0u32;
        if offer_ctrl_vq {
            mq_feature_bits |= VIRTIO_NET_F_CTRL_VQ;
            if offer_mq {
                mq_feature_bits |= VIRTIO_NET_F_MQ;
            }
        }
        let guest_f0 = dev_f0
            & (VIRTIO_NET_F_MAC | VIRTIO_RING_F_EVENT_IDX | offload_feature_bits | mq_feature_bits);
        let event_idx_enabled = ((guest_f0 & VIRTIO_RING_F_EVENT_IDX) != 0) as u8;
        let ctrl_vq_negotiated = (guest_f0 & VIRTIO_NET_F_CTRL_VQ) != 0;
        let mut mq_negotiated = (guest_f0 & VIRTIO_NET_F_MQ) != 0;
        mmio_write_u32(common + 0x08, 0);
        mmio_write_u32(common + 0x0c, guest_f0);
        mmio_write_u32(common + 0x08, 1);
        mmio_write_u32(common + 0x0c, VIRTIO_F_VERSION_1_HI);

        let status = STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_FEATURES_OK;
        mmio_write_u8(common + 0x14, status);
        if (mmio_read_u8(common + 0x14) & STATUS_FEATURES_OK) == 0 {
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern device rejected FEATURES_OK");
            return None;
        }

        let mut mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        if (dev_f0 & VIRTIO_NET_F_MAC) != 0 && caps.device_cfg != 0 {
            for (i, b) in mac.iter_mut().enumerate() {
                *b = mmio_read_u8(caps.device_cfg + i);
            }
        }

        let mut raw_max_pairs = 1u16;
        if mq_negotiated {
            if caps.device_cfg != 0 && caps.device_cfg_cap_len >= 10 {
                let advertised = mmio_read_u16(caps.device_cfg + 0x08);
                if (1..=0x7fff).contains(&advertised) {
                    raw_max_pairs = advertised;
                } else {
                    mq_negotiated = false;
                }
            } else {
                mq_negotiated = false;
            }
        }
        let ctrlq_idx = virtio_net_ctrlq_idx(mq_negotiated, raw_max_pairs);
        let max_virtqueue_pairs = raw_max_pairs.clamp(1, VIRTIO_MAX_QUEUE_PAIRS);

        // 3b. Attempt PCI MSI-X setup before configuring queues.
        let mut msix_info: Option<(PciMsixCap, usize)> = None;
        if let Some((cap, table_vaddr)) = setup_msix_for_boot(pci, bsp_apic_id) {
            mmio_write_u16(common + 0x10, MSIX_VEC_CONFIG);
            if mmio_read_u16(common + 0x10) == MSIX_VEC_CONFIG {
                msix_info = Some((cap, table_vaddr));
            } else {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
        }
        let msix_enabled = msix_info.is_some();
        let qp0_vec = if msix_enabled {
            MSIX_VEC_QP0
        } else {
            VIRTIO_MSI_NO_VECTOR
        };

        // 4. Configure RX queue (0) and TX queue (1).
        let rx_base = addr_of_mut!(RX_QUEUE_MEM) as u64;
        let tx_base = addr_of_mut!(TX_QUEUE_MEM) as u64;
        let Some((rxq, rx_q_notify_off)) =
            Self::setup_modern_queue(common, 0, rx_base, rx_base, qp0_vec, true)
        else {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern RX queue setup failed");
            return None;
        };
        let Some((txq, tx_q_notify_off)) =
            Self::setup_modern_queue(common, 1, tx_base, tx_base, qp0_vec, true)
        else {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern TX queue setup failed");
            return None;
        };

        // Split queue 0 (RX) and queue 1 (TX) doorbells into (page_pa, within_page_off < 4096)
        // supporting arbitrary `notify_off_multiplier` up to 4096 across 129+ queues.
        let Some((rx_notify_page_pa, rx_notify_off)) = virtio_modern_notify_page_and_offset(
            caps.notify_bar_phys,
            rx_q_notify_off,
            caps.notify_mult,
            caps.notify_cap_len,
        ) else {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern RX notify doorbell out of bounds");
            return None;
        };
        let Some((tx_notify_page_pa, tx_notify_off)) = virtio_modern_notify_page_and_offset(
            caps.notify_bar_phys,
            tx_q_notify_off,
            caps.notify_mult,
            caps.notify_cap_len,
        ) else {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern TX notify doorbell out of bounds");
            return None;
        };

        let map_notify_len = if rx_notify_page_pa == tx_notify_page_pa {
            uws_mmu::PAGE_SIZE
        } else if tx_notify_page_pa == rx_notify_page_pa.saturating_add(uws_mmu::PAGE_SIZE as u64) {
            uws_mmu::MMIO_NOTIFY_LEN
        } else {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern RX/TX notify pages non-adjacent");
            return None;
        };
        let notify_base =
            crate::mmu::map_notify_page_fixed(rx_notify_page_pa as usize, map_notify_len, true);

        // 4b. Optionally configure CTRL_VQ (non-fatal if unsupported).
        let (ctrlq, ctrlq_ready, ctrlq_notify_addr) = if ctrl_vq_negotiated {
            let ctrl_base = addr_of_mut!(CTRL_QUEUE_MEM) as u64;
            match Self::setup_modern_queue(
                common,
                ctrlq_idx,
                ctrl_base,
                ctrl_base,
                VIRTIO_MSI_NO_VECTOR,
                true,
            ) {
                Some((q, ctrl_q_notify_off)) => {
                    match virtio_modern_notify_page_and_offset(
                        caps.notify_bar_phys,
                        ctrl_q_notify_off,
                        caps.notify_mult,
                        caps.notify_cap_len,
                    ) {
                        Some((c_page_pa, c_off)) => {
                            crate::mmu::map_mmio(c_page_pa as usize, uws_mmu::PAGE_SIZE);
                            (q, true, (c_page_pa as usize) + (c_off as usize))
                        }
                        None => (QueueState::empty(), false, 0),
                    }
                }
                None => (QueueState::empty(), false, 0),
            }
        } else {
            (QueueState::empty(), false, 0)
        };

        let hdr_len = VIRTIO_MAX_HDR_LEN;
        if !validate_virtio_hdr_len(hdr_len)
            || !rxq.size.is_power_of_two()
            || !txq.size.is_power_of_two()
            || !validate_virtio_queue_layout(rxq.size, rxq.avail_off, rxq.used_off, 2)
            || !validate_virtio_queue_layout(txq.size, txq.avail_off, txq.used_off, 2)
            || rx_notify_off > (uws_mmu::PAGE_SIZE as u16) - 2
            || tx_notify_off > (uws_mmu::PAGE_SIZE as u16) - 2
            || rxq.base != addr_of!(RX_QUEUE_MEM) as usize
            || txq.base != addr_of!(TX_QUEUE_MEM) as usize
        {
            if let Some((cap, _)) = msix_info {
                pci.set_msix_control(cap.cap_ptr, false, false);
                pci.enable_intx();
            }
            mmio_write_u8(common + 0x14, 0);
            println!(
                "uws: virtio-net modern layout validation failed (qsize ",
                rxq.size, "/", txq.size, ", notify_mult=", caps.notify_mult, ")"
            );
            return None;
        }

        // 5. Driver OK.
        mmio_write_u8(common + 0x14, status | STATUS_DRIVER_OK);
        println!(
            "uws: virtio-net initialized (modern MMIO, features ",
            crate::serial::Hex(dev_f0 as u64),
            "/",
            crate::serial::Hex(dev_f1 as u64),
            ", qsize ",
            rxq.size,
            "/",
            txq.size,
            ", notify_mult=",
            caps.notify_mult,
            ", msix=",
            msix_enabled as u8,
            ")"
        );
        Self::log_tx_offloads(tx_offload_flags);

        // SAFETY: taking raw base addresses of static `.bss` DMA pools (no reference created).
        let rx_dma_phys = unsafe { addr_of!(BUFFERS.rx) as u64 };
        let tx_dma_phys = unsafe { addr_of!(BUFFERS.tx) as u64 };
        let (msix_cap_ptr, msix_table_size, msix_table_vaddr) = match msix_info {
            Some((cap, tv)) => (cap.cap_ptr, cap.table_size, tv),
            None => (0, 0, 0),
        };
        let mut nic = Self {
            transport: Transport {
                is_modern: true,
                chain_hdr: false,
                io_base: 0,
                rx_notify_off,
                tx_notify_off,
                notify_mult: caps.notify_mult,
                irq_line,
                tx_offload_flags,
                isr_off: caps.isr_off,
                notify_base,
                isr_base: caps.isr_base,
                rx_dma_phys,
                tx_dma_phys,
            },
            hdr_len,
            rxq,
            txq,
            mac,
            tx_next_slot: 0,
            tx_in_flight: 0,
            rx_notify_pending: 0,
            tx_notify_pending: 0,
            event_idx_enabled,
            _pad_93: 0,
            tx_last_notified: 0,
            queue_pair_idx: 0,
            tx_in_use: [0; NUM_TX_BUFFERS],
            ctrlq,
            common_cfg: common,
            notify_bar_phys: caps.notify_bar_phys,
            ctrlq_notify_addr,
            msix_table_vaddr,
            notify_cap_len: caps.notify_cap_len,
            max_virtqueue_pairs,
            ctrlq_idx,
            msix_table_size,
            active_pairs: 1,
            msix_enabled,
            mq_negotiated,
            ctrlq_ready,
            _pad_16f: 0,
            pci_bus: pci.bus,
            pci_dev: pci.dev,
            pci_func: pci.func,
            msix_cap_ptr,
            _pad_end: [0; 4],
            sg_hdrs_dma_phys: 0,
            buddy_rx_ct_dma_phys: 0,
            sg_tx_enabled: 0,
            _sg_pad0: 0,
            sg2_in_flight: 0,
            sg2_reclaimed_pending: 0,
            _sg_pad1: [0; 2],
        };
        nic.ack_isr();
        nic.populate_rx_ring();
        Some(nic)
    }

    fn setup_modern_queue(
        common: usize,
        q_idx: u16,
        q_vma: u64,
        q_phys: u64,
        msix_vec: u16,
        zero_mem: bool,
    ) -> Option<(QueueState, u16)> {
        mmio_write_u16(common + 0x16, q_idx);
        let max_size = mmio_read_u16(common + 0x18) as usize;
        if max_size < 2 || !max_size.is_power_of_two() {
            return None;
        }
        let qsize = max_size.min(MODERN_QUEUE_CAP);
        if qsize < 2 || !qsize.is_power_of_two() {
            return None;
        }
        let q = QueueState::from_mem(q_vma as usize, qsize)?;
        mmio_write_u16(common + 0x18, qsize as u16);
        if zero_mem {
            // SAFETY: caller guarantees `q_vma` points to a mapped 128 KiB `QueueMem` buffer.
            unsafe { core::ptr::write_bytes(q_vma as *mut u8, 0, QUEUE_MEM_BYTES) };
        }
        let desc_addr = q_phys;
        let avail_addr = q_phys.checked_add(q.avail_off as u64)?;
        let used_addr = q_phys.checked_add(q.used_off as u64)?;
        mmio_write_u32(common + 0x20, desc_addr as u32);
        mmio_write_u32(common + 0x24, (desc_addr >> 32) as u32);
        mmio_write_u32(common + 0x28, avail_addr as u32);
        mmio_write_u32(common + 0x2c, (avail_addr >> 32) as u32);
        mmio_write_u32(common + 0x30, used_addr as u32);
        mmio_write_u32(common + 0x34, (used_addr >> 32) as u32);
        if msix_vec != VIRTIO_MSI_NO_VECTOR {
            mmio_write_u16(common + 0x1a, msix_vec);
            if mmio_read_u16(common + 0x1a) != msix_vec {
                return None;
            }
        }
        let notify_off = mmio_read_u16(common + 0x1e);
        mmio_write_u16(common + 0x1c, 1); // queue_enable = 1
        Some((q, notify_off))
    }

    fn notify_queue(&self, q_idx: u16) {
        let hw_q_idx = self.queue_pair_idx.wrapping_mul(2).wrapping_add(q_idx & 1);
        if !self.transport.is_modern {
            outw(self.transport.io_base + 0x10, hw_q_idx);
        } else {
            let (page_base, off) = if (q_idx & 1) == 0 {
                (
                    self.transport.notify_base,
                    self.transport.rx_notify_off as usize,
                )
            } else {
                (
                    self.transport.notify_base + uws_mmu::PAGE_SIZE,
                    self.transport.tx_notify_off as usize,
                )
            };
            if off <= uws_mmu::PAGE_SIZE - 2 {
                mmio_write_u16(page_base + off, hw_q_idx);
            }
        }
    }

    /// Boot-only helper: submit `VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET` over `CTRL_VQ` and poll
    /// synchronously for `VIRTIO_NET_OK (0)`. Never called in steady-state `serve_loop`.
    #[allow(dead_code)]
    pub fn set_mq_pairs(&mut self, active_pairs: u16) -> bool {
        if !self.mq_negotiated
            || !self.ctrlq_ready
            || active_pairs == 0
            || active_pairs > self.max_virtqueue_pairs
            || self.ctrlq.size < 4
        {
            return false;
        }
        // SAFETY: single-threaded boot initialization; `CTRL_CMD_BUF` is dedicated to `CTRL_VQ`.
        unsafe {
            let cmd = &mut *addr_of_mut!(CTRL_CMD_BUF);
            cmd.hdr[0] = VIRTIO_NET_CTRL_MQ;
            cmd.hdr[1] = VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET;
            cmd.data = active_pairs.to_le_bytes();
            write_volatile(&mut cmd.status, 0xff);
            let hdr_addr = addr_of!(cmd.hdr) as u64;
            let data_addr = addr_of!(cmd.data) as u64;
            let status_addr = addr_of!(cmd.status) as u64;
            self.ctrlq.write_desc(
                0,
                VirtqDesc {
                    addr: hdr_addr,
                    len: 2,
                    flags: VRING_DESC_F_NEXT,
                    next: 1,
                },
            );
            self.ctrlq.write_desc(
                1,
                VirtqDesc {
                    addr: data_addr,
                    len: 2,
                    flags: VRING_DESC_F_NEXT,
                    next: 2,
                },
            );
            self.ctrlq.write_desc(
                2,
                VirtqDesc {
                    addr: status_addr,
                    len: 1,
                    flags: VRING_DESC_F_WRITE,
                    next: 0,
                },
            );
            self.ctrlq.push_avail(0);
            if !self.transport.is_modern {
                outw(self.transport.io_base + 0x10, self.ctrlq_idx);
            } else if self.ctrlq_notify_addr != 0 {
                mmio_write_u16(self.ctrlq_notify_addr, self.ctrlq_idx);
            } else {
                return false;
            }
            for _ in 0..1_000_000u32 {
                if self.ctrlq.pop_used().is_some() {
                    let st = read_volatile(&cmd.status);
                    if st == VIRTIO_NET_OK {
                        self.active_pairs = active_pairs;
                        return true;
                    }
                    return false;
                }
                crate::arch::pause();
            }
        }
        false
    }

    /// Boot-only helper for S1.6: configure hardware virtqueue pair `(2*pair_idx, 2*pair_idx + 1)`
    /// with the AP's private guest-physical ring and DMA buffer bases and optional MSI-X routing
    /// targeting `apic_id` on vector `0x31`.
    #[allow(dead_code)]
    pub fn configure_ap_queue_pair(
        &mut self,
        pair_idx: u16,
        apic_id: u32,
        rxq_phys: u64,
        txq_phys: u64,
        rx_dma_phys: u64,
        tx_dma_phys: u64,
    ) -> Option<ApQueueConfig> {
        if pair_idx == 0 || pair_idx >= self.max_virtqueue_pairs {
            return None;
        }
        let (rx_q_idx, tx_q_idx) = virtio_net_pair_queue_indices(pair_idx);
        let msix_vec = if self.msix_enabled && self.msix_table_vaddr != 0 {
            let v = pair_idx.checked_add(1)?;
            if v >= self.msix_table_size {
                return None;
            }
            if !write_msix_table_entry(
                self.msix_table_vaddr,
                self.msix_table_size,
                v,
                apic_id,
                LAPIC_VEC_VIRTIO_QUEUE,
            ) {
                return None;
            }
            v
        } else {
            VIRTIO_MSI_NO_VECTOR
        };

        if !self.transport.is_modern {
            let rxq = Self::setup_legacy_queue(
                self.transport.io_base,
                rx_q_idx,
                rxq_phys,
                rxq_phys,
                msix_vec,
                false,
            )?;
            let txq = Self::setup_legacy_queue(
                self.transport.io_base,
                tx_q_idx,
                txq_phys,
                txq_phys,
                msix_vec,
                false,
            )?;
            Some(ApQueueConfig {
                pair_idx,
                rx_q_idx,
                tx_q_idx,
                rx_q_size: rxq.size,
                rx_avail_off: rxq.avail_off,
                rx_used_off: rxq.used_off,
                tx_q_size: txq.size,
                tx_avail_off: txq.avail_off,
                tx_used_off: txq.used_off,
                rx_notify_page_pa: 0,
                tx_notify_page_pa: 0,
                rx_notify_off: 0,
                tx_notify_off: 0,
                rx_dma_phys,
                tx_dma_phys,
                msix_vec,
            })
        } else {
            let (rxq, rx_q_notify_off) = Self::setup_modern_queue(
                self.common_cfg,
                rx_q_idx,
                rxq_phys,
                rxq_phys,
                msix_vec,
                false,
            )?;
            let (txq, tx_q_notify_off) = Self::setup_modern_queue(
                self.common_cfg,
                tx_q_idx,
                txq_phys,
                txq_phys,
                msix_vec,
                false,
            )?;
            let (rx_notify_page_pa, rx_notify_off) = virtio_modern_notify_page_and_offset(
                self.notify_bar_phys,
                rx_q_notify_off,
                self.transport.notify_mult,
                self.notify_cap_len,
            )?;
            let (tx_notify_page_pa, tx_notify_off) = virtio_modern_notify_page_and_offset(
                self.notify_bar_phys,
                tx_q_notify_off,
                self.transport.notify_mult,
                self.notify_cap_len,
            )?;
            Some(ApQueueConfig {
                pair_idx,
                rx_q_idx,
                tx_q_idx,
                rx_q_size: rxq.size,
                rx_avail_off: rxq.avail_off,
                rx_used_off: rxq.used_off,
                tx_q_size: txq.size,
                tx_avail_off: txq.avail_off,
                tx_used_off: txq.used_off,
                rx_notify_page_pa,
                tx_notify_page_pa,
                rx_notify_off,
                tx_notify_off,
                rx_dma_phys,
                tx_dma_phys,
                msix_vec,
            })
        }
    }

    #[inline(always)]
    fn rx_ring_cap(&self) -> usize {
        let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
        let max_by_q = if chain_hdr {
            self.rxq.size / 2
        } else {
            self.rxq.size
        };
        NUM_RX_BUFFERS.min(max_by_q)
    }

    #[inline(always)]
    fn tx_ring_cap(&self) -> usize {
        let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
        let max_by_q = if chain_hdr {
            self.txq.size / 2
        } else {
            self.txq.size
        };
        NUM_TX_BUFFERS.min(max_by_q)
    }

    #[inline(always)]
    fn ack_isr(&self) {
        if !self.transport.is_modern {
            let _ = inb(self.transport.io_base + 0x13);
        } else if (self.transport.isr_off as usize) < VIRTIO_NOTIFY_MAP_BYTES {
            let _ = mmio_read_u8(self.transport.isr_base + (self.transport.isr_off as usize));
        }
    }

    /// Flush any deferred RX descriptor ring notification doorbell.
    #[inline(never)]
    pub fn flush_rx_notify(&mut self) {
        if self.rx_notify_pending != 0 {
            self.rx_notify_pending = 0;
            self.notify_queue(0);
        }
    }

    /// Flush any deferred TX descriptor ring notification doorbell.
    #[inline(never)]
    pub fn flush_tx(&mut self) {
        if self.tx_notify_pending != 0 {
            self.tx_notify_pending = 0;
            let new_idx = self.txq.next_avail_idx;
            let should_notify = if self.event_idx_enabled != 0 {
                // `push_avail()` already executed `fence(Ordering::SeqCst)` after updating
                // `avail.idx`; avoid emitting a second `lock or [rsp], 0` in zero-frame leaf
                // `flush_tx()` (which would touch the saved return address slot under M2).
                core::sync::atomic::compiler_fence(Ordering::SeqCst);
                crate::arch::lfence();
                match self.txq.read_avail_event() {
                    Some(avail_event) => {
                        virtio_need_event(avail_event, new_idx, self.tx_last_notified)
                    }
                    None => true,
                }
            } else {
                true
            };
            self.tx_last_notified = new_idx;
            if should_notify {
                self.notify_queue(1);
            }
        }
    }

    /// Flush deferred RX/TX notifications, check for already-arrived RX frames while `IF == 0`,
    /// sleep until either the 1000 Hz PIT tick or the Virtio PCI INTx line fires, and
    /// read-to-clear the Virtio ISR status register immediately after `cli`.
    #[inline(never)]
    pub fn idle_wait(&mut self) {
        self.flush_rx_notify();
        self.flush_tx();
        if self.event_idx_enabled != 0 {
            self.rxq.write_used_event(self.rxq.last_used_idx);
            fence(Ordering::SeqCst);
        }
        if self.rxq.has_used() {
            return;
        }
        crate::arch::idle_wait_irq(self.transport.irq_line);
        self.ack_isr();
    }

    fn populate_rx_ring(&mut self) {
        let count = self.rx_ring_cap();
        for i in 0..count {
            self.post_rx_buffer(i);
        }
        self.notify_queue(0);
    }

    fn post_rx_buffer(&mut self, buf_idx: usize) {
        let rx_pool_base = self.transport.rx_dma_phys;
        let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
        let Some(plan) = build_rx_desc_plan(
            rx_pool_base,
            self.rxq.size,
            self.hdr_len,
            chain_hdr,
            buf_idx,
        ) else {
            return;
        };
        self.rxq.write_desc(plan.d0_idx, plan.d0);
        if plan.count == 2 {
            self.rxq.write_desc(plan.d1_idx, plan.d1);
        }
        self.rxq.push_avail(plan.head);
    }

    /// Pop one completed RX descriptor, copy any payload frame out of DMA memory into
    /// `local_frame` using unaligned volatile 64-bit loads, and recycle the RX descriptor
    /// with batched doorbell notification.
    ///
    /// Returns `(0, 0)` if the RX used ring is empty, `(1, 0)` if a descriptor was consumed
    /// with no valid frame payload, or `(1, frame_len)` (`1 <= frame_len <= BUF_CAPACITY`)
    /// when `local_frame[..frame_len]` holds the copied Ethernet frame.
    #[inline(never)]
    pub(crate) fn pop_rx_frame(&mut self, local_frame: &mut [u8; BUF_CAPACITY]) -> (usize, usize) {
        let Some(used) = self.rxq.pop_used() else {
            return (0, 0);
        };
        let buf_idx = if !self.transport.is_modern && self.transport.chain_hdr {
            if (used.id & 1) != 0 {
                return (1, 0);
            }
            (used.id as usize) / 2
        } else {
            used.id as usize
        };
        let mut frame_len = 0usize;
        let rx_count = self.rx_ring_cap();
        if buf_idx < rx_count {
            let total_len = (used.len as usize).min(BUF_CAPACITY);
            // Serialize bounds check before reading DMA-shared RX memory (`Spectre-v1` + `TOCTOU` barrier).
            crate::arch::lfence();
            if total_len > self.hdr_len {
                let flen = total_len - self.hdr_len;
                // Copy frame bytes out of DMA-shared `BUFFERS.rx` via volatile loads into
                // private kernel stack memory before invoking verified `uws-net`/`uws-tls`
                // parsers so a concurrent/buggy hypervisor cannot mutate packet bytes mid-parse.
                // `BUFFERS.rx` is scrubbed in bulk once at the `boot_phase -> serve_loop` handoff
                // via `VirtioNet::scrub_rx_buffers()`.
                // SAFETY: `buf_idx < NUM_RX_BUFFERS` and `self.hdr_len + flen <= BUF_CAPACITY`.
                unsafe {
                    let src = (addr_of!(BUFFERS.rx) as *const u8)
                        .add(buf_idx * BUF_CAPACITY + self.hdr_len);
                    let dst = local_frame.as_mut_ptr();
                    let mut i = 0usize;
                    let words_end = flen & !7usize;
                    while i < words_end {
                        let word = read_volatile_u64_unaligned(src.add(i));
                        core::ptr::write_unaligned(dst.add(i).cast::<u64>(), word);
                        i += 8;
                    }
                    while i < flen {
                        *dst.add(i) = read_volatile(src.add(i));
                        core::arch::asm!("/* rx-tail */", options(nostack, preserves_flags));
                        i += 1;
                    }
                }
                frame_len = flen;
            }
            self.post_rx_buffer(buf_idx);
            self.rx_notify_pending = self.rx_notify_pending.saturating_add(1);
            if self.rx_notify_pending >= RX_NOTIFY_BATCH_THRESHOLD {
                self.flush_rx_notify();
            }
        }
        (1, frame_len)
    }

    /// Poll for one received Ethernet frame, invoke `f(frame)`, and recycle the RX buffer.
    pub fn poll_rx<F: FnMut(&[u8])>(&mut self, mut f: F) -> bool {
        let mut local_frame = [0u8; BUF_CAPACITY];
        let (had, frame_len) = self.pop_rx_frame(&mut local_frame);
        if had == 0 {
            return false;
        }
        // Keep the runtime `frame_len <= BUF_CAPACITY` branch intact for post-link M2 callers
        // (`drain_rx_boot` / `drain_rx_and_tx`) even when LLVM infers the bound from `pop_rx_frame`.
        let frame_len = core::hint::black_box(frame_len);
        if frame_len > 0 && frame_len <= BUF_CAPACITY {
            f(&local_frame[..frame_len]);
            crate::arch::zeroize_bytes(&mut local_frame[..frame_len]);
        }
        true
    }

    #[inline(never)]
    fn reclaim_tx_used(&mut self, tx_cap: usize, chain_hdr: bool) {
        let q_base = self.txq.base;
        let q_size = self.txq.size;
        let q_avail = self.txq.avail_off;
        let q_used = self.txq.used_off;
        if !validate_virtio_queue_layout(q_size, q_avail, q_used, 2) {
            return;
        }
        let is_modern = self.transport.is_modern;
        for _ in 0..(NUM_TX_BUFFERS + SG2_SLOT_COUNT) {
            let Some(used) = self
                .txq
                .pop_used_prechecked(q_base, q_size, q_avail, q_used)
            else {
                break;
            };
            if is_modern && !chain_hdr {
                match classify_tx_used_id(used.id) {
                    TxUsedKind::Inline(slot) => {
                        if slot < tx_cap && slot < NUM_TX_BUFFERS && self.tx_in_use[slot] != 0 {
                            self.tx_in_use[slot] = 0;
                            self.tx_in_flight = self.tx_in_flight.saturating_sub(1);
                        }
                    }
                    TxUsedKind::Sg2(slot) => {
                        if slot < SG2_SLOT_COUNT {
                            let bit = 1u16 << (slot as u32);
                            if (self.sg2_in_flight & bit) != 0 {
                                self.sg2_in_flight &= !bit;
                                self.sg2_reclaimed_pending |= bit;
                                self.tx_in_flight = self.tx_in_flight.saturating_sub(1);
                            }
                        }
                    }
                    TxUsedKind::Invalid => {}
                }
            } else {
                let slot = if chain_hdr {
                    if (used.id & 1) != 0 {
                        continue;
                    }
                    (used.id as usize) / 2
                } else {
                    used.id as usize
                };
                if slot < tx_cap && slot < NUM_TX_BUFFERS && self.tx_in_use[slot] != 0 {
                    self.tx_in_use[slot] = 0;
                    self.tx_in_flight = self.tx_in_flight.saturating_sub(1);
                }
            }
        }
    }

    /// Reclaim completed TX descriptors and return the accumulated bitmask of reclaimed `SG-2`
    /// buddy slots (`0..16`), clearing `sg2_reclaimed_pending`.
    #[inline(never)]
    pub fn drain_sg2_reclaimed(&mut self) -> u16 {
        let q_size = self.txq.size;
        let q_avail = self.txq.avail_off;
        let q_used = self.txq.used_off;
        if validate_virtio_queue_layout(q_size, q_avail, q_used, 2) {
            let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
            let tx_cap = self.tx_ring_cap();
            self.reclaim_tx_used(tx_cap, chain_hdr);
        }
        let mask = self.sg2_reclaimed_pending;
        self.sg2_reclaimed_pending = 0;
        mask
    }

    /// Borrow the writable header slice after the `virtio_net_hdr` inside `SG_TX_HDRS[slot]`
    /// so the caller can write ONLY the `54 B` (IPv4) or `74 B` (IPv6) L2+L3+L4 header.
    ///
    /// # Safety
    /// Caller must own buddy slot `slot < 16` with `sg2_in_flight` bit `slot == 0`.
    #[inline(always)]
    pub unsafe fn sg2_hdr_payload_mut(&mut self, slot: usize) -> &mut [u8] {
        let s = slot & (SG2_SLOT_COUNT - 1);
        let hdr_len = self.hdr_len.clamp(VIRTIO_MIN_HDR_LEN, VIRTIO_MAX_HDR_LEN);
        // SAFETY: `s < SG2_SLOT_COUNT`, `hdr_len <= 12 < SG2_HDR_STRIDE (128)`.
        unsafe {
            let ptr = (addr_of_mut!(SG_TX_HDRS) as *mut u8).add(s * SG2_HDR_STRIDE + hdr_len);
            core::slice::from_raw_parts_mut(ptr, SG2_HDR_STRIDE - hdr_len)
        }
    }

    /// Submit a zero-copy `SG-2` scatter-gather TX pair (`d0 = 128 + 2*slot` -> `SG_TX_HDRS[slot]`,
    /// `d1 = 129 + 2*slot` -> `buddy_rx_ct_dma_phys + slot * 16_384`).
    /// Never reads `d1` payload bytes on the CPU.
    #[inline(never)]
    pub fn submit_tx_sg2(
        &mut self,
        slot: usize,
        net_hdr_len: usize,
        ct_len: usize,
        meta: TxMeta,
        hw_offloads: u8,
    ) -> bool {
        if self.sg_tx_enabled == 0 || !self.transport.is_modern || self.transport.chain_hdr {
            return false;
        }
        if slot >= SG2_SLOT_COUNT {
            return false;
        }
        let bit = 1u16 << (slot as u32);
        if (self.sg2_in_flight & bit) != 0 {
            return false;
        }
        let hdr_len = self.hdr_len;
        if !validate_virtio_hdr_len(hdr_len)
            || net_hdr_len == 0
            || hdr_len + net_hdr_len > SG2_HDR_STRIDE
        {
            return false;
        }
        let q_size = self.txq.size;
        let q_avail = self.txq.avail_off;
        let q_used = self.txq.used_off;
        if q_size < SG2_DESC_END || !validate_virtio_queue_layout(q_size, q_avail, q_used, 2) {
            return false;
        }
        let hdr_total = hdr_len + net_hdr_len;
        let Some(plan) = build_tx_desc_plan_sg2(
            slot,
            self.sg_hdrs_dma_phys,
            self.buddy_rx_ct_dma_phys,
            hdr_total as u32,
            ct_len as u32,
        ) else {
            return false;
        };
        // SAFETY: `slot < 16` is unsubmitted (`sg2_in_flight` bit `slot` == 0).
        unsafe {
            let hdr_ptr = (addr_of_mut!(SG_TX_HDRS) as *mut u8).add(slot * SG2_HDR_STRIDE);
            let hdr_buf = core::slice::from_raw_parts_mut(hdr_ptr, hdr_len);
            write_virtio_tx_hdr(hdr_buf, hdr_len, meta, hw_offloads);
        }
        self.txq.write_desc(plan.d0_idx, plan.d0);
        self.txq.write_desc(plan.d1_idx, plan.d1);
        if !self.txq.push_avail_nofence(plan.d0_idx as u16) {
            return false;
        }
        fence(Ordering::SeqCst);
        self.sg2_in_flight |= bit;
        self.tx_in_flight = self.tx_in_flight.saturating_add(1);
        self.tx_notify_pending = 1;
        let tx_cap = self.tx_ring_cap();
        if (self.tx_in_flight as usize) >= tx_cap {
            self.flush_tx();
        }
        true
    }

    #[inline(never)]
    fn alloc_free_tx_slot(&self, tx_cap: usize) -> Option<usize> {
        let start = (self.tx_next_slot as usize) & (NUM_TX_BUFFERS - 1);
        for k in 0..NUM_TX_BUFFERS {
            if k >= tx_cap {
                break;
            }
            let slot = (start + k) & (NUM_TX_BUFFERS - 1);
            if slot < tx_cap && self.tx_in_use[slot] == 0 {
                return Some(slot);
            }
            // Prevent LLVM from unrolling the 128-slot scan into nested blocks in `ct-explorer`.
            unsafe {
                core::arch::asm!("/* tx-slot */", options(nomem, nostack, preserves_flags));
            }
        }
        None
    }

    /// Count currently free TX buffer slots (`0..tx_ring_cap()`).
    #[inline(never)]
    pub fn free_tx_slots(&self) -> usize {
        let tx_cap = self.tx_ring_cap();
        let mut free = 0usize;
        for k in 0..NUM_TX_BUFFERS {
            if k >= tx_cap {
                break;
            }
            if self.tx_in_use[k] == 0 {
                free += 1;
            }
            // Prevent LLVM from unrolling the 128-slot scan into nested blocks in `ct-explorer`.
            unsafe {
                core::arch::asm!("/* tx-free */", options(nomem, nostack, preserves_flags));
            }
        }
        free
    }

    /// Ensure at least `min_free` TX buffer slots are free, reclaiming completed descriptors
    /// and flushing any deferred TX doorbell if needed. Returns `true` iff
    /// `free_tx_slots() >= min_free`.
    #[inline(never)]
    pub fn ensure_free_tx_slots(&mut self, min_free: usize) -> bool {
        let q_size = self.txq.size;
        let q_avail = self.txq.avail_off;
        let q_used = self.txq.used_off;
        if !validate_virtio_queue_layout(q_size, q_avail, q_used, 2) {
            return false;
        }
        let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
        let tx_cap = self.tx_ring_cap();
        if tx_cap < min_free {
            return false;
        }
        if self.free_tx_slots() >= min_free {
            return true;
        }
        self.reclaim_tx_used(tx_cap, chain_hdr);
        if self.free_tx_slots() >= min_free {
            return true;
        }
        if self.tx_notify_pending != 0 {
            self.flush_tx();
        }
        self.reclaim_tx_used(tx_cap, chain_hdr);
        self.free_tx_slots() >= min_free
    }

    /// Acquire a free TX slot index (`0..NUM_TX_BUFFERS`), reclaiming used descriptors and
    /// flushing/waiting (bounded) if the ring is full. Does **not** mark `tx_in_use[slot]` yet,
    /// so returning early without calling `commit_tx_slot` is a zero-cost abort.
    #[inline(never)]
    pub fn acquire_tx_slot(&mut self) -> Option<usize> {
        let q_size = self.txq.size;
        let q_avail = self.txq.avail_off;
        let q_used = self.txq.used_off;
        if !validate_virtio_queue_layout(q_size, q_avail, q_used, 2) {
            return None;
        }
        let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
        let tx_cap = self.tx_ring_cap();
        if tx_cap == 0 {
            return None;
        }
        self.reclaim_tx_used(tx_cap, chain_hdr);
        if let Some(s) = self.alloc_free_tx_slot(tx_cap) {
            return Some(s);
        }
        if self.tx_notify_pending != 0 {
            self.flush_tx();
        }
        for _ in 0..100_000u32 {
            self.reclaim_tx_used(tx_cap, chain_hdr);
            if let Some(s) = self.alloc_free_tx_slot(tx_cap) {
                return Some(s);
            }
            crate::arch::pause();
        }
        None
    }

    /// Borrow the writable frame payload window directly inside `BUFFERS.tx[slot]`
    /// (`MAX_TX_FRAME_LEN = 16,352 B`, immediately following the 10/12 B `virtio_net_hdr`).
    ///
    /// # Safety
    /// Caller must own `slot` from `acquire_tx_slot()` (i.e. `tx_in_use[slot] == 0` and no
    /// live TX DMA descriptor references `BUFFERS.tx[slot]`), and must only write already-public
    /// bytes (headers or post-`RP-1` TLS ciphertext) because `BUFFERS.tx` is an M3 sink.
    #[inline(always)]
    pub unsafe fn tx_slot_payload_mut(&mut self, slot: usize) -> &mut [u8] {
        let s = slot & (NUM_TX_BUFFERS - 1);
        let hdr_len = self.hdr_len;
        // SAFETY: `s < NUM_TX_BUFFERS`, `hdr_len in 10..=12`, and `12 + MAX_TX_FRAME_LEN <= TX_BUF_CAPACITY`.
        unsafe {
            let ptr = (addr_of_mut!(BUFFERS.tx) as *mut u8).add(s * TX_BUF_CAPACITY + hdr_len);
            core::slice::from_raw_parts_mut(ptr, MAX_TX_FRAME_LEN)
        }
    }

    /// Copy the public header `[..hdr_n]` into `BUFFERS.tx[slot][hdr_len..]` and accumulate the
    /// RFC 1071 ones'-complement sum for the TCP header bytes (excluding checksum field `[16..18]`).
    ///
    /// # Safety
    /// Caller must own `slot` from `acquire_tx_slot()`. `hdr_local` must contain only public bytes.
    #[inline(never)]
    pub unsafe fn stage_buddy_hdr_to_tx_slot(
        &mut self,
        slot: usize,
        hdr_local: &[u8; 128],
        hdr_n: usize,
        tcp_off: usize,
    ) -> (bool, u32) {
        const TX_TOTAL: usize = NUM_TX_BUFFERS * TX_BUF_CAPACITY;
        let s = core::hint::black_box(slot);
        let hdr_len = self.hdr_len;
        if s >= NUM_TX_BUFFERS
            || !validate_virtio_hdr_len(hdr_len)
            || hdr_n > 128
            || hdr_len + hdr_n > TX_BUF_CAPACITY
        {
            return (false, 0);
        }
        // SAFETY: taking the base pointer of `BUFFERS.tx` does not create a reference.
        let tx_base = unsafe { addr_of_mut!(BUFFERS.tx) as *mut u8 };
        let slot_off = s * TX_BUF_CAPACITY + hdr_len;
        if slot_off >= TX_TOTAL || hdr_n > TX_TOTAL - slot_off {
            return (false, 0);
        }
        let mut csum_acc: u32 = 0;
        let mut h = 0usize;
        while h < hdr_n {
            let hi = core::hint::black_box(h);
            let di = core::hint::black_box(slot_off.wrapping_add(h));
            if hi >= 128 || di >= TX_TOTAL {
                return (false, 0);
            }
            let b = hdr_local[hi];
            // SAFETY: `hi < 128` and `di < TX_TOTAL`.
            unsafe { core::ptr::write_volatile(tx_base.add(di), b) };
            if hi >= tcp_off {
                let pos = hi - tcp_off;
                if pos != 16 && pos != 17 {
                    let shift = if (pos & 1) == 0 { 8u32 } else { 0u32 };
                    csum_acc = csum_acc.wrapping_add((b as u32) << shift);
                }
            }
            h += 1;
        }
        (true, csum_acc)
    }

    /// Copy `send_len` post-`RP-1` ciphertext bytes from `BUDDY_RX_CT.ct_slots[ready_slot][in_rec..]`
    /// into `BUFFERS.tx[slot][hdr_len + hdr_n..]` and fold them into `csum_acc`.
    ///
    /// # Safety
    /// Caller must own `slot` from `acquire_tx_slot()`, and `ready_slot < 16` must be `Ready`.
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    pub unsafe fn stage_buddy_ct_bytes_to_tx_slot(
        &mut self,
        slot: usize,
        hdr_n: usize,
        ready_slot: usize,
        in_rec: usize,
        send_len: usize,
        tcp_off: usize,
        mut csum_acc: u32,
    ) -> (bool, u32) {
        const TX_TOTAL: usize = NUM_TX_BUFFERS * TX_BUF_CAPACITY;
        const CT_SLOT_BYTES: usize = 16_384;
        const CT_SLOTS: usize = 16;
        const CT_TOTAL: usize = CT_SLOTS * CT_SLOT_BYTES;
        let s = core::hint::black_box(slot);
        let hdr_len = self.hdr_len;
        if s >= NUM_TX_BUFFERS
            || !validate_virtio_hdr_len(hdr_len)
            || hdr_n > 128
            || send_len > MAX_TX_FRAME_LEN
            || hdr_n > MAX_TX_FRAME_LEN - send_len
            || hdr_len + hdr_n + send_len > TX_BUF_CAPACITY
            || ready_slot >= CT_SLOTS
            || in_rec >= CT_SLOT_BYTES
            || send_len > CT_SLOT_BYTES - in_rec
        {
            return (false, 0);
        }
        let ct_start = (ready_slot * CT_SLOT_BYTES) + in_rec;
        if ct_start >= CT_TOTAL || send_len > CT_TOTAL - ct_start {
            return (false, 0);
        }
        // SAFETY: taking the base pointer of `BUFFERS.tx` does not create a reference.
        let tx_base = unsafe { addr_of_mut!(BUFFERS.tx) as *mut u8 };
        let dst_start = s * TX_BUF_CAPACITY + hdr_len + hdr_n;
        if dst_start >= TX_TOTAL || send_len > TX_TOTAL - dst_start {
            return (false, 0);
        }
        let ct_base = uws_mmu::BUDDY_RX_CT_VMA as *const u8;
        let mut off = ct_start;
        let mut dst_off = dst_start;
        let mut pos = hdr_n.saturating_sub(tcp_off);
        let mut i = 0usize;
        while i < send_len {
            let cur = core::hint::black_box(off);
            let di = core::hint::black_box(dst_off);
            if cur >= CT_TOTAL || di >= TX_TOTAL {
                return (false, 0);
            }
            // SAFETY: `cur < CT_TOTAL` is inside `BUDDY_RX_CT` and `di < TX_TOTAL` is inside `BUFFERS.tx`.
            let b = unsafe { core::ptr::read_volatile(ct_base.add(cur)) };
            unsafe { core::ptr::write_volatile(tx_base.add(di), b) };
            let shift = if (pos & 1) == 0 { 8u32 } else { 0u32 };
            csum_acc = csum_acc.wrapping_add((b as u32) << shift);
            off = off.wrapping_add(1);
            dst_off = dst_off.wrapping_add(1);
            pos = pos.wrapping_add(1);
            i += 1;
        }
        (true, csum_acc)
    }

    /// Finish TCP checksum (zero for SW-GSO, RFC 1071 ones'-complement when `!hw_csum`)
    /// directly in `BUFFERS.tx[slot][hdr_len + tcp_off + 16..18]` with zero loops.
    ///
    /// # Safety
    /// Caller must own `slot` from `acquire_tx_slot()`. `hdr_local` must contain only public bytes.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub unsafe fn finalize_buddy_tx_slot_csum(
        &mut self,
        slot: usize,
        hdr_local: &[u8; 128],
        frame_len: usize,
        is_ipv6: bool,
        hw_csum: bool,
        hw_tso: bool,
        csum_acc: u32,
        tx_meta: &mut TxMeta,
    ) {
        const TX_TOTAL: usize = NUM_TX_BUFFERS * TX_BUF_CAPACITY;
        let s = core::hint::black_box(slot);
        let hdr_len = self.hdr_len;
        if s >= NUM_TX_BUFFERS || !validate_virtio_hdr_len(hdr_len) {
            return;
        }
        // SAFETY: taking the base pointer of `BUFFERS.tx` does not create a reference.
        let tx_base = unsafe { addr_of_mut!(BUFFERS.tx) as *mut u8 };
        let tcp_off = if is_ipv6 { 54usize } else { 34usize };
        let p16 = core::hint::black_box(s * TX_BUF_CAPACITY + hdr_len + tcp_off + 16);
        let p17 = core::hint::black_box(s * TX_BUF_CAPACITY + hdr_len + tcp_off + 17);
        if p16 >= TX_TOTAL || p17 >= TX_TOTAL {
            return;
        }
        if tx_meta.is_gso() && !hw_tso {
            // SAFETY: `p16, p17 < TX_TOTAL`.
            unsafe {
                core::ptr::write_volatile(tx_base.add(p16), 0);
                core::ptr::write_volatile(tx_base.add(p17), 0);
            }
        } else if !hw_csum && frame_len >= tcp_off + 20 && frame_len - tcp_off <= 0xffff {
            let tcp_len = (frame_len - tcp_off) as u32;
            let mut sum = csum_acc.wrapping_add(6u32).wrapping_add(tcp_len);
            let pseudo_start = if is_ipv6 { 22usize } else { 26usize };
            let pseudo_words = if is_ipv6 { 16usize } else { 4usize };
            let mut k = 0usize;
            while k < pseudo_words {
                let hi_idx = core::hint::black_box(pseudo_start + (k << 1));
                let lo_idx = core::hint::black_box(pseudo_start + (k << 1) + 1);
                if hi_idx >= 128 || lo_idx >= 128 {
                    break;
                }
                sum = sum
                    .wrapping_add(((hdr_local[hi_idx] as u32) << 8) | (hdr_local[lo_idx] as u32));
                k += 1;
            }
            let s1 = (sum & 0xffff).wrapping_add(sum >> 16);
            let s2 = (s1 & 0xffff).wrapping_add(s1 >> 16);
            let csum = (!s2) as u16;
            // SAFETY: `p16, p17 < TX_TOTAL`.
            unsafe {
                core::ptr::write_volatile(tx_base.add(p16), (csum >> 8) as u8);
                core::ptr::write_volatile(tx_base.add(p17), (csum & 0xff) as u8);
            }
            *tx_meta = TxMeta::plain();
        }
    }

    #[inline(never)]
    fn submit_tx_slot(&mut self, slot: usize, frame_len: usize, meta: TxMeta, hw_offloads: u8) {
        let s = slot & (NUM_TX_BUFFERS - 1);
        let hdr_len = self.hdr_len;
        if frame_len == 0
            || !validate_virtio_hdr_len(hdr_len)
            || frame_len > MAX_TX_FRAME_LEN
            || hdr_len + frame_len > TX_BUF_CAPACITY
        {
            return;
        }
        let q_size = self.txq.size;
        let q_avail = self.txq.avail_off;
        let q_used = self.txq.used_off;
        if !validate_virtio_queue_layout(q_size, q_avail, q_used, 2) {
            return;
        }
        let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
        let tx_cap = self.tx_ring_cap();
        if tx_cap == 0 || s >= tx_cap {
            return;
        }
        let tx_pool_base = self.transport.tx_dma_phys;
        let Some(plan) =
            build_tx_desc_plan_slot(tx_pool_base, q_size, hdr_len, chain_hdr, s, frame_len)
        else {
            return;
        };
        // SAFETY: single-threaded kernel and `s` is owned by the caller (not yet visible to NIC).
        unsafe {
            let hdr_ptr = (addr_of_mut!(BUFFERS.tx) as *mut u8).add(s * TX_BUF_CAPACITY);
            let hdr_buf = core::slice::from_raw_parts_mut(hdr_ptr, hdr_len);
            write_virtio_tx_hdr(hdr_buf, hdr_len, meta, hw_offloads);
        }
        self.txq.write_desc(plan.d0_idx, plan.d0);
        if plan.count == 2 {
            self.txq.write_desc(plan.d1_idx, plan.d1);
        }
        self.txq.push_avail(plan.head);
        self.tx_in_use[s] = 1;
        self.tx_in_flight = self.tx_in_flight.saturating_add(1);
        self.tx_next_slot = ((s + 1) & (NUM_TX_BUFFERS - 1)) as u8;
        self.tx_notify_pending = 1;
        if (self.tx_in_flight as usize) >= tx_cap {
            self.flush_tx();
        }
    }

    #[inline(never)]
    fn commit_tx_slot_sw_gso(&mut self, slot: usize, frame_len: usize, meta: TxMeta) {
        let s = core::hint::black_box(slot);
        if s >= NUM_TX_BUFFERS {
            return;
        }
        let hdr_len = self.hdr_len;
        if !validate_virtio_hdr_len(hdr_len) || frame_len == 0 || frame_len > MAX_TX_FRAME_LEN {
            return;
        }
        // Pin `s` so `acquire_tx_slot()` can never re-allocate the super-frame slot while reading it.
        self.tx_in_use[s] = 1;
        let is_v6 = meta.is_ipv6();
        let tcp_off = meta.tcp_off as usize;
        let gso_size = meta.gso_size as usize;
        if gso_size == 0 || tcp_off > frame_len || frame_len - tcp_off < TCP_MIN_HDR_LEN {
            self.tx_in_use[s] = 0;
            return;
        }
        // SAFETY: `s` is pinned in `tx_in_use` and unsubmitted to the NIC; `hdr_len + frame_len <= TX_BUF_CAPACITY`.
        let super_info = unsafe {
            let super_ptr = (addr_of!(BUFFERS.tx) as *const u8).add(s * TX_BUF_CAPACITY + hdr_len);
            let superframe = core::slice::from_raw_parts(super_ptr, frame_len);
            let dof_words = (superframe[tcp_off + 12] >> 4) as usize;
            let tcp_hdr_len = dof_words * 4;
            let hdr_end = tcp_off.saturating_add(tcp_hdr_len);
            if tcp_hdr_len < TCP_MIN_HDR_LEN || hdr_end > frame_len {
                None
            } else {
                Some((hdr_end, frame_len - hdr_end))
            }
        };
        let Some((hdr_end, total_payload)) = super_info else {
            self.tx_in_use[s] = 0;
            return;
        };
        if total_payload == 0 {
            self.tx_in_use[s] = 0;
            self.submit_tx_slot(s, frame_len, TxMeta::plain(), 0);
            return;
        }
        let mut payload_off = 0usize;
        for seg_idx in 0..64usize {
            if payload_off >= total_payload {
                break;
            }
            let rem = total_payload - payload_off;
            let seg_len = rem.min(gso_size);
            let is_last = payload_off + seg_len >= total_payload;
            let Some(child) = self.acquire_tx_slot() else {
                break;
            };
            let c = child & (NUM_TX_BUFFERS - 1);
            if c == s {
                break;
            }
            // SAFETY: `s != c`, `s` is pinned unsubmitted, `c` is free from `acquire_tx_slot()`,
            // and both slices lie strictly inside their respective `BUFFERS.tx` slots.
            let built_len = unsafe {
                let super_ptr =
                    (addr_of!(BUFFERS.tx) as *const u8).add(s * TX_BUF_CAPACITY + hdr_len);
                let child_ptr =
                    (addr_of_mut!(BUFFERS.tx) as *mut u8).add(c * TX_BUF_CAPACITY + hdr_len);
                let super_addr = super_ptr as usize;
                let child_addr = child_ptr as usize;
                // Explicit disjointness guard proves `Disjoint(superframe, child_dst)` for M2/M3
                // (`NetBuildGsoSegment`) without any `ct-dag` slot-stride multiplication heuristic.
                if super_addr + frame_len > child_addr && child_addr + MAX_TX_FRAME_LEN > super_addr
                {
                    break;
                }
                let superframe = core::slice::from_raw_parts(super_ptr, frame_len);
                let child_dst = core::slice::from_raw_parts_mut(child_ptr, MAX_TX_FRAME_LEN);
                let _ = hdr_end;
                build_gso_segment_from_superframe(
                    superframe,
                    tcp_off,
                    is_v6,
                    seg_idx,
                    payload_off,
                    seg_len,
                    is_last,
                    child_dst,
                )
            };
            if let Some(out_len) = built_len {
                self.submit_tx_slot(c, out_len, TxMeta::plain(), 0);
                if (seg_idx & 15) == 15 {
                    self.flush_tx();
                }
            }
            payload_off += seg_len;
            if is_last {
                break;
            }
        }
        self.tx_in_use[s] = 0;
    }

    /// Commit a frame staged directly in `BUFFERS.tx[slot][hdr_len..hdr_len + frame_len]`.
    /// When `meta.is_gso()` and HW TSO for that IP family is not negotiated, segments in
    /// software into in-order child slots via verified `build_gso_segment_from_superframe`.
    #[inline(never)]
    pub fn commit_tx_slot(&mut self, slot: usize, frame_len: usize, meta: TxMeta) {
        if slot >= NUM_TX_BUFFERS
            || frame_len == 0
            || frame_len > MAX_TX_FRAME_LEN
            || !validate_virtio_hdr_len(self.hdr_len)
            || self.hdr_len + frame_len > TX_BUF_CAPACITY
        {
            return;
        }
        let hw_offloads = self.transport.tx_offload_flags;
        let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
        let hw_tso = hw_csum
            && if meta.is_ipv6() {
                (hw_offloads & TX_OFFLOAD_TSO6) != 0
            } else {
                (hw_offloads & TX_OFFLOAD_TSO4) != 0
            };
        if meta.is_gso() && !hw_tso {
            self.commit_tx_slot_sw_gso(slot, frame_len, meta);
        } else {
            self.submit_tx_slot(slot, frame_len, meta, hw_offloads);
        }
    }

    /// Queue a single Ethernet frame into the 128-slot async TX ring without ringing
    /// the doorbell unless the TX ring is full (auto-flush).
    #[inline(never)]
    pub fn send_queued(&mut self, frame: &[u8]) {
        if frame.is_empty()
            || frame.len() > MAX_TX_FRAME_LEN
            || !validate_virtio_hdr_len(self.hdr_len)
            || self.hdr_len + frame.len() > TX_BUF_CAPACITY
        {
            return;
        }
        let Some(slot) = self.acquire_tx_slot() else {
            return;
        };
        // SAFETY: single-threaded kernel and `self.tx_in_use[slot] == 0`, so no live
        // TX DMA references `BUFFERS.tx[slot]`.
        unsafe {
            let tx_dst = self.tx_slot_payload_mut(slot);
            tx_dst[..frame.len()].copy_from_slice(frame);
        }
        self.submit_tx_slot(slot, frame.len(), TxMeta::plain(), 0);
    }

    /// Transmit a single Ethernet frame asynchronously (enqueue + ring doorbell).
    /// @ct_contract(id = VirtioNetSend, name = "virtio_net::VirtioNet::send", public_only, len(frame = 0..=2048))
    #[inline(never)]
    pub fn send(&mut self, frame: &[u8]) {
        self.send_queued(frame);
        self.flush_tx();
    }
}

// ---------------------------------------------------------------------------
// PCI MSI-X Setup Helpers (boot-only; never touched in `serve_loop`)
// ---------------------------------------------------------------------------

fn write_msix_table_entry(
    table_vaddr: usize,
    table_size: u16,
    vec_idx: u16,
    apic_id: u32,
    idt_vec: u8,
) -> bool {
    let Some(rel) = msix_table_entry_offset(0, table_size, vec_idx) else {
        return false;
    };
    let entry = table_vaddr + (rel as usize);
    // x86 LAPIC MSI address/data format: physical destination mode, fixed delivery, edge-triggered.
    let msg_addr_lo = 0xfee0_0000u32 | ((apic_id & 0xff) << 12);
    let msg_addr_hi = 0u32;
    let msg_data = idt_vec as u32;
    mmio_write_u32(entry + 12, 1); // mask while programming
    mmio_write_u32(entry, msg_addr_lo);
    mmio_write_u32(entry + 4, msg_addr_hi);
    mmio_write_u32(entry + 8, msg_data);
    mmio_write_u32(entry + 12, 0); // unmask
    true
}

fn setup_msix_for_boot(pci: PciAddr, bsp_apic_id: u32) -> Option<(PciMsixCap, usize)> {
    if !crate::arch::lapic_is_active() {
        return None;
    }
    let cap = pci.find_msix_cap()?;
    if cap.table_size < 3 {
        return None;
    }
    let table_phys = cap.table_bar_phys.checked_add(cap.table_offset as u64)?;
    let table_bytes = (cap.table_size as u64).checked_mul(16)?;
    let table_end = table_phys.checked_add(table_bytes)?;
    let page_mask = (uws_mmu::PAGE_SIZE as u64) - 1;
    let page_start = table_phys & !page_mask;
    let page_end = table_end.checked_add(page_mask)? & !page_mask;
    let map_len = page_end.checked_sub(page_start)?;
    if map_len == 0 || map_len > 65_536 {
        return None;
    }
    crate::mmu::map_mmio(page_start as usize, map_len as usize);
    let table_vaddr = table_phys as usize;
    if !write_msix_table_entry(
        table_vaddr,
        cap.table_size,
        MSIX_VEC_CONFIG,
        bsp_apic_id,
        LAPIC_VEC_VIRTIO_CONFIG,
    ) || !write_msix_table_entry(
        table_vaddr,
        cap.table_size,
        MSIX_VEC_QP0,
        bsp_apic_id,
        LAPIC_VEC_VIRTIO_QUEUE,
    ) {
        return None;
    }
    pci.set_msix_control(cap.cap_ptr, true, false);
    pci.disable_intx();
    Some((cap, table_vaddr))
}

// ---------------------------------------------------------------------------
// Modern Virtio 1.0 PCI Capability Discovery & MMIO helpers
// ---------------------------------------------------------------------------

struct ModernCaps {
    common_cfg: usize,
    notify_bar_phys: u64,
    notify_cap_len: u32,
    notify_mult: u32,
    isr_base: usize,
    isr_off: u16,
    device_cfg: usize,
    device_cfg_cap_len: u32,
}

enum ModernCapsProbe {
    None,
    Invalid,
    Valid(ModernCaps),
}

fn find_modern_caps(pci: PciAddr) -> ModernCapsProbe {
    let status = pci.read_u16(0x06);
    if (status & (1 << 4)) == 0 {
        return ModernCapsProbe::None;
    }
    let mut saw_virtio_cap = false;
    let mut common_cfg = 0usize;
    let mut notify_bar_phys = 0u64;
    let mut notify_cap_len = 0u32;
    let mut notify_mult = 0u32;
    let mut isr_base = 0usize;
    let mut isr_off = 0u16;
    let mut device_cfg = 0usize;
    let mut device_cfg_cap_len = 0u32;

    let mut ptr = pci.read_u8(0x34) & !0x3;
    for _ in 0..48 {
        if ptr < 0x40 {
            break;
        }
        let cap_id = pci.read_u8(ptr);
        let next = pci.read_u8(ptr + 1) & !0x3;
        if cap_id == 0x09 {
            saw_virtio_cap = true;
            let Some(len_off) = ptr.checked_add(12) else {
                return ModernCapsProbe::Invalid;
            };
            let pci_cap_len = pci.read_u8(ptr + 2);
            if pci_cap_len < 16 {
                return ModernCapsProbe::Invalid;
            }
            let cfg_type = pci.read_u8(ptr + 3);
            let bar = pci.read_u8(ptr + 4);
            let offset = pci.read_u32(ptr + 8);
            let cap_len = pci.read_u32(len_off);
            match cfg_type {
                1 => {
                    let Some(bar_base) = pci.bar_mmio_base(bar) else {
                        return ModernCapsProbe::Invalid;
                    };
                    let Some((addr, map_len)) = validate_virtio_pci_mmio_cap(
                        cfg_type,
                        pci_cap_len,
                        bar_base,
                        offset,
                        cap_len,
                        0,
                    ) else {
                        return ModernCapsProbe::Invalid;
                    };
                    crate::mmu::map_mmio(addr, map_len);
                    common_cfg = addr;
                }
                2 => {
                    let Some(mult_off) = ptr.checked_add(16) else {
                        return ModernCapsProbe::Invalid;
                    };
                    if pci_cap_len < 20 {
                        return ModernCapsProbe::Invalid;
                    }
                    let Some(bar_base) = pci.bar_mmio_base(bar) else {
                        return ModernCapsProbe::Invalid;
                    };
                    let mult = pci.read_u32(mult_off);
                    let Some((addr, clen)) = validate_virtio_pci_notify_cap_mq(
                        pci_cap_len,
                        bar_base,
                        offset,
                        cap_len,
                        mult,
                    ) else {
                        return ModernCapsProbe::Invalid;
                    };
                    notify_bar_phys = addr;
                    notify_cap_len = clen;
                    notify_mult = mult;
                }
                3 => {
                    let Some(bar_base) = pci.bar_mmio_base(bar) else {
                        return ModernCapsProbe::Invalid;
                    };
                    let Some((addr, _map_len)) = validate_virtio_pci_mmio_cap(
                        cfg_type,
                        pci_cap_len,
                        bar_base,
                        offset,
                        cap_len,
                        0,
                    ) else {
                        return ModernCapsProbe::Invalid;
                    };
                    let page_mask = uws_mmu::PAGE_SIZE - 1;
                    let page_addr = addr & !page_mask;
                    let page_off = addr & page_mask;
                    let mapped_isr =
                        crate::mmu::map_isr_page_fixed(page_addr, uws_mmu::PAGE_SIZE, true);
                    isr_base = mapped_isr;
                    isr_off = page_off as u16;
                }
                4 => {
                    let Some(bar_base) = pci.bar_mmio_base(bar) else {
                        return ModernCapsProbe::Invalid;
                    };
                    let Some((addr, map_len)) = validate_virtio_pci_mmio_cap(
                        cfg_type,
                        pci_cap_len,
                        bar_base,
                        offset,
                        cap_len,
                        0,
                    ) else {
                        return ModernCapsProbe::Invalid;
                    };
                    crate::mmu::map_mmio(addr, map_len);
                    device_cfg = addr;
                    device_cfg_cap_len = cap_len;
                }
                _ => {}
            }
        }
        ptr = next;
    }
    if !saw_virtio_cap {
        return ModernCapsProbe::None;
    }
    if common_cfg == 0 || notify_bar_phys == 0 || isr_base == 0 {
        return ModernCapsProbe::Invalid;
    }
    ModernCapsProbe::Valid(ModernCaps {
        common_cfg,
        notify_bar_phys,
        notify_cap_len,
        notify_mult,
        isr_base,
        isr_off,
        device_cfg,
        device_cfg_cap_len,
    })
}

#[inline]
fn mmio_read_u8(addr: usize) -> u8 {
    // SAFETY: `addr` points to a mapped PCI MMIO register.
    unsafe { read_volatile(addr as *const u8) }
}

#[inline]
fn mmio_write_u8(addr: usize, val: u8) {
    // SAFETY: `addr` points to a mapped PCI MMIO register.
    unsafe { write_volatile(addr as *mut u8, val) }
}

#[inline]
fn mmio_read_u16(addr: usize) -> u16 {
    // SAFETY: `addr` points to a mapped PCI MMIO register.
    unsafe { read_volatile(addr as *const u16) }
}

#[inline]
fn mmio_write_u16(addr: usize, val: u16) {
    // SAFETY: `addr` points to a mapped PCI MMIO register.
    unsafe { write_volatile(addr as *mut u16, val) }
}

#[inline]
fn mmio_read_u32(addr: usize) -> u32 {
    // SAFETY: `addr` points to a mapped PCI MMIO register.
    unsafe { read_volatile(addr as *const u32) }
}

#[inline]
fn mmio_write_u32(addr: usize, val: u32) {
    // SAFETY: `addr` points to a mapped PCI MMIO register.
    unsafe { write_volatile(addr as *mut u32, val) }
}
