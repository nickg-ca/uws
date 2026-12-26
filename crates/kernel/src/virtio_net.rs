//! Virtio network device driver (`virtio-net`), supporting both:
//! * Modern Virtio 1.0+ PCI (MMIO vendor capabilities), and
//! * Legacy / Transitional Virtio 0.9.5 PCI (I/O port BAR0, used by GCE `e2-micro`).
//!
//! All memory (virtqueues, RX buffers, TX buffer) is statically allocated in `.bss`:
//! there is no heap allocation at any point.

use core::ptr::{addr_of, addr_of_mut, read_volatile, write_volatile};
use core::sync::atomic::{Ordering, fence};

use uws_net::{
    VIRTIO_BUF_CAPACITY, VIRTIO_MAX_HDR_LEN, VIRTIO_MAX_QUEUE_SIZE, VIRTIO_MIN_HDR_LEN,
    VIRTIO_NOTIFY_MAP_BYTES, VIRTIO_NUM_RX_BUFFERS, VIRTIO_QUEUE_MEM_BYTES, VIRTIO_RX_POOL_BYTES,
    VerifiedVirtqDesc, build_rx_desc_plan, build_tx_desc_plan, compute_virtio_queue_offsets,
    validate_virtio_hdr_len, validate_virtio_modern_notify, validate_virtio_pci_mmio_cap,
    validate_virtio_queue_layout, virtio_avail_ring_offsets, virtio_desc_byte_offset,
    virtio_used_ring_offsets,
};

use crate::arch::{inb, inl, inw, outb, outl, outw};
use crate::pci::{PciAddr, find_virtio_net};
use crate::println;

const MAX_QUEUE_SIZE: usize = VIRTIO_MAX_QUEUE_SIZE;
const MODERN_QUEUE_CAP: usize = 256;
const QUEUE_MEM_BYTES: usize = VIRTIO_QUEUE_MEM_BYTES;
const NUM_RX_BUFFERS: usize = VIRTIO_NUM_RX_BUFFERS;
const BUF_CAPACITY: usize = VIRTIO_BUF_CAPACITY;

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

#[repr(C, align(64))]
struct PacketBuffers {
    rx: [[u8; BUF_CAPACITY]; NUM_RX_BUFFERS],
    tx: [u8; BUF_CAPACITY],
}

#[repr(C, align(4096))]
struct DummyNotifyPage([u8; VIRTIO_NOTIFY_MAP_BYTES]);

static mut RX_QUEUE_MEM: QueueMem = QueueMem([0; QUEUE_MEM_BYTES]);
static mut TX_QUEUE_MEM: QueueMem = QueueMem([0; QUEUE_MEM_BYTES]);
static mut BUFFERS: PacketBuffers = PacketBuffers {
    rx: [[0; BUF_CAPACITY]; NUM_RX_BUFFERS],
    tx: [0; BUF_CAPACITY],
};
/// Dedicated 4 KiB dummy page (`RW- | NX` in `.bss`, never written) backing `notify_base`
/// on `LegacyIo` boots so `LIVE_NIC + 0x10` satisfies M2/M3's 4 KiB `PtrInRegion` invariant
/// identically on both Modern MMIO and Legacy I/O boots.
static mut LEGACY_DUMMY_NOTIFY: DummyNotifyPage = DummyNotifyPage([0; VIRTIO_NOTIFY_MAP_BYTES]);

// M3-B compile-time sink region pins — MUST match `crates/ct-contracts/src/secrecy_policy.rs`
// (`M3_SINK_REGIONS`).
const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(size_of::<QueueMem>() == 131_072);
    assert!(size_of::<PacketBuffers>() == 67_584);
    assert!(offset_of!(PacketBuffers, rx) == 0);
    assert!(offset_of!(PacketBuffers, tx) == 65_536);
    assert!(size_of::<[u8; BUF_CAPACITY]>() == 2_048);
    assert!(size_of::<[[u8; BUF_CAPACITY]; NUM_RX_BUFFERS]>() == VIRTIO_RX_POOL_BYTES);
    assert!(size_of::<VirtqDesc>() == 16);
};

#[repr(C)]
#[derive(Clone, Copy)]
struct Transport {
    is_modern: bool,
    chain_hdr: bool,
    io_base: u16,
    rx_notify_off: u16,
    tx_notify_off: u16,
    notify_mult: u32,
    _pad: u32,
    notify_base: usize,
}

#[repr(C)]
struct QueueState {
    base: usize,
    size: usize,
    avail_off: usize,
    used_off: usize,
    last_used_idx: u16,
    next_avail_idx: u16,
}

impl QueueState {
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

    fn push_avail(&mut self, desc_head: u16) {
        if !validate_virtio_queue_layout(self.size, self.avail_off, self.used_off, 1) {
            return;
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

#[repr(C)]
pub struct VirtioNet {
    transport: Transport,
    hdr_len: usize,
    rxq: QueueState,
    txq: QueueState,
    pub mac: [u8; 6],
    tx_in_flight: bool,
}

// M2/M3 `LIVE_NIC` layout pins — MUST match `crates/ct-contracts/src/steady_state.rs` (`NIC_STRUCT_LEN`
// and `RegionValInv` offsets on `nic_ro_hdr` / `nic_ro_txq`).
const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(size_of::<Transport>() == 0x18);
    assert!(offset_of!(Transport, notify_mult) == 0x08);
    assert!(offset_of!(Transport, notify_base) == 0x10);
    assert!(size_of::<QueueState>() == 0x28);
    assert!(offset_of!(QueueState, base) == 0x00);
    assert!(offset_of!(QueueState, size) == 0x08);
    assert!(offset_of!(QueueState, avail_off) == 0x10);
    assert!(offset_of!(QueueState, used_off) == 0x18);
    assert!(offset_of!(QueueState, last_used_idx) == 0x20);
    assert!(offset_of!(QueueState, next_avail_idx) == 0x22);
    assert!(size_of::<VirtioNet>() == 0x78);
    assert!(offset_of!(VirtioNet, transport) == 0x00);
    assert!(offset_of!(VirtioNet, hdr_len) == 0x18);
    assert!(offset_of!(VirtioNet, rxq) == 0x20);
    assert!(offset_of!(VirtioNet, txq) == 0x48);
    assert!(offset_of!(VirtioNet, mac) == 0x70);
    assert!(offset_of!(VirtioNet, tx_in_flight) == 0x76);
};

impl VirtioNet {
    /// Return the active notify page virtual base address (must equal `mmu::MMIO_NOTIFY_BASE`).
    #[inline]
    pub fn notify_base(&self) -> usize {
        self.transport.notify_base
    }

    /// Discover and initialize the PCI `virtio-net` device.
    pub fn init() -> Option<Self> {
        let (pci, device_id) = find_virtio_net()?;
        pci.enable_bus_master();
        println!(
            "uws: virtio-net at PCI ",
            crate::serial::Hex02(pci.bus),
            ":",
            crate::serial::Hex02(pci.dev),
            ".",
            pci.func,
            " (device ",
            crate::serial::Hex04(device_id),
            ")"
        );

        // Prefer Modern Virtio 1.0 MMIO when PCI vendor capabilities are present;
        // do not fall back to legacy if modern capabilities or layout checks fail.
        match find_modern_caps(pci) {
            ModernCapsProbe::Valid(caps) => Self::init_modern_with_caps(caps),
            ModernCapsProbe::Invalid => {
                println!("uws: virtio-net modern PCI capabilities failed layout validation");
                None
            }
            ModernCapsProbe::None => Self::init_legacy(pci),
        }
    }

    fn init_legacy(pci: PciAddr) -> Option<Self> {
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
        // 3. Negotiate features.
        let dev_features = inl(io_base);
        let guest_features = dev_features & (VIRTIO_NET_F_MAC | VIRTIO_F_ANY_LAYOUT);
        outl(io_base + 0x04, guest_features);
        let chain_hdr = (guest_features & VIRTIO_F_ANY_LAYOUT) == 0;

        let mut mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        if (dev_features & VIRTIO_NET_F_MAC) != 0 {
            for (i, b) in mac.iter_mut().enumerate() {
                *b = inb(io_base + 0x14 + i as u16);
            }
        }

        // 4. Configure RX queue (0) and TX queue (1).
        let rx_base = addr_of_mut!(RX_QUEUE_MEM) as usize;
        let tx_base = addr_of_mut!(TX_QUEUE_MEM) as usize;
        let Some(rxq) = Self::setup_legacy_queue(io_base, 0, rx_base) else {
            outb(io_base + 0x12, 0);
            return None;
        };
        let Some(txq) = Self::setup_legacy_queue(io_base, 1, tx_base) else {
            outb(io_base + 0x12, 0);
            return None;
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
            ")"
        );

        let notify_base = crate::mmu::map_notify_page_fixed(
            addr_of!(LEGACY_DUMMY_NOTIFY) as usize,
            VIRTIO_NOTIFY_MAP_BYTES,
            false,
        );
        let mut nic = Self {
            transport: Transport {
                is_modern: false,
                chain_hdr,
                io_base,
                rx_notify_off: 0,
                tx_notify_off: 0,
                notify_mult: 0,
                _pad: 0,
                notify_base,
            },
            hdr_len,
            rxq,
            txq,
            mac,
            tx_in_flight: false,
        };
        nic.populate_rx_ring();
        Some(nic)
    }

    fn setup_legacy_queue(io_base: u16, q_idx: u16, mem_base: usize) -> Option<QueueState> {
        outw(io_base + 0x0e, q_idx);
        let qsize = inw(io_base + 0x0c) as usize;
        if !(2..=MAX_QUEUE_SIZE).contains(&qsize) || !qsize.is_power_of_two() {
            println!(
                "uws: virtio-net legacy queue ",
                q_idx, " unsupported size ", qsize, " (max ", MAX_QUEUE_SIZE, ")"
            );
            return None;
        }
        let q = QueueState::from_mem(mem_base, qsize)?;
        // SAFETY: `mem_base` is a 128 KiB static buffer (`RX_QUEUE_MEM` or `TX_QUEUE_MEM`).
        unsafe { core::ptr::write_bytes(mem_base as *mut u8, 0, QUEUE_MEM_BYTES) };
        outl(io_base + 0x08, (mem_base >> 12) as u32);
        Some(q)
    }

    fn init_modern_with_caps(caps: ModernCaps) -> Option<Self> {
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

        // 3. Negotiate features: word 0 (MAC) + word 1 (VERSION_1).
        mmio_write_u32(common, 0);
        let dev_f0 = mmio_read_u32(common + 0x04);
        mmio_write_u32(common, 1);
        let dev_f1 = mmio_read_u32(common + 0x04);
        if (dev_f1 & VIRTIO_F_VERSION_1_HI) == 0 {
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern device missing VIRTIO_F_VERSION_1");
            return None;
        }
        mmio_write_u32(common + 0x08, 0);
        mmio_write_u32(common + 0x0c, dev_f0 & VIRTIO_NET_F_MAC);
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

        // 4. Configure RX queue (0) and TX queue (1).
        let rx_base = addr_of_mut!(RX_QUEUE_MEM) as usize;
        let tx_base = addr_of_mut!(TX_QUEUE_MEM) as usize;
        let Some((rxq, rx_notify_off)) = Self::setup_modern_queue(common, 0, rx_base) else {
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern RX queue setup failed");
            return None;
        };
        let Some((txq, tx_notify_off)) = Self::setup_modern_queue(common, 1, tx_base) else {
            mmio_write_u8(common + 0x14, 0);
            println!("uws: virtio-net modern TX queue setup failed");
            return None;
        };

        let hdr_len = VIRTIO_MAX_HDR_LEN;
        if !validate_virtio_hdr_len(hdr_len)
            || !rxq.size.is_power_of_two()
            || !txq.size.is_power_of_two()
            || !validate_virtio_queue_layout(rxq.size, rxq.avail_off, rxq.used_off, 2)
            || !validate_virtio_queue_layout(txq.size, txq.avail_off, txq.used_off, 2)
            || !validate_virtio_modern_notify(
                caps.notify_base,
                caps.notify_cap_len,
                VIRTIO_NOTIFY_MAP_BYTES,
                caps.notify_mult,
                rx_notify_off,
                tx_notify_off,
            )
            || rxq.base != addr_of!(RX_QUEUE_MEM) as usize
            || txq.base != addr_of!(TX_QUEUE_MEM) as usize
        {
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
            ")"
        );

        let mut nic = Self {
            transport: Transport {
                is_modern: true,
                chain_hdr: false,
                io_base: 0,
                rx_notify_off,
                tx_notify_off,
                notify_mult: caps.notify_mult,
                _pad: 0,
                notify_base: caps.notify_base,
            },
            hdr_len,
            rxq,
            txq,
            mac,
            tx_in_flight: false,
        };
        nic.populate_rx_ring();
        Some(nic)
    }

    fn setup_modern_queue(common: usize, q_idx: u16, mem_base: usize) -> Option<(QueueState, u16)> {
        mmio_write_u16(common + 0x16, q_idx);
        let max_size = mmio_read_u16(common + 0x18) as usize;
        if max_size < 2 || !max_size.is_power_of_two() {
            return None;
        }
        let qsize = max_size.min(MODERN_QUEUE_CAP);
        if qsize < 2 || !qsize.is_power_of_two() {
            return None;
        }
        let q = QueueState::from_mem(mem_base, qsize)?;
        mmio_write_u16(common + 0x18, qsize as u16);
        // SAFETY: `mem_base` is a 128 KiB static buffer.
        unsafe { core::ptr::write_bytes(mem_base as *mut u8, 0, QUEUE_MEM_BYTES) };
        let desc_addr = q.base as u64;
        let avail_addr = (q.base + q.avail_off) as u64;
        let used_addr = (q.base + q.used_off) as u64;
        mmio_write_u32(common + 0x20, desc_addr as u32);
        mmio_write_u32(common + 0x24, (desc_addr >> 32) as u32);
        mmio_write_u32(common + 0x28, avail_addr as u32);
        mmio_write_u32(common + 0x2c, (avail_addr >> 32) as u32);
        mmio_write_u32(common + 0x30, used_addr as u32);
        mmio_write_u32(common + 0x34, (used_addr >> 32) as u32);
        let notify_off = mmio_read_u16(common + 0x1e);
        mmio_write_u16(common + 0x1c, 1); // queue_enable = 1
        Some((q, notify_off))
    }

    fn notify_queue(&self, q_idx: u16) {
        if !self.transport.is_modern {
            outw(self.transport.io_base + 0x10, q_idx);
        } else {
            let off = if q_idx == 0 {
                self.transport.rx_notify_off
            } else {
                self.transport.tx_notify_off
            };
            let byte_off = (off as usize) * (self.transport.notify_mult as usize);
            if byte_off <= VIRTIO_NOTIFY_MAP_BYTES - 2 {
                mmio_write_u16(self.transport.notify_base + byte_off, q_idx);
            }
        }
    }

    fn populate_rx_ring(&mut self) {
        let count = NUM_RX_BUFFERS.min(self.rxq.size / 2);
        for i in 0..count {
            self.post_rx_buffer(i);
        }
        self.notify_queue(0);
    }

    fn post_rx_buffer(&mut self, buf_idx: usize) {
        // SAFETY: taking the raw base address of the static DMA RX pool (no reference created).
        let rx_pool_base = unsafe { addr_of!(BUFFERS.rx) as u64 };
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
    /// `local_frame`, and immediately recycle the DMA RX buffer.
    ///
    /// Returns `(0, 0)` if the RX used ring is empty, `(1, 0)` if a descriptor was consumed
    /// with no valid frame payload, or `(1, frame_len)` (`1 <= frame_len <= BUF_CAPACITY`)
    /// when `local_frame[..frame_len]` holds the copied Ethernet frame.
    #[inline(never)]
    fn pop_rx_frame(&mut self, local_frame: &mut [u8; BUF_CAPACITY]) -> (usize, usize) {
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
        let rx_count = NUM_RX_BUFFERS.min(self.rxq.size / 2);
        if buf_idx < rx_count {
            let total_len = (used.len as usize).min(BUF_CAPACITY);
            // Serialize bounds check before reading DMA-shared RX memory (`Spectre-v1` + `TOCTOU` barrier).
            crate::arch::lfence();
            if total_len > self.hdr_len {
                let flen = total_len - self.hdr_len;
                // Copy frame bytes out of DMA-shared `BUFFERS.rx` via `read_volatile` into
                // private kernel stack memory before invoking verified `uws-net`/`uws-tls`
                // parsers so a concurrent/buggy hypervisor cannot mutate packet bytes mid-parse.
                // SAFETY: `buf_idx < NUM_RX_BUFFERS` and `self.hdr_len + flen <= BUF_CAPACITY`.
                // Scrub the DMA RX buffer slot in place immediately after copying so stale
                // `boot_phase` secrets (e.g. GCE metadata OAuth2 tokens) cannot persist into
                // `serve_loop` across the boot-to-serve handoff.
                unsafe {
                    let dma_base = core::ptr::addr_of_mut!(BUFFERS.rx[buf_idx]) as *mut u8;
                    for (i, dst) in local_frame[..flen].iter_mut().enumerate() {
                        *dst = read_volatile(dma_base.add(self.hdr_len + i));
                        write_volatile(dma_base.add(self.hdr_len + i), 0);
                    }
                }
                frame_len = flen;
            }
            self.post_rx_buffer(buf_idx);
            self.notify_queue(0);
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
        if frame_len > 0 && frame_len <= BUF_CAPACITY {
            f(&local_frame[..frame_len]);
            crate::arch::zeroize_bytes(&mut local_frame[..frame_len]);
        }
        true
    }

    /// Transmit a single Ethernet frame synchronously.
    /// @ct_contract(id = VirtioNetSend, name = "virtio_net::VirtioNet::send", public_only, len(frame = 0..=2048))
    #[inline(never)]
    pub fn send(&mut self, frame: &[u8]) {
        if frame.is_empty() || self.hdr_len + frame.len() > BUF_CAPACITY {
            return;
        }
        let q_base = self.txq.base;
        let q_size = self.txq.size;
        let q_avail = self.txq.avail_off;
        let q_used = self.txq.used_off;
        if !validate_virtio_queue_layout(q_size, q_avail, q_used, 2) {
            return;
        }
        if self.tx_in_flight {
            if self
                .txq
                .pop_used_prechecked(q_base, q_size, q_avail, q_used)
                .is_none()
            {
                return;
            }
            self.tx_in_flight = false;
        }
        // Reclaim any completed TX descriptors first (bounded to <= 256 iterations).
        for _ in 0..256 {
            if self
                .txq
                .pop_used_prechecked(q_base, q_size, q_avail, q_used)
                .is_none()
            {
                break;
            }
        }

        // SAFETY: taking the raw base address of the static DMA TX buffer (no reference created).
        let tx_buf_base = unsafe { addr_of!(BUFFERS.tx) as u64 };
        let chain_hdr = !self.transport.is_modern && self.transport.chain_hdr;
        let Some(plan) =
            build_tx_desc_plan(tx_buf_base, q_size, self.hdr_len, chain_hdr, frame.len())
        else {
            return;
        };
        // SAFETY: single-threaded kernel and `!self.tx_in_flight`, so no live TX DMA
        // references `BUFFERS.tx` or TX descriptors 0..2.
        let tx_buf = unsafe { &mut *core::ptr::addr_of_mut!(BUFFERS.tx) };
        for b in &mut tx_buf[..self.hdr_len] {
            *b = 0;
        }
        tx_buf[self.hdr_len..self.hdr_len + frame.len()].copy_from_slice(frame);

        self.txq.write_desc(plan.d0_idx, plan.d0);
        if plan.count == 2 {
            self.txq.write_desc(plan.d1_idx, plan.d1);
        }
        self.txq.push_avail(plan.head);
        self.tx_in_flight = true;
        self.notify_queue(1);
        for _ in 0..1_000_000u32 {
            if self
                .txq
                .pop_used_prechecked(q_base, q_size, q_avail, q_used)
                .is_some()
            {
                self.tx_in_flight = false;
                break;
            }
            crate::arch::pause();
        }
    }
}

// ---------------------------------------------------------------------------
// Modern Virtio 1.0 PCI Capability Discovery & MMIO helpers
// ---------------------------------------------------------------------------

struct ModernCaps {
    common_cfg: usize,
    notify_base: usize,
    notify_cap_len: usize,
    notify_mult: u32,
    device_cfg: usize,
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
    let mut notify_base = 0usize;
    let mut notify_cap_len = 0usize;
    let mut notify_mult = 0u32;
    let mut device_cfg = 0usize;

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
                    let Some((addr, map_len)) = validate_virtio_pci_mmio_cap(
                        cfg_type,
                        pci_cap_len,
                        bar_base,
                        offset,
                        cap_len,
                        mult,
                    ) else {
                        return ModernCapsProbe::Invalid;
                    };
                    let mapped_notify = crate::mmu::map_notify_page_fixed(addr, map_len, true);
                    notify_base = mapped_notify;
                    notify_cap_len = cap_len as usize;
                    notify_mult = mult;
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
                }
                _ => {}
            }
        }
        ptr = next;
    }
    if !saw_virtio_cap {
        return ModernCapsProbe::None;
    }
    if common_cfg == 0 || notify_base == 0 {
        return ModernCapsProbe::Invalid;
    }
    ModernCapsProbe::Valid(ModernCaps {
        common_cfg,
        notify_base,
        notify_cap_len,
        notify_mult,
        device_cfg,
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
