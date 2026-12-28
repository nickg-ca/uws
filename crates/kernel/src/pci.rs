//! PCI Configuration Mechanism #1 (ports `0xCF8` / `0xCFC`) and device discovery.

use crate::arch::{inl, outl};

const CONFIG_ADDRESS: u16 = 0x0cf8;
const CONFIG_DATA: u16 = 0x0cfc;

pub const VENDOR_VIRTIO: u16 = 0x1af4;
pub const DEVICE_VIRTIO_NET_LEGACY: u16 = 0x1000;
pub const DEVICE_VIRTIO_NET_MODERN: u16 = 0x1041;

#[derive(Clone, Copy, Debug)]
pub struct PciAddr {
    pub bus: u8,
    pub dev: u8,
    pub func: u8,
}

impl PciAddr {
    fn cfg_addr(self, offset: u8) -> u32 {
        0x8000_0000
            | ((self.bus as u32) << 16)
            | (((self.dev & 0x1f) as u32) << 11)
            | (((self.func & 0x07) as u32) << 8)
            | ((offset & 0xfc) as u32)
    }

    pub fn read_u32(self, offset: u8) -> u32 {
        outl(CONFIG_ADDRESS, self.cfg_addr(offset));
        inl(CONFIG_DATA)
    }

    pub fn write_u32(self, offset: u8, value: u32) {
        outl(CONFIG_ADDRESS, self.cfg_addr(offset));
        outl(CONFIG_DATA, value);
    }

    pub fn read_u16(self, offset: u8) -> u16 {
        let shift = ((offset & 2) * 8) as u32;
        ((self.read_u32(offset) >> shift) & 0xffff) as u16
    }

    pub fn read_u8(self, offset: u8) -> u8 {
        let shift = ((offset & 3) * 8) as u32;
        ((self.read_u32(offset) >> shift) & 0xff) as u8
    }

    /// Enable I/O Space (bit 0), Memory Space (bit 1), and Bus Mastering (bit 2),
    /// and clear Interrupt Disable (bit 10) so legacy PCI INTx wakeup signals reach the PIC.
    pub fn enable_bus_master(self) {
        let cmd_status = self.read_u32(0x04);
        self.write_u32(0x04, (cmd_status | 0x0007) & !(1u32 << 10));
    }

    /// Return the I/O port base of `bar` (`0..6`) if it is an I/O-space BAR.
    /// If UEFI firmware left the I/O BAR unassigned (`base == 0`), assign a
    /// non-conflicting I/O port range starting at `0xc000`.
    pub fn bar_io_base(self, bar: u8) -> Option<u16> {
        if bar >= 6 {
            return None;
        }
        let reg = 0x10 + bar * 4;
        let raw = self.read_u32(reg);
        if (raw & 1) != 1 {
            return None;
        }
        let base = (raw & 0xfffc) as u16;
        if base != 0 {
            return Some(base);
        }
        let assigned: u16 = 0xc000 + (self.dev as u16) * 0x100;
        self.write_u32(reg, (assigned as u32) | 1);
        self.enable_bus_master();
        Some(assigned)
    }

    /// Return the physical MMIO base of `bar` (`0..6`) if it is a memory-space BAR.
    pub fn bar_mmio_base(self, bar: u8) -> Option<u64> {
        if bar >= 6 {
            return None;
        }
        let low = self.read_u32(0x10 + bar * 4);
        if (low & 1) != 0 {
            return None;
        }
        let kind = (low >> 1) & 0x3;
        let base = if kind == 2 {
            if bar + 1 >= 6 {
                return None;
            }
            let high = self.read_u32(0x10 + (bar + 1) * 4);
            ((high as u64) << 32) | ((low & !0xf) as u64)
        } else {
            (low & !0xf) as u64
        };
        (base != 0).then_some(base)
    }
}

/// Scan PCI buses for a `virtio-net` device (`0x1AF4:0x1000` or `0x1AF4:0x1041`).
pub fn find_virtio_net() -> Option<(PciAddr, u16)> {
    for bus in 0..=255u8 {
        for dev in 0..32u8 {
            let addr0 = PciAddr { bus, dev, func: 0 };
            let id0 = addr0.read_u32(0x00);
            if (id0 & 0xffff) == 0xffff {
                continue;
            }
            let header_type = addr0.read_u8(0x0e);
            let max_func = if (header_type & 0x80) != 0 { 8 } else { 1 };
            for func in 0..max_func {
                let addr = PciAddr { bus, dev, func };
                let id = addr.read_u32(0x00);
                let vendor = (id & 0xffff) as u16;
                let device = (id >> 16) as u16;
                if vendor == VENDOR_VIRTIO
                    && (device == DEVICE_VIRTIO_NET_LEGACY || device == DEVICE_VIRTIO_NET_MODERN)
                {
                    if device == DEVICE_VIRTIO_NET_LEGACY {
                        // Subsystem ID 1 is network card on transitional virtio-pci.
                        let subsys = addr.read_u16(0x2e);
                        if subsys != 1 {
                            continue;
                        }
                    }
                    return Some((addr, device));
                }
            }
        }
    }
    None
}
