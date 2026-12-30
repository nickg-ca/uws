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

    pub fn write_u16(self, offset: u8, value: u16) {
        let aligned = offset & !0x3;
        let shift = ((offset & 2) * 8) as u32;
        let old = self.read_u32(aligned);
        let mask = 0xffffu32 << shift;
        self.write_u32(aligned, (old & !mask) | ((value as u32) << shift));
    }

    /// Enable I/O Space (bit 0), Memory Space (bit 1), and Bus Mastering (bit 2),
    /// and clear Interrupt Disable (bit 10) so legacy PCI INTx wakeup signals reach the PIC.
    pub fn enable_bus_master(self) {
        let cmd_status = self.read_u32(0x04);
        self.write_u32(0x04, (cmd_status | 0x0007) & !(1u32 << 10));
    }

    /// Set `PCI_COMMAND` bit 10 (`Interrupt Disable`) to silence legacy INTx when MSI-X is active.
    pub fn disable_intx(self) {
        let cmd = self.read_u16(0x04);
        self.write_u16(0x04, cmd | (1u16 << 10));
    }

    /// Clear `PCI_COMMAND` bit 10 (`Interrupt Disable`) to restore legacy INTx fallback.
    pub fn enable_intx(self) {
        let cmd = self.read_u16(0x04);
        self.write_u16(0x04, cmd & !(1u16 << 10));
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

    /// Probe the byte size of memory-space `bar` (`0..6`) per PCI Local Bus Spec §6.2.5.1.
    /// Temporarily disables I/O and Memory decode (bits 0..1) while sizing and restores both
    /// the BAR register(s) and `PCI_COMMAND` immediately afterward.
    pub fn bar_mmio_size(self, bar: u8) -> Option<u64> {
        if bar >= 6 {
            return None;
        }
        let reg = 0x10 + bar * 4;
        let orig_low = self.read_u32(reg);
        if (orig_low & 1) != 0 {
            return None;
        }
        let kind = (orig_low >> 1) & 0x3;
        let is_64 = kind == 2;
        if is_64 && bar + 1 >= 6 {
            return None;
        }

        let orig_cmd = self.read_u16(0x04);
        self.write_u16(0x04, orig_cmd & !0x0003);

        let orig_high = if is_64 { self.read_u32(reg + 4) } else { 0 };
        self.write_u32(reg, 0xffff_ffff);
        if is_64 {
            self.write_u32(reg + 4, 0xffff_ffff);
        }
        let mask_low = self.read_u32(reg) & !0xf;
        let mask_high = if is_64 { self.read_u32(reg + 4) } else { 0 };

        self.write_u32(reg, orig_low);
        if is_64 {
            self.write_u32(reg + 4, orig_high);
        }
        self.write_u16(0x04, orig_cmd);

        if is_64 {
            let mask = ((mask_high as u64) << 32) | (mask_low as u64);
            if mask == 0 {
                return None;
            }
            Some((!mask).wrapping_add(1))
        } else {
            if mask_low == 0 {
                return None;
            }
            Some(((!mask_low).wrapping_add(1)) as u64)
        }
    }

    /// Walk the PCI capability list for MSI-X (`Cap ID 0x11`) and validate its table/PBA
    /// layout via Verus-verified `uws_net::validate_pci_msix_cap`.
    pub fn find_msix_cap(self) -> Option<PciMsixCap> {
        let status = self.read_u16(0x06);
        if (status & (1 << 4)) == 0 {
            return None;
        }
        let mut ptr = self.read_u8(0x34) & !0x3;
        for _ in 0..48 {
            if ptr < 0x40 {
                break;
            }
            let cap_id = self.read_u8(ptr);
            let next = self.read_u8(ptr + 1) & !0x3;
            if cap_id == 0x11 {
                let Some(pba_off_reg) = ptr.checked_add(8) else {
                    return None;
                };
                let msg_ctrl = self.read_u16(ptr + 2);
                let table_size = (msg_ctrl & 0x07ff).saturating_add(1);
                let table_dword = self.read_u32(ptr + 4);
                let table_bir = (table_dword & 0x7) as u8;
                let table_offset = table_dword & !0x7;
                let pba_dword = self.read_u32(pba_off_reg);
                let pba_bir = (pba_dword & 0x7) as u8;
                let pba_offset = pba_dword & !0x7;
                let table_bar_phys = self.bar_mmio_base(table_bir)?;
                let table_bar_size = self.bar_mmio_size(table_bir)?;
                let pba_bar_size = if pba_bir == table_bir {
                    table_bar_size
                } else {
                    self.bar_mmio_size(pba_bir)?
                };
                if !uws_net::validate_pci_msix_cap(
                    table_size,
                    table_bir,
                    table_offset,
                    table_bar_size,
                    pba_bir,
                    pba_offset,
                    pba_bar_size,
                ) {
                    return None;
                }
                return Some(PciMsixCap {
                    cap_ptr: ptr,
                    table_size,
                    table_bir,
                    table_offset,
                    table_bar_phys,
                    table_bar_size,
                    pba_bir,
                    pba_offset,
                    pba_bar_size,
                });
            }
            ptr = next;
        }
        None
    }

    /// Update MSI-X `Message Control` bits: bit 15 (`MSI-X Enable`) and bit 14 (`Function Mask`).
    pub fn set_msix_control(self, cap_ptr: u8, enable: bool, func_mask: bool) {
        let mut msg_ctrl = self.read_u16(cap_ptr + 2);
        if enable {
            msg_ctrl |= 1u16 << 15;
        } else {
            msg_ctrl &= !(1u16 << 15);
        }
        if func_mask {
            msg_ctrl |= 1u16 << 14;
        } else {
            msg_ctrl &= !(1u16 << 14);
        }
        self.write_u16(cap_ptr + 2, msg_ctrl);
    }
}

/// Validated PCI MSI-X capability (`Cap ID 0x11`) descriptor.
#[derive(Clone, Copy, Debug)]
pub struct PciMsixCap {
    pub cap_ptr: u8,
    pub table_size: u16,
    #[allow(dead_code)]
    pub table_bir: u8,
    pub table_offset: u32,
    pub table_bar_phys: u64,
    #[allow(dead_code)]
    pub table_bar_size: u64,
    #[allow(dead_code)]
    pub pba_bir: u8,
    #[allow(dead_code)]
    pub pba_offset: u32,
    #[allow(dead_code)]
    pub pba_bar_size: u64,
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
