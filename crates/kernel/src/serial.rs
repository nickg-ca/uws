//! 16550 UART on COM1 (0x3F8). GCE exposes this as "serial port 1", readable
//! with `gcloud compute instances get-serial-port-output`.
//!
//! Intentionally `core::fmt`-free: `core::fmt::Arguments` / `core::fmt::write`
//! dispatch dynamically through `&dyn fmt::Display`/`Debug` vtables, introducing
//! indirect calls that M1/M2/M3 machine-code certification forbids in steady-state
//! code paths.

use crate::arch::{inb, outb};

const COM1: u16 = 0x3f8;
const LSR_THR_EMPTY: u8 = 1 << 5;

fn hex_nibble_ascii(nib: u8) -> u8 {
    let d = nib & 0xf;
    let mask = ((9u8.wrapping_sub(d) as i8) >> 7) as u8;
    d.wrapping_add(b'0').wrapping_add(mask & 39)
}

pub struct Serial;

impl Serial {
    pub fn init() {
        outb(COM1 + 1, 0x00); // no interrupts
        outb(COM1 + 3, 0x80); // DLAB on
        outb(COM1, 0x01); // divisor 1 => 115200 baud
        outb(COM1 + 1, 0x00);
        outb(COM1 + 3, 0x03); // 8N1, DLAB off
        outb(COM1 + 2, 0xc7); // FIFO on, clear, 14-byte threshold
        outb(COM1 + 4, 0x03); // DTR | RTS
    }

    fn write_byte(b: u8) {
        // If no UART is present the LSR reads as 0xFF, so this normally exits immediately;
        // bound spins so a stuck UART cannot hang the unikernel.
        let mut spins: u32 = 0;
        while inb(COM1 + 5) & LSR_THR_EMPTY == 0 {
            if spins >= 100_000 {
                return;
            }
            spins += 1;
            crate::arch::pause();
        }
        outb(COM1, b);
    }

    #[inline(never)]
    pub fn write_bytes(bytes: &[u8]) {
        for &b in bytes {
            if b == b'\n' {
                Self::write_byte(b'\r');
            }
            Self::write_byte(b);
        }
    }

    pub fn write_str(s: &str) {
        Self::write_bytes(s.as_bytes());
    }
}

fn format_u64_decimal(mut n: u64, buf: &mut [u8; 20]) -> usize {
    let mut idx = buf.len();
    loop {
        idx -= 1;
        buf[idx] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    idx
}

#[inline(never)]
fn write_u64_hex_fixed(n: u64, nibbles: usize) {
    let mut buf = [b'0'; 16];
    let count = nibbles.min(16);
    let mut i = count;
    let start = 16 - count;
    let mut v = n;
    while i > 0 {
        i -= 1;
        buf[start + i] = hex_nibble_ascii(v as u8);
        v >>= 4;
    }
    Serial::write_bytes(&buf[start..]);
}

pub trait SerialArg {
    fn write_serial(&self);
}

impl SerialArg for str {
    fn write_serial(&self) {
        Serial::write_str(self);
    }
}

impl<T: SerialArg + ?Sized> SerialArg for &T {
    fn write_serial(&self) {
        (**self).write_serial();
    }
}

impl SerialArg for char {
    #[inline(never)]
    fn write_serial(&self) {
        let mut buf = [0u8; 4];
        Serial::write_str(self.encode_utf8(&mut buf));
    }
}

impl SerialArg for bool {
    #[inline(never)]
    fn write_serial(&self) {
        Serial::write_str(if *self { "true" } else { "false" });
    }
}

impl SerialArg for u64 {
    #[inline(never)]
    fn write_serial(&self) {
        let mut buf = [0u8; 20];
        let start = format_u64_decimal(*self, &mut buf);
        if start <= 20 {
            Serial::write_bytes(&buf[start..]);
        }
    }
}

impl SerialArg for u8 {
    fn write_serial(&self) {
        (*self as u64).write_serial();
    }
}

impl SerialArg for u16 {
    fn write_serial(&self) {
        (*self as u64).write_serial();
    }
}

impl SerialArg for u32 {
    fn write_serial(&self) {
        (*self as u64).write_serial();
    }
}

impl SerialArg for usize {
    fn write_serial(&self) {
        (*self as u64).write_serial();
    }
}

impl SerialArg for i32 {
    #[inline(never)]
    fn write_serial(&self) {
        if *self < 0 {
            Serial::write_bytes(b"-");
        }
        (self.unsigned_abs() as u64).write_serial();
    }
}

/// Format a `u64` as lowercase hexadecimal with `"0x"` prefix (`{:#x}`).
pub struct Hex(pub u64);

impl SerialArg for Hex {
    #[inline(never)]
    fn write_serial(&self) {
        Serial::write_bytes(b"0x");
        let mut buf = [0u8; 16];
        let mut idx = buf.len();
        let mut v = self.0;
        loop {
            idx -= 1;
            buf[idx] = hex_nibble_ascii(v as u8);
            v >>= 4;
            if v == 0 {
                break;
            }
        }
        if idx <= 16 {
            Serial::write_bytes(&buf[idx..]);
        }
    }
}

/// Format a `u8` as 2 zero-padded lowercase hex digits (`{:02x}`).
pub struct Hex02(pub u8);

impl SerialArg for Hex02 {
    #[inline(never)]
    fn write_serial(&self) {
        write_u64_hex_fixed(self.0 as u64, 2);
    }
}

/// Format a `u16` as 4 zero-padded lowercase hex digits (`{:04x}`).
pub struct Hex04(pub u16);

impl SerialArg for Hex04 {
    #[inline(never)]
    fn write_serial(&self) {
        write_u64_hex_fixed(self.0 as u64, 4);
    }
}

/// Format a `u32` as `"0x"` followed by 8 zero-padded lowercase hex digits (`{:#010x}`).
pub struct Hex08Prefix(pub u32);

impl SerialArg for Hex08Prefix {
    #[inline(never)]
    fn write_serial(&self) {
        Serial::write_bytes(b"0x");
        write_u64_hex_fixed(self.0 as u64, 8);
    }
}

/// Format a `&str` left-aligned in `width` characters (`{:<width}`).
pub struct PadRight<'a>(pub &'a str, pub usize);

impl SerialArg for PadRight<'_> {
    #[inline(never)]
    fn write_serial(&self) {
        Serial::write_str(self.0);
        let len = self.0.chars().count();
        for _ in len..self.1 {
            Serial::write_bytes(b" ");
        }
    }
}

/// Format a `usize` right-aligned in `width` characters (`{:>width}`).
pub struct PadLeft(pub usize, pub usize);

impl SerialArg for PadLeft {
    #[inline(never)]
    fn write_serial(&self) {
        let mut buf = [0u8; 20];
        let start = format_u64_decimal(self.0 as u64, &mut buf);
        if start <= 20 {
            let len = buf.len() - start;
            for _ in len..self.1 {
                Serial::write_bytes(b" ");
            }
            Serial::write_bytes(&buf[start..]);
        }
    }
}

#[macro_export]
macro_rules! println {
    () => {{
        $crate::serial::Serial::write_bytes(b"\n");
    }};
    ($($arg:expr),+ $(,)?) => {{
        $( $crate::serial::SerialArg::write_serial(&($arg)); )+
        $crate::serial::Serial::write_bytes(b"\n");
    }};
}
