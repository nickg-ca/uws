#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};

use uws_ct_dag::pe::{PeSections, extract_pe32_plus_sections, parse_lld_map_symbols};

pub const TEST_SENTINEL_RIP: u64 = 0x0000_dead_beef_0000;

pub fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

pub fn load_built_kernel() -> (PeSections, Vec<(u64, String)>) {
    let root = workspace_root();
    let efi_path = root.join("target/x86_64-unknown-uefi/release/uws-kernel.efi");
    let map_path = root.join("build/uws-kernel.map");
    assert!(
        efi_path.exists(),
        "missing built kernel image at {}; run `cargo xtask kernel --release` first",
        efi_path.display()
    );
    assert!(
        map_path.exists(),
        "missing kernel linker map at {}; run `cargo xtask kernel --release` first",
        map_path.display()
    );
    let pe_bytes = fs::read(&efi_path).expect("read efi");
    let map_text = fs::read_to_string(&map_path).expect("read map");
    let pe = extract_pe32_plus_sections(&pe_bytes).expect("parse pe");
    let symbols = parse_lld_map_symbols(&map_text, pe.image_base).expect("parse map");
    (pe, symbols)
}

pub fn run_on_large_stack<F, T>(name: &str, f: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .name(name.into())
        .stack_size(64 * 1024 * 1024)
        .spawn(f)
        .expect("spawn test thread")
        .join()
        .expect("test thread panicked")
}

pub const OVMF_REBASED_IMAGE_BASE: u64 = 0x0000_0000_0d6f_2000;
pub const GCE_REBASED_IMAGE_BASE: u64 = 0x0000_0000_3d81_1000;

pub fn load_rebased_kernel(new_base: u64) -> (PeSections, Vec<(u64, String)>) {
    let root = workspace_root();
    let efi_path = root.join("target/x86_64-unknown-uefi/release/uws-kernel.efi");
    let map_path = root.join("build/uws-kernel.map");
    let pe_bytes =
        fs::read(&efi_path).unwrap_or_else(|e| panic!("read {}: {e}", efi_path.display()));
    let map_text = fs::read_to_string(&map_path)
        .unwrap_or_else(|e| panic!("read {}: {e}", map_path.display()));
    let pe = extract_pe32_plus_sections(&pe_bytes).expect("parse PE32+");
    assert!(
        !pe.reloc_ranges.is_empty(),
        "expected non-empty PE32+ .reloc table in {}",
        efi_path.display()
    );
    let reloc_pe = pe.relocated_at(new_base).expect("relocate PE32+");
    let reloc_symbols = parse_lld_map_symbols(&map_text, reloc_pe.image_base)
        .expect("parse LLD map at rebased image_base");
    (reloc_pe, reloc_symbols)
}
