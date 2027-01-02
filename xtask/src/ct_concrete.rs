// ---------------------------------------------------------------------------
// Post-Link x86_64 Machine-Code Constant-Time Proof Gate (BOOTX64.EFI)
// ---------------------------------------------------------------------------

use std::fs;
use std::path::Path;
use std::time::Instant;

use crate::{
    PeSections, Result, extract_pe32_plus_sections, find_crate_symbol, find_tls_symbol,
    format_rip_symbol, parse_lld_map_symbols_checked,
};

pub(crate) fn verify_bootx64_machine_code_ct(
    efi_path: &Path,
    map_path: &Path,
    verbose: bool,
) -> Result {
    use std::mem::{offset_of, size_of};
    use uws_tls::TrafficKeys;
    use uws_tls::p256::p256_n_minus_2;
    use uws_x86_ct::concrete::verifier::{
        CachedCallSite, CalleeContract, MemLayout, NamedReleaseSpec, RelCpu,
        init_ms_x64_nonvolatile_params, verify_function_ct_with_contracts,
        verify_function_ct_with_release, word_from_public_exec, write_mem_rel_exec,
        write_reg_rel_exec,
    };
    use uws_x86_ct::isa::model::{RelFlags, SecBit, SecByte, Width};

    const STACK_BASE: u64 = 0x0000_7fff_0000_0000;
    const STACK_LEN: usize = 65_536;
    const ARENA_BASE: u64 = 0x0000_7ffe_0000_0000;
    const ARENA_LEN: usize = 65_536;
    const ARENA_SLOT_STRIDE: usize = 8192;
    const GUARD_BAND: usize = 64;
    const SENTINEL_RIP: u64 = 0x0000_dead_beef_0000;

    let started = Instant::now();
    let pe_bytes = fs::read(efi_path).map_err(|e| format!("read {}: {e}", efi_path.display()))?;
    let map_text =
        fs::read_to_string(map_path).map_err(|e| format!("read {}: {e}", map_path.display()))?;

    let pe = extract_pe32_plus_sections(&pe_bytes)?;
    let symbols = parse_lld_map_symbols_checked(&map_text, &pe)?;

    struct CtHarness<'a> {
        pe: &'a PeSections,
        symbols: &'a [(u64, String)],
        stack: Vec<SecByte>,
        stack_perm: Vec<u8>,
        arena: Vec<SecByte>,
        arena_perm: Vec<u8>,
        sbx_stack: Vec<SecByte>,
        sbx_stack_perm: Vec<u8>,
        sbx_arena: Vec<SecByte>,
        sbx_arena_perm: Vec<u8>,
        cache: Vec<CachedCallSite>,
        cpu: RelCpu,
        entry_rsp: u64,
        next_slot: usize,
        verified_count: usize,
        verbose: bool,
        extra_pub_base: u64,
        extra_pub: &'static [u8],
    }

    impl<'a> CtHarness<'a> {
        fn new(pe: &'a PeSections, symbols: &'a [(u64, String)], verbose: bool) -> Self {
            const TLS_SIMD_CAPS_VAL: &[u8] = &[0x0f, 0, 0, 0, 0, 0, 0, 0];
            let (extra_pub_base, extra_pub): (u64, &'static [u8]) =
                match uws_ct_contracts::steady_state::find_static_symbol_span(
                    symbols,
                    "TLS_SIMD_CAPS",
                    8,
                ) {
                    Ok((vma, _)) => (vma, TLS_SIMD_CAPS_VAL),
                    Err(_) => (0, &[]),
                };
            let entry_rsp = STACK_BASE + (STACK_LEN as u64) - 512;
            Self {
                pe,
                symbols,
                stack: vec![SecByte::Secret; STACK_LEN],
                stack_perm: vec![0u8; STACK_LEN],
                arena: vec![SecByte::Secret; ARENA_LEN],
                arena_perm: vec![0u8; ARENA_LEN],
                sbx_stack: vec![SecByte::Secret; STACK_LEN],
                sbx_stack_perm: vec![0u8; STACK_LEN],
                sbx_arena: vec![SecByte::Secret; ARENA_LEN],
                sbx_arena_perm: vec![0u8; ARENA_LEN],
                cache: vec![CachedCallSite::empty(); 256],
                cpu: RelCpu {
                    regs: [SecByte::Secret; 128],
                    ymm: uws_x86_ct::concrete::verifier::init_ms_x64_ymm(),
                    flags: RelFlags {
                        cf: SecBit::Secret,
                        pf: SecBit::Secret,
                        af: SecBit::Secret,
                        zf: SecBit::Secret,
                        sf: SecBit::Secret,
                        of: SecBit::Secret,
                        df: SecBit::Public(false),
                    },
                    rip: 0,
                },
                entry_rsp,
                next_slot: 0,
                verified_count: 0,
                verbose,
                extra_pub_base,
                extra_pub,
            }
        }

        fn reset(&mut self, entry_rip: u64) {
            self.stack.fill(SecByte::Secret);
            self.stack_perm[..GUARD_BAND].fill(0);
            self.stack_perm[GUARD_BAND..].fill(3);
            self.arena.fill(SecByte::Secret);
            self.arena_perm.fill(0);
            self.next_slot = 0;

            self.cpu = RelCpu {
                regs: [SecByte::Secret; 128],
                ymm: uws_x86_ct::concrete::verifier::init_ms_x64_ymm(),
                flags: RelFlags {
                    cf: SecBit::Secret,
                    pf: SecBit::Secret,
                    af: SecBit::Secret,
                    zf: SecBit::Secret,
                    sf: SecBit::Secret,
                    of: SecBit::Secret,
                    df: SecBit::Public(false),
                },
                rip: entry_rip,
            };
            init_ms_x64_nonvolatile_params(&mut self.cpu.regs);
            self.set_reg_pub(4, self.entry_rsp);
        }

        fn alloc_arena(&mut self, len: usize, perm: u8) -> u64 {
            let slot = self.next_slot;
            self.next_slot += 1;
            let off = slot * ARENA_SLOT_STRIDE + GUARD_BAND;
            assert!(off + len + GUARD_BAND <= ARENA_LEN);
            self.arena_perm[off..off + len].fill(perm);
            ARENA_BASE + (off as u64)
        }

        fn alloc_ro(&mut self, len: usize) -> u64 {
            self.alloc_arena(len, 1)
        }

        fn alloc_rw(&mut self, len: usize) -> u64 {
            self.alloc_arena(len, 3)
        }

        fn write_arena_public_bytes(&mut self, ptr: u64, byte_off: usize, data: &[u8]) {
            let base = (ptr - ARENA_BASE) as usize + byte_off;
            for (i, &b) in data.iter().enumerate() {
                self.arena[base + i] = SecByte::Public(b);
            }
        }

        fn set_reg_pub(&mut self, reg: u8, val: u64) {
            write_reg_rel_exec(
                &mut self.cpu.regs,
                reg,
                Width::W64,
                true,
                word_from_public_exec(val),
            );
        }

        fn set_stack_u64_pub(&mut self, rsp_off: u64, val: u64) {
            let off = ((self.entry_rsp + rsp_off) - STACK_BASE) as usize;
            for (i, &b) in val.to_le_bytes().iter().enumerate() {
                self.stack[off + i] = SecByte::Public(b);
            }
        }

        fn verify(
            &mut self,
            label: &str,
            max_steps: usize,
            contracts: &[CalleeContract],
        ) -> Result {
            let cfg = MemLayout {
                rdata: &self.pe.rdata,
                rdata_base: self.pe.rdata_base,
                extra_pub: self.extra_pub,
                extra_pub_base: self.extra_pub_base,
                stack_perm: &self.stack_perm,
                stack_base: STACK_BASE,
                arena_perm: &self.arena_perm,
                arena_base: ARENA_BASE,
            };
            if !cfg.check_wf(self.stack.len(), self.arena.len()) {
                return Err(format!("invalid MemLayout wf() for `{label}`"));
            }
            let snap = self.cpu;
            if !write_mem_rel_exec(
                &snap,
                &cfg,
                &mut self.stack,
                &mut self.arena,
                self.entry_rsp,
                Width::W64,
                word_from_public_exec(SENTINEL_RIP),
            ) {
                return Err(format!("failed to write sentinel return RIP for `{label}`"));
            }

            let entry_vma = self.cpu.rip;
            let mut cache_len = 0usize;
            verify_function_ct_with_contracts(
                &mut self.cpu,
                &cfg,
                &mut self.stack,
                &mut self.arena,
                &self.pe.code,
                self.pe.code_base,
                self.entry_rsp,
                SENTINEL_RIP,
                max_steps,
                contracts,
                &mut self.sbx_stack,
                &mut self.sbx_stack_perm,
                &mut self.sbx_arena,
                &mut self.sbx_arena_perm,
                &mut self.cache,
                &mut cache_len,
            )
            .map_err(|v| {
                let loc = format_rip_symbol(self.symbols, v.rip);
                format!(
                    "BOOTX64.EFI machine-code constant-time proof FAILED in `{label}` at RIP={:#x} ({loc}): {:?}",
                    v.rip, v.kind
                )
            })?;

            self.verified_count += 1;
            if self.verbose {
                println!(
                    "  [{:02}] PASS  vma={entry_vma:#012x}  contracts={}  {label}",
                    self.verified_count,
                    contracts.len()
                );
            }
            Ok(())
        }

        #[allow(clippy::too_many_arguments)]
        fn verify_with_release(
            &mut self,
            label: &str,
            max_steps: usize,
            contracts: &[CalleeContract],
            release: &NamedReleaseSpec,
        ) -> Result {
            let cfg = MemLayout {
                rdata: &self.pe.rdata,
                rdata_base: self.pe.rdata_base,
                extra_pub: self.extra_pub,
                extra_pub_base: self.extra_pub_base,
                stack_perm: &self.stack_perm,
                stack_base: STACK_BASE,
                arena_perm: &self.arena_perm,
                arena_base: ARENA_BASE,
            };
            if !cfg.check_wf(self.stack.len(), self.arena.len()) {
                return Err(format!("invalid MemLayout wf() for `{label}`"));
            }
            let snap = self.cpu;
            if !write_mem_rel_exec(
                &snap,
                &cfg,
                &mut self.stack,
                &mut self.arena,
                self.entry_rsp,
                Width::W64,
                word_from_public_exec(SENTINEL_RIP),
            ) {
                return Err(format!("failed to write sentinel return RIP for `{label}`"));
            }

            let entry_vma = self.cpu.rip;
            let mut cache_len = 0usize;
            verify_function_ct_with_release(
                &mut self.cpu,
                &cfg,
                &mut self.stack,
                &mut self.arena,
                &self.pe.code,
                self.pe.code_base,
                self.entry_rsp,
                SENTINEL_RIP,
                max_steps,
                contracts,
                release,
                &mut self.sbx_stack,
                &mut self.sbx_stack_perm,
                &mut self.sbx_arena,
                &mut self.sbx_arena_perm,
                &mut self.cache,
                &mut cache_len,
            )
            .map_err(|v| {
                let loc = format_rip_symbol(self.symbols, v.rip);
                format!(
                    "BOOTX64.EFI machine-code constant-time proof FAILED in `{label}` at RIP={:#x} ({loc}): {:?}",
                    v.rip, v.kind
                )
            })?;

            self.verified_count += 1;
            if self.verbose {
                println!(
                    "  [{:02}] PASS  vma={entry_vma:#012x}  release=1  {label}",
                    self.verified_count,
                );
            }
            Ok(())
        }
    }

    if verbose {
        println!("=== uws BOOTX64.EFI x86_64 Machine-Code Constant-Time Audit ===");
        println!("Binary : {}", efi_path.display());
        println!(
            ".text  : base={:#x}, size={} B | .rdata: base={:#x}, size={} B",
            pe.code_base,
            pe.code.len(),
            pe.rdata_base,
            pe.rdata.len()
        );
    }
    let mut h = CtHarness::new(&pe, &symbols, verbose);

    // 1. Direct verification of P-256 4x64-bit CIOS Montgomery, modular, and CT table primitives.
    let p256_fp_mont_mul64_vma = find_tls_symbol(&symbols, "p256", "p256_fp_mont_mul64")?;
    let p256_fn_mont_mul64_vma = find_tls_symbol(&symbols, "p256", "p256_fn_mont_mul64")?;
    let p256_fn_mul_mod_vma = find_tls_symbol(&symbols, "p256", "p256_fn_mul_mod")?;
    for (fn_name, max_steps) in [("u256_add_mod", 50_000usize), ("u256_sub_mod", 50_000)] {
        let vma = find_tls_symbol(&symbols, "p256", fn_name)?;
        h.reset(vma);
        let sret = h.alloc_rw(32);
        let a = h.alloc_ro(32);
        let b = h.alloc_ro(32);
        let m = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        h.set_reg_pub(9, m);
        h.verify(&format!("p256::{fn_name}"), max_steps, &[])?;
    }

    for fn_name in [
        "p256_fp_mont_mul64",
        "p256_fn_mont_mul64",
        "p256_fp_mul_mod",
        "p256_fn_mul_mod",
    ] {
        let vma = find_tls_symbol(&symbols, "p256", fn_name)?;
        h.reset(vma);
        let sret = h.alloc_rw(32);
        let a = h.alloc_ro(32);
        let b = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        h.verify(&format!("p256::{fn_name}"), 200_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "u256_reduce_once")?;
        h.reset(vma);
        let sret = h.alloc_rw(32);
        let a = h.alloc_ro(32);
        let m = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, m);
        h.verify("p256::u256_reduce_once", 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "u256_cmov")?;
        h.reset(vma);
        let sret = h.alloc_rw(32);
        let a = h.alloc_ro(32);
        let b = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        // r9 (choice) remains Secret
        h.verify("p256::u256_cmov", 50_000, &[])?;
    }

    {
        let fn_name = "u64x4_is_zero_ct";
        let vma = find_tls_symbol(&symbols, "p256", fn_name)?;
        h.reset(vma);
        let a = h.alloc_ro(32);
        h.set_reg_pub(1, a);
        h.verify(&format!("p256::{fn_name}"), 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "u64x4_eq_ct")?;
        h.reset(vma);
        let a = h.alloc_ro(32);
        let b = h.alloc_ro(32);
        h.set_reg_pub(1, a);
        h.set_reg_pub(2, b);
        h.verify("p256::u64x4_eq_ct", 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "point64_cmov")?;
        h.reset(vma);
        let sret = h.alloc_rw(96);
        let a = h.alloc_ro(96);
        let b = h.alloc_ro(96);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        // r9 (choice) remains Secret
        h.verify("p256::point64_cmov", 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "select_base_precomp_ct")?;
        h.reset(vma);
        let sret = h.alloc_rw(64);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, 0); // public window index 0..64; r8 (nibble) remains Secret
        h.verify("p256::select_base_precomp_ct", 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "select_window_point64_ct")?;
        h.reset(vma);
        let sret = h.alloc_rw(96);
        let tbl = h.alloc_ro(16 * 96);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, tbl); // r8 (nibble) remains Secret
        h.verify("p256::select_window_point64_ct", 50_000, &[])?;
    }

    // 2. Direct verification of constant-time equality / zero checks, SHA-256, AES-128-GCM,
    //    and ChaCha20-Poly1305 primitives.
    for (fn_name, len) in [("ct_eq_16", 16usize), ("ct_eq_32", 32usize)] {
        let vma = find_tls_symbol(&symbols, "aead", fn_name)?;
        h.reset(vma);
        let a = h.alloc_ro(len);
        let b = h.alloc_ro(len);
        h.set_reg_pub(1, a);
        h.set_reg_pub(2, b);
        h.verify(&format!("aead::{fn_name}"), 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "ct_is_zero_32")?;
        h.reset(vma);
        let a = h.alloc_ro(32);
        h.set_reg_pub(1, a);
        h.verify("aead::ct_is_zero_32", 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "sha256", "compress_block")?;
        h.reset(vma);
        let state = h.alloc_rw(32);
        let block = h.alloc_ro(64);
        h.set_reg_pub(1, state);
        h.set_reg_pub(2, block);
        h.set_reg_pub(8, 64);
        h.verify("sha256::compress_block", 100_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "aes_sbox_ct")?;
        h.reset(vma);
        // rcx (input byte x) remains Secret
        h.verify("aead::aes_sbox_ct", 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "aes128_expand_key")?;
        h.reset(vma);
        let sret = h.alloc_rw(176);
        let key = h.alloc_ro(16);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, key);
        h.verify("aead::aes128_expand_key", 100_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "aes128_encrypt_block")?;
        h.reset(vma);
        let sret = h.alloc_rw(16);
        let rk = h.alloc_ro(176);
        let block = h.alloc_ro(16);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, rk);
        h.set_reg_pub(8, block);
        h.verify("aead::aes128_encrypt_block", 1_000_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "ghash_mul")?;
        h.reset(vma);
        // rcx, rdx, r8, r9 (x_hi, x_lo, h_hi, h_lo) all remain Secret
        h.verify("aead::ghash_mul", 100_000, &[])?;
    }

    {
        let vma = uws_ct_contracts::steady_state::find_symbol_vma(
            &symbols,
            "uws_aes128_ctr_ghash_stitched_aesni",
        )?;
        h.reset(vma);
        let rk = h.alloc_ro(176);
        let nonce = h.alloc_ro(12);
        let h_be = h.alloc_ro(16);
        let y_be = h.alloc_rw(16);
        let bulk_len = 192usize;
        let in_pt = h.alloc_ro(bulk_len);
        let out_ct = h.alloc_rw(bulk_len);
        h.set_reg_pub(1, rk);
        h.set_reg_pub(2, nonce);
        h.set_reg_pub(8, h_be);
        h.set_reg_pub(9, y_be);
        h.set_stack_u64_pub(0x28, in_pt);
        h.set_stack_u64_pub(0x30, out_ct);
        h.set_stack_u64_pub(0x38, bulk_len as u64);
        h.verify(
            "simd_aead::uws_aes128_ctr_ghash_stitched_aesni(192 B)",
            100_000,
            &[],
        )?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "chacha20_block")?;
        h.reset(vma);
        let sret = h.alloc_rw(64);
        let key = h.alloc_ro(32);
        let nonce = h.alloc_ro(12);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, key);
        // r8 (counter) remains Secret
        h.set_reg_pub(9, nonce);
        h.verify("aead::chacha20_block", 100_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "poly1305_blocks")?;
        h.reset(vma);
        let acc = h.alloc_rw(40);
        let r = h.alloc_ro(40);
        let data = h.alloc_ro(32);
        h.set_reg_pub(1, acc);
        h.set_reg_pub(2, r);
        h.set_reg_pub(8, data);
        h.set_reg_pub(9, 32);
        // [entry_rsp + 0x28] (hibi) remains Secret on stack
        h.verify("aead::poly1305_blocks", 100_000, &[])?;
    }

    {
        let vma = symbols
            .iter()
            .find(|(_, name)| name == "uws_poly1305_blocks_avx2")
            .map(|(addr, _)| *addr)
            .ok_or("symbol `uws_poly1305_blocks_avx2` not found in map")?;
        h.reset(vma);
        let acc = h.alloc_rw(40);
        let r_sched = h.alloc_ro(288);
        let data = h.alloc_ro(192);
        h.set_reg_pub(1, acc);
        h.set_reg_pub(2, r_sched);
        h.set_reg_pub(8, data);
        h.set_reg_pub(9, 192);
        h.verify("uws_poly1305_blocks_avx2", 100_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "aead", "poly1305_finalize")?;
        h.reset(vma);
        let sret = h.alloc_rw(16);
        let acc = h.alloc_ro(40);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, acc);
        // r8, r9, [entry_rsp+0x28], [entry_rsp+0x30] (s0..s3) remain Secret
        h.verify("aead::poly1305_finalize", 50_000, &[])?;
    }

    // 3. Direct whole-program verification of 5-limb radix-2^51 X25519 field arithmetic & full scalar ladders.
    {
        let vma = find_tls_symbol(&symbols, "x25519", "fe_mul")?;
        h.reset(vma);
        let sret = h.alloc_rw(40);
        let a = h.alloc_ro(40);
        let b = h.alloc_ro(40);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        h.verify("x25519::fe_mul", 100_000, &[])?;
    }

    for fn_name in ["fe_sq", "fe_mul121665"] {
        let vma = find_tls_symbol(&symbols, "x25519", fn_name)?;
        h.reset(vma);
        let sret = h.alloc_rw(40);
        let a = h.alloc_ro(40);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.verify(&format!("x25519::{fn_name}"), 100_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "x25519", "fe_cswap")?;
        h.reset(vma);
        let f = h.alloc_rw(40);
        let g = h.alloc_rw(40);
        h.set_reg_pub(1, f);
        h.set_reg_pub(2, g);
        // r8 (swap bit) remains Secret
        h.verify("x25519::fe_cswap", 50_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "x25519", "fe_invert")?;
        h.reset(vma);
        let sret = h.alloc_rw(40);
        let z = h.alloc_ro(40);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, z);
        h.verify("x25519::fe_invert", 2_000_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "x25519", "fe_to_bytes")?;
        h.reset(vma);
        let sret = h.alloc_rw(32);
        let fe = h.alloc_ro(40);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, fe);
        h.verify("x25519::fe_to_bytes", 100_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "x25519", "x25519")?;
        h.reset(vma);
        let sret = h.alloc_rw(32);
        let scalar = h.alloc_ro(32);
        let u_bytes = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, scalar);
        h.set_reg_pub(8, u_bytes);
        h.verify("x25519::x25519", 10_000_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "x25519", "x25519_basepoint")?;
        h.reset(vma);
        let sret = h.alloc_rw(32);
        let scalar = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, scalar);
        h.verify("x25519::x25519_basepoint", 10_000_000, &[])?;
    }

    // 4. Direct end-to-end verification of TLS 1.3 key derivation and record encryption
    //    across both cipher suites (`TLS_AES_128_GCM_SHA256` and `TLS_CHACHA20_POLY1305_SHA256`),
    //    stepping through HKDF-Expand-Label, HMAC-SHA256, SHA-256, AES-128-GCM, ChaCha20-Poly1305,
    //    `___rust_probestack`, `memcpy`, and `memset`.
    let tk_size = size_of::<TrafficKeys>();
    let tk_suite_off = offset_of!(TrafficKeys, cipher_suite);
    let derive_vma = find_tls_symbol(&symbols, "", "derive_traffic_keys")?;
    let encrypt_vma = find_tls_symbol(&symbols, "", "encrypt_tls13_record")?;

    for (suite_name, suite_id) in [
        ("TLS_AES_128_GCM_SHA256", 0x1301u16),
        ("TLS_CHACHA20_POLY1305_SHA256", 0x1303u16),
    ] {
        h.reset(derive_vma);
        let sret = h.alloc_rw(tk_size);
        let secret = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, suite_id as u64);
        h.set_reg_pub(8, secret);
        h.verify(
            &format!("derive_traffic_keys({suite_name})"),
            5_000_000,
            &[],
        )?;

        h.reset(encrypt_vma);
        let keys_ptr = h.alloc_ro(tk_size);
        h.write_arena_public_bytes(keys_ptr, tk_suite_off, &suite_id.to_le_bytes());
        let pt_len = 135usize;
        let out_len = 2200usize;
        let pt_ptr = h.alloc_ro(pt_len);
        let out_ptr = h.alloc_rw(out_len);
        h.set_reg_pub(1, keys_ptr);
        // rdx (seq) and r8 (inner_content_type) remain Secret!
        h.set_reg_pub(9, pt_ptr);
        h.set_stack_u64_pub(0x28, pt_len as u64);
        h.set_stack_u64_pub(0x30, out_ptr);
        h.set_stack_u64_pub(0x38, out_len as u64);
        h.verify(
            &format!("encrypt_tls13_record({suite_name})"),
            10_000_000,
            &[],
        )?;
    }

    // 5. Compositional verification of P-256 4x64-bit Montgomery Jacobian curve arithmetic,
    //    addition-chain F_p inversion, precomputed base-point comb scalar multiplication,
    //    4-bit windowed general scalar multiplication, public key derivation, and deterministic
    //    ECDSA signing using Verus-proved (`spec_decoded_trace_ct_sound`) sandbox contracts.
    let point_double_mont64_vma = find_tls_symbol(&symbols, "p256", "point_double_mont64")?;
    let point_add_mont64_vma = find_tls_symbol(&symbols, "p256", "point_add_mont64")?;
    let p256_contracts = [
        CalleeContract {
            entry_rip: p256_fp_mont_mul64_vma,
            sret_len: 32,
            arg1_len: 32,
            arg2_len: 32,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 100_000,
        },
        CalleeContract {
            entry_rip: p256_fn_mont_mul64_vma,
            sret_len: 32,
            arg1_len: 32,
            arg2_len: 32,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 100_000,
        },
        CalleeContract {
            entry_rip: p256_fn_mul_mod_vma,
            sret_len: 32,
            arg1_len: 32,
            arg2_len: 32,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 200_000,
        },
        CalleeContract {
            entry_rip: point_double_mont64_vma,
            sret_len: 96,
            arg1_len: 96,
            arg2_len: 0,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 100_000,
        },
        CalleeContract {
            entry_rip: point_add_mont64_vma,
            sret_len: 96,
            arg1_len: 96,
            arg2_len: 96,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 100_000,
        },
    ];

    {
        let inv_vma = find_tls_symbol(&symbols, "p256", "p256_fp_inv_mont64")?;
        h.reset(inv_vma);
        let sret = h.alloc_rw(32);
        let base = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, base);
        h.verify("p256::p256_fp_inv_mont64", 250_000, &p256_contracts)?;
    }

    {
        let pow_vma = find_tls_symbol(&symbols, "p256", "p256_fn_pow_mod")?;
        h.reset(pow_vma);
        let sret = h.alloc_rw(32);
        let base = h.alloc_ro(32);
        let exp = h.alloc_ro(32);
        for (idx, limb) in p256_n_minus_2().iter().enumerate() {
            h.write_arena_public_bytes(exp, idx * 4, &limb.to_le_bytes());
        }
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, base);
        h.set_reg_pub(8, exp);
        h.verify("p256::p256_fn_pow_mod(n_minus_2)", 250_000, &p256_contracts)?;
    }

    {
        h.reset(point_double_mont64_vma);
        let sret = h.alloc_rw(96);
        let p = h.alloc_ro(96);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, p);
        h.verify("p256::point_double_mont64", 250_000, &p256_contracts)?;
    }

    {
        h.reset(point_add_mont64_vma);
        let sret = h.alloc_rw(96);
        let p = h.alloc_ro(96);
        let q = h.alloc_ro(96);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, p);
        h.set_reg_pub(8, q);
        h.verify("p256::point_add_mont64", 250_000, &p256_contracts)?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "point_add_mixed_mont64")?;
        h.reset(vma);
        let sret = h.alloc_rw(96);
        let p1 = h.alloc_ro(96);
        let qx_m = h.alloc_ro(32);
        let qy_m = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, p1);
        h.set_reg_pub(8, qx_m);
        h.set_reg_pub(9, qy_m);
        // [entry_rsp + 0x28] (`q_is_inf`) remains Secret on stack
        h.verify("p256::point_add_mixed_mont64", 250_000, &p256_contracts)?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "point_base_scalar_mul_affine")?;
        h.reset(vma);
        let sret = h.alloc_rw(64);
        let scalar = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, scalar);
        h.verify(
            "p256::point_base_scalar_mul_affine",
            5_000_000,
            &p256_contracts,
        )?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p256", "point_scalar_mul_affine")?;
        h.reset(vma);
        let sret = h.alloc_rw(64);
        let p = h.alloc_ro(96);
        let scalar = h.alloc_ro(32);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, p);
        h.set_reg_pub(8, scalar);
        h.verify("p256::point_scalar_mul_affine", 5_000_000, &p256_contracts)?;
    }

    // 5b. Constant-time verification of HMAC-SHA384 and P-384 (secp384r1) 6x64-bit
    //     Montgomery Jacobian arithmetic, F_p/F_n inversion, fixed-base comb scalar
    //     multiplication, keygen, public key derivation, raw & DER ECDSA signing,
    //     and DCE-resistant zeroization helpers.
    {
        // Whole-program LTO specialized `key.len == 48` (dead-arg eliminated), shifting
        // `(msg.ptr, msg.len)` into `(r8, r9)`.
        let vma = find_tls_symbol(&symbols, "hmac_sha384", "hmac_sha384")?;
        h.reset(vma);
        let sret = h.alloc_rw(48);
        let key = h.alloc_ro(48);
        let msg_len = 145usize;
        let msg = h.alloc_ro(msg_len);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, key);
        h.set_reg_pub(8, msg);
        h.set_reg_pub(9, msg_len as u64);
        h.verify("hmac_sha384::hmac_sha384(48, 145)", 500_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "hmac_sha384", "zeroize_u64x8")?;
        h.reset(vma);
        let ptr = h.alloc_rw(64);
        h.set_reg_pub(1, ptr);
        h.verify("hmac_sha384::zeroize_u64x8", 50_000, &[])?;
        let base = (ptr - ARENA_BASE) as usize;
        for rel in 0..64 {
            if h.arena[base + rel] != SecByte::Public(0) {
                return Err(format!(
                    "BOOTX64.EFI machine-code zeroization proof FAILED: `hmac_sha384::zeroize_u64x8` left byte +{rel} as {:?}",
                    h.arena[base + rel]
                ));
            }
        }
    }

    let p384_fp_mont_mul64_vma = find_tls_symbol(&symbols, "p384", "p384_fp_mont_mul64")?;
    let p384_fn_mont_mul64_vma = find_tls_symbol(&symbols, "p384", "p384_fn_mont_mul64")?;
    let p384_fn_mul_mod_vma = find_tls_symbol(&symbols, "p384", "p384_fn_mul_mod")?;
    let p384_point_double_mont64_vma =
        find_tls_symbol(&symbols, "p384", "p384_point_double_mont64")?;

    let p384_contracts = [
        CalleeContract {
            entry_rip: p384_fp_mont_mul64_vma,
            sret_len: 48,
            arg1_len: 48,
            arg2_len: 48,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 200_000,
        },
        CalleeContract {
            entry_rip: p384_fn_mont_mul64_vma,
            sret_len: 48,
            arg1_len: 48,
            arg2_len: 48,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 200_000,
        },
        CalleeContract {
            entry_rip: p384_fn_mul_mod_vma,
            sret_len: 48,
            arg1_len: 48,
            arg2_len: 48,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 200_000,
        },
        CalleeContract {
            entry_rip: p384_point_double_mont64_vma,
            sret_len: 144,
            arg1_len: 144,
            arg2_len: 0,
            arg3_len: 0,
            stack_frame_bytes: 4096,
            sub_max_steps: 200_000,
        },
    ];

    {
        h.reset(p384_fp_mont_mul64_vma);
        let sret = h.alloc_rw(48);
        let a = h.alloc_ro(48);
        let b = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        h.verify("p384::p384_fp_mont_mul64", 200_000, &[])?;
    }

    {
        h.reset(p384_fn_mont_mul64_vma);
        let sret = h.alloc_rw(48);
        let a = h.alloc_ro(48);
        let b = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        h.verify("p384::p384_fn_mont_mul64", 200_000, &[])?;
    }

    {
        h.reset(p384_fn_mul_mod_vma);
        let sret = h.alloc_rw(48);
        let a = h.alloc_ro(48);
        let b = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, a);
        h.set_reg_pub(8, b);
        h.verify("p384::p384_fn_mul_mod", 200_000, &[])?;
    }

    {
        let inv_vma = find_tls_symbol(&symbols, "p384", "p384_fp_inv_mont64")?;
        h.reset(inv_vma);
        let sret = h.alloc_rw(48);
        let base = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, base);
        h.verify("p384::p384_fp_inv_mont64", 500_000, &p384_contracts)?;
    }

    {
        let pow_vma = find_tls_symbol(&symbols, "p384", "p384_fn_pow_mod")?;
        h.reset(pow_vma);
        let sret = h.alloc_rw(48);
        let base = h.alloc_ro(48);
        let exp = h.alloc_ro(48);
        for (idx, limb) in uws_tls::p384::p384_n_minus_2_64().iter().enumerate() {
            h.write_arena_public_bytes(exp, idx * 8, &limb.to_le_bytes());
        }
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, base);
        h.set_reg_pub(8, exp);
        h.verify("p384::p384_fn_pow_mod(n_minus_2)", 500_000, &p384_contracts)?;
    }

    {
        h.reset(p384_point_double_mont64_vma);
        let sret = h.alloc_rw(144);
        let p = h.alloc_ro(144);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, p);
        h.verify("p384::p384_point_double_mont64", 250_000, &p384_contracts)?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p384", "p384_point_add_mixed_mont64")?;
        h.reset(vma);
        let sret = h.alloc_rw(144);
        let p1 = h.alloc_ro(144);
        let qx_m = h.alloc_ro(48);
        let qy_m = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, p1);
        h.set_reg_pub(8, qx_m);
        h.set_reg_pub(9, qy_m);
        // [entry_rsp + 0x28] (`q_is_inf`) remains Secret on stack
        h.verify(
            "p384::p384_point_add_mixed_mont64",
            250_000,
            &p384_contracts,
        )?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p384", "p384_point_base_scalar_mul_affine")?;
        h.reset(vma);
        let sret = h.alloc_rw(104);
        let scalar = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, scalar);
        h.verify(
            "p384::p384_point_base_scalar_mul_affine",
            5_000_000,
            &p384_contracts,
        )?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p384", "encode_der_integer_48_ct")?;
        h.reset(vma);
        let sret = h.alloc_rw(64);
        let be = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, be);
        h.verify("p384::encode_der_integer_48_ct", 200_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p384", "p384_keygen_from_seed")?;
        h.reset(vma);
        let sret = h.alloc_rw(48);
        let seed = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, seed);
        h.verify("p384::p384_keygen_from_seed", 500_000, &p384_contracts)?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p384", "p384_public_key_uncompressed")?;
        h.reset(vma);
        let sret = h.alloc_rw(97);
        let priv_scalar = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, priv_scalar);
        h.verify(
            "p384::p384_public_key_uncompressed",
            5_000_000,
            &p384_contracts,
        )?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p384", "p384_ecdsa_sign_raw")?;
        h.reset(vma);
        let sret = h.alloc_rw(96);
        let priv_scalar = h.alloc_ro(48);
        let msg_hash = h.alloc_ro(48);
        h.set_reg_pub(1, sret);
        h.set_reg_pub(2, priv_scalar);
        h.set_reg_pub(8, msg_hash);
        h.verify("p384::p384_ecdsa_sign_raw", 10_000_000, &p384_contracts)?;
    }

    {
        let vma = find_tls_symbol(&symbols, "p384", "p384_ecdsa_sign_der")?;
        h.reset(vma);
        let priv_scalar = h.alloc_ro(48);
        let msg_hash = h.alloc_ro(48);
        let out_der = h.alloc_rw(104);
        h.set_reg_pub(1, priv_scalar);
        h.set_reg_pub(2, msg_hash);
        h.set_reg_pub(8, out_der);
        h.verify("p384::p384_ecdsa_sign_der", 10_000_000, &p384_contracts)?;
    }

    for (fn_name, len) in [
        ("zeroize_u384x64", 48usize),
        ("zeroize_p384_point64", 144usize),
        ("zeroize_u8_48", 48usize),
        ("zeroize_u8_145", 145usize),
    ] {
        let vma = find_tls_symbol(&symbols, "p384", fn_name)?;
        h.reset(vma);
        let ptr = h.alloc_rw(len);
        h.set_reg_pub(1, ptr);
        h.verify(&format!("p384::{fn_name}"), 50_000, &[])?;
        let base = (ptr - ARENA_BASE) as usize;
        for rel in 0..len {
            if h.arena[base + rel] != SecByte::Public(0) {
                return Err(format!(
                    "BOOTX64.EFI machine-code zeroization proof FAILED: `p384::{fn_name}` left byte +{rel} as {:?}",
                    h.arena[base + rel]
                ));
            }
        }
    }

    // 5c. ML-KEM-768, Keccak-f[1600], and hybrid X25519MLKEM768 key schedule.
    {
        use uws_tls::keccak::{KeccakSponge, KeccakXof, sha3_512};
        use uws_tls::mlkem::hash::SamplerScratch;
        use uws_tls::mlkem::pke::PkeScratch;
        use uws_tls::mlkem::{MlKemScratch, encaps_into, keygen_into};
        use uws_tls::{ServerHelloParsed, TLS_GROUP_X25519MLKEM768};

        let d_bytes = [0x11u8; 32];
        let z_bytes = [0x22u8; 32];
        let mut d_k = [0u8; 33];
        d_k[..32].copy_from_slice(&d_bytes);
        d_k[32] = 3;
        let g_out = sha3_512(&d_k);
        let mut rho = [0u8; 32];
        rho.copy_from_slice(&g_out[..32]);

        let mut real_ek = [0u8; 1184];
        let mut real_dk = [0u8; 2400];
        let mut s_host = MlKemScratch::new();
        assert!(keygen_into(
            &d_bytes,
            &z_bytes,
            &mut real_ek,
            &mut real_dk,
            &mut s_host
        ));
        let mut real_ct = [0u8; 1088];
        let mut real_ss = [0u8; 32];
        assert!(encaps_into(
            &real_ek,
            &[0x33u8; 32],
            &mut real_ct,
            &mut real_ss,
            &mut s_host
        ));
        s_host.zeroize();

        let phase2_release_rho_vma = find_tls_symbol(&symbols, "pke", "phase2_release_rho")?;
        let init_sampler_scratch_pub = |h: &mut CtHarness<'_>, hs_ptr: u64| {
            h.write_arena_public_bytes(
                hs_ptr,
                offset_of!(SamplerScratch, sponge) + offset_of!(KeccakSponge, buf_len),
                &0usize.to_le_bytes(),
            );
            h.write_arena_public_bytes(
                hs_ptr,
                offset_of!(SamplerScratch, sponge) + offset_of!(KeccakSponge, rate),
                &168usize.to_le_bytes(),
            );
            h.write_arena_public_bytes(
                hs_ptr,
                offset_of!(SamplerScratch, xof) + offset_of!(KeccakXof, pos),
                &0usize.to_le_bytes(),
            );
            h.write_arena_public_bytes(
                hs_ptr,
                offset_of!(SamplerScratch, xof) + offset_of!(KeccakXof, rate),
                &168usize.to_le_bytes(),
            );
        };

        // `mlkem::keygen_into`: `d`, `z` secret; `PHASE2-RELEASE(rho)` at `phase2_release_rho`.
        {
            let vma = find_tls_symbol(&symbols, "mlkem", "keygen_into")?;
            h.reset(vma);
            let d = h.alloc_ro(32);
            let z = h.alloc_ro(32);
            let ek = h.alloc_rw(1184);
            let dk = h.alloc_rw(2400);
            let scratch = h.alloc_rw(size_of::<MlKemScratch>());
            init_sampler_scratch_pub(
                &mut h,
                scratch + offset_of!(MlKemScratch, pke) as u64 + offset_of!(PkeScratch, hs) as u64,
            );
            h.set_reg_pub(1, d);
            h.set_reg_pub(2, z);
            h.set_reg_pub(8, ek);
            h.set_reg_pub(9, dk);
            h.set_stack_u64_pub(0x28, scratch);
            let rel = NamedReleaseSpec {
                callee_rip: phase2_release_rho_vma,
                dst_reg: 1,
                release_len: 32,
                released_bytes: rho,
            };
            h.verify_with_release(
                "mlkem::keygen_into(PHASE2-RELEASE(rho))",
                20_000_000,
                &[],
                &rel,
            )?;
        }

        // `mlkem::decaps_into`: `dk[0..1152]` and `dk[2368..2400]` secret, `dk[1152..2368]` and `ct` public.
        {
            let vma = find_tls_symbol(&symbols, "mlkem", "decaps_into")?;
            h.reset(vma);
            let dk = h.alloc_ro(2400);
            let ct = h.alloc_ro(1088);
            let ss = h.alloc_rw(32);
            let scratch = h.alloc_rw(size_of::<MlKemScratch>());
            init_sampler_scratch_pub(
                &mut h,
                scratch + offset_of!(MlKemScratch, pke) as u64 + offset_of!(PkeScratch, hs) as u64,
            );
            h.write_arena_public_bytes(dk, 1152, &real_dk[1152..2368]);
            h.write_arena_public_bytes(ct, 0, &real_ct);
            h.set_reg_pub(1, dk);
            h.set_reg_pub(2, ct);
            h.set_reg_pub(8, ss);
            h.set_reg_pub(9, scratch);
            h.verify("mlkem::decaps_into", 20_000_000, &[])?;
        }

        // `mlkem::encaps_into`: `ek` public (1184 B), `m` secret (32 B).
        {
            let vma = find_tls_symbol(&symbols, "mlkem", "encaps_into")?;
            h.reset(vma);
            let ek = h.alloc_ro(1184);
            let m = h.alloc_ro(32);
            let ct = h.alloc_rw(1088);
            let ss = h.alloc_rw(32);
            let scratch = h.alloc_rw(size_of::<MlKemScratch>());
            init_sampler_scratch_pub(
                &mut h,
                scratch + offset_of!(MlKemScratch, pke) as u64 + offset_of!(PkeScratch, hs) as u64,
            );
            h.write_arena_public_bytes(ek, 0, &real_ek);
            h.set_reg_pub(1, ek);
            h.set_reg_pub(2, m);
            h.set_reg_pub(8, ct);
            h.set_reg_pub(9, ss);
            h.set_stack_u64_pub(0x28, scratch);
            h.verify("mlkem::encaps_into", 20_000_000, &[])?;
        }

        // `mlkem::pke::phase2_release_rho`
        {
            h.reset(phase2_release_rho_vma);
            let dst = h.alloc_rw(32);
            let src = h.alloc_ro(64);
            h.set_reg_pub(1, dst);
            h.set_reg_pub(2, src);
            h.verify("mlkem::pke::phase2_release_rho", 50_000, &[])?;
        }

        // `mlkem::pke::k_pke_keygen_after_rho`
        {
            let vma = find_tls_symbol(&symbols, "pke", "k_pke_keygen_after_rho")?;
            h.reset(vma);
            let rho_ptr = h.alloc_ro(32);
            h.write_arena_public_bytes(rho_ptr, 0, &rho);
            let ek = h.alloc_rw(1184);
            let dk = h.alloc_rw(2400);
            let scratch = h.alloc_rw(size_of::<PkeScratch>());
            init_sampler_scratch_pub(&mut h, scratch + offset_of!(PkeScratch, hs) as u64);
            h.set_reg_pub(1, rho_ptr);
            h.set_reg_pub(2, ek);
            h.set_reg_pub(8, dk);
            h.set_reg_pub(9, scratch);
            h.set_stack_u64_pub(0x28, 64);
            h.verify("mlkem::pke::k_pke_keygen_after_rho", 20_000_000, &[])?;
        }

        // `mlkem::pke::k_pke_encrypt_into_capped`
        {
            let vma = find_tls_symbol(&symbols, "pke", "k_pke_encrypt_into_capped")?;
            h.reset(vma);
            let ek = h.alloc_ro(1184);
            h.write_arena_public_bytes(ek, 0, &real_ek);
            let m = h.alloc_ro(32);
            let r = h.alloc_ro(32);
            let ct = h.alloc_rw(1088);
            let scratch = h.alloc_rw(size_of::<PkeScratch>());
            init_sampler_scratch_pub(&mut h, scratch + offset_of!(PkeScratch, hs) as u64);
            h.set_reg_pub(1, ek);
            h.set_reg_pub(2, m);
            h.set_reg_pub(8, r);
            h.set_reg_pub(9, ct);
            h.set_stack_u64_pub(0x28, scratch);
            h.set_stack_u64_pub(0x30, 64);
            h.verify("mlkem::pke::k_pke_encrypt_into_capped", 20_000_000, &[])?;
        }

        // `mlkem::pke::k_pke_decrypt_into`
        {
            let vma = find_tls_symbol(&symbols, "pke", "k_pke_decrypt_into")?;
            h.reset(vma);
            let dk = h.alloc_ro(1152);
            let ct = h.alloc_ro(1088);
            h.write_arena_public_bytes(ct, 0, &real_ct);
            let m = h.alloc_rw(32);
            let scratch = h.alloc_rw(size_of::<PkeScratch>());
            init_sampler_scratch_pub(&mut h, scratch + offset_of!(PkeScratch, hs) as u64);
            h.set_reg_pub(1, dk);
            h.set_reg_pub(2, ct);
            h.set_reg_pub(8, m);
            h.set_reg_pub(9, scratch);
            h.verify("mlkem::pke::k_pke_decrypt_into", 5_000_000, &[])?;
        }

        // `mlkem::pke::noise_poly`
        {
            let vma = find_tls_symbol(&symbols, "pke", "noise_poly")?;
            h.reset(vma);
            let prf_in = h.alloc_rw(33);
            let prf_out = h.alloc_rw(128);
            let hs = h.alloc_rw(size_of::<SamplerScratch>());
            init_sampler_scratch_pub(&mut h, hs);
            let out = h.alloc_rw(512);
            h.set_reg_pub(1, prf_in);
            h.set_reg_pub(2, prf_out);
            h.set_reg_pub(8, hs);
            h.set_reg_pub(9, out);
            h.set_stack_u64_pub(0x28, 0);
            h.set_stack_u64_pub(0x30, 1);
            h.verify("mlkem::pke::noise_poly", 1_000_000, &[])?;
        }

        // `mlkem::ntt::{ntt, inv_ntt, multiply_ntts_acc}`
        for fn_name in ["ntt", "inv_ntt"] {
            let vma = find_tls_symbol(&symbols, "ntt", fn_name)?;
            h.reset(vma);
            let f = h.alloc_rw(512);
            h.set_reg_pub(1, f);
            h.verify(&format!("mlkem::ntt::{fn_name}"), 500_000, &[])?;
        }
        {
            let vma = find_tls_symbol(&symbols, "ntt", "multiply_ntts_acc")?;
            h.reset(vma);
            let acc = h.alloc_rw(512);
            let f = h.alloc_ro(512);
            let g = h.alloc_ro(512);
            h.set_reg_pub(1, acc);
            h.set_reg_pub(2, f);
            h.set_reg_pub(8, g);
            h.verify("mlkem::ntt::multiply_ntts_acc", 500_000, &[])?;
        }

        // `mlkem::sample::sample_poly_cbd2` & `mlkem::ct_neq_1088`
        {
            let vma = find_tls_symbol(&symbols, "sample", "sample_poly_cbd2")?;
            h.reset(vma);
            let b = h.alloc_ro(128);
            let out = h.alloc_rw(512);
            h.set_reg_pub(1, b);
            h.set_reg_pub(2, out);
            h.verify("mlkem::sample::sample_poly_cbd2", 200_000, &[])?;
        }
        {
            let vma = find_tls_symbol(&symbols, "mlkem", "ct_neq_1088")?;
            h.reset(vma);
            let a = h.alloc_ro(1088);
            let b = h.alloc_ro(1088);
            h.set_reg_pub(1, a);
            h.set_reg_pub(2, b);
            h.verify("mlkem::ct_neq_1088", 200_000, &[])?;
        }

        // `mlkem::field::{poly_add, poly_sub, poly_compress_{1,4,10}, poly_decompress_{1,4,10}}`
        for fn_name in ["poly_add", "poly_sub"] {
            let vma = find_tls_symbol(&symbols, "field", fn_name)?;
            h.reset(vma);
            let a = h.alloc_rw(512);
            let b = h.alloc_ro(512);
            h.set_reg_pub(1, a);
            h.set_reg_pub(2, b);
            h.verify(&format!("mlkem::field::{fn_name}"), 200_000, &[])?;
        }
        for fn_name in [
            "poly_compress_1",
            "poly_compress_4",
            "poly_compress_10",
            "poly_decompress_1",
            "poly_decompress_4",
            "poly_decompress_10",
        ] {
            let vma = find_tls_symbol(&symbols, "field", fn_name)?;
            h.reset(vma);
            let p = h.alloc_rw(512);
            h.set_reg_pub(1, p);
            h.verify(&format!("mlkem::field::{fn_name}"), 200_000, &[])?;
        }

        // Scratch zeroizers
        for (mod_name, fn_name, sz) in [
            ("MlKemScratch", "zeroize", size_of::<MlKemScratch>()),
            ("PkeScratch", "zeroize", size_of::<PkeScratch>()),
            ("SamplerScratch", "zeroize", size_of::<SamplerScratch>()),
        ] {
            let vma = find_tls_symbol(&symbols, mod_name, fn_name)?;
            h.reset(vma);
            let ptr = h.alloc_rw(sz);
            h.set_reg_pub(1, ptr);
            h.verify(&format!("mlkem::{mod_name}::zeroize"), 200_000, &[])?;
        }

        // Linked Keccak functions
        {
            let vma = find_tls_symbol(&symbols, "keccak", "keccak_f1600")?;
            h.reset(vma);
            let state = h.alloc_rw(200);
            h.set_reg_pub(1, state);
            h.verify("keccak::keccak_f1600", 200_000, &[])?;
        }
        {
            let vma = find_tls_symbol(&symbols, "keccak", "zeroize_keccak_state")?;
            h.reset(vma);
            let state = h.alloc_rw(200);
            h.set_reg_pub(1, state);
            h.verify("keccak::zeroize_keccak_state", 50_000, &[])?;
            let base = (state - ARENA_BASE) as usize;
            for rel in 0..200 {
                if h.arena[base + rel] != SecByte::Public(0) {
                    return Err(format!(
                        "BOOTX64.EFI machine-code zeroization proof FAILED: `keccak::zeroize_keccak_state` left byte +{rel} as {:?}",
                        h.arena[base + rel]
                    ));
                }
            }
        }
        {
            let vma = find_tls_symbol(&symbols, "KeccakSponge", "update")?;
            h.reset(vma);
            let sponge = h.alloc_rw(size_of::<KeccakSponge>());
            h.write_arena_public_bytes(
                sponge,
                offset_of!(KeccakSponge, buf_len),
                &0usize.to_le_bytes(),
            );
            h.write_arena_public_bytes(
                sponge,
                offset_of!(KeccakSponge, rate),
                &136usize.to_le_bytes(),
            );
            h.write_arena_public_bytes(sponge, offset_of!(KeccakSponge, ds), &[0x06u8]);
            let data = h.alloc_ro(200);
            h.set_reg_pub(1, sponge);
            h.set_reg_pub(2, data);
            h.set_reg_pub(8, 200);
            h.verify("keccak::KeccakSponge::update", 1_000_000, &[])?;
        }
        {
            let vma = find_tls_symbol(&symbols, "KeccakSponge", "finalize_xof_into")?;
            h.reset(vma);
            let dst = h.alloc_rw(size_of::<KeccakXof>());
            let sponge = h.alloc_rw(size_of::<KeccakSponge>());
            h.write_arena_public_bytes(
                sponge,
                offset_of!(KeccakSponge, buf_len),
                &32usize.to_le_bytes(),
            );
            h.write_arena_public_bytes(
                sponge,
                offset_of!(KeccakSponge, rate),
                &136usize.to_le_bytes(),
            );
            h.write_arena_public_bytes(sponge, offset_of!(KeccakSponge, ds), &[0x1fu8]);
            h.set_reg_pub(1, sponge);
            h.set_reg_pub(2, dst);
            h.verify("keccak::KeccakSponge::finalize_xof_into", 500_000, &[])?;
        }
        {
            let vma = find_tls_symbol(&symbols, "KeccakXof", "squeeze")?;
            h.reset(vma);
            let xof = h.alloc_rw(size_of::<KeccakXof>());
            h.write_arena_public_bytes(xof, offset_of!(KeccakXof, pos), &168usize.to_le_bytes());
            h.write_arena_public_bytes(xof, offset_of!(KeccakXof, rate), &168usize.to_le_bytes());
            let out = h.alloc_rw(168);
            h.set_reg_pub(1, xof);
            h.set_reg_pub(2, out);
            h.set_reg_pub(8, 168);
            h.verify("keccak::KeccakXof::squeeze", 500_000, &[])?;
        }

        // `uws_tls::derive_client_handshake_keys_hybrid`
        {
            let vma = find_tls_symbol(&symbols, "", "derive_client_handshake_keys_hybrid")?;
            h.reset(vma);
            let sret = h.alloc_rw(size_of::<uws_tls::ClientHandshakeKeys>());
            let ch_hs = h.alloc_ro(1531);
            h.write_arena_public_bytes(ch_hs, 0, &[0x11u8; 1531]);
            let sh_hs = h.alloc_ro(1200);
            h.write_arena_public_bytes(sh_hs, 0, &[0x22u8; 1200]);
            let sh = h.alloc_rw(size_of::<ServerHelloParsed>());
            h.write_arena_public_bytes(sh, 0, &vec![0u8; size_of::<ServerHelloParsed>()]);
            h.write_arena_public_bytes(
                sh,
                offset_of!(ServerHelloParsed, cipher_suite),
                &0x1303u16.to_le_bytes(),
            );
            h.write_arena_public_bytes(
                sh,
                offset_of!(ServerHelloParsed, key_share_group),
                &TLS_GROUP_X25519MLKEM768.to_le_bytes(),
            );
            let x_priv = h.alloc_ro(32);
            let mlkem_ss = h.alloc_ro(32);
            h.set_reg_pub(1, sret);
            h.set_reg_pub(2, ch_hs);
            h.set_reg_pub(8, 1531);
            h.set_reg_pub(9, sh_hs);
            h.set_stack_u64_pub(0x28, 1200);
            h.set_stack_u64_pub(0x30, sh);
            h.set_stack_u64_pub(0x38, x_priv);
            h.set_stack_u64_pub(0x40, mlkem_ss);
            h.verify(
                "uws_tls::derive_client_handshake_keys_hybrid",
                5_000_000,
                &[],
            )?;
        }
    }

    // 6. Direct machine-code verification of `X-Origin-Verify` 64-byte constant-time
    //    authenticator (`uws_http::verify_origin_token_64_ct`) and DCE-resistant key
    //    zeroization (`uws_tls::TrafficKeys::zeroize`).
    {
        let vma = find_crate_symbol(&symbols, "uws_http", "", "verify_origin_token_64_ct")?;
        h.reset(vma);
        let provided = h.alloc_ro(64);
        let expected = h.alloc_ro(64);
        h.set_reg_pub(1, provided);
        h.set_reg_pub(2, expected);
        h.verify("uws_http::verify_origin_token_64_ct", 50_000, &[])?;
    }

    {
        let vma = find_crate_symbol(&symbols, "uws_tls", "TrafficKeys", "zeroize")?;
        h.reset(vma);
        let tk_ptr = h.alloc_rw(tk_size);
        h.set_reg_pub(1, tk_ptr);
        h.verify("uws_tls::TrafficKeys::zeroize", 50_000, &[])?;

        // Machine-code zeroization completeness check: prove LLVM did NOT dead-store-eliminate
        // any byte write of `cipher_suite`, `key[0..32]`, or `iv[0..12]` in `BOOTX64.EFI`.
        let tk_base = (tk_ptr - ARENA_BASE) as usize;
        let key_off = offset_of!(TrafficKeys, key);
        let iv_off = offset_of!(TrafficKeys, iv);
        for rel in (tk_suite_off..tk_suite_off + 2)
            .chain(key_off..key_off + 32)
            .chain(iv_off..iv_off + 12)
        {
            if h.arena[tk_base + rel] != SecByte::Public(0) {
                return Err(format!(
                    "BOOTX64.EFI machine-code zeroization proof FAILED: `TrafficKeys::zeroize` left byte +{rel} as {:?}",
                    h.arena[tk_base + rel]
                ));
            }
        }
    }

    // 7. Direct machine-code constant-time verification of TLS 1.3 stateless resumption
    //    ticket sealing (`seal_resumption_ticket`), branchless opening (`open_resumption_ticket`),
    //    and PSK binder authentication (`verify_psk_binder_ct`).
    {
        let vma = find_tls_symbol(&symbols, "", "seal_resumption_ticket")?;
        h.reset(vma);
        let ticket_key = h.alloc_ro(32);
        let nonce = h.alloc_ro(12);
        let psk = h.alloc_ro(32);
        let out_ticket = h.alloc_rw(uws_tls::STATELESS_TICKET_LEN);
        h.set_reg_pub(1, ticket_key);
        h.set_reg_pub(2, nonce);
        h.set_reg_pub(8, psk);
        h.set_reg_pub(9, out_ticket);
        // [rsp+0x28] (cipher_suite) and [rsp+0x30] (issued_epoch) remain Secret
        h.verify("uws_tls::seal_resumption_ticket", 500_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "", "open_resumption_ticket")?;
        h.reset(vma);
        let ticket_key = h.alloc_ro(32);
        let ticket = h.alloc_ro(uws_tls::STATELESS_TICKET_LEN);
        let out_psk = h.alloc_rw(32);
        h.set_reg_pub(1, ticket_key);
        h.set_reg_pub(2, ticket);
        h.set_reg_pub(8, out_psk);
        // r9 (expected_cipher_suite), [rsp+0x28] (cur_epoch), and [rsp+0x30] (max_age) remain Secret
        h.verify("uws_tls::open_resumption_ticket", 500_000, &[])?;
    }

    {
        let vma = find_tls_symbol(&symbols, "", "verify_psk_binder_ct")?;
        h.reset(vma);
        let psk = h.alloc_ro(32);
        let trunc_hash = h.alloc_ro(32);
        let offered_binder = h.alloc_ro(32);
        h.set_reg_pub(1, psk);
        h.set_reg_pub(2, trunc_hash);
        h.set_reg_pub(8, offered_binder);
        h.verify("uws_tls::verify_psk_binder_ct", 5_000_000, &[])?;
    }

    let cert_count =
        uws_ct_contracts::verify_all_leaf_ct_certificates(&pe, &symbols, SENTINEL_RIP, verbose)?;

    eprintln!(
        "xtask: verified x86_64 machine-code constant-time non-interference across {} concrete harnesses + {} all-public-inputs inductive certificates in {} ({} ms)",
        h.verified_count,
        cert_count,
        efi_path.display(),
        started.elapsed().as_millis()
    );
    Ok(())
}
