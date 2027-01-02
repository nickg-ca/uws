//! M1 all-public-inputs entry-point specifications, verification runner, and diagnostic sweep.

use std::mem::{offset_of, size_of};

use uws_tls::mlkem::MlKemScratch;
use uws_tls::mlkem::hash::SamplerScratch;
use uws_tls::mlkem::pke::PkeScratch;
use uws_tls::sha256::Sha256;
use uws_tls::{ClientHandshakeKeys, Tls13ResumableSessionKeys, TrafficKeys};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
use uws_x86_ct::symbolic::domain::{AbsByte, Constraint, RegionKind};

use super::{ORIGIN_VERIFY_TOKEN_LEN, RootEntryBuilder, find_origin_verify_token_vma};
use uws_ct_dag::pe::{PeSections, find_crate_symbol, find_tls_symbol};
use uws_ct_explorer::explorer::OwnedFuncCert;

/// Statistics and summary for a certified M1 entry point.
pub struct CertifiedEntryStats {
    pub label: String,
    pub entry_rip: u64,
    pub num_funcs_in_bundle: usize,
    pub num_blocks_in_root: usize,
    pub total_insts_in_bundle: usize,
}

type PostCheckHook = Box<dyn FnOnce(&[OwnedFuncCert]) -> Result<(), String>>;

pub struct LeafCtEntrySpec {
    pub label: String,
    pub entry_rip: u64,
    pub builder: RootEntryBuilder,
    post_check: Option<PostCheckHook>,
}

pub fn spec_u256_binop(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    fn_name: &str,
) -> Result<LeafCtEntrySpec, String> {
    let vma = find_tls_symbol(symbols, "p256", fn_name)?;
    let mut b = RootEntryBuilder::for_kernel(pe, symbols, sentinel_rip)?;
    let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
    let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 32);
    let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 32);
    let (_, m) = b.alloc_region_const(RegionKind::SecretRo, 32);
    b.set_reg_node(1, sret);
    b.set_reg_node(2, a);
    b.set_reg_node(8, rhs);
    b.set_reg_node(9, m);
    Ok(LeafCtEntrySpec {
        label: format!("p256::{fn_name}"),
        entry_rip: vma,
        builder: b,
        post_check: None,
    })
}

pub fn spec_select_base_precomp_ct(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    pub_win: bool,
    bound_win: bool,
) -> Result<LeafCtEntrySpec, String> {
    let vma = find_tls_symbol(symbols, "p256", "select_base_precomp_ct")?;
    let mut b = RootEntryBuilder::for_kernel(pe, symbols, sentinel_rip)?;
    let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 64);
    let v_win = b.alloc_scalar_var();
    let c63 = b.dag.const_u64(63);
    if bound_win {
        b.add_precond(Constraint::Ule { a: v_win, b: c63 });
    }
    b.set_reg_node(1, sret);
    if pub_win {
        b.set_reg_node(2, v_win);
    }
    Ok(LeafCtEntrySpec {
        label: "p256::select_base_precomp_ct(all window_idx <= 63)".to_string(),
        entry_rip: vma,
        builder: b,
        post_check: None,
    })
}

pub fn spec_sha256_compress_block(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    bound_blen: bool,
) -> Result<LeafCtEntrySpec, String> {
    let vma = find_tls_symbol(symbols, "sha256", "compress_block")?;
    let mut b = RootEntryBuilder::for_kernel(pe, symbols, sentinel_rip)?;
    let (_, state) = b.alloc_region_const(RegionKind::BufferRw, 32);
    let v_blen = b.alloc_scalar_var();
    let c64 = b.dag.const_u64(64);
    if bound_blen {
        b.add_precond(Constraint::Ule { a: c64, b: v_blen });
    }
    let (_, block) = b.alloc_region_node(RegionKind::SecretRo, v_blen);
    b.set_reg_node(1, state);
    b.set_reg_node(2, block);
    b.set_reg_node(8, v_blen);
    Ok(LeafCtEntrySpec {
        label: "sha256::compress_block(all block_len >= 64)".to_string(),
        entry_rip: vma,
        builder: b,
        post_check: None,
    })
}

/// Generate and verify M1 all-public-inputs certificates for all 88 cryptographic, parsing & zeroization entry points.
pub fn verify_all_leaf_ct_certificates(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    verbose: bool,
) -> Result<usize, String> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .name("m1-cert-verify".into())
            .stack_size(128 * 1024 * 1024)
            .spawn_scoped(s, || {
                verify_all_leaf_ct_certificates_inner(pe, symbols, sentinel_rip, verbose)
            })
            .map_err(|e| format!("failed to spawn m1-cert-verify worker thread: {e}"))?
            .join()
            .map_err(|_| "m1-cert-verify worker thread panicked".to_string())?
    })
}

fn verify_all_leaf_ct_certificates_inner(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    verbose: bool,
) -> Result<usize, String> {
    let specs = collect_all_leaf_ct_specs(pe, symbols, sentinel_rip)?;
    let mut stats: Vec<CertifiedEntryStats> = Vec::with_capacity(specs.len());
    for (idx_0, spec) in specs.into_iter().enumerate() {
        let idx = idx_0 + 1;
        // Anti-vacuity gate: fail closed unless the entry specification has a concrete
        // `(env, s1, s2)` witness satisfying all entry preconditions, `rel_matches`, and
        // `spec_func_region_invs_hold`, and both states execute to `sentinel_rip`.
        let wit = super::witness::verify_leaf_ct_entry_witness_and_exec(
            pe,
            &spec.label,
            spec.entry_rip,
            sentinel_rip,
            &spec.builder,
            20_000_000,
        )?;
        let bundle = spec.builder.certify_and_check(
            pe,
            symbols,
            sentinel_rip,
            &spec.label,
            spec.entry_rip,
        )?;
        if let Some(post_check) = spec.post_check {
            post_check(&bundle)?;
        }
        let total_insts: usize = bundle
            .iter()
            .flat_map(|f| f.blocks.iter())
            .map(|b| b.inst_hints.len() + 1)
            .sum();
        let root_blocks = bundle.first().map_or(0, |f| f.blocks.len());
        let st = CertifiedEntryStats {
            label: spec.label,
            entry_rip: spec.entry_rip,
            num_funcs_in_bundle: bundle.len(),
            num_blocks_in_root: root_blocks,
            total_insts_in_bundle: total_insts,
        };
        if verbose {
            println!(
                "  [M1-{idx:02}] CERT PASS  vma={:#012x}  funcs={}  blocks={}  insts={}  wit_steps=({},{})  sec_diff={}  {}",
                st.entry_rip,
                st.num_funcs_in_bundle,
                st.num_blocks_in_root,
                st.total_insts_in_bundle,
                wit.steps_s1,
                wit.steps_s2,
                wit.secret_input_diff_bytes,
                st.label,
            );
        }
        stats.push(st);
    }
    Ok(stats.len())
}

pub struct DiagnosticRow {
    pub index: usize,
    pub label: String,
    pub entry_rip: u64,
    pub status: String,
    pub elapsed_ms: u128,
    pub blocks: usize,
    pub detail: String,
}

pub fn sweep_all_leaf_ct_entries_diagnostic(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
) -> Result<Vec<DiagnosticRow>, String> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .name("m1-cert-sweep".into())
            .stack_size(128 * 1024 * 1024)
            .spawn_scoped(s, || {
                let specs = collect_all_leaf_ct_specs(pe, symbols, sentinel_rip)?;
                let filter_list: Vec<String> = std::env::var("M1_FILTER")
                    .ok()
                    .map(|s| {
                        s.split(',')
                            .map(|p| p.trim().to_string())
                            .filter(|p| !p.is_empty())
                            .collect()
                    })
                    .unwrap_or_default();
                let total = specs.len();
                let mut rows = Vec::with_capacity(total);
                for (i, spec) in specs.into_iter().enumerate() {
                    let idx = i + 1;
                    let label = spec.label.clone();
                    if !filter_list.is_empty() && !filter_list.iter().any(|f| label.contains(f)) {
                        continue;
                    }
                    let t0 = std::time::Instant::now();
                    uws_ct_dag::dag::prof::reset();
                    let entry_rip = spec.entry_rip;
                    let res = spec
                        .builder
                        .certify_and_check(pe, symbols, sentinel_rip, &label, entry_rip)
                        .and_then(|bundle| {
                            if let Some(post_check) = spec.post_check {
                                post_check(&bundle)?;
                            }
                            Ok(bundle)
                        });
                    let elapsed_ms = t0.elapsed().as_millis();
                    let (status, blocks, detail) = match res {
                        Ok(bundle) => {
                            let blks = bundle.first().map_or(0, |f| f.blocks.len());
                            let insts: usize = bundle
                                .iter()
                                .flat_map(|f| f.blocks.iter())
                                .map(|b| b.inst_hints.len() + 1)
                                .sum();
                            (
                                "PASS".to_string(),
                                blks,
                                format!("funcs={} insts={insts}", bundle.len()),
                            )
                        }
                        Err(e) => {
                            let status = if e.starts_with("TIMEOUT") || e.starts_with("STEP_BUDGET") {
                                "TIMEOUT"
                            } else {
                                "REJECTED"
                            };
                            (status.to_string(), 0, e)
                        }
                    };
                    println!(
                        "[{idx:02}/{total:02}] {status:8} {elapsed_ms:6} ms  blocks={blocks:4}  {label} :: {detail}"
                    );
                    if std::env::var("M1_FILTER").is_ok() {
                        uws_ct_dag::dag::prof::dump(&label);
                    }
                    rows.push(DiagnosticRow {
                        index: idx,
                        label,
                        entry_rip,
                        status,
                        elapsed_ms,
                        blocks,
                        detail,
                    });
                }
                Ok(rows)
            })
            .map_err(|e| format!("failed to spawn sweep thread: {e}"))?
            .join()
            .map_err(|_| "sweep thread panicked".to_string())?
    })
}

fn push_range(out: &mut Vec<u32>, base: usize, len: usize) {
    let b = base as u32;
    let l = len as u32;
    out.extend(b..b + l);
}

fn push_traffic_keys_zero_ranges(base: usize, out: &mut Vec<u32>) {
    push_range(out, base + offset_of!(TrafficKeys, cipher_suite), 2);
    push_range(out, base + offset_of!(TrafficKeys, key), 32);
    push_range(out, base + offset_of!(TrafficKeys, iv), 12);
}

fn push_sha256_zero_ranges(base: usize, out: &mut Vec<u32>) {
    push_range(out, base + offset_of!(Sha256, state), 32);
    push_range(out, base + offset_of!(Sha256, buf), 64);
    push_range(out, base + offset_of!(Sha256, buf_len), size_of::<usize>());
    push_range(
        out,
        base + offset_of!(Sha256, total_bytes),
        size_of::<u64>(),
    );
}

fn make_zeroize_post_check(
    label: &'static str,
    region_idx: u8,
    offsets: Vec<u32>,
) -> PostCheckHook {
    Box::new(move |bundle: &[OwnedFuncCert]| {
        for rel in offsets {
            let got = bundle[0]
                .exit_overrides
                .iter()
                .find(|ov| ov.region_idx == region_idx && ov.off == rel)
                .map(|ov| ov.val);
            if got != Some(AbsByte::Const(0)) {
                return Err(format!(
                    "`{label}` universal certificate failed to prove byte +{rel} == 0 (got {got:?})"
                ));
            }
        }
        Ok(())
    })
}

fn push_leaf_ct_spec(
    specs: &mut Vec<LeafCtEntrySpec>,
    label: &str,
    entry_rip: u64,
    builder: RootEntryBuilder,
) {
    specs.push(LeafCtEntrySpec {
        label: label.to_string(),
        entry_rip,
        builder,
        post_check: None,
    });
}

pub fn collect_all_leaf_ct_specs(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
) -> Result<Vec<LeafCtEntrySpec>, String> {
    let mut specs: Vec<LeafCtEntrySpec> = Vec::with_capacity(56);
    let tok_vma = find_origin_verify_token_vma(pe, symbols)?;
    let tls_caps_vma = crate::steady_state::find_static_symbol_span(symbols, "TLS_SIMD_CAPS", 8)
        .ok()
        .map(|(vma, _)| vma);
    let mk_root = || {
        let mut b = RootEntryBuilder::new_with_secret_rdata(
            pe.rdata_base,
            pe.rdata.len(),
            Some((tok_vma, ORIGIN_VERIFY_TOKEN_LEN)),
            sentinel_rip,
        );
        if let Some(caps_vma) = tls_caps_vma {
            b.add_fixed_public_ro_region(caps_vma, 8);
        }
        b
    };

    // 1–2. `p256::u256_add_mod`, `p256::u256_sub_mod`
    for fn_name in ["u256_add_mod", "u256_sub_mod"] {
        specs.push(spec_u256_binop(pe, symbols, sentinel_rip, fn_name)?);
    }

    // 3–6. `p256::{p256_fp_mont_mul64, p256_fn_mont_mul64, p256_fp_mul_mod, p256_fn_mul_mod}`
    for fn_name in [
        "p256_fp_mont_mul64",
        "p256_fn_mont_mul64",
        "p256_fp_mul_mod",
        "p256_fn_mul_mod",
    ] {
        let vma = find_tls_symbol(symbols, "p256", fn_name)?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, a);
        b.set_reg_node(8, rhs);
        let label = format!("p256::{fn_name}");
        push_leaf_ct_spec(&mut specs, &label, vma, b);
    }

    // 7. `p256::u256_reduce_once`
    {
        let vma = find_tls_symbol(symbols, "p256", "u256_reduce_once")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, m) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, a);
        b.set_reg_node(8, m);
        let label = "p256::u256_reduce_once";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 8. `p256::u256_cmov` (`r9 = choice` Secret)
    {
        let vma = find_tls_symbol(symbols, "p256", "u256_cmov")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, a);
        b.set_reg_node(8, rhs);
        let label = "p256::u256_cmov";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 10. `p256::u64x4_is_zero_ct`
    {
        let fn_name = "u64x4_is_zero_ct";
        let vma = find_tls_symbol(symbols, "p256", fn_name)?;
        let mut b = mk_root();
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, a);
        let label = format!("p256::{fn_name}");
        push_leaf_ct_spec(&mut specs, &label, vma, b);
    }

    // 11. `p256::u64x4_eq_ct`
    {
        let vma = find_tls_symbol(symbols, "p256", "u64x4_eq_ct")?;
        let mut b = mk_root();
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, a);
        b.set_reg_node(2, rhs);
        let label = "p256::u64x4_eq_ct";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 12. `p256::point64_cmov` (`r9 = choice` Secret)
    {
        let vma = find_tls_symbol(symbols, "p256", "point64_cmov")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 96);
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 96);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 96);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, a);
        b.set_reg_node(8, rhs);
        let label = "p256::point64_cmov";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 13. `p256::select_base_precomp_ct` — ALL public window indices `rdx in 0..64` (`Ule(v_win, 63)`)!
    specs.push(spec_select_base_precomp_ct(
        pe,
        symbols,
        sentinel_rip,
        true,
        true,
    )?);

    // 14. `p256::select_window_point64_ct`
    {
        let vma = find_tls_symbol(symbols, "p256", "select_window_point64_ct")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 96);
        let (_, tbl) = b.alloc_region_const(RegionKind::SecretRo, 16 * 96);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, tbl);
        let label = "p256::select_window_point64_ct";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 15–16. `aead::{ct_eq_16, ct_eq_32}`
    for (fn_name, len) in [("ct_eq_16", 16usize), ("ct_eq_32", 32usize)] {
        let vma = find_tls_symbol(symbols, "aead", fn_name)?;
        let mut b = mk_root();
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, len);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, len);
        b.set_reg_node(1, a);
        b.set_reg_node(2, rhs);
        let label = format!("aead::{fn_name}");
        push_leaf_ct_spec(&mut specs, &label, vma, b);
    }

    // 17. `aead::ct_is_zero_32`
    {
        let vma = find_tls_symbol(symbols, "aead", "ct_is_zero_32")?;
        let mut b = mk_root();
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, a);
        let label = "aead::ct_is_zero_32";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 18. `sha256::compress_block` — ALL valid slices `block.len() >= 64`!
    specs.push(spec_sha256_compress_block(pe, symbols, sentinel_rip, true)?);

    // 19. `aead::aes_sbox_ct`
    {
        let vma = find_tls_symbol(symbols, "aead", "aes_sbox_ct")?;
        let b = mk_root();
        let label = "aead::aes_sbox_ct";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 20. `aead::aes128_expand_key`
    {
        let vma = find_tls_symbol(symbols, "aead", "aes128_expand_key")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 176);
        let (_, key) = b.alloc_region_const(RegionKind::SecretRo, 16);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, key);
        let label = "aead::aes128_expand_key";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 21. `aead::aes128_encrypt_block`
    {
        let vma = find_tls_symbol(symbols, "aead", "aes128_encrypt_block")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 16);
        let (_, rk) = b.alloc_region_const(RegionKind::SecretRo, 176);
        let (_, block) = b.alloc_region_const(RegionKind::SecretRo, 16);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, rk);
        b.set_reg_node(8, block);
        let label = "aead::aes128_encrypt_block";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 22. `aead::ghash_mul`
    {
        let vma = find_tls_symbol(symbols, "aead", "ghash_mul")?;
        let b = mk_root();
        let label = "aead::ghash_mul";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 22b. `uws_aes128_ctr_ghash_stitched_aesni` — ALL public `bulk_len <= 16384`!
    {
        let vma =
            crate::steady_state::find_symbol_vma(symbols, "uws_aes128_ctr_ghash_stitched_aesni")?;
        let mut b = mk_root();
        let (_, rk) = b.alloc_region_const(RegionKind::SecretRo, 176);
        let (_, nonce) = b.alloc_region_const(RegionKind::SecretRo, 12);
        let (_, h_be) = b.alloc_region_const(RegionKind::SecretRo, 16);
        let (_, y_be) = b.alloc_region_const(RegionKind::BufferRw, 16);
        let v_bulk_len = b.alloc_scalar_var();
        let c_16384 = b.dag.const_u64(16384);
        b.add_precond(Constraint::Ule {
            a: v_bulk_len,
            b: c_16384,
        });
        let c_mask64 = b.dag.const_u64(!63u64);
        let bulk_masked = b.dag.alu_val(Width::W64, AluOp::And, v_bulk_len, c_mask64);
        let (_, in_pt) = b.alloc_region_node(RegionKind::SecretRo, bulk_masked);
        let (_, out_ct) = b.alloc_region_node(RegionKind::BufferRw, bulk_masked);
        b.set_reg_node(1, rk);
        b.set_reg_node(2, nonce);
        b.set_reg_node(8, h_be);
        b.set_reg_node(9, y_be);
        b.set_stack_arg_node(0x28, in_pt);
        b.set_stack_arg_node(0x30, out_ct);
        b.set_stack_arg_node(0x38, v_bulk_len);
        push_leaf_ct_spec(
            &mut specs,
            "simd_aead::uws_aes128_ctr_ghash_stitched_aesni(all bulk_len <= 16384)",
            vma,
            b,
        );
    }

    // 23. `aead::chacha20_block`
    {
        let vma = find_tls_symbol(symbols, "aead", "chacha20_block")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 64);
        let (_, key) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, nonce) = b.alloc_region_const(RegionKind::SecretRo, 12);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, key);
        b.set_reg_node(9, nonce);
        let label = "aead::chacha20_block";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 24. `aead::poly1305_blocks` — ALL valid slice lengths `data: &[u8]`!
    {
        let vma = find_tls_symbol(symbols, "aead", "poly1305_blocks")?;
        let mut b = mk_root();
        let (_, acc) = b.alloc_region_const(RegionKind::BufferRw, 40);
        let (_, r) = b.alloc_region_const(RegionKind::SecretRo, 40);
        let v_dlen = b.alloc_scalar_var();
        let (_, data) = b.alloc_region_node(RegionKind::SecretRo, v_dlen);
        b.set_reg_node(1, acc);
        b.set_reg_node(2, r);
        b.set_reg_node(8, data);
        b.set_reg_node(9, v_dlen);
        let label = "aead::poly1305_blocks(all data_len)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 24b. `uws_poly1305_blocks_avx2` — 4-way AVX2 Poly1305 bulk kernel over ALL `data_len`!
    {
        let vma = symbols
            .iter()
            .find(|(_, name)| name == "uws_poly1305_blocks_avx2")
            .map(|(addr, _)| *addr)
            .ok_or_else(|| "symbol `uws_poly1305_blocks_avx2` not found in map".to_string())?;
        let mut b = mk_root();
        let (_, acc) = b.alloc_region_const(RegionKind::BufferRw, 40);
        let (_, r_sched) = b.alloc_region_const(RegionKind::SecretRo, 288);
        let v_dlen = b.alloc_scalar_var();
        let (_, data) = b.alloc_region_node(RegionKind::SecretRo, v_dlen);
        b.set_reg_node(1, acc);
        b.set_reg_node(2, r_sched);
        b.set_reg_node(8, data);
        b.set_reg_node(9, v_dlen);
        let label = "uws_poly1305_blocks_avx2(all data_len)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 25. `aead::poly1305_finalize`
    {
        let vma = find_tls_symbol(symbols, "aead", "poly1305_finalize")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 16);
        let (_, acc) = b.alloc_region_const(RegionKind::SecretRo, 40);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, acc);
        let label = "aead::poly1305_finalize";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 26. `x25519::fe_mul`
    {
        let vma = find_tls_symbol(symbols, "x25519", "fe_mul")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 40);
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 40);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 40);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, a);
        b.set_reg_node(8, rhs);
        let label = "x25519::fe_mul";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 27–28. `x25519::{fe_sq, fe_mul121665}`
    for fn_name in ["fe_sq", "fe_mul121665"] {
        let vma = find_tls_symbol(symbols, "x25519", fn_name)?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 40);
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 40);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, a);
        let label = format!("x25519::{fn_name}");
        push_leaf_ct_spec(&mut specs, &label, vma, b);
    }

    // 29. `x25519::fe_cswap`
    {
        let vma = find_tls_symbol(symbols, "x25519", "fe_cswap")?;
        let mut b = mk_root();
        let (_, f) = b.alloc_region_const(RegionKind::BufferRw, 40);
        let (_, g) = b.alloc_region_const(RegionKind::BufferRw, 40);
        b.set_reg_node(1, f);
        b.set_reg_node(2, g);
        let label = "x25519::fe_cswap";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 30. `x25519::fe_invert`
    {
        let vma = find_tls_symbol(symbols, "x25519", "fe_invert")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 40);
        let (_, z) = b.alloc_region_const(RegionKind::SecretRo, 40);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, z);
        let label = "x25519::fe_invert";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 31. `x25519::fe_to_bytes`
    {
        let vma = find_tls_symbol(symbols, "x25519", "fe_to_bytes")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, fe) = b.alloc_region_const(RegionKind::SecretRo, 40);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, fe);
        let label = "x25519::fe_to_bytes";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 32. `x25519::x25519`
    {
        let vma = find_tls_symbol(symbols, "x25519", "x25519")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, scalar) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, u_bytes) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, scalar);
        b.set_reg_node(8, u_bytes);
        let label = "x25519::x25519";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 33. `x25519::x25519_basepoint`
    {
        let vma = find_tls_symbol(symbols, "x25519", "x25519_basepoint")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, scalar) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, scalar);
        let label = "x25519::x25519_basepoint";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 34. `derive_traffic_keys` — ALL `u16` cipher suites (`0..=0xffff`)!
    let tk_size = size_of::<TrafficKeys>();
    let tk_suite_off = offset_of!(TrafficKeys, cipher_suite) as u32;
    {
        let vma = find_tls_symbol(symbols, "", "derive_traffic_keys")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, tk_size);
        let v_suite = b.alloc_scalar_var();
        let c_ffff = b.dag.const_u64(0xffff);
        b.add_precond(Constraint::Ule {
            a: v_suite,
            b: c_ffff,
        });
        let (_, secret) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, v_suite);
        b.set_reg_node(8, secret);
        let label = "derive_traffic_keys(all cipher_suite: u16)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 35. `encrypt_tls13_record` — ALL `u16` cipher suites, ALL `1 <= pt_len <= 16384`, ALL `out_len >= pt_len + 22`!
    {
        let vma = find_tls_symbol(symbols, "", "encrypt_tls13_record")?;
        let mut b = mk_root();
        let (keys_r, keys_ptr) = b.alloc_region_const(RegionKind::StackArgRo, tk_size);
        let v_suite = b.alloc_scalar_var();
        let c_ffff = b.dag.const_u64(0xffff);
        b.add_precond(Constraint::Ule {
            a: v_suite,
            b: c_ffff,
        });
        b.set_region_pub_u16(keys_r, tk_suite_off, v_suite);

        let v_pt_len = b.alloc_scalar_var();
        let c_0 = b.dag.const_u64(0);
        let c_16384 = b.dag.const_u64(16384);
        // Whole-program LTO specializes `encrypt_tls13_record` in `uws-kernel.efi` to `1 <= pt_len <= 16384`
        // (every call site in `uws-kernel`/`uws-net`/`uws-tls` passes non-empty plaintext; M2 discharges `1 <= pt_len` at all call sites).
        b.add_precond(Constraint::Ult {
            a: c_0,
            b: v_pt_len,
        });
        b.add_precond(Constraint::Ule {
            a: v_pt_len,
            b: c_16384,
        });
        let (_, pt_ptr) = b.alloc_region_node(RegionKind::SecretRo, v_pt_len);

        let v_out_len = b.alloc_scalar_var();
        let pt_plus_22 = b.dag.addr_offset(v_pt_len, 22);
        b.add_precond(Constraint::Ule {
            a: pt_plus_22,
            b: v_out_len,
        });
        let (_, out_ptr) = b.alloc_region_node(RegionKind::BufferRw, v_out_len);

        b.set_reg_node(1, keys_ptr);
        // `rdx` (`seq`) and `r8` (`inner_content_type`) remain `Secret`!
        b.set_reg_node(9, pt_ptr);
        b.set_stack_arg_node(0x28, v_pt_len);
        b.set_stack_arg_node(0x30, out_ptr);
        b.set_stack_arg_node(0x38, v_out_len);

        let label =
            "encrypt_tls13_record(all suite: u16, 1 <= pt_len <= 16384, out_len >= pt_len + 22)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 36. `p256::p256_fp_inv_mont64`
    {
        let vma = find_tls_symbol(symbols, "p256", "p256_fp_inv_mont64")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, base) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, base);
        let label = "p256::p256_fp_inv_mont64";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 37. `p256::p256_fn_pow_mod` — ALL `2^256` 32-byte public exponents (`RegionKind::PublicRo`)!
    {
        let vma = find_tls_symbol(symbols, "p256", "p256_fn_pow_mod")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, base) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, exp) = b.alloc_region_const(RegionKind::PublicRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, base);
        b.set_reg_node(8, exp);
        let label = "p256::p256_fn_pow_mod(all 2^256 public exp: &[u32; 8])";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 38. `p256::point_double_mont64`
    {
        let vma = find_tls_symbol(symbols, "p256", "point_double_mont64")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 96);
        let (_, p) = b.alloc_region_const(RegionKind::SecretRo, 96);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, p);
        let label = "p256::point_double_mont64";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 39. `p256::point_add_mont64`
    {
        let vma = find_tls_symbol(symbols, "p256", "point_add_mont64")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 96);
        let (_, p) = b.alloc_region_const(RegionKind::SecretRo, 96);
        let (_, q) = b.alloc_region_const(RegionKind::SecretRo, 96);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, p);
        b.set_reg_node(8, q);
        let label = "p256::point_add_mont64";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 40. `p256::point_add_mixed_mont64`
    {
        let vma = find_tls_symbol(symbols, "p256", "point_add_mixed_mont64")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 96);
        let (_, p1) = b.alloc_region_const(RegionKind::SecretRo, 96);
        let (_, qx_m) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, qy_m) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, p1);
        b.set_reg_node(8, qx_m);
        b.set_reg_node(9, qy_m);
        let label = "p256::point_add_mixed_mont64";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 41. `p256::point_base_scalar_mul_affine`
    {
        let vma = find_tls_symbol(symbols, "p256", "point_base_scalar_mul_affine")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 64);
        let (_, scalar) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, scalar);
        let label = "p256::point_base_scalar_mul_affine";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 42. `p256::point_scalar_mul_affine`
    {
        let vma = find_tls_symbol(symbols, "p256", "point_scalar_mul_affine")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 64);
        let (_, p) = b.alloc_region_const(RegionKind::SecretRo, 96);
        let (_, scalar) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, p);
        b.set_reg_node(8, scalar);
        let label = "p256::point_scalar_mul_affine";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 45. `uws_http::verify_origin_token_64_ct`
    {
        let vma = find_crate_symbol(symbols, "uws_http", "", "verify_origin_token_64_ct")?;
        let mut b = mk_root();
        let (_, provided) = b.alloc_region_const(RegionKind::SecretRo, 64);
        let (_, expected) = b.alloc_region_const(RegionKind::SecretRo, 64);
        b.set_reg_node(1, provided);
        b.set_reg_node(2, expected);
        let label = "uws_http::verify_origin_token_64_ct";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 46. `uws_tls::TrafficKeys::zeroize` + universal 46-byte `Const(0)` exit postcondition check!
    {
        let vma = find_crate_symbol(symbols, "uws_tls", "TrafficKeys", "zeroize")?;
        let mut b = mk_root();
        let (tk_r, tk_ptr) = b.alloc_region_const(RegionKind::BufferRw, tk_size);
        b.set_reg_node(1, tk_ptr);
        let label = "uws_tls::TrafficKeys::zeroize";
        let mut zero_offs = Vec::new();
        push_traffic_keys_zero_ranges(0, &mut zero_offs);
        let hook = make_zeroize_post_check("TrafficKeys::zeroize", tk_r, zero_offs);
        specs.push(LeafCtEntrySpec {
            label: label.to_string(),
            entry_rip: vma,
            builder: b,
            post_check: Some(hook),
        });
    }

    // 47. `uws_tls::Tls13ResumableSessionKeys::zeroize`
    {
        let vma = find_crate_symbol(symbols, "uws_tls", "Tls13ResumableSessionKeys", "zeroize")?;
        let mut b = mk_root();
        let (r_idx, ptr) =
            b.alloc_region_const(RegionKind::BufferRw, size_of::<Tls13ResumableSessionKeys>());
        b.set_reg_node(1, ptr);
        let label = "uws_tls::Tls13ResumableSessionKeys::zeroize";
        let mut zero_offs = Vec::new();
        push_range(
            &mut zero_offs,
            offset_of!(Tls13ResumableSessionKeys, expected_client_verify_data),
            32,
        );
        push_range(
            &mut zero_offs,
            offset_of!(Tls13ResumableSessionKeys, master_secret),
            32,
        );
        push_sha256_zero_ranges(
            offset_of!(Tls13ResumableSessionKeys, transcript_after_sfin),
            &mut zero_offs,
        );
        push_traffic_keys_zero_ranges(
            offset_of!(Tls13ResumableSessionKeys, c_hs_keys),
            &mut zero_offs,
        );
        push_traffic_keys_zero_ranges(
            offset_of!(Tls13ResumableSessionKeys, c_ap_keys),
            &mut zero_offs,
        );
        push_traffic_keys_zero_ranges(
            offset_of!(Tls13ResumableSessionKeys, s_ap_keys),
            &mut zero_offs,
        );
        push_range(
            &mut zero_offs,
            offset_of!(Tls13ResumableSessionKeys, resumed),
            size_of::<bool>(),
        );
        let hook = make_zeroize_post_check("Tls13ResumableSessionKeys::zeroize", r_idx, zero_offs);
        specs.push(LeafCtEntrySpec {
            label: label.to_string(),
            entry_rip: vma,
            builder: b,
            post_check: Some(hook),
        });
    }

    // 48. `uws_tls::ClientHandshakeKeys::zeroize`
    {
        let vma = find_crate_symbol(symbols, "uws_tls", "ClientHandshakeKeys", "zeroize")?;
        let mut b = mk_root();
        let (r_idx, ptr) =
            b.alloc_region_const(RegionKind::BufferRw, size_of::<ClientHandshakeKeys>());
        b.set_reg_node(1, ptr);
        let label = "uws_tls::ClientHandshakeKeys::zeroize";
        let mut zero_offs = Vec::new();
        push_range(
            &mut zero_offs,
            offset_of!(ClientHandshakeKeys, cipher_suite),
            size_of::<u16>(),
        );
        push_range(
            &mut zero_offs,
            offset_of!(ClientHandshakeKeys, valid_shared_secret),
            size_of::<bool>(),
        );
        push_range(
            &mut zero_offs,
            offset_of!(ClientHandshakeKeys, handshake_secret),
            32,
        );
        push_range(
            &mut zero_offs,
            offset_of!(ClientHandshakeKeys, c_hs_traffic),
            32,
        );
        push_range(
            &mut zero_offs,
            offset_of!(ClientHandshakeKeys, s_hs_traffic),
            32,
        );
        push_traffic_keys_zero_ranges(offset_of!(ClientHandshakeKeys, c_hs_keys), &mut zero_offs);
        push_traffic_keys_zero_ranges(offset_of!(ClientHandshakeKeys, s_hs_keys), &mut zero_offs);
        let hook = make_zeroize_post_check("ClientHandshakeKeys::zeroize", r_idx, zero_offs);
        specs.push(LeafCtEntrySpec {
            label: label.to_string(),
            entry_rip: vma,
            builder: b,
            post_check: Some(hook),
        });
    }

    // 49. `uws_tls::seal_resumption_ticket`
    {
        let vma = find_tls_symbol(symbols, "", "seal_resumption_ticket")?;
        let mut b = mk_root();
        let (_, ticket_key) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, nonce) = b.alloc_region_const(RegionKind::SecretRo, 12);
        let (_, psk) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, out_ticket) =
            b.alloc_region_const(RegionKind::BufferRw, uws_tls::STATELESS_TICKET_LEN);
        b.set_reg_node(1, ticket_key);
        b.set_reg_node(2, nonce);
        b.set_reg_node(8, psk);
        b.set_reg_node(9, out_ticket);
        let label = "uws_tls::seal_resumption_ticket";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 50. `uws_tls::open_resumption_ticket`
    {
        let vma = find_tls_symbol(symbols, "", "open_resumption_ticket")?;
        let mut b = mk_root();
        let (_, ticket_key) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, ticket) = b.alloc_region_const(RegionKind::SecretRo, uws_tls::STATELESS_TICKET_LEN);
        let (_, out_psk) = b.alloc_region_const(RegionKind::BufferRw, 32);
        b.set_reg_node(1, ticket_key);
        b.set_reg_node(2, ticket);
        b.set_reg_node(8, out_psk);
        let label = "uws_tls::open_resumption_ticket";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 51. `uws_tls::verify_psk_binder_ct`
    {
        let vma = find_tls_symbol(symbols, "", "verify_psk_binder_ct")?;
        let mut b = mk_root();
        let (_, psk) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, trunc_hash) = b.alloc_region_const(RegionKind::SecretRo, 32);
        let (_, offered_binder) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, psk);
        b.set_reg_node(2, trunc_hash);
        b.set_reg_node(8, offered_binder);
        let label = "uws_tls::verify_psk_binder_ct";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 52. `uws_gcp_codecs::http_deframe_ct(resp: &[u8], secret_len: usize, is_head_req: bool) -> HttpFramingDesc`
    // Whole-program LTO specializes `resp.len()` to `1 <= resp.len() <= 16384` (all kernel HTTP/TLS readers pass non-empty buffers up to 16 KiB).
    {
        let vma = find_crate_symbol(symbols, "uws_gcp_codecs", "", "http_deframe_ct")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(
            RegionKind::BufferRw,
            size_of::<uws_gcp_codecs::HttpFramingDesc>(),
        );
        let c_0 = b.dag.const_u64(0);
        let c_16384 = b.dag.const_u64(16_384);
        let v_resp_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ult {
            a: c_0,
            b: v_resp_len,
        });
        b.add_precond(Constraint::Ule {
            a: v_resp_len,
            b: c_16384,
        });
        let (_, resp_ptr) = b.alloc_region_node(RegionKind::SecretRo, v_resp_len);
        let v_head = b.alloc_scalar_var();
        let c_1 = b.dag.const_u64(1);
        b.add_precond(Constraint::Ule { a: v_head, b: c_1 });
        b.set_reg_node(1, sret);
        b.set_reg_node(2, resp_ptr);
        b.set_reg_node(8, v_resp_len);
        // `r9` (`secret_len`) remains `Secret`!
        b.set_stack_arg_node(0x28, v_head);
        let label =
            "uws_gcp_codecs::http_deframe_ct(1 <= resp.len <= 16384, secret_len, head <= 1)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 53. `uws_gcp_codecs::json_extract_string_field_ct(json, secret_len, key, out, work, shift) -> (bool, usize)`
    // Whole-program LTO specializes `json.len()` to `1..=16384` and `key.len()` to `2..=15` (`b"data"` len 4, `b"access_token"` len 12).
    {
        let vma = find_crate_symbol(
            symbols,
            "uws_gcp_codecs",
            "",
            "json_extract_string_field_ct",
        )?;
        let mut b = mk_root();
        let c_0 = b.dag.const_u64(0);
        let c_1 = b.dag.const_u64(1);
        let c_2 = b.dag.const_u64(2);
        let c_15 = b.dag.const_u64(15);
        let c_16384 = b.dag.const_u64(16_384);
        let c_max_shift = b.dag.const_u64(1u64 << 62);

        let v_json_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ult {
            a: c_0,
            b: v_json_len,
        });
        b.add_precond(Constraint::Ule {
            a: v_json_len,
            b: c_16384,
        });
        let (_, json_ptr) = b.alloc_region_node(RegionKind::SecretRo, v_json_len);

        let v_key_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ule {
            a: c_2,
            b: v_key_len,
        });
        b.add_precond(Constraint::Ule {
            a: v_key_len,
            b: c_15,
        });
        let (_, key_ptr) = b.alloc_region_node(RegionKind::PublicRo, v_key_len);

        let v_out_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ult {
            a: c_0,
            b: v_out_len,
        });
        let (_, out_ptr) = b.alloc_region_node(RegionKind::BufferRw, v_out_len);

        let v_work_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ule {
            a: v_json_len,
            b: v_work_len,
        });
        let (_, work_ptr) = b.alloc_region_node(RegionKind::BufferRw, v_work_len);

        let v_shift_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ule {
            a: v_json_len,
            b: v_shift_len,
        });
        b.add_precond(Constraint::Ule {
            a: v_shift_len,
            b: c_max_shift,
        });
        let shift_bytes = b.dag.shift_val(Width::W64, ShiftOp::Shl, v_shift_len, c_1);
        let (_, shift_ptr) = b.alloc_region_node(RegionKind::BufferRw, shift_bytes);

        b.set_reg_node(1, json_ptr);
        b.set_reg_node(2, v_json_len);
        // `r8` (`secret_len`) remains `Secret`!
        b.set_reg_node(9, key_ptr);
        b.set_stack_arg_node(0x28, v_key_len);
        b.set_stack_arg_node(0x30, out_ptr);
        b.set_stack_arg_node(0x38, v_out_len);
        b.set_stack_arg_node(0x40, work_ptr);
        b.set_stack_arg_node(0x48, v_work_len);
        b.set_stack_arg_node(0x50, shift_ptr);
        b.set_stack_arg_node(0x58, v_shift_len);

        let label = "uws_gcp_codecs::json_extract_string_field_ct(1 <= json.len <= 16384, secret_len, 2 <= key.len <= 15)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 54. `uws_gcp_codecs::base64_decode_strict_ct(src: &[u8; 10240], secret_len: usize, out: &mut [u8]) -> (bool, usize)`
    // Single LTO call site (`client.rs:322`) passes `&[u8; 10240]` and `&mut [u8; 8192]`; LLVM DAE elided both slice lengths (`0x2800` fixed).
    {
        let vma = find_crate_symbol(symbols, "uws_gcp_codecs", "", "base64_decode_strict_ct")?;
        let mut b = mk_root();
        let (_, src_ptr) = b.alloc_region_const(RegionKind::SecretRo, 10_240);
        let c_7680 = b.dag.const_u64(7_680);
        let v_out_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ule {
            a: c_7680,
            b: v_out_len,
        });
        let (_, out_ptr) = b.alloc_region_node(RegionKind::BufferRw, v_out_len);

        b.set_reg_node(1, src_ptr);
        // `rdx` (`secret_len`) remains `Secret`!
        b.set_reg_node(8, out_ptr);

        let label = "uws_gcp_codecs::base64_decode_strict_ct(src.len == 10240, secret_len, out.len >= 7680)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 57. `hmac_sha384::hmac_sha384(key: &[u8; 48], msg: &[u8]) -> [u8; 48]`
    // Whole-program LTO specialized `key.len == 48` (dead-arg eliminated), shifting `(msg.ptr, msg.len)` into `(r8, r9)`.
    {
        let vma = find_tls_symbol(symbols, "hmac_sha384", "hmac_sha384")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 48);
        let (_, key_ptr) = b.alloc_region_const(RegionKind::SecretRo, 48);
        let c_1 = b.dag.const_u64(1);
        let c_255 = b.dag.const_u64(255);
        let v_msg_len = b.alloc_scalar_var();
        b.add_precond(Constraint::Ule {
            a: c_1,
            b: v_msg_len,
        });
        b.add_precond(Constraint::Ule {
            a: v_msg_len,
            b: c_255,
        });
        let (_, msg_ptr) = b.alloc_region_node(RegionKind::SecretRo, v_msg_len);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, key_ptr);
        b.set_reg_node(8, msg_ptr);
        b.set_reg_node(9, v_msg_len);
        let label = "hmac_sha384::hmac_sha384(key.len == 48, 1 <= msg.len <= 255)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 58. `hmac_sha384::zeroize_u64x8`
    {
        let vma = find_tls_symbol(symbols, "hmac_sha384", "zeroize_u64x8")?;
        let mut b = mk_root();
        let (_, ptr) = b.alloc_region_const(RegionKind::BufferRw, 64);
        b.set_reg_node(1, ptr);
        let label = "hmac_sha384::zeroize_u64x8";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 59..61. `p384::{p384_fp_mont_mul64, p384_fn_mont_mul64, p384_fn_mul_mod}`
    for fn_name in [
        "p384_fp_mont_mul64",
        "p384_fn_mont_mul64",
        "p384_fn_mul_mod",
    ] {
        let vma = find_tls_symbol(symbols, "p384", fn_name)?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 48);
        let (_, arg_a) = b.alloc_region_const(RegionKind::SecretRo, 48);
        let (_, arg_b) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, arg_a);
        b.set_reg_node(8, arg_b);
        let label = format!("p384::{fn_name}");
        push_leaf_ct_spec(&mut specs, &label, vma, b);
    }

    // 62. `p384::p384_fp_inv_mont64`
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_fp_inv_mont64")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 48);
        let (_, base) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, base);
        let label = "p384::p384_fp_inv_mont64";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 63. `p384::p384_fn_pow_mod` (all 2^384 public exponents)
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_fn_pow_mod")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 48);
        let (_, base) = b.alloc_region_const(RegionKind::SecretRo, 48);
        let (_, exp) = b.alloc_region_const(RegionKind::PublicRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, base);
        b.set_reg_node(8, exp);
        let label = "p384::p384_fn_pow_mod(all 2^384 public exp: &[u64; 6])";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 64. `p384::p384_point_double_mont64`
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_point_double_mont64")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 144);
        let (_, p) = b.alloc_region_const(RegionKind::SecretRo, 144);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, p);
        let label = "p384::p384_point_double_mont64";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 65. `p384::p384_point_add_mixed_mont64` (`[rsp+0x28]` q_is_inf stays Secret)
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_point_add_mixed_mont64")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 144);
        let (_, p1) = b.alloc_region_const(RegionKind::SecretRo, 144);
        let (_, qx_m) = b.alloc_region_const(RegionKind::SecretRo, 48);
        let (_, qy_m) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, p1);
        b.set_reg_node(8, qx_m);
        b.set_reg_node(9, qy_m);
        let label = "p384::p384_point_add_mixed_mont64";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 66. `p384::p384_point_base_scalar_mul_affine`
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_point_base_scalar_mul_affine")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 104);
        let (_, scalar) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, scalar);
        let label = "p384::p384_point_base_scalar_mul_affine";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 67. `p384::encode_der_integer_48_ct`
    {
        let vma = find_tls_symbol(symbols, "p384", "encode_der_integer_48_ct")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 64);
        let (_, be) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, be);
        let label = "p384::encode_der_integer_48_ct";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 68. `p384::p384_keygen_from_seed`
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_keygen_from_seed")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 48);
        let (_, seed) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, seed);
        let label = "p384::p384_keygen_from_seed";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 69. `p384::p384_public_key_uncompressed`
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_public_key_uncompressed")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 97);
        let (_, priv_scalar) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, priv_scalar);
        let label = "p384::p384_public_key_uncompressed";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 70. `p384::p384_ecdsa_sign_raw`
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_ecdsa_sign_raw")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(RegionKind::BufferRw, 96);
        let (_, priv_scalar) = b.alloc_region_const(RegionKind::SecretRo, 48);
        let (_, msg_hash) = b.alloc_region_const(RegionKind::SecretRo, 48);
        b.set_reg_node(1, sret);
        b.set_reg_node(2, priv_scalar);
        b.set_reg_node(8, msg_hash);
        let label = "p384::p384_ecdsa_sign_raw";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 71. `p384::p384_ecdsa_sign_der`
    {
        let vma = find_tls_symbol(symbols, "p384", "p384_ecdsa_sign_der")?;
        let mut b = mk_root();
        let (_, priv_scalar) = b.alloc_region_const(RegionKind::SecretRo, 48);
        let (_, msg_hash) = b.alloc_region_const(RegionKind::SecretRo, 48);
        let (_, out_der) = b.alloc_region_const(RegionKind::BufferRw, 104);
        b.set_reg_node(1, priv_scalar);
        b.set_reg_node(2, msg_hash);
        b.set_reg_node(8, out_der);
        let label = "p384::p384_ecdsa_sign_der";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 72..75. `p384::{zeroize_u384x64, zeroize_p384_point64, zeroize_u8_48, zeroize_u8_145}`
    for (fn_name, len) in [
        ("zeroize_u384x64", 48usize),
        ("zeroize_p384_point64", 144usize),
        ("zeroize_u8_48", 48usize),
        ("zeroize_u8_145", 145usize),
    ] {
        let vma = find_tls_symbol(symbols, "p384", fn_name)?;
        let mut b = mk_root();
        let (_, ptr) = b.alloc_region_const(RegionKind::BufferRw, len);
        b.set_reg_node(1, ptr);
        let label = format!("p384::{fn_name}");
        push_leaf_ct_spec(&mut specs, &label, vma, b);
    }

    // 77. `uws_gcp_codecs::parse_tls_secret_bundle_v2(buf: &[u8]) -> Option<TlsSecretBundleHeaderV2>`
    // Per RP-9, `[0..8]` (magic), `[104..112]` (`not_after`), and `[112..114]` (`cert_chain_len`)
    // are public; `[8..104]` (`cert_priv_scalar`, `acct_priv_scalar`) stay `Secret`.
    {
        let vma = find_crate_symbol(symbols, "uws_gcp_codecs", "", "parse_tls_secret_bundle_v2")?;
        let mut b = mk_root();
        let (_, sret) = b.alloc_region_const(
            RegionKind::BufferRw,
            size_of::<Option<uws_gcp_codecs::TlsSecretBundleHeaderV2>>(),
        );
        let v_buf_len = b.alloc_scalar_var();
        let (buf_r, buf_ptr) = b.alloc_region_node(RegionKind::StackArgRo, v_buf_len);
        let v_hdr_magic = b.alloc_scalar_var();
        let v_not_after = b.alloc_scalar_var();
        let v_clen = b.alloc_scalar_var();
        b.set_region_pub_u64(buf_r, 0, v_hdr_magic);
        b.set_region_pub_u64(buf_r, 104, v_not_after);
        b.set_region_pub_u16(buf_r, 112, v_clen);

        b.set_reg_node(1, sret);
        b.set_reg_node(2, buf_ptr);
        b.set_reg_node(8, v_buf_len);

        let label = "uws_gcp_codecs::parse_tls_secret_bundle_v2(RP-9 public header, secret keys)";
        push_leaf_ct_spec(&mut specs, label, vma, b);
    }

    // 79..95. ML-KEM-768 and Keccak-f[1600] pure-CT inductive certificates.

    // `mlkem::pke::phase2_release_rho`
    {
        let vma = find_tls_symbol(symbols, "pke", "phase2_release_rho")?;
        let mut b = mk_root();
        let (_, dst) = b.alloc_region_const(RegionKind::BufferRw, 32);
        let (_, src) = b.alloc_region_const(RegionKind::SecretRo, 64);
        b.set_reg_node(1, dst);
        b.set_reg_node(2, src);
        push_leaf_ct_spec(&mut specs, "mlkem::pke::phase2_release_rho", vma, b);
    }

    // `mlkem::pke::k_pke_decrypt_into` — covered in concrete M1 (calls `ntt` -> `ntt_layer` with scaled `.rdata` index).

    // `mlkem::pke::noise_poly` — covered in concrete M1 (calls `prf2` -> `KeccakSponge::update`).

    // `mlkem::ntt::{ntt, inv_ntt}` — covered in concrete M1 (use `ntt_layer`/`inv_ntt_layer` scaled `.rdata` index).
    // `mlkem::ntt::multiply_ntts_acc`
    {
        let vma = find_tls_symbol(symbols, "ntt", "multiply_ntts_acc")?;
        let mut b = mk_root();
        let (_, acc) = b.alloc_region_const(RegionKind::BufferRw, 512);
        let (_, f) = b.alloc_region_const(RegionKind::SecretRo, 512);
        let (_, g) = b.alloc_region_const(RegionKind::SecretRo, 512);
        b.set_reg_node(1, acc);
        b.set_reg_node(2, f);
        b.set_reg_node(8, g);
        push_leaf_ct_spec(&mut specs, "mlkem::ntt::multiply_ntts_acc", vma, b);
    }

    // `mlkem::sample::sample_poly_cbd2` & `mlkem::ct_neq_1088`
    {
        let vma = find_tls_symbol(symbols, "sample", "sample_poly_cbd2")?;
        let mut b = mk_root();
        let (_, buf) = b.alloc_region_const(RegionKind::SecretRo, 128);
        let (_, out) = b.alloc_region_const(RegionKind::BufferRw, 512);
        b.set_reg_node(1, buf);
        b.set_reg_node(2, out);
        push_leaf_ct_spec(&mut specs, "mlkem::sample::sample_poly_cbd2", vma, b);
    }
    {
        let vma = find_tls_symbol(symbols, "mlkem", "ct_neq_1088")?;
        let mut b = mk_root();
        let (_, a) = b.alloc_region_const(RegionKind::SecretRo, 1088);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 1088);
        b.set_reg_node(1, a);
        b.set_reg_node(2, rhs);
        push_leaf_ct_spec(&mut specs, "mlkem::ct_neq_1088", vma, b);
    }

    // `mlkem::field::{poly_add, poly_sub, poly_compress_{1,4,10}, poly_decompress_{1,4,10}}`
    for fn_name in ["poly_add", "poly_sub"] {
        let vma = find_tls_symbol(symbols, "field", fn_name)?;
        let mut b = mk_root();
        let (_, a) = b.alloc_region_const(RegionKind::BufferRw, 512);
        let (_, rhs) = b.alloc_region_const(RegionKind::SecretRo, 512);
        b.set_reg_node(1, a);
        b.set_reg_node(2, rhs);
        push_leaf_ct_spec(&mut specs, &format!("mlkem::field::{fn_name}"), vma, b);
    }
    for fn_name in [
        "poly_compress_1",
        "poly_compress_4",
        "poly_compress_10",
        "poly_decompress_1",
        "poly_decompress_4",
        "poly_decompress_10",
    ] {
        let vma = find_tls_symbol(symbols, "field", fn_name)?;
        let mut b = mk_root();
        let (_, p) = b.alloc_region_const(RegionKind::BufferRw, 512);
        b.set_reg_node(1, p);
        push_leaf_ct_spec(&mut specs, &format!("mlkem::field::{fn_name}"), vma, b);
    }

    // Scratch zeroizers
    // Note: `post_check` is intentionally `None` for these three ML-KEM scratch zeroizers:
    // 1. `ct-explorer` drops loop-written `AbsByte::Const(0)` overrides at loop-head widening
    //    (e.g. `zeroize_poly`/`zeroize_slice` volatile loops emit `DROP ... ov=Const(0)`).
    // 2. `MAX_OVERRIDES` in `crates/x86-ct/src/cert_step.rs:14` is `2048`, smaller than
    //    `size_of::<PkeScratch>()` (~3672 B) and `size_of::<MlKemScratch>()` (~4952 B).
    // Follow-up: add quantified zero-range postconditions to `x86-ct`/`ct-explorer`.
    {
        let vma = find_tls_symbol(symbols, "MlKemScratch", "zeroize")?;
        let mut b = mk_root();
        let (_, ptr) = b.alloc_region_const(RegionKind::BufferRw, size_of::<MlKemScratch>());
        b.set_reg_node(1, ptr);
        push_leaf_ct_spec(&mut specs, "mlkem::MlKemScratch::zeroize", vma, b);
    }
    {
        let vma = find_tls_symbol(symbols, "PkeScratch", "zeroize")?;
        let mut b = mk_root();
        let (_, ptr) = b.alloc_region_const(RegionKind::BufferRw, size_of::<PkeScratch>());
        b.set_reg_node(1, ptr);
        push_leaf_ct_spec(&mut specs, "mlkem::PkeScratch::zeroize", vma, b);
    }
    {
        let vma = find_tls_symbol(symbols, "SamplerScratch", "zeroize")?;
        let mut b = mk_root();
        let (_, ptr) = b.alloc_region_const(RegionKind::BufferRw, size_of::<SamplerScratch>());
        b.set_reg_node(1, ptr);
        push_leaf_ct_spec(&mut specs, "mlkem::SamplerScratch::zeroize", vma, b);
    }

    // Linked Keccak functions
    {
        let vma = find_tls_symbol(symbols, "keccak", "keccak_f1600")?;
        let mut b = mk_root();
        let (_, state) = b.alloc_region_const(RegionKind::BufferRw, 200);
        b.set_reg_node(1, state);
        push_leaf_ct_spec(&mut specs, "keccak::keccak_f1600", vma, b);
    }
    {
        let vma = find_tls_symbol(symbols, "keccak", "zeroize_keccak_state")?;
        let mut b = mk_root();
        let (_, state) = b.alloc_region_const(RegionKind::BufferRw, 200);
        b.set_reg_node(1, state);
        push_leaf_ct_spec(&mut specs, "keccak::zeroize_keccak_state", vma, b);
    }
    // `KeccakSponge::{update, finalize_xof}` & `KeccakXof::squeeze` — covered in concrete M1
    // (mutate `buf_len`/`pos` inside `BufferRw` `&mut self` across loop widening).

    // `uws_tls::drbg::FastKeyErasureDrbg::{reseed, draw_32}` (Tier 1 #6)
    {
        let vma = find_tls_symbol(symbols, "FastKeyErasureDrbg", "reseed")?;
        let mut b = mk_root();
        let (_, self_ptr) = b.alloc_region_const(
            RegionKind::BufferRw,
            size_of::<uws_tls::drbg::FastKeyErasureDrbg>(),
        );
        let (_, ent_ptr) = b.alloc_region_const(RegionKind::SecretRo, 32);
        b.set_reg_node(1, self_ptr);
        b.set_reg_node(2, ent_ptr);
        push_leaf_ct_spec(&mut specs, "drbg::FastKeyErasureDrbg::reseed", vma, b);
    }
    {
        let vma = find_tls_symbol(symbols, "FastKeyErasureDrbg", "draw_32")?;
        let mut b = mk_root();
        let (self_r, self_ptr) = b.alloc_region_const(
            RegionKind::BufferRw,
            size_of::<uws_tls::drbg::FastKeyErasureDrbg>(),
        );
        let v_ctr = b.alloc_scalar_var();
        let v_rem = b.alloc_scalar_var();
        b.set_region_pub_u64(self_r, 0x20, v_ctr);
        b.set_region_pub_u32(self_r, 0x28, v_rem);
        let (_, tag_ptr) = b.alloc_region_const(RegionKind::StackArgRo, 8);
        let (_, out_ptr) = b.alloc_region_const(RegionKind::BufferRw, 32);
        b.set_reg_node(1, self_ptr);
        b.set_reg_node(2, tag_ptr);
        b.set_reg_node(8, out_ptr);
        push_leaf_ct_spec(&mut specs, "drbg::FastKeyErasureDrbg::draw_32", vma, b);
    }

    // `uws_tls::derive_client_handshake_keys_hybrid` — covered in concrete M1 & M2
    // (calls `Sha256::update` on stack-local `Sha256` state).

    Ok(specs)
}

pub fn leaf_ct_entry_rips(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<Vec<(String, u64)>, String> {
    let specs = collect_all_leaf_ct_specs(pe, symbols, 0x0000_dead_beef_0000)?;
    Ok(specs.into_iter().map(|s| (s.label, s.entry_rip)).collect())
}
