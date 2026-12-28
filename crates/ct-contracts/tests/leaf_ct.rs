#![allow(clippy::unusual_byte_groupings)]

//! M1 certificate integration, tamper-rejection, spec-mutation, and tactic unit tests.

mod common;

use common::{TEST_SENTINEL_RIP, load_built_kernel, run_on_large_stack};
use uws_ct_contracts::leaf_ct::{
    collect_all_leaf_ct_specs, spec_select_base_precomp_ct, spec_sha256_compress_block,
    spec_u256_binop, sweep_all_leaf_ct_entries_diagnostic,
};
use uws_ct_contracts::*;
use uws_ct_dag::pe::{PeSections, find_origin_verify_token_vma};
use uws_ct_explorer::explorer::{OwnedFuncCert, check_owned_bundle};
use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::domain::*;

fn assert_cert_tamper_rejected<F>(name: &'static str, mutator: F)
where
    F: FnOnce(&mut Vec<OwnedFuncCert>) -> bool + Send + 'static,
{
    run_on_large_stack(name, move || {
        let (pe, symbols) = load_built_kernel();
        let spec = spec_select_base_precomp_ct(&pe, &symbols, TEST_SENTINEL_RIP, true, true)
            .expect("build select_base_precomp_ct spec");
        let mut bundle = spec
            .builder
            .certify_and_check(
                &pe,
                &symbols,
                TEST_SENTINEL_RIP,
                &spec.label,
                spec.entry_rip,
            )
            .expect("unmodified certificate must verify");
        assert!(
            check_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                TEST_SENTINEL_RIP,
                &bundle,
            ),
            "unmodified bundle must pass check_m1_cert_bundle before tampering"
        );
        assert!(
            mutator(&mut bundle),
            "tamper mutator `{name}` failed to find target element in bundle"
        );
        assert!(
            !check_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                TEST_SENTINEL_RIP,
                &bundle,
            ),
            "tamper `{name}` was NOT rejected by check_m1_cert_bundle"
        );
    });
}

#[test]
fn tamper_exit_rax_const() {
    // Claim return register low byte is the public constant 0.
    assert_cert_tamper_rejected("exit_rax_const", |bundle| {
        bundle[0].exit_core.regs[0] = AbsByte::Const(0);
        true
    });
}

#[test]
fn tamper_block_entry_const() {
    // Claim a Secret register byte is Const(0) at entry to a non-entry block.
    assert_cert_tamper_rejected("block_entry_const", |bundle| {
        for b in bundle[0].blocks.iter_mut().skip(1) {
            for r in b.entry_core.regs.iter_mut() {
                if *r == AbsByte::Secret {
                    *r = AbsByte::Const(0);
                    return true;
                }
            }
        }
        false
    });
}

#[test]
fn tamper_drop_step() {
    // Drop the last proof step of the first block that has any.
    assert_cert_tamper_rejected("drop_step", |bundle| {
        for b in bundle[0].blocks.iter_mut() {
            if !b.steps.is_empty() {
                b.steps.pop();
                return true;
            }
        }
        false
    });
}

#[test]
fn tamper_drop_hint() {
    // Drop the last instruction hint from a block that has multiple hints.
    assert_cert_tamper_rejected("drop_hint", |bundle| {
        for b in bundle[0].blocks.iter_mut() {
            if b.inst_hints.len() > 1 {
                b.inst_hints.pop();
                return true;
            }
        }
        false
    });
}

#[test]
fn tamper_exit_flag_const() {
    // Claim ZF is the public constant true at function exit.
    assert_cert_tamper_rejected("exit_flag_const", |bundle| {
        bundle[0].exit_core.flags.zf = AbsFlag::Const(true);
        true
    });
}

#[test]
fn tamper_exit_ov_forge() {
    // Forge an exit memory claim: assert byte 0 of the first writable buffer region is Const(0x41)
    // on function exit (and append a corresponding eq_step slot on each Ret terminator so it
    // fails specifically on semantic Const(0x41) vs Secret subsumption).
    assert_cert_tamper_rejected("exit_ov_forge", |bundle| {
        use uws_ct_explorer::explorer::OwnedTermCert;
        let Some(rw_idx) = bundle[0]
            .regions
            .iter()
            .position(|r| r.kind == RegionKind::BufferRw)
        else {
            return false;
        };
        let target_r = rw_idx as u8;
        if let Some(pos) = bundle[0]
            .exit_overrides
            .iter()
            .position(|o| o.region_idx == target_r && o.off == 0)
        {
            bundle[0].exit_overrides[pos].val = AbsByte::Const(0x41);
        } else {
            bundle[0].exit_overrides.push(TrackedMemByte {
                region_idx: target_r,
                off: 0,
                val: AbsByte::Const(0x41),
            });
            for b in bundle[0].blocks.iter_mut() {
                if let OwnedTermCert::Ret(rc) = &mut b.term {
                    rc.exit_ov_eq_steps.push(None);
                }
            }
        }
        true
    });
}

#[test]
fn spec_mut_win_secret() {
    run_on_large_stack("spec_mut_win_secret", || {
        let (pe, symbols) = load_built_kernel();
        let ok_spec = spec_select_base_precomp_ct(&pe, &symbols, TEST_SENTINEL_RIP, true, true)
            .expect("build baseline spec");
        assert!(
            ok_spec
                .builder
                .certify_and_check(
                    &pe,
                    &symbols,
                    TEST_SENTINEL_RIP,
                    &ok_spec.label,
                    ok_spec.entry_rip
                )
                .is_ok(),
            "unmodified select_base_precomp_ct must pass"
        );

        let mut_spec = spec_select_base_precomp_ct(&pe, &symbols, TEST_SENTINEL_RIP, false, true)
            .expect("build win_secret spec");
        let err = mut_spec
            .builder
            .certify_and_check(
                &pe,
                &symbols,
                TEST_SENTINEL_RIP,
                &mut_spec.label,
                mut_spec.entry_rip,
            )
            .expect_err("secret window_idx must be rejected");
        let low = err.to_ascii_lowercase();
        assert!(
            low.contains("secret-dependent branch") || low.contains("secret"),
            "unexpected error for win_secret: {err}"
        );
    });
}

#[test]
fn spec_mut_win_no_bound() {
    run_on_large_stack("spec_mut_win_no_bound", || {
        let (pe, symbols) = load_built_kernel();
        let ok_spec = spec_select_base_precomp_ct(&pe, &symbols, TEST_SENTINEL_RIP, true, true)
            .expect("build baseline spec");
        assert!(
            ok_spec
                .builder
                .certify_and_check(
                    &pe,
                    &symbols,
                    TEST_SENTINEL_RIP,
                    &ok_spec.label,
                    ok_spec.entry_rip
                )
                .is_ok(),
            "unmodified select_base_precomp_ct must pass"
        );

        let mut_spec = spec_select_base_precomp_ct(&pe, &symbols, TEST_SENTINEL_RIP, true, false)
            .expect("build win_no_bound spec");
        let err = mut_spec
            .builder
            .certify_and_check(
                &pe,
                &symbols,
                TEST_SENTINEL_RIP,
                &mut_spec.label,
                mut_spec.entry_rip,
            )
            .expect_err("unbounded window_idx must be rejected");
        let low = err.to_ascii_lowercase();
        assert!(
            low.contains("panic"),
            "expected reachable panic rejection for win_no_bound, got: {err}"
        );
    });
}

#[test]
fn spec_mut_blen_no_bound() {
    run_on_large_stack("spec_mut_blen_no_bound", || {
        let (pe, symbols) = load_built_kernel();
        let ok_spec = spec_sha256_compress_block(&pe, &symbols, TEST_SENTINEL_RIP, true)
            .expect("build baseline spec");
        assert!(
            ok_spec
                .builder
                .certify_and_check(
                    &pe,
                    &symbols,
                    TEST_SENTINEL_RIP,
                    &ok_spec.label,
                    ok_spec.entry_rip
                )
                .is_ok(),
            "unmodified sha256::compress_block must pass"
        );

        let mut_spec = spec_sha256_compress_block(&pe, &symbols, TEST_SENTINEL_RIP, false)
            .expect("build blen_no_bound spec");
        let err = mut_spec
            .builder
            .certify_and_check(
                &pe,
                &symbols,
                TEST_SENTINEL_RIP,
                &mut_spec.label,
                mut_spec.entry_rip,
            )
            .expect_err("unbounded block_len must be rejected");
        let low = err.to_ascii_lowercase();
        assert!(
            low.contains("oob") || low.contains("hint") || low.contains("mem"),
            "expected OOB load rejection for blen_no_bound, got: {err}"
        );
    });
}

#[test]
fn neg_pub_cmp37_secret_branch_rejected() {
    // Required P5.4 M1 negative test:
    //   cmp rdx, 37       ; 48 83 fa 25
    //   jne ok            ; 75 06        -> +0x0c (`ok`)
    //   test r8b, 1       ; 41 f6 c0 01
    //   jnz leak          ; 75 01        -> +0x0d (`leak`)
    // ok:
    //   ret               ; c3
    // leak:
    //   xor eax, eax      ; 31 c0
    //   ret               ; c3
    // A concrete-public-input harness with `rdx = 0` would miss the `rdx == 37` path;
    // universal M1 quantification over all public `rdx` values MUST explore `rdx == 37`
    // and reject the secret-dependent `jnz leak` on `r8b & 1`!
    run_on_large_stack("neg_pub_cmp37_secret_branch", || {
        let code: Vec<u8> = vec![
            0x48, 0x83, 0xfa, 0x25, // cmp rdx, 37
            0x75, 0x06, // jne ok (+6 -> 0x0c)
            0x41, 0xf6, 0xc0, 0x01, // test r8b, 1
            0x75, 0x01, // jnz leak (+1 -> 0x0d)
            0xc3, // ok: ret
            0x31, 0xc0, // leak: xor eax, eax
            0xc3, // ret
        ];
        let pe = PeSections {
            image_base: 0x0001_4000_0000,
            code_base: 0x0001_4000_1000,
            code,
            rdata_base: 0x0001_4000_2000,
            rdata: vec![0u8; 64],
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            entry_point: 0,
            section_rvas: Vec::new(),
        };
        let symbols = vec![(0x0001_4000_1000, "synthetic_cmp37_leak".to_string())];

        // 1. Sanity check: when `rdx != 37` IS explicitly assumed, `jne ok` is always taken and `jnz leak` is unreachable.
        let mut guarded = RootEntryBuilder::new(pe.rdata_base, pe.rdata.len(), TEST_SENTINEL_RIP);
        let v_rdx_g = guarded.alloc_scalar_var();
        let c_37_g = guarded.dag.const_u64(37);
        guarded.add_precond(Constraint::Ne {
            a: v_rdx_g,
            b: c_37_g,
        });
        guarded.set_reg_node(2, v_rdx_g);
        let ok_bundle = guarded
            .certify_and_check(
                &pe,
                &symbols,
                TEST_SENTINEL_RIP,
                "synthetic_cmp37_guarded",
                pe.code_base,
            )
            .expect("guarded rdx != 37 must certify cleanly");

        // 2. Unconstrained public `rdx` (`r8b` Secret): certification MUST reject the secret branch at `rdx == 37`!
        let mut unguarded = RootEntryBuilder::new(pe.rdata_base, pe.rdata.len(), TEST_SENTINEL_RIP);
        let v_rdx_u = unguarded.alloc_scalar_var();
        unguarded.set_reg_node(2, v_rdx_u);
        let err = unguarded
            .clone()
            .certify_and_check(
                &pe,
                &symbols,
                TEST_SENTINEL_RIP,
                "synthetic_cmp37_unguarded",
                pe.code_base,
            )
            .expect_err("unconstrained public rdx with secret branch at rdx == 37 must fail");
        let low = err.to_ascii_lowercase();
        assert!(
            low.contains("secret-dependent branch") || low.contains("secret"),
            "expected secret-branch rejection, got: {err}"
        );

        // 3. Even if an attacker takes the valid `rdx != 37` certificate and strips the `Ne(rdx, 37)` precondition
        // from `bundle[0]` (and `blocks[0]`), BOTH `check_m1_cert_bundle` AND `verify_bundle_matches_declared_root_spec` reject it!
        assert!(
            verify_bundle_matches_declared_root_spec(
                "synthetic_cmp37_unguarded",
                pe.code_base,
                &unguarded,
                &ok_bundle,
            )
            .is_err(),
            "root-spec gate must reject bundle carrying extra unapproved precondition `rdx != 37`"
        );
        let mut stripped = ok_bundle;
        stripped[0]
            .preconditions
            .retain(|c| !matches!(c, Constraint::Ne { .. }));
        stripped[0].blocks[0]
            .assumptions
            .retain(|c| !matches!(c, Constraint::Ne { .. }));
        stripped[0].blocks[0].num_entry_assumptions = stripped[0].preconditions.len() as u16;
        assert!(
            !check_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                TEST_SENTINEL_RIP,
                &stripped,
            ),
            "Verus checker must reject certificate when `Ne(rdx, 37)` precondition is stripped"
        );
    });
}

#[test]
fn neg_reloc_overlap_rejected_and_relocated_base_passes() {
    run_on_large_stack("neg_reloc_overlap", || {
        let (pe, symbols) = load_built_kernel();
        let spec = spec_u256_binop(&pe, &symbols, TEST_SENTINEL_RIP, "u256_add_mod")
            .expect("build u256_add_mod spec");
        let bundle = spec
            .builder
            .certify_and_check(
                &pe,
                &symbols,
                TEST_SENTINEL_RIP,
                &spec.label,
                spec.entry_rip,
            )
            .expect("baseline u256_add_mod must pass");

        // 1. Injecting a synthetic relocation into `.text` must be rejected by `.reloc` gate.
        let mut pe_bad_text = pe.clone();
        pe_bad_text.reloc_ranges.push((spec.entry_rip, 8));
        assert!(
            verify_no_reloc_touches_analysed_bytes(&pe_bad_text, &spec.label, &bundle).is_err(),
            ".reloc gate must reject relocation touching .text"
        );

        // 2. Injecting a synthetic relocation into `RAW_ORIGIN_VERIFY_TOKEN` (`SecretRo` .rdata) must be rejected.
        let tok_vma = find_origin_verify_token_vma(&pe, &symbols).unwrap();
        let mut pe_bad_tok = pe.clone();
        pe_bad_tok.reloc_ranges.push((tok_vma, 8));
        assert!(
            verify_no_reloc_touches_analysed_bytes(&pe_bad_tok, &spec.label, &bundle).is_err(),
            ".reloc gate must reject relocation touching RAW_ORIGIN_VERIFY_TOKEN"
        );

        // 3. Relocating the entire PE32+ image via `PeSections::relocated_at` to an alternate UEFI base passes!
        let alt_base = 0x0000_0002_8000_0000u64;
        let delta = alt_base.wrapping_sub(pe.image_base);
        let reloc_pe = pe.relocated_at(alt_base).expect("relocate PE32+");
        let reloc_symbols: Vec<(u64, String)> = symbols
            .iter()
            .map(|(vma, s)| (vma.wrapping_add(delta), s.clone()))
            .collect();
        let reloc_spec =
            spec_u256_binop(&reloc_pe, &reloc_symbols, TEST_SENTINEL_RIP, "u256_add_mod")
                .expect("build relocated u256_add_mod spec");
        reloc_spec
            .builder
            .certify_and_check(
                &reloc_pe,
                &reloc_symbols,
                TEST_SENTINEL_RIP,
                &reloc_spec.label,
                reloc_spec.entry_rip,
            )
            .expect("relocated PE32+ image must certify cleanly");
    });
}

#[test]
fn test_collect_all_m1_specs_resolve() {
    let (pe, symbols) = load_built_kernel();
    let specs = collect_all_leaf_ct_specs(&pe, &symbols, TEST_SENTINEL_RIP)
        .expect("all 90 M1 entry specs should resolve in built kernel");
    assert_eq!(specs.len(), 90);
}

#[test]
fn test_m1_certs_on_built_efi() {
    run_on_large_stack("m1-cert-test", || {
        let (pe, symbols) = load_built_kernel();
        let count = verify_all_leaf_ct_certificates(&pe, &symbols, TEST_SENTINEL_RIP, true)
            .expect("all M1 certificates should pass");
        assert_eq!(count, 90);
    });
}

#[test]
#[ignore]
fn test_m1_diagnostic_sweep() {
    run_on_large_stack("m1-diag-sweep", || {
        let (pe, symbols) = load_built_kernel();
        let rows = sweep_all_leaf_ct_entries_diagnostic(&pe, &symbols, TEST_SENTINEL_RIP)
            .expect("sweep specs");
        let mut summary = String::from("# P0 M1 95-Entry Diagnostic Sweep\n\n");
        summary.push_str("| # | Label | RIP | Status | ms | Blocks | Detail |\n");
        summary.push_str("|---:|---|---|---|---:|---:|---|\n");
        let mut pass_cnt = 0usize;
        for r in &rows {
            if r.status == "PASS" {
                pass_cnt += 1;
            }
            let clean_detail = r.detail.replace('\n', " ").replace('|', "\\|");
            summary.push_str(&format!(
                "| {} | `{}` | `{:#x}` | **{}** | {} | {} | `{}` |\n",
                r.index, r.label, r.entry_rip, r.status, r.elapsed_ms, r.blocks, clean_detail
            ));
        }
        summary.push_str(&format!("\nTotal: {pass_cnt}/{} passed.\n", rows.len()));
        println!("{summary}");
        if std::env::var("M1_FILTER").is_err() {
            assert_eq!(rows.len(), 95);
        }
    });
}

mod pdb_lines_tests {
    use uws_ct_contracts::boundaries::find_module_rip;
    use uws_ct_dag::pdb_lines::*;

    #[test]
    fn pdb_lines_resolves_run_network() {
        let (pe, symbols) = crate::common::load_built_kernel();
        let efi_path = crate::common::workspace_root()
            .join("target/x86_64-unknown-uefi/release/uws-kernel.efi");
        let idx = PdbLineIndex::load_for_efi(&efi_path).expect("load uws_kernel.pdb");
        let run_rip = find_module_rip(&symbols, "run_network").expect("run_network rip");
        let (file, line) = idx
            .resolve_vma(pe.image_base, run_rip)
            .expect("resolve run_network VMA");
        assert!(file.contains("crates/"), "unexpected file {file}");
        assert!(line > 0);
        let annotated = idx.annotate_message(pe.image_base, &format!("err at {run_rip:#x}"));
        assert!(annotated.contains(&format!("({file}:{line})")));

        let sha_rip = find_module_rip(
            &symbols,
            uws_ct_contracts::boundaries::BoundaryModuleId::Sha256CompressBlock.fn_suffix(),
        )
        .expect("sha256 rip");
        let (sfile, sline) = idx
            .resolve_vma(pe.image_base, sha_rip)
            .expect("resolve sha256_compress_block VMA");
        assert!(
            sfile.contains("crates/tls/"),
            "unexpected sha256 file {sfile}"
        );
        assert!(sline > 0);
    }
}

#[cfg(test)]
mod m2_inline_tests {
    use uws_ct_contracts::steady_state::*;
    use uws_ct_dag::dag::{SymDag, abs_word_const, abs_word_from_node, write_reg_local};
    use uws_ct_dag::pe::PeSections;
    use uws_ct_explorer::explorer::{BundleBuilder, SafetyExplorerConfig};
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::*;

    fn load_built_kernel() -> (PeSections, Vec<(u64, String)>) {
        let efi_path = crate::common::workspace_root()
            .join("target")
            .join("x86_64-unknown-uefi/release/uws-kernel.efi");
        let map_path = crate::common::workspace_root()
            .join("build")
            .join("uws-kernel.map");
        let pe_bytes =
            std::fs::read(&efi_path).unwrap_or_else(|e| panic!("read {}: {e}", efi_path.display()));
        let map_text = std::fs::read_to_string(&map_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", map_path.display()));
        let pe = uws_ct_dag::pe::extract_pe32_plus_sections(&pe_bytes).unwrap();
        let symbols = uws_ct_dag::pe::parse_lld_map_symbols(&map_text, pe.image_base).unwrap();
        (pe, symbols)
    }

    #[test]
    fn m2_isr_standalone_check() {
        let (pe, symbols) = load_built_kernel();
        verify_isr_standalone(&pe, &symbols).expect("uws_irq_eoi_isr standalone verification");
    }

    #[test]
    #[ignore]
    fn m2_run_network_check() {
        let (pe, symbols) = load_built_kernel();
        let summary = verify_safety_on_pe(&pe, &symbols, 0x0000_dead_beef_0000, true)
            .expect("M2 steady-state verification");
        eprintln!("M2 SUMMARY: {summary:?}");
    }

    #[test]
    #[ignore]
    fn m2_virtio_send_debug() {
        let (pe, symbols) = load_built_kernel();
        let globals = collect_steady_state_globals(&symbols).unwrap();
        let placement = SteadyStatePlacement::from_kernel_map(&symbols).unwrap();
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).unwrap();
        let isr_entry_rip = isr_cert.entry_rip;
        let (layout, mut ret_addr_node) =
            build_steady_state_layout(&pe, &symbols, 0x0000_dead_beef_0000, &globals, placement)
                .unwrap();
        let (func_static_refs, _) =
            compute_transitive_static_refs(&pe, &symbols, layout.run_network_rip, &globals)
                .unwrap();
        let needle = std::env::var("M2_DEBUG_FN").unwrap_or_else(|_| "VirtioNet4send".to_string());
        let (send_rip, sym_name) = symbols
            .iter()
            .find(|(_, s)| s.contains(&needle))
            .map(|(a, s)| (*a, s.clone()))
            .unwrap_or_else(|| panic!("no symbol matching {needle}"));
        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        builder.deadline = Some(std::time::Instant::now() + std::time::Duration::from_secs(180));
        builder.max_total_steps = 20_000_000;
        let isr_postorder_idx = builder.postorder_callees.len();
        builder
            .postorder_callees
            .push(uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(
                isr_cert,
            ));
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top: layout.stack_top,
            nic_base: placement.nic_base,
            isr_entry_rip,
            isr_postorder_idx,
            isr_scratch_bytes: 8,
            single_trace_pub_rng: true,
            verbose: true,
            func_static_refs,
        });
        let mut entry_core = layout.entry_core;
        entry_core.rip = send_rip;
        let mut root_dag = SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
        let mut regions = layout.regions.clone();
        let mut entry_overrides = layout.entry_overrides.clone();
        let mut preconditions = layout.preconditions.clone();
        if needle.contains("VirtioNet4send") {
            let src_base = globals
                .iter()
                .find(|g| g.name == "LIVE_NET.tls")
                .unwrap()
                .base;
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(src_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_const(304),
            );
        } else if needle.contains("pop_rx_frame") {
            let local_base = 0x0000_0000_3000_0000u64;
            let b = root_dag.const_u64(local_base);
            let l = root_dag.const_u64(2048);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b,
                len_node: l,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(local_base),
            );
        } else if needle.contains("reset_in_place") {
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_const(0x0000_5254_0012_3456),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(0x1234_5678),
            );
        } else if needle.contains("handle_frame_https") {
            let tls_base = globals
                .iter()
                .find(|g| g.name == "LIVE_TLS_CFG")
                .unwrap()
                .base;
            let rx_base = 0x0000_0000_3000_0000u64;
            let tx_base = 0x0000_0000_3100_0000u64;
            let b1 = root_dag.const_u64(rx_base);
            let l1 = root_dag.const_u64(2048);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b1,
                len_node: l1,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let b2 = root_dag.const_u64(tx_base);
            let l2 = root_dag.const_u64(2048);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b2,
                len_node: l2,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let stack_arg_base = layout.stack_top;
            let b3 = root_dag.const_u64(stack_arg_base);
            let l3 = root_dag.const_u64(0x40);
            let stack_arg_ridx = regions.len() as u8;
            regions.push(MemRegionSpec {
                kind: RegionKind::StackArgRo,
                base_node: b3,
                len_node: l3,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            for k in 0u8..8u8 {
                entry_overrides.push(TrackedMemByte {
                    region_idx: stack_arg_ridx,
                    off: 0x20 + (k as u32),
                    val: AbsByte::Const(((tx_base >> (8 * (k as usize))) & 0xff) as u8),
                });
            }
            let v_len = root_dag.alloc_var();
            let v_len_n = root_dag.var(v_len);
            let c1 = root_dag.const_u64(1);
            let c2048 = root_dag.const_u64(2048);
            preconditions.push(Constraint::Ule { a: c1, b: v_len_n });
            preconditions.push(Constraint::Ule {
                a: v_len_n,
                b: c2048,
            });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_const(placement.content_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(tls_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_const(rx_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                9,
                Width::W64,
                true,
                abs_word_from_node(v_len_n),
            );
        } else if needle.contains("handle_frame_http") {
            let rx_base = 0x0000_0000_3000_0000u64;
            let tx_base = 0x0000_0000_3100_0000u64;
            let b1 = root_dag.const_u64(rx_base);
            let l1 = root_dag.const_u64(2048);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b1,
                len_node: l1,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let b2 = root_dag.const_u64(tx_base);
            let l2 = root_dag.const_u64(2048);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b2,
                len_node: l2,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let v_len = root_dag.alloc_var();
            let v_len_n = root_dag.var(v_len);
            let c1 = root_dag.const_u64(1);
            let c2048 = root_dag.const_u64(2048);
            preconditions.push(Constraint::Ule { a: c1, b: v_len_n });
            preconditions.push(Constraint::Ule {
                a: v_len_n,
                b: c2048,
            });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_const(placement.content_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(rx_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_from_node(v_len_n),
            );
            write_reg_local(
                &mut entry_core.regs,
                9,
                Width::W64,
                true,
                abs_word_const(tx_base),
            );
        } else if needle.contains("resolve_content_entry_pair") {
            let path_base = 0x0000_0000_3000_0000u64;
            let b1 = root_dag.const_u64(path_base);
            let l1 = root_dag.const_u64(1024);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b1,
                len_node: l1,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let v_len = root_dag.alloc_var();
            let v_len_n = root_dag.var(v_len);
            let c1024 = root_dag.const_u64(1024);
            preconditions.push(Constraint::Ule {
                a: v_len_n,
                b: c1024,
            });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_const(placement.content_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(path_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_from_node(v_len_n),
            );
        } else if needle.contains("http_plain_exchange") {
            let req_base = 0x0000_0000_3000_0000u64;
            let resp_base = 0x0000_0000_3100_0000u64;
            let b1 = root_dag.const_u64(req_base);
            let l1 = root_dag.const_u64(143);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b1,
                len_node: l1,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let b2 = root_dag.const_u64(resp_base);
            let l2 = root_dag.const_u64(4096);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b2,
                len_node: l2,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let stack_arg_base = layout.stack_top;
            let b3 = root_dag.const_u64(stack_arg_base);
            let l3 = root_dag.const_u64(0x40);
            let stack_arg_ridx = regions.len() as u8;
            regions.push(MemRegionSpec {
                kind: RegionKind::StackArgRo,
                base_node: b3,
                len_node: l3,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            for k in 0u8..8u8 {
                entry_overrides.push(TrackedMemByte {
                    region_idx: stack_arg_ridx,
                    off: 0x20 + (k as u32),
                    val: AbsByte::Const(((resp_base >> (8 * (k as usize))) & 0xff) as u8),
                });
            }
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_const(req_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                9,
                Width::W64,
                true,
                abs_word_const(143),
            );
        } else if needle.contains("fetch_metadata_oauth_token") {
            let out_base = 0x0000_0000_3000_0000u64;
            let b = root_dag.const_u64(out_base);
            let l = root_dag.const_u64(2048);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b,
                len_node: l,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_const(out_base),
            );
        } else if needle.contains("Content5entry") {
            let out_base = 0x0000_0000_3000_0000u64;
            let b = root_dag.const_u64(out_base);
            let l = root_dag.const_u64(0x60);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b,
                len_node: l,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let (blob_va, blob_len) =
                find_content_blob_slice(&pe, &symbols).expect("embedded UWSC blob");
            let v_idx = root_dag.alloc_var();
            let n_idx = root_dag.var(v_idx);
            let n_cnt = root_dag.const_u64(8);
            preconditions.push(Constraint::Ult { a: n_idx, b: n_cnt });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_const(out_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(blob_va),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_const(blob_len),
            );
            write_reg_local(
                &mut entry_core.regs,
                9,
                Width::W64,
                true,
                abs_word_from_node(n_idx),
            );
        } else if needle.contains("http_copy_body_from_desc") {
            let src_base = 0x0000_0000_3000_0000u64;
            let desc_base = 0x0000_0000_3100_0000u64;
            let dst_base = 0x0000_0000_3200_0000u64;
            for (base, len) in [
                (src_base, 4096u64),
                (desc_base, 0x300u64),
                (dst_base, 4096u64),
            ] {
                let b = root_dag.const_u64(base);
                let l = root_dag.const_u64(len);
                regions.push(MemRegionSpec {
                    kind: RegionKind::BufferRw,
                    base_node: b,
                    len_node: l,
                    default_class: RegionDefault::PubUnknown,
                    is_sink: false,
                    is_dma: false,
                });
            }
            let stack_arg_base = layout.stack_top;
            let b3 = root_dag.const_u64(stack_arg_base);
            let l3 = root_dag.const_u64(0x40);
            let stack_arg_ridx = regions.len() as u8;
            regions.push(MemRegionSpec {
                kind: RegionKind::StackArgRo,
                base_node: b3,
                len_node: l3,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            for k in 0u8..8u8 {
                entry_overrides.push(TrackedMemByte {
                    region_idx: stack_arg_ridx,
                    off: 0x20 + (k as u32),
                    val: AbsByte::Const(((4096u64 >> (8 * (k as usize))) & 0xff) as u8),
                });
            }
            let v_len = root_dag.alloc_var();
            let n_len = root_dag.var(v_len);
            let c4096 = root_dag.const_u64(4096);
            preconditions.push(Constraint::Ule { a: n_len, b: c4096 });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_const(src_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_from_node(n_len),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_const(desc_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                9,
                Width::W64,
                true,
                abs_word_const(dst_base),
            );
        } else if needle.contains("copy_range") {
            let cr_base = 0x0000_0000_3000_0000u64;
            let dst_base = 0x0000_0000_3100_0000u64;
            let b1 = root_dag.const_u64(cr_base);
            let l1 = root_dag.const_u64(0x1a0);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b1,
                len_node: l1,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let b2 = root_dag.const_u64(dst_base);
            let l2 = root_dag.const_u64(1460);
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: b2,
                len_node: l2,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            let stack_arg_base = layout.stack_top;
            let b3 = root_dag.const_u64(stack_arg_base);
            let l3 = root_dag.const_u64(0x40);
            let stack_arg_ridx = regions.len() as u8;
            regions.push(MemRegionSpec {
                kind: RegionKind::StackArgRo,
                base_node: b3,
                len_node: l3,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            for k in 0u8..8u8 {
                entry_overrides.push(TrackedMemByte {
                    region_idx: stack_arg_ridx,
                    off: 0x20 + (k as u32),
                    val: AbsByte::Const(((1460u64 >> (8 * (k as usize))) & 0xff) as u8),
                });
            }
            let v_off = root_dag.alloc_var();
            let n_off = root_dag.var(v_off);
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_const(cr_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_const(placement.content_base),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_from_node(n_off),
            );
            write_reg_local(
                &mut entry_core.regs,
                9,
                Width::W64,
                true,
                abs_word_const(dst_base),
            );
        } else if needle.contains("parse_request") {
            regions.truncate(3);
            entry_overrides.retain(|ov| (ov.region_idx as usize) < regions.len());
            let v_out = root_dag.alloc_var();
            let n_out = root_dag.var(v_out);
            let l1 = root_dag.const_u64(512);
            let v_buf = root_dag.alloc_var();
            let n_buf = root_dag.var(v_buf);
            let v_len = root_dag.alloc_var();
            let n_len = root_dag.var(v_len);
            let c1024 = root_dag.const_u64(1024);
            preconditions.push(Constraint::RegionValid {
                base: n_out,
                len: l1,
            });
            preconditions.push(Constraint::NoOverflowAdd { a: n_out, b: l1 });
            preconditions.push(Constraint::RegionValid {
                base: n_buf,
                len: n_len,
            });
            preconditions.push(Constraint::NoOverflowAdd { a: n_buf, b: n_len });
            preconditions.push(Constraint::Ule { a: n_len, b: c1024 });
            preconditions.push(Constraint::Disjoint {
                b1: n_out,
                l1,
                b2: n_buf,
                l2: n_len,
            });
            for r in &regions {
                preconditions.push(Constraint::Disjoint {
                    b1: r.base_node,
                    l1: r.len_node,
                    b2: n_out,
                    l2: l1,
                });
                preconditions.push(Constraint::Disjoint {
                    b1: r.base_node,
                    l1: r.len_node,
                    b2: n_buf,
                    l2: n_len,
                });
            }
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: n_out,
                len_node: l1,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: n_buf,
                len_node: n_len,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_from_node(n_out),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_from_node(n_buf),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_from_node(n_len),
            );
        } else if needle.contains("build_self_signed_p256_cert_der") {
            regions.truncate(3);
            entry_overrides.retain(|ov| (ov.region_idx as usize) < regions.len());
            let v_priv = root_dag.alloc_var();
            let n_priv = root_dag.var(v_priv);
            let l_priv = root_dag.const_u64(32);
            let v_out = root_dag.alloc_var();
            let n_out = root_dag.var(v_out);
            let l_out = root_dag.const_u64(512);
            preconditions.push(Constraint::RegionValid {
                base: n_priv,
                len: l_priv,
            });
            preconditions.push(Constraint::NoOverflowAdd {
                a: n_priv,
                b: l_priv,
            });
            preconditions.push(Constraint::RegionValid {
                base: n_out,
                len: l_out,
            });
            preconditions.push(Constraint::NoOverflowAdd { a: n_out, b: l_out });
            preconditions.push(Constraint::Disjoint {
                b1: n_priv,
                l1: l_priv,
                b2: n_out,
                l2: l_out,
            });
            for r in &regions {
                preconditions.push(Constraint::Disjoint {
                    b1: r.base_node,
                    l1: r.len_node,
                    b2: n_priv,
                    l2: l_priv,
                });
                preconditions.push(Constraint::Disjoint {
                    b1: r.base_node,
                    l1: r.len_node,
                    b2: n_out,
                    l2: l_out,
                });
            }
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: n_priv,
                len_node: l_priv,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: n_out,
                len_node: l_out,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_from_node(n_priv),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_from_node(n_out),
            );
        } else if needle.contains("extract_etag") {
            regions.truncate(3);
            entry_overrides.retain(|ov| (ov.region_idx as usize) < regions.len());
            let rdata_reg = regions[2];
            let v_ptr = root_dag.alloc_var();
            let n_ptr = root_dag.var(v_ptr);
            let v_len = root_dag.alloc_var();
            let n_len = root_dag.var(v_len);
            let off_n = root_dag.alu_val(
                Width::W64,
                uws_x86_ct::isa::model::AluOp::Sub,
                n_ptr,
                rdata_reg.base_node,
            );
            let end_n =
                root_dag.alu_val(Width::W64, uws_x86_ct::isa::model::AluOp::Add, off_n, n_len);
            let c16384 = root_dag.const_u64(16384);
            let c65535 = root_dag.const_u64(65535);
            preconditions.push(Constraint::Ule {
                a: c16384,
                b: n_ptr,
            });
            preconditions.push(Constraint::Ule {
                a: rdata_reg.base_node,
                b: n_ptr,
            });
            preconditions.push(Constraint::Ule {
                a: off_n,
                b: rdata_reg.len_node,
            });
            preconditions.push(Constraint::NoOverflowAdd { a: off_n, b: n_len });
            preconditions.push(Constraint::Ule {
                a: end_n,
                b: rdata_reg.len_node,
            });
            preconditions.push(Constraint::Ule {
                a: n_len,
                b: c65535,
            });
            preconditions.push(Constraint::Ult { a: n_len, b: n_ptr });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_from_node(n_ptr),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_from_node(n_len),
            );
        } else if needle.contains("contains_subslice") {
            regions.truncate(3);
            entry_overrides.retain(|ov| (ov.region_idx as usize) < regions.len());
            let rdata_reg = regions[2];
            let v_hay = root_dag.alloc_var();
            let n_hay = root_dag.var(v_hay);
            let v_hay_len = root_dag.alloc_var();
            let n_hay_len = root_dag.var(v_hay_len);
            let v_ndl = root_dag.alloc_var();
            let n_ndl = root_dag.var(v_ndl);
            let v_ndl_len = root_dag.alloc_var();
            let n_ndl_len = root_dag.var(v_ndl_len);

            let c2 = root_dag.const_u64(2);
            let c16384 = root_dag.const_u64(16384);
            let c65535 = root_dag.const_u64(65535);
            let ndl_off = root_dag.alu_val(
                Width::W64,
                uws_x86_ct::isa::model::AluOp::Sub,
                n_ndl,
                rdata_reg.base_node,
            );
            let ndl_end = root_dag.alu_val(
                Width::W64,
                uws_x86_ct::isa::model::AluOp::Add,
                ndl_off,
                n_ndl_len,
            );

            preconditions.push(Constraint::RegionValid {
                base: n_hay,
                len: n_hay_len,
            });
            preconditions.push(Constraint::NoOverflowAdd {
                a: n_hay,
                b: n_hay_len,
            });
            preconditions.push(Constraint::Ule {
                a: n_hay_len,
                b: c16384,
            });
            for r in &regions {
                preconditions.push(Constraint::Disjoint {
                    b1: r.base_node,
                    l1: r.len_node,
                    b2: n_hay,
                    l2: n_hay_len,
                });
            }
            preconditions.push(Constraint::Ule {
                a: rdata_reg.base_node,
                b: n_ndl,
            });
            preconditions.push(Constraint::Ule {
                a: ndl_off,
                b: rdata_reg.len_node,
            });
            preconditions.push(Constraint::NoOverflowAdd {
                a: ndl_off,
                b: n_ndl_len,
            });
            preconditions.push(Constraint::Ule {
                a: ndl_end,
                b: rdata_reg.len_node,
            });
            preconditions.push(Constraint::Ule {
                a: c2,
                b: n_ndl_len,
            });
            preconditions.push(Constraint::Ule {
                a: n_ndl_len,
                b: c65535,
            });

            regions.push(MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: n_hay,
                len_node: n_hay_len,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            });
            write_reg_local(
                &mut entry_core.regs,
                1,
                Width::W64,
                true,
                abs_word_from_node(n_hay),
            );
            write_reg_local(
                &mut entry_core.regs,
                2,
                Width::W64,
                true,
                abs_word_from_node(n_hay_len),
            );
            write_reg_local(
                &mut entry_core.regs,
                8,
                Width::W64,
                true,
                abs_word_from_node(n_ndl),
            );
            write_reg_local(
                &mut entry_core.regs,
                9,
                Width::W64,
                true,
                abs_word_from_node(n_ndl_len),
            );
        }
        if std::env::var("M2_DEBUG_CALLEE").is_ok() {
            let v_ret = root_dag.alloc_var();
            ret_addr_node = root_dag.var(v_ret);
            regions[1].kind = RegionKind::StackRetAddr {
                ret_node: ret_addr_node,
            };
        }
        uws_ct_dag::dag::prof::reset();
        let debug_invs = if needle.contains("parse_request")
            || needle.contains("build_self_signed_p256_cert_der")
            || needle.contains("extract_etag")
            || needle.contains("contains_subslice")
        {
            Vec::new()
        } else {
            layout.region_invs.clone()
        };
        let res = builder.certify_function_with_invs(
            sym_name.clone(),
            send_rip,
            root_dag,
            ret_addr_node,
            preconditions,
            regions,
            debug_invs,
            entry_core,
            entry_overrides,
        );
        uws_ct_dag::dag::prof::dump(&sym_name);
        let cert = res.unwrap_or_else(|e| panic!("{sym_name}: {e}"));
        println!(
            "  [DBG EXIT] alt_exit={} postconditions={:?} rax={:?}",
            cert.alt_exit.is_some(),
            cert.postconditions,
            &cert.exit_core.regs[0..8]
        );
    }
}

#[cfg(test)]
mod stack_budgets_tests {
    use std::collections::HashSet;
    use uws_ct_contracts::boundaries::*;
    use uws_ct_contracts::boundaries::{BoundaryModuleId, find_module_rip};

    #[test]
    fn bottom_up_stack_budgets_kernel_headroom() {
        let (pe, symbols) = crate::common::load_built_kernel();
        let run_network_rip = find_module_rip(&symbols, "run_network").expect("run_network rip");
        let mut boundary_rips = HashSet::new();
        for &id in BoundaryModuleId::ALL {
            if let Some(rip) = find_module_rip(&symbols, id.fn_suffix()) {
                boundary_rips.insert(rip);
            }
        }
        let budgets =
            compute_bottom_up_stack_budgets(&pe, &symbols, &boundary_rips, run_network_rip)
                .expect("compute_bottom_up_stack_budgets");
        let root_b = budgets[&run_network_rip];
        assert!(
            root_b + ISR_RESERVE_BYTES <= KERNEL_STACK_BYTES - MIN_HEADROOM_BYTES,
            "root budget {root_b} B violates 128 KiB headroom"
        );
    }
}

// Relocated from calls_and_ptrs.rs (uses RootEntryBuilder from uws_ct_contracts)
#[test]
fn test_callee_precond_probe_no_ctx_drift() {
    let code_base: u64 = 0x14000_1000;
    let sentinel_rip: u64 = 0xDEAD_BEEF_0000_0001;
    let rdata_base: u64 = 0x14006_0000;
    let rdata = [0u8; 64];

    // Caller @ +0x00, Callee @ +0x22:
    //   sub  $0x28, %rsp
    //   xor  %r11d, %r11d
    //   test %cl, %cl
    //   setne %r11b
    //   lea  0x2b(%r11,%r11,4), %r11
    //   mov  %rdx, %rcx
    //   mov  %r11, %rdx
    //   call callee (+0x22)
    //   add  $0x28, %rsp
    //   ret
    // Callee @ +0x22:
    //   movb $0, (%rcx,%rdx,1)
    //   lea  (%rdx,%r8,1), %rax
    //   ret
    #[rustfmt::skip]
    let code: Vec<u8> = vec![
        0x48, 0x83, 0xec, 0x28,             // +0x00: sub $0x28, %rsp
        0x45, 0x31, 0xdb,                   // +0x04: xor %r11d, %r11d
        0x84, 0xc9,                         // +0x07: test %cl, %cl
        0x41, 0x0f, 0x95, 0xc3,             // +0x09: setne %r11b
        0x4f, 0x8d, 0x5c, 0x9b, 0x2b,       // +0x0d: lea 0x2b(%r11,%r11,4), %r11
        0x48, 0x89, 0xd1,                   // +0x12: mov %rdx, %rcx
        0x4c, 0x89, 0xda,                   // +0x15: mov %r11, %rdx
        0xe8, 0x05, 0x00, 0x00, 0x00,       // +0x18: call 0x140001022
        0x48, 0x83, 0xc4, 0x28,             // +0x1d: add $0x28, %rsp
        0xc3,                               // +0x21: ret
        0xc6, 0x04, 0x11, 0x00,             // +0x22: movb $0, (%rcx,%rdx,1)
        0x4a, 0x8d, 0x04, 0x02,             // +0x26: lea (%rdx,%r8,1), %rax
        0xc3,                               // +0x2a: ret
    ];
    assert_eq!(code.len(), 0x2b);
    assert!(decode_x86_64(&code, 0x0d, code_base + 0x0d).is_some());
    assert!(decode_x86_64(&code, 0x22, code_base + 0x22).is_some());
    assert!(decode_x86_64(&code, 0x26, code_base + 0x26).is_some());

    let pe = PeSections {
        image_base: 0x14000_0000,
        code_base,
        code,
        rdata_base,
        rdata: rdata.to_vec(),
        reloc_ranges: Vec::new(),
        rw_ranges: Vec::new(),
        entry_point: 0,
        section_rvas: Vec::new(),
    };
    let symbols = vec![
        (code_base, "test_caller".to_string()),
        (code_base + 0x22, "test_callee".to_string()),
    ];

    let mut root = RootEntryBuilder::new(pe.rdata_base, pe.rdata.len(), sentinel_rip);
    let flag_v = root.alloc_scalar_var();
    let (_buf_ridx, buf_base) = root.alloc_region_const(RegionKind::BufferRw, 65);
    let len_v = root.alloc_scalar_var();
    let c16 = root.dag.const_u64(16);
    root.add_precond(Constraint::Ule { a: len_v, b: c16 });
    root.set_reg_node(uws_ct_dag::dag::REG_RCX, flag_v);
    root.set_reg_node(uws_ct_dag::dag::REG_RDX, buf_base);
    root.set_reg_node(uws_ct_dag::dag::REG_R8, len_v);

    let bundle = root
        .certify_and_check(&pe, &symbols, sentinel_rip, "test_caller", code_base)
        .expect("callee precond probe must not suffer ProofCtx drift");
    assert!(bundle.len() >= 2, "expected caller + callee certificates");
}

#[test]
fn test_rdata_dedup_len_reg_pair() {
    use uws_x86_ct::isa::model::AluOp;

    let code_base: u64 = 0x14000_1000;
    let sentinel_rip: u64 = 0xDEAD_BEEF_0000_0001;
    let rdata_base: u64 = 0x14006_0000;
    let rdata = [0x41u8; 64];

    // Caller @ +0x00 (rcx=buf_ptr, rdx=len, r8=rdata_ptr), Callee @ +0x11:
    //   sub  $0x28, %rsp
    //   mov  %rdx, %r9              ; R9 shares RDX's len node -> scalar_vars dedup
    //   call callee (+0x11)
    //   add  $0x28, %rsp
    //   ret
    // Callee @ +0x11:
    //   movzbl -1(%r8,%r9,1), %eax
    //   ret
    #[rustfmt::skip]
    let code: Vec<u8> = vec![
        0x48, 0x83, 0xec, 0x28,             // +0x00: sub $0x28, %rsp
        0x49, 0x89, 0xd1,                   // +0x04: mov %rdx, %r9
        0xe8, 0x05, 0x00, 0x00, 0x00,       // +0x07: call 0x140001011
        0x48, 0x83, 0xc4, 0x28,             // +0x0c: add $0x28, %rsp
        0xc3,                               // +0x10: ret
        0x43, 0x0f, 0xb6, 0x44, 0x08, 0xff, // +0x11: movzbl -1(%r8,%r9,1), %eax
        0xc3,                               // +0x17: ret
    ];
    assert!(decode_x86_64(&code, 0x04, code_base + 0x04).is_some());
    assert!(decode_x86_64(&code, 0x11, code_base + 0x11).is_some());

    let pe = PeSections {
        image_base: 0x14000_0000,
        code_base,
        code,
        rdata_base,
        rdata: rdata.to_vec(),
        reloc_ranges: Vec::new(),
        rw_ranges: Vec::new(),
        entry_point: 0,
        section_rvas: Vec::new(),
    };
    let symbols = vec![
        (code_base, "test_dedup_caller".to_string()),
        (code_base + 0x11, "test_dedup_callee".to_string()),
    ];

    let mut root = RootEntryBuilder::new(pe.rdata_base, pe.rdata.len(), sentinel_rip);
    let (_buf_ridx, buf_base) = root.alloc_region_const(RegionKind::BufferRw, 64);
    let len_v = root.alloc_scalar_var();
    let rptr_v = root.alloc_scalar_var();
    let rb = root.dag.const_u64(rdata_base);
    let rl = root.dag.const_u64(rdata.len() as u64);
    let c1 = root.dag.const_u64(1);
    let c32 = root.dag.const_u64(32);
    let off = root.dag.alu_val(Width::W64, AluOp::Sub, rptr_v, rb);
    let end = root.dag.alu_val(Width::W64, AluOp::Add, off, len_v);

    root.add_precond(Constraint::Ule { a: c1, b: len_v });
    root.add_precond(Constraint::Ule { a: len_v, b: c32 });
    root.add_precond(Constraint::Ule { a: rb, b: rptr_v });
    root.add_precond(Constraint::Ule { a: off, b: rl });
    root.add_precond(Constraint::NoOverflowAdd { a: off, b: len_v });
    root.add_precond(Constraint::Ule { a: end, b: rl });

    root.set_reg_node(uws_ct_dag::dag::REG_RCX, buf_base);
    root.set_reg_node(uws_ct_dag::dag::REG_RDX, len_v);
    root.set_reg_node(uws_ct_dag::dag::REG_R8, rptr_v);

    let bundle = root
        .certify_and_check(&pe, &symbols, sentinel_rip, "test_dedup_caller", code_base)
        .expect("deduplicated (R8, R9) ImageRdata sub-slice must certify and check");
    assert!(bundle.len() >= 2, "expected caller + callee certificates");
}
