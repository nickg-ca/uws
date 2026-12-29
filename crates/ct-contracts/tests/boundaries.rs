//! Compositional M2 module contract unit tests, fail-closed negative tests,
//! and per-module kernel certification scorecard.

use std::collections::HashMap;
use std::time::Instant;

use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, Constraint, MemRegionSpec, RegionDefault, RegionKind, SymFlags, SymNode,
    TrackedMemByte,
};
use uws_x86_ct::symbolic::step::SymCoreState;

mod common;
use common::{
    OVMF_REBASED_IMAGE_BASE, TEST_SENTINEL_RIP, load_built_kernel, load_rebased_kernel,
    run_on_large_stack,
};
use uws_ct_contracts::boundaries::{
    BoundaryContractTable, BoundaryModuleContract, BoundaryModuleId, ContractSpecBuilder,
    DEFAULT_MODULE_DEADLINE_SECS, DEFAULT_STEADY_STATE_SENTINEL_RIP, DeclaredFnSpec,
    compute_certified_bundle_max_stack_bytes, enforce_declared_exit_spec,
    finalize_compositional_unit, find_module_rip, match_symbol_by_fn_name,
    merge_compositional_safety_bundle, verify_safety_compositional_on_pe,
    verify_safety_compositional_on_pe_at, verify_safety_compositional_on_pe_opts,
    verify_safety_module_with_table, verify_safety_run_network_root_with_table,
};
use uws_ct_contracts::steady_state::{
    MMIO_NOTIFY_LEN, NIC_STRUCT_BASE, STEADY_STATE_MIN_STACK_HEADROOM_BYTES,
    STEADY_STATE_NON_ISR_STACK_FLOOR, STEADY_STATE_STACK_BYTES, STEADY_STATE_STACK_TOP,
    SteadyStatePlacement, build_uws_irq_eoi_isr_cert, collect_steady_state_globals,
    compute_transitive_static_refs,
};
use uws_ct_dag::dag::{
    REG_RAX, REG_RBX, REG_RCX, REG_RDX, REG_RSI, REG_RSP, SymDag, abs_word_const,
    abs_word_from_node, write_reg_local,
};
use uws_ct_dag::pe::PeSections;
use uws_ct_explorer::explorer::{
    BundleBuilder, OwnedFuncCert, OwnedSteadyStateLayout, SafetyExplorerConfig,
    check_owned_safety_bundle,
};

const SYNTH_IMAGE_BASE: u64 = 0x0001_4000_0000;
const SYNTH_CODE_BASE: u64 = 0x0001_4000_1000;
const SYNTH_RDATA_BASE: u64 = 0x0001_4000_2000;
const SYNTH_BUF_BASE: u64 = 0x0000_0000_7000_0000;
const SYNTH_BUF_LEN: u64 = 16;
const SYNTH_CALLEE_OFF: usize = 0x30;
const SYNTH_ISR_OFF: usize = 0x60;
const SYNTH_CALLEE_RIP: u64 = SYNTH_CODE_BASE + (SYNTH_CALLEE_OFF as u64);
const SYNTH_ISR_RIP: u64 = SYNTH_CODE_BASE + (SYNTH_ISR_OFF as u64);

/// Exact 6-instruction `uws_irq_eoi_isr` machine code:
/// `push rax; mov al, 0x20; out 0xa0, al; out 0x20, al; pop rax; iretq`.
const UWS_IRQ_EOI_ISR_BYTES: [u8; 10] = [
    0x50, // push rax
    0xb0, 0x20, // mov al, 0x20
    0xe6, 0xa0, // out 0xa0, al
    0xe6, 0x20, // out 0x20, al
    0x58, // pop rax
    0x48, 0xcf, // iretq
];

fn make_compositional_pe(
    caller_bytes: &[u8],
    callee_bytes: &[u8],
) -> (PeSections, Vec<(u64, String)>) {
    assert!(
        caller_bytes.len() <= SYNTH_CALLEE_OFF,
        "caller ({} B) overlaps callee offset {SYNTH_CALLEE_OFF}",
        caller_bytes.len()
    );
    assert!(
        SYNTH_CALLEE_OFF + callee_bytes.len() <= SYNTH_ISR_OFF,
        "callee ({} B) overlaps ISR offset {SYNTH_ISR_OFF}",
        callee_bytes.len()
    );
    let mut code = vec![0x90u8; SYNTH_ISR_OFF + UWS_IRQ_EOI_ISR_BYTES.len()];
    code[..caller_bytes.len()].copy_from_slice(caller_bytes);
    code[SYNTH_CALLEE_OFF..SYNTH_CALLEE_OFF + callee_bytes.len()].copy_from_slice(callee_bytes);
    code[SYNTH_ISR_OFF..SYNTH_ISR_OFF + UWS_IRQ_EOI_ISR_BYTES.len()]
        .copy_from_slice(&UWS_IRQ_EOI_ISR_BYTES);
    let pe = PeSections {
        image_base: SYNTH_IMAGE_BASE,
        code_base: SYNTH_CODE_BASE,
        code,
        rdata_base: SYNTH_RDATA_BASE,
        rdata: vec![0u8; 64],
        reloc_ranges: Vec::new(),
        rw_ranges: Vec::new(),
        entry_point: 0,
        section_rvas: Vec::new(),
    };
    let symbols = vec![
        (SYNTH_CODE_BASE, "synthetic_run_network".to_string()),
        (
            SYNTH_CALLEE_RIP,
            "_RNvNtCs2vLBhvgvkjc_10uws_kernel6server11poll_tcp_tx".to_string(),
        ),
        (SYNTH_ISR_RIP, "uws_irq_eoi_isr".to_string()),
    ];
    (pe, symbols)
}

/// Build a minimal `H-BOOT-1` steady-state layout for synthetic compositional callers:
/// - `regions[0]`: `StackFrame` `[STEADY_STATE_NON_ISR_STACK_FLOOR, STEADY_STATE_STACK_TOP - 8)` (`PubUnknown`)
/// - `regions[1]`: `StackRetAddr` `[STEADY_STATE_STACK_TOP - 8, STEADY_STATE_STACK_TOP)`
/// - `regions[2]`: `ImageRdata` `[pe.rdata_base, pe.rdata_base + pe.rdata.len())`
/// - `regions[3]`: `BufferRw` `[SYNTH_BUF_BASE, SYNTH_BUF_BASE + SYNTH_BUF_LEN)` (`PubUnknown`)
fn build_synthetic_caller_layout(pe: &PeSections) -> (OwnedSteadyStateLayout, u16) {
    let mut dag = SymDag::new(0);
    let _c0 = dag.const_u64(0);
    let _c1 = dag.const_u64(1);
    let ret_addr_node = dag.const_u64(TEST_SENTINEL_RIP);

    let sb_node = dag.const_u64(STEADY_STATE_NON_ISR_STACK_FLOOR);
    let stack_frame_len = (STEADY_STATE_STACK_TOP - 8) - STEADY_STATE_NON_ISR_STACK_FLOOR;
    let stack_len_node = dag.const_u64(stack_frame_len);
    let ret_slot_base = dag.const_u64(STEADY_STATE_STACK_TOP - 8);
    let eight_n = dag.const_u64(8);
    let rdata_b = dag.const_u64(pe.rdata_base);
    let rdata_l = dag.const_u64(pe.rdata.len() as u64);
    let buf_b = dag.const_u64(SYNTH_BUF_BASE);
    let buf_l = dag.const_u64(SYNTH_BUF_LEN);

    let regions = vec![
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: sb_node,
            len_node: stack_len_node,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::StackRetAddr {
                ret_node: ret_addr_node,
            },
            base_node: ret_slot_base,
            len_node: eight_n,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::ImageRdata,
            base_node: rdata_b,
            len_node: rdata_l,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: buf_b,
            len_node: buf_l,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
    ];

    let mut regs = [AbsByte::Const(0); 128];
    write_reg_local(
        &mut regs,
        REG_RSI,
        Width::W64,
        true,
        abs_word_const(SYNTH_BUF_BASE),
    );
    write_reg_local(
        &mut regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_from_node(ret_slot_base),
    );
    let entry_core = SymCoreState {
        regs,
        flags: SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
        rip: SYNTH_CODE_BASE,
    };

    let layout = OwnedSteadyStateLayout {
        run_network_rip: SYNTH_CODE_BASE,
        isr_entry_rip: SYNTH_ISR_RIP,
        stack_top: STEADY_STATE_STACK_TOP,
        sentinel_rip: TEST_SENTINEL_RIP,
        num_func_vars: dag.num_vars,
        func_nodes: dag.nodes,
        preconditions: Vec::new(),
        regions,
        region_invs: Vec::new(),
        entry_core,
        entry_overrides: Vec::<TrackedMemByte>::new(),
    };
    (layout, ret_addr_node)
}

/// Build a declared callee `FnSpec`:
/// - `RCX`: writable `BufferRw` (`PubUnknown`) of length `v_len`
/// - `RDX`: `v_len` with precondition `min_len <= v_len`
/// - Returns `RAX = ev_ret` with postcondition `ev_ret <= max_ret`
/// - Preserves Win64 non-volatile registers (`RSI`, etc.).
fn build_synthetic_callee_spec(
    pe: &PeSections,
    max_stack_bytes: u32,
    min_len: u64,
    max_ret: u64,
) -> DeclaredFnSpec {
    let mut b = ContractSpecBuilder::new(
        "synthetic_callee",
        SYNTH_CALLEE_RIP,
        Some(SYNTH_ISR_RIP),
        STEADY_STATE_STACK_TOP,
        max_stack_bytes,
        0,
    );
    b.add_rdata_region(pe.rdata_base, pe.rdata.len() as u64);
    let v_len = b.alloc_scalar_var();
    let c_min = b.dag.const_u64(min_len);
    b.add_precond(Constraint::Ule { a: c_min, b: v_len });
    let (_buf_r, buf_base) =
        b.add_dynamic_region_len_node(RegionKind::BufferRw, v_len, RegionDefault::PubUnknown);
    b.set_entry_reg_node(REG_RCX, buf_base);
    b.set_entry_reg_node(REG_RDX, v_len);
    b.preserve_nonvolatile_regs_for_code(pe.code_base, &pe.code);
    b.freeze_entry(pe.rdata_base, &pe.rdata)
        .expect("freeze synthetic callee entry");
    let ev_ret = b.alloc_exit_var();
    let c_max = b.exit_const_u64(max_ret);
    b.set_exit_reg_node(REG_RAX, ev_ret);
    b.add_postcond(Constraint::Ule {
        a: ev_ret,
        b: c_max,
    });
    b.build(pe.rdata_base, &pe.rdata)
        .expect("build synthetic callee spec")
}

/// Helper to certify a standalone callee unit against its declared contract.
fn certify_synthetic_callee(
    pe: &PeSections,
    symbols: &[(u64, String)],
    isr_cert: &OwnedFuncCert,
    table: &BoundaryContractTable,
    spec: &DeclaredFnSpec,
) -> Result<uws_ct_contracts::boundaries::CompositionalUnitCert, String> {
    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    let isr_idx = builder.postorder_callees.len();
    builder
        .postorder_callees
        .push(uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(
            isr_cert.clone(),
        ));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: STEADY_STATE_STACK_TOP,
        nic_base: NIC_STRUCT_BASE,
        isr_entry_rip: SYNTH_ISR_RIP,
        isr_postorder_idx: isr_idx,
        isr_scratch_bytes: 8,
        single_trace_pub_rng: true,
        verbose: false,
        func_static_refs: HashMap::new(),
    });
    builder.m2_contracts = Some(table.clone());
    builder.active_contract_root_rip = Some(spec.entry_rip);

    let efn = spec.entry_func_node_len as usize;
    let func_dag = SymDag::from_nodes(spec.num_func_vars, spec.func_nodes[..efn].to_vec());
    let mut cert = builder.certify_function_with_invs(
        spec.name.clone(),
        spec.entry_rip,
        func_dag,
        spec.ret_addr_node,
        spec.preconditions.clone(),
        spec.regions.clone(),
        spec.region_invs.clone(),
        spec.entry_core,
        spec.entry_overrides.clone(),
    )?;
    enforce_declared_exit_spec(&mut cert, spec, pe)?;
    let (unit, _, _) = finalize_compositional_unit(
        pe,
        builder,
        cert,
        (spec.entry_rip, 0, spec.preserved_nonvol_mask()),
        Some(spec.clone()),
    )?;
    Ok(unit)
}

/// Helper to certify the synthetic diverging caller against a declared `BoundaryContractTable`
/// (stopping as an opaque contract at `SYNTH_CALLEE_RIP`).
fn certify_synthetic_caller(
    pe: &PeSections,
    symbols: &[(u64, String)],
    isr_cert: &OwnedFuncCert,
    table: &BoundaryContractTable,
) -> Result<
    (
        OwnedSteadyStateLayout,
        uws_ct_contracts::boundaries::CompositionalUnitCert,
    ),
    String,
> {
    let (mut layout, ret_addr_node) = build_synthetic_caller_layout(pe);
    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    let isr_idx = builder.postorder_callees.len();
    builder
        .postorder_callees
        .push(uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(
            isr_cert.clone(),
        ));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: layout.stack_top,
        nic_base: NIC_STRUCT_BASE,
        isr_entry_rip: SYNTH_ISR_RIP,
        isr_postorder_idx: isr_idx,
        isr_scratch_bytes: 8,
        single_trace_pub_rng: true,
        verbose: false,
        func_static_refs: HashMap::new(),
    });
    builder.m2_contracts = Some(table.clone());
    builder.active_contract_root_rip = Some(layout.run_network_rip);

    let root_dag = SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
    let root_cert = builder.certify_function_with_invs(
        "synthetic_run_network".to_string(),
        layout.run_network_rip,
        root_dag,
        ret_addr_node,
        layout.preconditions.clone(),
        layout.regions.clone(),
        layout.region_invs.clone(),
        layout.entry_core,
        layout.entry_overrides.clone(),
    )?;
    layout.func_nodes = root_cert.func_nodes.clone();
    layout.region_invs = root_cert.region_invs.clone();
    let (unit, _, _) =
        finalize_compositional_unit(pe, builder, root_cert, (layout.run_network_rip, 0, 0), None)?;
    Ok((layout, unit))
}

#[test]
fn m2_contract_symbol_matching() {
    // 1. Exact unmangled symbol name (ISR assembly stub).
    assert!(match_symbol_by_fn_name(
        "uws_irq_eoi_isr",
        "uws_irq_eoi_isr"
    ));
    assert!(!match_symbol_by_fn_name(
        "uws_irq_eoi_isr_alt",
        "uws_irq_eoi_isr"
    ));

    // 2. Pre-split AND post-split Rust v0 mangled symbols (Track A client/{dns,http,tls,secret_manager,acme}.rs).
    let v0_cases = [
        (
            "_RNvNtCs2vLBhvgvkjc_10uws_kernel6client13resolve_dns_a",
            "resolve_dns_a",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client3dns13resolve_dns_a",
            "resolve_dns_a",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client4http19http_plain_exchange",
            "http_plain_exchange",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client4http20wait_servicing_https",
            "wait_servicing_https",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client3tls20https_tls13_exchange",
            "https_tls13_exchange",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client3tls29try_complete_client_handshake",
            "try_complete_client_handshake",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client3tls23read_tls13_app_response",
            "read_tls13_app_response",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client14secret_manager26fetch_metadata_oauth_token",
            "fetch_metadata_oauth_token",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client14secret_manager27fetch_and_install_sm_bundle",
            "fetch_and_install_sm_bundle",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client14secret_manager31upload_bundle_to_secret_manager",
            "upload_bundle_to_secret_manager",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client14secret_manager29gcp_retry_secret_manager_sync",
            "gcp_retry_secret_manager_sync",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client14secret_manager13gcp_boot_sync",
            "gcp_boot_sync",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client14secret_manager18gcp_send_heartbeat",
            "gcp_send_heartbeat",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client4acme26gcp_periodic_renewal_check",
            "gcp_periodic_renewal_check",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client4acme13post_acme_jws",
            "post_acme_jws",
        ),
        (
            "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client4acme24gcp_in_kernel_acme_renew",
            "gcp_in_kernel_acme_renew",
        ),
    ];
    for (sym, needle) in v0_cases {
        assert!(
            match_symbol_by_fn_name(sym, needle),
            "expected `{sym}` to match `{needle}`"
        );
    }

    // 3. Demangled and legacy Rust symbols.
    assert!(match_symbol_by_fn_name(
        "uws_kernel::client::dns::resolve_dns_a",
        "resolve_dns_a"
    ));
    assert!(match_symbol_by_fn_name(
        "uws_kernel::client::resolve_dns_a::h0123456789abcdef",
        "resolve_dns_a"
    ));
    assert!(match_symbol_by_fn_name(
        "_ZN10uws_kernel6client3dns13resolve_dns_a17h0123456789abcdefE",
        "resolve_dns_a"
    ));

    // 4. Reject prefix/substring collisions!
    assert!(!match_symbol_by_fn_name(
        "_RNvNtNtCs2vLBhvgvkjc_10uws_kernel6client3tls25https_tls13_exchange_once",
        "https_tls13_exchange"
    ));
    assert!(!match_symbol_by_fn_name(
        "uws_kernel::client::tls::https_tls13_exchange_once",
        "https_tls13_exchange"
    ));
    assert!(!match_symbol_by_fn_name(
        "_RNvNtCs2vLBhvgvkjc_10uws_kernel6client113resolve_dns_a",
        "resolve_dns_a"
    ));
    assert!(!match_symbol_by_fn_name(
        "uws_kernel::client::my_resolve_dns_a",
        "resolve_dns_a"
    ));

    // 5. Nested submodule insertion (including digit-ending submodules like `arith64` / `p256`).
    assert!(match_symbol_by_fn_name(
        "_RNvNtNtCsabc123_7uws_tls4p2567arith6418p256_fp_mont_mul64",
        "p256::p256_fp_mont_mul64"
    ));
    assert!(match_symbol_by_fn_name(
        "_RNvNtNtCsabc123_7uws_tls4p2565arith18p256_fp_mont_mul64",
        "p256::p256_fp_mont_mul64"
    ));
    assert!(match_symbol_by_fn_name(
        "_ZN7uws_tls4p2567arith6418p256_fp_mont_mul6417h0123456789abcdefE",
        "p256::p256_fp_mont_mul64"
    ));
    assert!(match_symbol_by_fn_name(
        "uws_tls::p256::arith64::p256_fp_mont_mul64",
        "p256::p256_fp_mont_mul64"
    ));
    assert!(match_symbol_by_fn_name(
        "uws_tls::p256::arith64::p256_fp_mont_mul64::h0123456789abcdef",
        "p256::p256_fp_mont_mul64"
    ));
    // Reject wrong module prefix, out-of-order prefix segments, and tail prefix collisions.
    assert!(!match_symbol_by_fn_name(
        "_RNvNtNtCsabc123_7uws_tls4p3847arith6418p256_fp_mont_mul64",
        "p256::p256_fp_mont_mul64"
    ));
    assert!(!match_symbol_by_fn_name(
        "_RNvNtNtCsabc123_7uws_tls7arith644p25618p256_fp_mont_mul64",
        "p256::arith64::p256_fp_mont_mul64"
    ));
    assert!(!match_symbol_by_fn_name(
        "_RNvNtNtCsabc123_7uws_tls4p2567arith6423p256_fp_mont_mul64_wide",
        "p256::p256_fp_mont_mul64"
    ));
    assert!(!match_symbol_by_fn_name(
        "uws_tls::p384::arith64::p256_fp_mont_mul64",
        "p256::p256_fp_mont_mul64"
    ));

    // 6. Rust v0 inherent methods on digit-ending types with `NtB2_` backrefs (e.g. `Sha256`).
    assert!(match_symbol_by_fn_name(
        "_RNvMNtCs6rUCHttb6Nt_7uws_tls6sha256NtB2_6Sha2566update",
        "Sha256::update"
    ));
    assert!(match_symbol_by_fn_name(
        "_RNvMNtCs6rUCHttb6Nt_7uws_tls6sha256NtB2_6Sha2566update",
        "sha256::Sha256::update"
    ));
    assert!(match_symbol_by_fn_name(
        "_RNvMNtCs6rUCHttb6Nt_7uws_tls6sha256NtB2_6Sha2568finalize",
        "Sha256::finalize"
    ));
    assert!(!match_symbol_by_fn_name(
        "_RNvMNtCs6rUCHttb6Nt_7uws_tls6sha256NtB2_6Sha2566update",
        "Sha384::update"
    ));
    assert!(!match_symbol_by_fn_name(
        "_RNvCsabc123_3foo113resolve_dns_a",
        "foo::resolve_dns_a"
    ));
}

#[test]
fn pos_m2_compositional_caller_callee_verified() {
    run_on_large_stack("pos_m2_compositional_caller_callee", || {
        // Caller @ 0x00:
        //   0x00: lea rsp, [rsp - 40]              (48 8d 64 24 d8)  ; enters StackFrame without clobbering flags
        //   0x05: sti ; hlt ; cli                  (fb f4 fa)
        //   0x08: mov rcx, rsi                     (48 89 f1)
        //   0x0b: mov edx, 16                      (ba 10 00 00 00)
        //   0x10: call 0x30                        (e8 1b 00 00 00)  ; next=0x15, rel=+0x1b
        //   0x15: mov byte ptr [rsi + rax], 0x42   (c6 04 06 42)     ; relies on RAX <= 15
        //   0x19: jmp 0x05                         (eb ea)           ; next=0x1b, rel=-22
        let caller_bytes: &[u8] = &[
            0x48, 0x8d, 0x64, 0x24, 0xd8, // lea rsp, [rsp - 40]
            0xfb, 0xf4, 0xfa, // sti; hlt; cli
            0x48, 0x89, 0xf1, // mov rcx, rsi
            0xba, 0x10, 0x00, 0x00, 0x00, // mov edx, 16
            0xe8, 0x1b, 0x00, 0x00, 0x00, // call callee (0x30)
            0xc6, 0x04, 0x06, 0x42, // mov byte ptr [rsi + rax], 0x42
            0xeb, 0xea, // jmp 0x05
        ];
        // Callee @ 0x30:
        //   sub rsp, 16                  (48 83 ec 10)
        //   mov byte ptr [rcx + 15], 0x55 (c6 41 0f 55)
        //   mov eax, 7                   (b8 07 00 00 00)
        //   add rsp, 16                  (48 83 c4 10)
        //   ret                          (c3)
        let callee_bytes: &[u8] = &[
            0x48, 0x83, 0xec, 0x10, // sub rsp, 16
            0xc6, 0x41, 0x0f, 0x55, // mov byte ptr [rcx + 15], 0x55
            0xb8, 0x07, 0x00, 0x00, 0x00, // mov eax, 7
            0x48, 0x83, 0xc4, 0x10, // add rsp, 16
            0xc3, // ret
        ];

        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let callee_spec = build_synthetic_callee_spec(&pe, 64, 16, 15);
        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            callee_spec.clone(),
        ));

        // 1. Certify callee standalone against its declared contract.
        let callee_unit = certify_synthetic_callee(&pe, &symbols, &isr_cert, &table, &callee_spec)
            .expect("callee must certify standalone against its declared contract");
        assert!(callee_unit.boundary_calls.is_empty());

        // 2. Certify caller standalone treating callee as an opaque contract.
        let (layout, caller_unit) = certify_synthetic_caller(&pe, &symbols, &isr_cert, &table)
            .expect("caller must certify standalone against callee's opaque contract");
        assert_eq!(
            caller_unit.boundary_calls.len(),
            1,
            "caller must discharge exactly 1 opaque boundary call"
        );
        assert_eq!(
            caller_unit.boundary_calls[0].callee_id,
            BoundaryModuleId::ServerPollTx
        );
        assert!(
            caller_unit.internal_callees.is_empty(),
            "caller must NOT recursively explore the declared boundary callee"
        );
        assert_eq!(caller_unit.stub_targets.len(), 1);

        // 3. Merge into one global M2Bundle and verify through frozen `check_m2_bundle`!
        let (merged_funcs, irq_idx) = merge_compositional_safety_bundle(
            &pe,
            &layout,
            caller_unit,
            vec![callee_unit],
            isr_cert,
        )
        .expect("merged compositional M2Bundle must pass frozen check_m2_bundle");
        assert_eq!(merged_funcs.len(), 3);
        assert!(
            check_owned_safety_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                &layout,
                &merged_funcs,
                irq_idx,
            ),
            "frozen uws_x86_ct::symbolic::theorems::safety_cfi::check_m2_bundle must accept the merged compositional bundle"
        );
    });
}

#[test]
fn pos_m2_compositional_alt_exit_option_verified() {
    run_on_large_stack("pos_m2_compositional_alt_exit_option", || {
        // Caller @ 0x00:
        //   0x00: lea rsp, [rsp - 40]              (48 8d 64 24 d8)
        //   0x05: sti ; hlt ; cli                  (fb f4 fa)
        //   0x08: mov rcx, rsi                     (48 89 f1)
        //   0x0b: mov edx, 16                      (ba 10 00 00 00)
        //   0x10: call 0x30                        (e8 1b 00 00 00)
        //   0x15: test rax, rax                    (48 85 c0)
        //   0x18: jz +4 (-> 0x1e)                  (74 04)
        //   0x1a: mov byte ptr [rsi + rdx], 0x42   (c6 04 16 42)
        //   0x1e: jmp 0x05                         (eb e5)  ; next=0x20, rel=-27
        let caller_bytes: &[u8] = &[
            0x48, 0x8d, 0x64, 0x24, 0xd8, // lea rsp, [rsp - 40]
            0xfb, 0xf4, 0xfa, // sti; hlt; cli
            0x48, 0x89, 0xf1, // mov rcx, rsi
            0xba, 0x10, 0x00, 0x00, 0x00, // mov edx, 16
            0xe8, 0x1b, 0x00, 0x00, 0x00, // call 0x30
            0x48, 0x85, 0xc0, // test rax, rax
            0x74, 0x04, // jz 0x1e
            0xc6, 0x04, 0x16, 0x42, // mov byte ptr [rsi + rdx], 0x42
            0xeb, 0xe5, // jmp 0x05
        ];
        // Callee @ 0x30 (returns Option<usize> in (RAX, RDX): Some(9) if rdx >= 32 else None):
        //   0x30: cmp rdx, 32                      (48 83 fa 20)
        //   0x34: jb +15 (-> 0x45)                 (72 0f)
        //   0x36: mov byte ptr [rcx + 15], 0xaa    (c6 41 0f aa)
        //   0x3a: mov eax, 1                       (b8 01 00 00 00)
        //   0x3f: mov edx, 9                       (ba 09 00 00 00)
        //   0x44: ret                              (c3)
        //   0x45: xor eax, eax                     (31 c0)
        //   0x47: ret                              (c3)
        let callee_bytes: &[u8] = &[
            0x48, 0x83, 0xfa, 0x20, // cmp rdx, 32
            0x72, 0x0f, // jb 0x45
            0xc6, 0x41, 0x0f, 0xaa, // mov byte ptr [rcx + 15], 0xaa
            0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
            0xba, 0x09, 0x00, 0x00, 0x00, // mov edx, 9
            0xc3, // ret
            0x31, 0xc0, // xor eax, eax
            0xc3, // ret
        ];

        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");

        let mut b = ContractSpecBuilder::new(
            "synthetic_option_callee",
            SYNTH_CALLEE_RIP,
            Some(SYNTH_ISR_RIP),
            STEADY_STATE_STACK_TOP,
            64,
            0,
        );
        b.add_rdata_region(pe.rdata_base, pe.rdata.len() as u64);
        let v_len = b.alloc_scalar_var();
        let c_16 = b.dag.const_u64(16);
        b.add_precond(Constraint::Ule { a: c_16, b: v_len });
        let (_buf_r, buf_base) =
            b.add_dynamic_region_len_node(RegionKind::BufferRw, v_len, RegionDefault::PubUnknown);
        b.set_entry_reg_node(REG_RCX, buf_base);
        b.set_entry_reg_node(REG_RDX, v_len);
        b.preserve_nonvolatile_regs_for_code(pe.code_base, &pe.code);
        b.freeze_entry(pe.rdata_base, &pe.rdata)
            .expect("freeze option callee");
        b.set_option_usize_return(0, 15, false);
        let callee_spec = b
            .build(pe.rdata_base, &pe.rdata)
            .expect("build option callee spec");

        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            callee_spec.clone(),
        ));

        let callee_unit = certify_synthetic_callee(&pe, &symbols, &isr_cert, &table, &callee_spec)
            .expect("2-exit Option<usize> callee must certify standalone");
        let (layout, caller_unit) = certify_synthetic_caller(&pe, &symbols, &isr_cert, &table)
            .expect("caller must discharge 2-exit alt_exit Option<usize> contract");
        let (merged_funcs, irq_idx) = merge_compositional_safety_bundle(
            &pe,
            &layout,
            caller_unit,
            vec![callee_unit],
            isr_cert,
        )
        .expect("merged 2-exit Option<usize> compositional bundle must pass check_m2_bundle");
        assert!(check_owned_safety_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            &layout,
            &merged_funcs,
            irq_idx,
        ));
    });
}

#[test]
fn pos_m2_compositional_projected_nv_and_internal_helper_verified() {
    run_on_large_stack("pos_m2_compositional_projected_nv_helper", || {
        // 3-tier synthetic call graph exercising:
        //   caller (0x00) -> declared boundary mid_callee (0x30) with projected nv_mask (RBX=Secret)
        //   mid_callee (0x30) -> internal non-boundary leaf_helper (0x60)
        //   plus uws_irq_eoi_isr (0x80)
        const LEAF_OFF: usize = 0x60;
        const ISR_OFF: usize = 0x80;
        const LEAF_RIP: u64 = SYNTH_CODE_BASE + (LEAF_OFF as u64);
        const ISR_RIP: u64 = SYNTH_CODE_BASE + (ISR_OFF as u64);

        let caller_bytes: &[u8] = &[
            0x48, 0x8d, 0x64, 0x24, 0xd8, // lea rsp, [rsp - 40]
            0xfb, 0xf4, 0xfa, // sti; hlt; cli
            0x48, 0x89, 0xf1, // mov rcx, rsi
            0xba, 0x10, 0x00, 0x00, 0x00, // mov edx, 16
            0xe8, 0x1b, 0x00, 0x00, 0x00, // call mid_callee (0x30)
            0xc6, 0x04, 0x06, 0x42, // mov byte ptr [rsi + rax], 0x42
            0xeb, 0xea, // jmp 0x05
        ];
        // mid_callee @ 0x30: calls internal non-boundary leaf_helper @ 0x60
        let mid_bytes: &[u8] = &[
            0x48, 0x83, 0xec, 0x28, // sub rsp, 40
            0xe8, 0x27, 0x00, 0x00, 0x00, // call leaf_helper (0x60); next=0x39, rel=+0x27
            0x48, 0x83, 0xc4, 0x28, // add rsp, 40
            0xc3, // ret
        ];
        // leaf_helper @ 0x60: writes [rcx + 15] and returns RAX = 5
        let leaf_bytes: &[u8] = &[
            0x48, 0x83, 0xec, 0x10, // sub rsp, 16
            0xc6, 0x41, 0x0f, 0x77, // mov byte ptr [rcx + 15], 0x77
            0xb8, 0x05, 0x00, 0x00, 0x00, // mov eax, 5
            0x48, 0x83, 0xc4, 0x10, // add rsp, 16
            0xc3, // ret
        ];

        let mut code = vec![0x90u8; ISR_OFF + UWS_IRQ_EOI_ISR_BYTES.len()];
        code[..caller_bytes.len()].copy_from_slice(caller_bytes);
        code[SYNTH_CALLEE_OFF..SYNTH_CALLEE_OFF + mid_bytes.len()].copy_from_slice(mid_bytes);
        code[LEAF_OFF..LEAF_OFF + leaf_bytes.len()].copy_from_slice(leaf_bytes);
        code[ISR_OFF..ISR_OFF + UWS_IRQ_EOI_ISR_BYTES.len()]
            .copy_from_slice(&UWS_IRQ_EOI_ISR_BYTES);
        let pe = PeSections {
            image_base: SYNTH_IMAGE_BASE,
            code_base: SYNTH_CODE_BASE,
            code,
            rdata_base: SYNTH_RDATA_BASE,
            rdata: vec![0u8; 64],
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            entry_point: 0,
            section_rvas: Vec::new(),
        };
        let symbols = vec![
            (SYNTH_CODE_BASE, "synthetic_run_network".to_string()),
            (
                SYNTH_CALLEE_RIP,
                "_RNvNtCs2vLBhvgvkjc_10uws_kernel6server11poll_tcp_tx".to_string(),
            ),
            (LEAF_RIP, "synthetic_internal_leaf".to_string()),
            (ISR_RIP, "uws_irq_eoi_isr".to_string()),
        ];
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");

        // Build mid_callee contract declaring full Win64 non-volatile preservation (including RBX).
        let mut b = ContractSpecBuilder::new(
            "synthetic_mid_callee",
            SYNTH_CALLEE_RIP,
            Some(ISR_RIP),
            STEADY_STATE_STACK_TOP,
            128,
            0,
        );
        b.add_rdata_region(pe.rdata_base, pe.rdata.len() as u64);
        let v_len = b.alloc_scalar_var();
        let c_16 = b.dag.const_u64(16);
        b.add_precond(Constraint::Ule { a: c_16, b: v_len });
        let (_buf_r, buf_base) =
            b.add_dynamic_region_len_node(RegionKind::BufferRw, v_len, RegionDefault::PubUnknown);
        b.set_entry_reg_node(REG_RCX, buf_base);
        b.set_entry_reg_node(REG_RDX, v_len);
        b.preserve_nonvolatile_regs_for_code(pe.code_base, &pe.code);
        b.freeze_entry(pe.rdata_base, &pe.rdata)
            .expect("freeze mid_callee");
        let ev_ret = b.alloc_exit_var();
        let c_15 = b.exit_const_u64(15);
        b.set_exit_reg_node(REG_RAX, ev_ret);
        b.add_postcond(Constraint::Ule { a: ev_ret, b: c_15 });
        let full_mid_spec = b
            .build(pe.rdata_base, &pe.rdata)
            .expect("build mid_callee spec");
        let full_nv_mask = full_mid_spec.preserved_nonvol_mask();
        assert_ne!(full_nv_mask & (1u16 << REG_RBX), 0);

        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            full_mid_spec.clone(),
        ));

        // 1. Certify caller FIRST with RBX = Secret (forces non-volatile mask projection!).
        let (mut layout, ret_addr_node) = build_synthetic_caller_layout(&pe);
        layout.isr_entry_rip = ISR_RIP;
        for k in 0..8usize {
            layout.entry_core.regs[(REG_RBX as usize) * 8 + k] = AbsByte::Secret;
        }
        let mut c_builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        let c_isr_idx = c_builder.postorder_callees.len();
        c_builder
            .postorder_callees
            .push(uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(
                isr_cert.clone(),
            ));
        c_builder.m2 = Some(SafetyExplorerConfig {
            stack_top: STEADY_STATE_STACK_TOP,
            nic_base: NIC_STRUCT_BASE,
            isr_entry_rip: ISR_RIP,
            isr_postorder_idx: c_isr_idx,
            isr_scratch_bytes: 8,
            single_trace_pub_rng: true,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        c_builder.m2_contracts = Some(table.clone());
        c_builder.active_contract_root_rip = Some(layout.run_network_rip);
        let root_dag = SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
        let root_cert = c_builder
            .certify_function_with_invs(
                "synthetic_run_network".to_string(),
                layout.run_network_rip,
                root_dag,
                ret_addr_node,
                layout.preconditions.clone(),
                layout.regions.clone(),
                layout.region_invs.clone(),
                layout.entry_core,
                layout.entry_overrides.clone(),
            )
            .expect("caller must certify against projected mid_callee stub");
        layout.func_nodes = root_cert.func_nodes.clone();
        layout.region_invs = root_cert.region_invs.clone();
        let (caller_unit, _, _) = finalize_compositional_unit(
            &pe,
            c_builder,
            root_cert,
            (layout.run_network_rip, 0, 0),
            None,
        )
        .expect("finalize caller unit");

        assert_eq!(caller_unit.stub_targets.len(), 1);
        let &(stub_rip, stub_variant, proj_nv_mask) =
            caller_unit.stub_targets.values().next().unwrap();
        assert_eq!(stub_rip, SYNTH_CALLEE_RIP);
        assert_eq!(stub_variant, 0);
        assert_eq!(
            proj_nv_mask & (1u16 << REG_RBX),
            0,
            "Secret RBX in caller must project RBX out of boundary nv_mask"
        );
        assert_ne!(
            proj_nv_mask & (1u16 << REG_RSI),
            0,
            "Public RSI in caller must remain preserved in projected nv_mask"
        );
        assert_ne!(proj_nv_mask, full_nv_mask);

        // 2. Demand-driven certification of the exact projected `(rip, variant, proj_nv_mask)` stub.
        let proj_mid_spec = full_mid_spec.project_nonvol_mask(proj_nv_mask);
        let mut m_builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        let m_isr_idx = m_builder.postorder_callees.len();
        m_builder
            .postorder_callees
            .push(uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(
                isr_cert.clone(),
            ));
        m_builder.m2 = Some(SafetyExplorerConfig {
            stack_top: STEADY_STATE_STACK_TOP,
            nic_base: NIC_STRUCT_BASE,
            isr_entry_rip: ISR_RIP,
            isr_postorder_idx: m_isr_idx,
            isr_scratch_bytes: 8,
            single_trace_pub_rng: true,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        m_builder.m2_contracts = Some(table.clone());
        m_builder.active_contract_root_rip = Some(proj_mid_spec.entry_rip);
        let efn = proj_mid_spec.entry_func_node_len as usize;
        let m_dag = SymDag::from_nodes(
            proj_mid_spec.num_func_vars,
            proj_mid_spec.func_nodes[..efn].to_vec(),
        );
        let mut m_cert = m_builder
            .certify_function_with_invs(
                proj_mid_spec.name.clone(),
                proj_mid_spec.entry_rip,
                m_dag,
                proj_mid_spec.ret_addr_node,
                proj_mid_spec.preconditions.clone(),
                proj_mid_spec.regions.clone(),
                proj_mid_spec.region_invs.clone(),
                proj_mid_spec.entry_core,
                proj_mid_spec.entry_overrides.clone(),
            )
            .expect("projected mid_callee must certify with internal leaf_helper");
        enforce_declared_exit_spec(&mut m_cert, &proj_mid_spec, &pe)
            .expect("enforce projected mid_callee exit spec");
        let (mid_unit, _, internal_cnt) = finalize_compositional_unit(
            &pe,
            m_builder,
            m_cert,
            (stub_rip, stub_variant, proj_nv_mask),
            Some(proj_mid_spec),
        )
        .expect("finalize projected mid_callee unit");
        assert_eq!(
            internal_cnt, 1,
            "mid_callee must include 1 internal non-boundary helper (leaf_helper)"
        );

        // 3. Merge into ONE global M2Bundle (caller + mid_callee + leaf_helper + ISR) and pass
        //    through frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_bundle`!
        let (merged_funcs, irq_idx) =
            merge_compositional_safety_bundle(&pe, &layout, caller_unit, vec![mid_unit], isr_cert)
                .expect(
                    "3-tier projected-nv + internal-helper bundle must pass frozen check_m2_bundle",
                );
        assert_eq!(merged_funcs.len(), 4);
        assert!(check_owned_safety_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            &layout,
            &merged_funcs,
            irq_idx,
        ));
    });
}

#[test]
fn neg_m2_contract_caller_precondition_violation_rejected() {
    run_on_large_stack("neg_m2_contract_caller_precond", || {
        // Caller passes RDX = 8 when callee contract requires RDX >= 16!
        let caller_bytes: &[u8] = &[
            0x48, 0x8d, 0x64, 0x24, 0xd8, // lea rsp, [rsp - 40]
            0xfb, 0xf4, 0xfa, // sti; hlt; cli
            0x48, 0x89, 0xf1, // mov rcx, rsi
            0xba, 0x08, 0x00, 0x00, 0x00, // mov edx, 8  (<-- violates 16 <= v_len!)
            0xe8, 0x1b, 0x00, 0x00, 0x00, // call callee (0x30)
            0xc6, 0x04, 0x06, 0x42, // mov byte ptr [rsi + rax], 0x42
            0xeb, 0xea, // jmp 0x05
        ];
        let callee_bytes: &[u8] = &[
            0xc6, 0x41, 0x0f, 0x55, // mov byte ptr [rcx + 15], 0x55
            0xb8, 0x07, 0x00, 0x00, 0x00, // mov eax, 7
            0xc3, // ret
        ];
        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let callee_spec = build_synthetic_callee_spec(&pe, 64, 16, 15);
        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            callee_spec,
        ));

        let err = certify_synthetic_caller(&pe, &symbols, &isr_cert, &table)
            .expect_err("caller passing len=8 for contract requiring len>=16 must be rejected");
        assert!(
            err.contains("precondition") || err.contains("contract"),
            "unexpected error for caller precondition violation: {err}"
        );
    });
}

#[test]
fn neg_m2_contract_caller_stack_budget_violation_rejected() {
    run_on_large_stack("neg_m2_contract_caller_stack_budget", || {
        let caller_bytes: &[u8] = &[
            0x48, 0x8d, 0x64, 0x24, 0xd8, // lea rsp, [rsp - 40]
            0xfb, 0xf4, 0xfa, // sti; hlt; cli
            0x48, 0x89, 0xf1, // mov rcx, rsi
            0xba, 0x10, 0x00, 0x00, 0x00, // mov edx, 16
            0xe8, 0x1b, 0x00, 0x00, 0x00, // call callee (0x30)
            0xc6, 0x04, 0x06, 0x42, // mov byte ptr [rsi + rax], 0x42
            0xeb, 0xea, // jmp 0x05
        ];
        let callee_bytes: &[u8] = &[
            0xb8, 0x07, 0x00, 0x00, 0x00, // mov eax, 7
            0xc3, // ret
        ];
        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        // Callee declares a stack budget exceeding total available non-ISR stack headroom (512 KiB).
        let callee_spec = build_synthetic_callee_spec(&pe, 512 * 1024, 16, 15);
        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            callee_spec,
        ));

        let err = certify_synthetic_caller(&pe, &symbols, &isr_cert, &table)
            .expect_err("caller violating callee declared stack budget must be rejected");
        assert!(
            err.contains("stack budget") || err.contains("contract"),
            "unexpected error for stack budget violation: {err}"
        );
    });
}

#[test]
fn neg_m2_contract_callee_stack_budget_exceeded_rejected() {
    run_on_large_stack("neg_m2_contract_callee_stack_exceeded", || {
        let caller_bytes: &[u8] = &[0xfb, 0xf4, 0xfa, 0xeb, 0xfb];
        // Callee declares max_stack_bytes = 16, but allocates 32 bytes and writes [rsp] (16 B below StackFrame)!
        let callee_bytes: &[u8] = &[
            0x48, 0x83, 0xec, 0x20, // sub rsp, 32  (<-- exceeds declared 16 B budget!)
            0xc6, 0x04, 0x24, 0x01, // mov byte ptr [rsp], 1
            0xb8, 0x07, 0x00, 0x00, 0x00, // mov eax, 7
            0x48, 0x83, 0xc4, 0x20, // add rsp, 32
            0xc3, // ret
        ];
        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let callee_spec = build_synthetic_callee_spec(&pe, 16, 16, 15);
        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            callee_spec.clone(),
        ));

        let err = certify_synthetic_callee(&pe, &symbols, &isr_cert, &table, &callee_spec)
            .expect_err("callee exceeding its declared stack budget must be rejected");
        assert!(
            err.to_ascii_lowercase().contains("mem")
                || err.to_ascii_lowercase().contains("stack")
                || err.to_ascii_lowercase().contains("oob")
                || err.to_ascii_lowercase().contains("region")
                || err.to_ascii_lowercase().contains("hint"),
            "unexpected error for callee stack overflow: {err}"
        );
    });
}

#[test]
fn neg_m2_contract_callee_postcondition_violation_rejected() {
    run_on_large_stack("neg_m2_contract_callee_postcond", || {
        let caller_bytes: &[u8] = &[0xfb, 0xf4, 0xfa, 0xeb, 0xfb];
        // Callee returns RAX = 32 when declared postcondition requires RAX <= 15!
        let callee_bytes: &[u8] = &[
            0xc6, 0x41, 0x0f, 0x55, // mov byte ptr [rcx + 15], 0x55
            0xb8, 0x20, 0x00, 0x00, 0x00, // mov eax, 32  (<-- violates RAX <= 15!)
            0xc3, // ret
        ];
        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let callee_spec = build_synthetic_callee_spec(&pe, 64, 16, 15);
        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            callee_spec.clone(),
        ));

        let err = certify_synthetic_callee(&pe, &symbols, &isr_cert, &table, &callee_spec)
            .expect_err("callee returning RAX=32 against declared postcondition RAX<=15 must fail");
        assert!(
            err.contains("postcondition") || err.contains("exit"),
            "unexpected error for callee postcondition violation: {err}"
        );
    });
}

#[test]
fn neg_m2_contract_forged_callsite_spec_disagreement_rejected() {
    run_on_large_stack("neg_m2_contract_forged_spec", || {
        // Start from the valid merged compositional bundle, then forge disagreement between
        // caller's CallCert expectations and callee's actual FuncCert spec.
        let caller_bytes: &[u8] = &[
            0x48, 0x8d, 0x64, 0x24, 0xd8, // lea rsp, [rsp - 40]
            0xfb, 0xf4, 0xfa, // sti; hlt; cli
            0x48, 0x89, 0xf1, // mov rcx, rsi
            0xba, 0x10, 0x00, 0x00, 0x00, // mov edx, 16
            0xe8, 0x1b, 0x00, 0x00, 0x00, // call 0x30
            0xc6, 0x04, 0x06, 0x42, // mov byte ptr [rsi + rax], 0x42
            0xeb, 0xea, // jmp 0x05
        ];
        let callee_bytes: &[u8] = &[
            0x48, 0x83, 0xec, 0x10, // sub rsp, 16
            0xc6, 0x41, 0x0f, 0x55, // mov byte ptr [rcx + 15], 0x55
            0xb8, 0x07, 0x00, 0x00, 0x00, // mov eax, 7
            0x48, 0x83, 0xc4, 0x10, // add rsp, 16
            0xc3, // ret
        ];
        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let callee_spec = build_synthetic_callee_spec(&pe, 64, 16, 15);
        let mut table = BoundaryContractTable::new(STEADY_STATE_STACK_TOP);
        table.insert(BoundaryModuleContract::new(
            BoundaryModuleId::ServerPollTx,
            callee_spec.clone(),
        ));

        let callee_unit = certify_synthetic_callee(&pe, &symbols, &isr_cert, &table, &callee_spec)
            .expect("callee must certify");
        let (layout, caller_unit) = certify_synthetic_caller(&pe, &symbols, &isr_cert, &table)
            .expect("caller must certify");
        let (merged_funcs, irq_idx) = merge_compositional_safety_bundle(
            &pe,
            &layout,
            caller_unit,
            vec![callee_unit],
            isr_cert,
        )
        .expect("baseline merged bundle must pass");
        assert!(check_owned_safety_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            &layout,
            &merged_funcs,
            irq_idx,
        ));

        let callee_idx = merged_funcs
            .iter()
            .position(|f| f.entry_rip == SYNTH_CALLEE_RIP)
            .expect("callee present in merged bundle");

        // Forgery A: weaken callee's FuncCert postcondition from `<= 15` to `<= 16` while
        // caller's CallCert relies on `<= 15` for its 16-byte buffer store `[rsi + rax]`.
        let mut forged_post = merged_funcs.clone();
        let mut mutated_const = false;
        for node in &mut forged_post[callee_idx].func_nodes {
            if *node == SymNode::Const(15) {
                *node = SymNode::Const(16);
                mutated_const = true;
            }
        }
        assert!(mutated_const, "expected Const(15) in callee func_nodes");
        assert!(
            !check_owned_safety_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                &layout,
                &forged_post,
                irq_idx,
            ),
            "frozen check_m2_bundle MUST reject postcondition disagreement between caller CallCert and callee FuncCert"
        );

        // Forgery B: strengthen callee's FuncCert preconditions without caller's CallCert discharging it.
        let mut forged_pre = merged_funcs;
        let mut mutated_pre = false;
        for node in &mut forged_pre[callee_idx].func_nodes {
            if *node == SymNode::Const(16) {
                *node = SymNode::Const(32);
                mutated_pre = true;
                break;
            }
        }
        assert!(mutated_pre, "expected Const(16) in callee func_nodes");
        assert!(
            !check_owned_safety_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                &layout,
                &forged_pre,
                irq_idx,
            ),
            "frozen check_m2_bundle MUST reject precondition disagreement between caller CallCert and callee FuncCert"
        );
    });
}

fn extract_frontier_summary(err: &str) -> String {
    let clean = err.replace('\n', " ").replace('|', "\\|");
    if std::env::var("M2_FULL_ERR").is_ok() {
        return clean;
    }
    if clean.len() <= 180 {
        clean
    } else {
        // Prefer the leaf error (after the last ` -> `) so call-chain prefixes don't hide the cause.
        let tail = clean.rsplit(" -> ").next().unwrap_or(&clean);
        if tail.len() <= 180 {
            format!("... -> {tail}")
        } else {
            format!("{}...", &tail[..177])
        }
    }
}

#[test]
#[ignore]
fn m2_module_scorecard() {
    run_on_large_stack("m2-module-scorecard", || {
        let (pe, symbols) = load_built_kernel();
        let globals = collect_steady_state_globals(&symbols).expect("collect steady-state globals");
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let run_network_rip =
            find_module_rip(&symbols, "run_network").expect("find run_network symbol");
        let (func_static_refs, _) =
            compute_transitive_static_refs(&pe, &symbols, run_network_rip, &globals)
                .expect("compute transitive static refs");
        let placement = SteadyStatePlacement::from_kernel_map(&symbols)
            .expect("derive SteadyStatePlacement from kernel map");
        let table = uws_ct_contracts::boundaries::build_for_kernel(
            &pe,
            &symbols,
            &globals,
            &func_static_refs,
            isr_cert.entry_rip,
            placement,
        )
        .expect("build kernel BoundaryContractTable");

        let filter = std::env::var("M2_MODULE_FILTER").ok();
        let deadline_secs: u64 = std::env::var("M2_MODULE_TIMEOUT")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(45);
        let verbose = std::env::var("M2_VERBOSE").is_ok();

        let mut out = String::from("# M2 Compositional Per-Module Scorecard\n\n");
        out.push_str("| Layer | Module | Function | RIP | Status | ms | Blocks | Stack (obs/decl) | Boundaries | Detail / Frontier |\n");
        out.push_str("|---|---|---|---|---:|---:|---:|---:|---:|---|\n");

        let mut pass_cnt = 0usize;
        let mut fail_cnt = 0usize;
        let mut inlined_cnt = 0usize;

        for &id in BoundaryModuleId::ALL {
            if let Some(ref f) = filter {
                let matched = f.split(',').any(|tok| {
                    let t = tok.trim();
                    !t.is_empty()
                        && (id.name().contains(t) || id.fn_suffix().contains(t) || id.layer() == t)
                });
                if !matched {
                    continue;
                }
            }
            if table.lookup_by_id(id).is_none() {
                inlined_cnt += 1;
                out.push_str(&format!(
                    "| `{}` | `{}` | `{}` | `-` | **INLINED** | 0 | 0 | - / - | 0 | symbol absent (inlined into caller) |\n",
                    id.layer(),
                    id.name(),
                    id.fn_suffix(),
                ));
                continue;
            }
            let entry_rip = table.lookup_by_id(id).unwrap().entry_rip;
            let t0 = Instant::now();
            match verify_safety_module_with_table(
                &pe,
                &symbols,
                &table,
                &func_static_refs,
                &isr_cert,
                id,
                deadline_secs,
                verbose,
            ) {
                Ok(res) => {
                    pass_cnt += 1;
                    let bnames: Vec<&str> = res
                        .boundary_calls
                        .iter()
                        .map(|e| e.callee_id.name())
                        .collect();
                    let detail = if bnames.is_empty() {
                        format!("internal_funcs={}", res.internal_funcs)
                    } else {
                        format!(
                            "internal_funcs={}, calls=[{}]",
                            res.internal_funcs,
                            bnames.join(", ")
                        )
                    };
                    let row = format!(
                        "| `{}` | `{}` | `{}` | `{:#x}` | **PASS** | {} | {} | {} / {} | {} | `{}` |\n",
                        id.layer(),
                        id.name(),
                        id.fn_suffix(),
                        res.entry_rip,
                        res.elapsed_ms,
                        res.blocks,
                        res.observed_stack_bytes,
                        res.declared_stack_bytes,
                        res.boundary_calls.len(),
                        detail,
                    );
                    eprint!("[scorecard] {row}");
                    out.push_str(&row);
                }
                Err(err) => {
                    fail_cnt += 1;
                    let ms = t0.elapsed().as_millis();
                    if verbose {
                        eprintln!("[scorecard FULL ERR] {}: {err}", id.name());
                    }
                    let summary = extract_frontier_summary(&err);
                    let row = format!(
                        "| `{}` | `{}` | `{}` | `{:#x}` | **FAIL** | {} | - | - / {} | - | `{}` |\n",
                        id.layer(),
                        id.name(),
                        id.fn_suffix(),
                        entry_rip,
                        ms,
                        table.lookup_by_id(id).map_or(0, |c| c.max_stack_bytes),
                        summary,
                    );
                    eprint!("[scorecard] {row}");
                    out.push_str(&row);
                }
            }
        }
        // Layer 3 root: `run_network` stopping at all declared L0/L1/L2 boundaries.
        let include_l3 = match filter {
            None => true,
            Some(ref f) => f.split(',').any(|tok| {
                let t = tok.trim();
                !t.is_empty()
                    && ("RunNetwork".contains(t) || "run_network".contains(t) || t == "L3")
            }),
        };
        if include_l3 {
            let t0 = Instant::now();
            match verify_safety_run_network_root_with_table(
                &pe,
                &symbols,
                &globals,
                &table,
                &func_static_refs,
                &isr_cert,
                DEFAULT_STEADY_STATE_SENTINEL_RIP,
                deadline_secs,
                verbose,
            ) {
                Ok((rip, ms, blocks, internal_funcs, obs_stack, decl_stack, bcalls)) => {
                    pass_cnt += 1;
                    let bnames: Vec<&str> = bcalls.iter().map(|e| e.callee_id.name()).collect();
                    let detail = if bnames.is_empty() {
                        format!("internal_funcs={internal_funcs}")
                    } else {
                        format!(
                            "internal_funcs={internal_funcs}, calls=[{}]",
                            bnames.join(", ")
                        )
                    };
                    let row = format!(
                        "| `L3` | `RunNetwork` | `run_network` | `{rip:#x}` | **PASS** | {ms} | {blocks} | {obs_stack} / {decl_stack} | {} | `{detail}` |\n",
                        bcalls.len(),
                    );
                    eprint!("[scorecard] {row}");
                    out.push_str(&row);
                }
                Err(err) => {
                    fail_cnt += 1;
                    let ms = t0.elapsed().as_millis();
                    if verbose {
                        eprintln!("[scorecard FULL ERR] RunNetwork: {err}");
                    }
                    let summary = extract_frontier_summary(&err);
                    let row = format!(
                        "| `L3` | `RunNetwork` | `run_network` | `{run_network_rip:#x}` | **FAIL** | {ms} | - | - / 524280 | - | `{summary}` |\n",
                    );
                    eprint!("[scorecard] {row}");
                    out.push_str(&row);
                }
            }
        }
        out.push_str(&format!(
            "\nSummary: **{pass_cnt} PASS**, **{fail_cnt} FAIL**, **{inlined_cnt} INLINED** (of {} declared modules + L3 root).\n",
            BoundaryModuleId::ALL.len()
        ));
        println!("{out}");
    });
}

#[test]
fn m2_diverging_callee_preserves_in_stack_rsp_through_check_m2_bundle() {
    run_on_large_stack("m2-diverging-callee-rsp", || {
        // Caller: `call +0x2b` (targets `SYNTH_CALLEE_RIP = SYNTH_CODE_BASE + 0x30`); `ud2`.
        let caller_bytes: &[u8] = &[
            0xe8, 0x2b, 0x00, 0x00, 0x00, // call SYNTH_CALLEE_RIP
            0x0f, 0x0b, // ud2 (unreachable post-call block)
        ];
        // Diverging (`-> !`) callee: `cli; L: pause; jmp L` (0 `Ret` blocks).
        let callee_bytes: &[u8] = &[
            0xfa, // cli
            0xf3, 0x90, // pause
            0xeb, 0xfc, // jmp -4 (back to pause)
        ];
        let (pe, symbols) = make_compositional_pe(caller_bytes, callee_bytes);
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let (mut layout, ret_addr_node) = build_synthetic_caller_layout(&pe);

        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        let isr_postorder_idx = builder.postorder_callees.len();
        builder
            .postorder_callees
            .push(uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(
                isr_cert.clone(),
            ));
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top: layout.stack_top,
            nic_base: NIC_STRUCT_BASE,
            isr_entry_rip: isr_cert.entry_rip,
            isr_postorder_idx,
            isr_scratch_bytes: 8,
            single_trace_pub_rng: true,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        let root_dag = SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
        let root_cert = builder
            .certify_function_with_invs(
                "synthetic_run_network".to_string(),
                layout.run_network_rip,
                root_dag,
                ret_addr_node,
                layout.preconditions.clone(),
                layout.regions.clone(),
                layout.region_invs.clone(),
                layout.entry_core,
                layout.entry_overrides.clone(),
            )
            .expect("certify caller invoking diverging callee");
        layout.func_nodes = root_cert.func_nodes.clone();
        layout.region_invs = root_cert.region_invs.clone();
        let (root_unit, _, _) = finalize_compositional_unit(
            &pe,
            builder,
            root_cert,
            (layout.run_network_rip, 0, 0),
            None,
        )
        .expect("finalize root unit with diverging callee");
        let (merged, final_isr_idx) =
            merge_compositional_safety_bundle(&pe, &layout, root_unit, Vec::new(), isr_cert)
                .expect("merge bundle with diverging callee must pass frozen check_m2_bundle");
        assert!(
            check_owned_safety_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                &layout,
                &merged,
                final_isr_idx,
            ),
            "frozen check_m2_bundle must accept caller with unreachable ud2 post-call block after diverging callee"
        );
    });
}

#[test]
#[ignore]
fn m2_compositional_full_check() {
    run_on_large_stack("m2-compositional-full-check", || {
        let (pe, symbols) = load_built_kernel();
        let timeout_env = std::env::var("M2_MODULE_TIMEOUT")
            .ok()
            .and_then(|v| v.parse::<u64>().ok());
        let verbose = std::env::var("M2_VERBOSE").is_ok();
        let t0 = Instant::now();
        let summary = if timeout_env.is_none() && !verbose {
            verify_safety_compositional_on_pe(&pe, &symbols)
        } else {
            verify_safety_compositional_on_pe_opts(
                &pe,
                &symbols,
                DEFAULT_STEADY_STATE_SENTINEL_RIP,
                timeout_env.unwrap_or(DEFAULT_MODULE_DEADLINE_SECS),
                verbose,
            )
        }
        .expect("whole-image compositional M2 proof must pass frozen check_m2_bundle");
        assert_eq!(summary.indirect_branches, 0);
        assert!(summary.num_funcs >= 2);
        assert!(summary.unique_funcs >= 2);
        assert!(summary.total_blocks >= 2);
        assert!(summary.max_stack_bytes <= STEADY_STATE_STACK_BYTES);
        assert_eq!(
            summary.max_stack_bytes + summary.stack_headroom_bytes,
            STEADY_STATE_STACK_BYTES
        );
        assert!(
            summary.stack_headroom_bytes >= STEADY_STATE_MIN_STACK_HEADROOM_BYTES,
            "stack headroom {} B < {} B",
            summary.stack_headroom_bytes,
            STEADY_STATE_MIN_STACK_HEADROOM_BYTES
        );
        assert!(!summary.critical_stack_path.is_empty());
        println!(
            "m2_compositional_full_check PASS in {} ms: unique_funcs={}, funcs={}, blocks={}, insts={}, max_stack_bytes={}, headroom_bytes={}, run_network={:#x}, isr={:#x}, indirect_branches={}",
            t0.elapsed().as_millis(),
            summary.unique_funcs,
            summary.num_funcs,
            summary.total_blocks,
            summary.total_insts,
            summary.max_stack_bytes,
            summary.stack_headroom_bytes,
            summary.run_network_rip,
            summary.isr_entry_rip,
            summary.indirect_branches,
        );
    });
}

#[test]
fn m2_relocated_stack_and_nic_placement_partial_check() {
    run_on_large_stack("m2-relocated-placement-partial", || {
        assert_eq!(MMIO_NOTIFY_LEN, 4096);
        let (pe, symbols) = load_built_kernel();
        let globals = collect_steady_state_globals(&symbols).expect("collect steady-state globals");
        let real_placement = SteadyStatePlacement::from_kernel_map(&symbols)
            .expect("derive real SteadyStatePlacement from map");
        assert!(real_placement.stack_top.is_multiple_of(16));
        assert!(real_placement.nic_base.is_multiple_of(16));
        assert!(real_placement.content_base.is_multiple_of(16));

        let relocated = SteadyStatePlacement {
            stack_top: 0x9000_0000,
            nic_base: 0x6000_0000,
            content_base: 0x6000_1000,
            mmio_notify_base: 0xfc00_0000,
            mmio_isr_base: 0xfc00_1000,
        };
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("build ISR cert");
        let run_network_rip =
            find_module_rip(&symbols, "run_network").expect("find run_network symbol");
        let (func_static_refs, _) =
            compute_transitive_static_refs(&pe, &symbols, run_network_rip, &globals)
                .expect("compute transitive static refs");
        let table = uws_ct_contracts::boundaries::build_for_kernel(
            &pe,
            &symbols,
            &globals,
            &func_static_refs,
            isr_cert.entry_rip,
            relocated,
        )
        .expect("build relocated BoundaryContractTable");

        let root_res = verify_safety_run_network_root_with_table(
            &pe,
            &symbols,
            &globals,
            &table,
            &func_static_refs,
            &isr_cert,
            DEFAULT_STEADY_STATE_SENTINEL_RIP,
            DEFAULT_MODULE_DEADLINE_SECS,
            false,
        )
        .expect("relocated run_network root partial check must pass");
        assert!(root_res.2 > 0);

        let dns_res = verify_safety_module_with_table(
            &pe,
            &symbols,
            &table,
            &func_static_refs,
            &isr_cert,
            BoundaryModuleId::DnsResolve,
            DEFAULT_MODULE_DEADLINE_SECS,
            false,
        )
        .expect("relocated DnsResolve (nic + content + 4 KiB MMIO notify + stack) partial check must pass");
        assert!(dns_res.blocks > 0);

        // Negative placement checks: unaligned base and overlapping spans fail closed.
        let unaligned = SteadyStatePlacement {
            nic_base: 0x6000_0008,
            ..relocated
        };
        assert!(unaligned.validate_basic().is_err());
        let overlapping = SteadyStatePlacement {
            content_base: 0x6000_0040,
            ..relocated
        };
        assert!(overlapping.validate_basic().is_err());
    });
}

#[test]
fn m2_rebased_image_reloc_gate_and_partial_check() {
    run_on_large_stack("m2-rebased-image-reloc-gate", || {
        use uws_ct_contracts::steady_state::verify_isr_standalone;
        use uws_ct_contracts::verify_no_reloc_touches_analysed_bytes;
        use uws_x86_ct::symbolic::domain::RegionKind;

        let (link_pe, _) = load_built_kernel();
        let (reloc_pe, reloc_symbols) = load_rebased_kernel(OVMF_REBASED_IMAGE_BASE);
        assert_eq!(reloc_pe.image_base, OVMF_REBASED_IMAGE_BASE);
        assert_ne!(reloc_pe.code_base, link_pe.code_base);
        assert_ne!(reloc_pe.rdata_base, link_pe.rdata_base);
        assert_eq!(reloc_pe.reloc_ranges.len(), link_pe.reloc_ranges.len());

        // Rebased standalone ISR + map-derived H-BOOT-1 placement must verify cleanly.
        verify_isr_standalone(&reloc_pe, &reloc_symbols)
            .expect("rebased uws_irq_eoi_isr standalone verification must pass");
        let placement = SteadyStatePlacement::from_kernel_map(&reloc_symbols)
            .expect("derive SteadyStatePlacement from rebased kernel map");
        assert!(
            placement.stack_top < reloc_pe.rdata_base || placement.stack_top > reloc_pe.code_base
        );

        let globals = collect_steady_state_globals(&reloc_symbols)
            .expect("collect steady-state globals at rebased image_base");
        let isr_cert =
            build_uws_irq_eoi_isr_cert(&reloc_pe, &reloc_symbols).expect("build rebased ISR cert");
        let run_network_rip =
            find_module_rip(&reloc_symbols, "run_network").expect("find rebased run_network");
        let (func_static_refs, indirect_branches) =
            compute_transitive_static_refs(&reloc_pe, &reloc_symbols, run_network_rip, &globals)
                .expect("compute rebased static refs");
        assert_eq!(indirect_branches, 0);

        let table = uws_ct_contracts::boundaries::build_for_kernel(
            &reloc_pe,
            &reloc_symbols,
            &globals,
            &func_static_refs,
            isr_cert.entry_rip,
            placement,
        )
        .expect("build rebased BoundaryContractTable");

        let root_res = verify_safety_run_network_root_with_table(
            &reloc_pe,
            &reloc_symbols,
            &globals,
            &table,
            &func_static_refs,
            &isr_cert,
            DEFAULT_STEADY_STATE_SENTINEL_RIP,
            DEFAULT_MODULE_DEADLINE_SECS,
            false,
        )
        .expect("rebased run_network root partial check must pass");
        assert!(root_res.2 > 0);

        let dns_res = verify_safety_module_with_table(
            &reloc_pe,
            &reloc_symbols,
            &table,
            &func_static_refs,
            &isr_cert,
            BoundaryModuleId::DnsResolveOnce,
            DEFAULT_MODULE_DEADLINE_SECS,
            false,
        )
        .expect("rebased DnsResolve partial check must pass");
        assert!(dns_res.blocks > 0);

        let mut dns_bundle = vec![dns_res.unit.root_cert];
        dns_bundle.extend(dns_res.unit.internal_callees.into_values());
        verify_no_reloc_touches_analysed_bytes(&reloc_pe, "M2-rebased-DnsResolve", &dns_bundle)
            .expect("real .reloc entries must not overlap rebased M2 code or folded .rdata");

        // Negative check 1: inject a relocation into `.text` -> .reloc gate must reject it.
        let mut pe_bad_text = reloc_pe.clone();
        pe_bad_text.reloc_ranges.push((run_network_rip, 8));
        assert!(
            verify_no_reloc_touches_analysed_bytes(&pe_bad_text, "M2-bad-text", &dns_bundle)
                .is_err(),
            ".reloc gate must reject relocation touching M2 .text"
        );

        // Negative check 2: find a concrete folded `ImageRdata` read (or `SecretRo` region) and
        // inject an overlapping relocation -> .reloc gate must reject it.
        let mut target_rdata_addr = None;
        'outer: for f in &dns_bundle {
            for b in &f.blocks {
                let extra_ft = match &b.term {
                    uws_ct_explorer::explorer::OwnedTermCert::Fallthrough { last_hint, .. } => {
                        Some(last_hint)
                    }
                    _ => None,
                };
                for hint in b.inst_hints.iter().chain(extra_ft) {
                    for mc in [hint.mem_src.as_ref(), hint.mem_dst.as_ref()]
                        .into_iter()
                        .flatten()
                    {
                        let reg = f.regions[mc.region_idx as usize];
                        if matches!(reg.kind, RegionKind::ImageRdata)
                            && let (Some(c_off), Some(&SymNode::Const(cb))) =
                                (mc.const_off, f.func_nodes.get(reg.base_node as usize))
                        {
                            target_rdata_addr = Some(cb + (c_off as u64));
                            break 'outer;
                        }
                    }
                }
            }
            for r in &f.regions {
                if r.kind == RegionKind::SecretRo
                    && let Some(&SymNode::Const(cb)) = f.func_nodes.get(r.base_node as usize)
                    && cb >= reloc_pe.rdata_base
                    && cb < reloc_pe.rdata_base + (reloc_pe.rdata.len() as u64)
                {
                    target_rdata_addr = Some(cb);
                    break 'outer;
                }
            }
        }
        let rdata_addr = target_rdata_addr
            .expect("expected folded ImageRdata read or SecretRo region in DnsResolve");
        let mut pe_bad_rdata = reloc_pe.clone();
        pe_bad_rdata.reloc_ranges.push((rdata_addr, 8));
        assert!(
            verify_no_reloc_touches_analysed_bytes(&pe_bad_rdata, "M2-bad-rdata", &dns_bundle)
                .is_err(),
            ".reloc gate must reject relocation overlapping folded M2 .rdata at {rdata_addr:#x}"
        );
    });
}

#[test]
#[ignore]
fn m2_compositional_full_check_rebased_image() {
    run_on_large_stack("m2-compositional-full-check-rebased", || {
        let (reloc_pe, reloc_symbols) = load_rebased_kernel(OVMF_REBASED_IMAGE_BASE);
        let timeout_env = std::env::var("M2_MODULE_TIMEOUT")
            .ok()
            .and_then(|v| v.parse::<u64>().ok());
        let verbose = std::env::var("M2_VERBOSE").is_ok();
        let t0 = Instant::now();
        let summary = verify_safety_compositional_on_pe_opts(
            &reloc_pe,
            &reloc_symbols,
            DEFAULT_STEADY_STATE_SENTINEL_RIP,
            timeout_env.unwrap_or(DEFAULT_MODULE_DEADLINE_SECS),
            verbose,
        )
        .expect("whole-image compositional M2 proof on OVMF-rebased image must pass check_m2_bundle and .reloc gate");
        assert_eq!(summary.indirect_branches, 0);
        assert!(summary.num_funcs >= 2);
        assert!(summary.unique_funcs >= 2);
        assert!(summary.total_blocks >= 2);
        assert!(summary.max_stack_bytes <= STEADY_STATE_STACK_BYTES);
        assert_eq!(
            summary.max_stack_bytes + summary.stack_headroom_bytes,
            STEADY_STATE_STACK_BYTES
        );
        assert!(summary.stack_headroom_bytes >= STEADY_STATE_MIN_STACK_HEADROOM_BYTES);
        println!(
            "m2_compositional_full_check_rebased_image (image_base={:#x}) PASS in {} ms: unique_funcs={}, funcs={}, blocks={}, insts={}, max_stack_bytes={}, headroom_bytes={}, run_network={:#x}, isr={:#x}, indirect_branches={}",
            reloc_pe.image_base,
            t0.elapsed().as_millis(),
            summary.unique_funcs,
            summary.num_funcs,
            summary.total_blocks,
            summary.total_insts,
            summary.max_stack_bytes,
            summary.stack_headroom_bytes,
            summary.run_network_rip,
            summary.isr_entry_rip,
            summary.indirect_branches,
        );
    });
}

#[test]
#[ignore]
fn m2_compositional_full_check_relocated_placement() {
    run_on_large_stack("m2-compositional-full-check-relocated", || {
        let (pe, symbols) = load_built_kernel();
        let relocated = SteadyStatePlacement {
            stack_top: 0x9000_0000,
            nic_base: 0x6000_0000,
            content_base: 0x6000_1000,
            mmio_notify_base: 0xfc00_0000,
            mmio_isr_base: 0xfc00_1000,
        };
        let timeout_env = std::env::var("M2_MODULE_TIMEOUT")
            .ok()
            .and_then(|v| v.parse::<u64>().ok());
        let verbose = std::env::var("M2_VERBOSE").is_ok();
        let t0 = Instant::now();
        let summary = verify_safety_compositional_on_pe_at(
            &pe,
            &symbols,
            DEFAULT_STEADY_STATE_SENTINEL_RIP,
            timeout_env.unwrap_or(DEFAULT_MODULE_DEADLINE_SECS),
            verbose,
            relocated,
        )
        .expect(
            "whole-image compositional M2 proof at relocated placement must pass check_m2_bundle",
        );
        assert_eq!(summary.indirect_branches, 0);
        assert!(summary.num_funcs >= 2);
        assert!(summary.unique_funcs >= 2);
        assert!(summary.total_blocks >= 2);
        assert!(summary.max_stack_bytes <= STEADY_STATE_STACK_BYTES);
        assert_eq!(
            summary.max_stack_bytes + summary.stack_headroom_bytes,
            STEADY_STATE_STACK_BYTES
        );
        assert!(summary.stack_headroom_bytes >= STEADY_STATE_MIN_STACK_HEADROOM_BYTES);
        println!(
            "m2_compositional_full_check_relocated_placement PASS in {} ms: unique_funcs={}, funcs={}, blocks={}, insts={}, max_stack_bytes={}, headroom_bytes={}, run_network={:#x}, isr={:#x}, indirect_branches={}",
            t0.elapsed().as_millis(),
            summary.unique_funcs,
            summary.num_funcs,
            summary.total_blocks,
            summary.total_insts,
            summary.max_stack_bytes,
            summary.stack_headroom_bytes,
            summary.run_network_rip,
            summary.isr_entry_rip,
            summary.indirect_branches,
        );
    });
}

#[test]
fn m2_certified_bundle_max_stack_bytes_multi_level_and_symbolic_fallback() {
    use uws_ct_explorer::explorer::{
        OwnedBlockCert, OwnedCallCert, OwnedEdgeCert, OwnedFuncCert, OwnedRetCert, OwnedTermCert,
    };
    use uws_x86_ct::symbolic::cert::Ud2Cert;
    use uws_x86_ct::symbolic::step::{InstCertHint, MemAccessCert, PubOpHint};

    let empty_core = SymCoreState {
        regs: [AbsByte::Const(0); 128],
        flags: SymFlags {
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Const(false),
            af: AbsFlag::Const(false),
            zf: AbsFlag::Const(false),
            sf: AbsFlag::Const(false),
            of: AbsFlag::Const(false),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
        rip: 0,
    };
    let mk_mem = |region_idx: u8, const_off: Option<u32>| MemAccessCert {
        base_node: None,
        index_node: None,
        raw_addr_node: 0,
        addr_node: 0,
        addr_eq_step: None,
        region_idx,
        const_off,
        off_node: 0,
        off_add_node: if const_off.is_none() && region_idx == 0 {
            1
        } else {
            0
        },
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: if const_off.is_none() && region_idx == 0 {
            Some(0)
        } else {
            None
        },
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let mk_hint_mem = |mc: MemAccessCert| InstCertHint {
        mem_dst: Some(mc),
        mem_src: None,
        op1_pub: None,
        op2_pub: None,
        op3_pub: None,
        res_node: None,
        res_hi_node: None,
        aux_node: None,
        aux_step: None,
        flag_nodes: [None; 6],
        st_promote: None,
    };
    let mk_edge = |target_block: u16| OwnedEdgeCert {
        target_block,
        var_subst: Vec::new(),
        node_map: Vec::new(),
        edge_hyps: Vec::new(),
        edge_hyp_sources: Vec::new(),
        edge_steps: Vec::new(),
        assumption_proofs: Vec::new(),
        reg_eq_steps: [None; 128],
        flag_eq_steps: [None; 8],
        ov_eq_steps: Vec::new(),
    };
    let mk_call = |callee_idx: u16, push_off: Option<u32>| {
        OwnedTermCert::Call(Box::new(OwnedCallCert {
            callee_idx,
            rsp_hint: PubOpHint {
                node: 0,
                eq_step: None,
            },
            new_rsp_raw_node: 0,
            new_rsp_node: 0,
            new_rsp_eq_step: None,
            push_mem: mk_mem(0, push_off),
            ret_addr_const_node: 0,
            ret_addr_eq_step: None,
            callee_var_subst: Vec::new(),
            callee_node_map: Vec::new(),
            callee_precond_proofs: Vec::new(),
            entry_reg_eq_steps: [None; 128],
            entry_flag_eq_steps: [None; 8],
            entry_ov_eq_steps: Vec::new(),
            region_binds: Vec::new(),
            exit_mem_transfers: Vec::new(),
            callee_exit_var_nodes: Vec::new(),
            callee_exit_node_map: Vec::new(),
            ret_edge: mk_edge(0),
            alt_ret: None,
        }))
    };
    let mk_ret = || {
        OwnedTermCert::Ret(Box::new(OwnedRetCert {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 0,
                eq_step: None,
            },
            ret_mem: mk_mem(1, Some(0)),
            ret_val_eq_step: None,
            new_rsp_raw_node: 0,
            new_rsp_node: 0,
            new_rsp_eq_step: None,
            exit_extra_var_subst: Vec::new(),
            exit_extra_node_map: Vec::new(),
            exit_postcond_proofs: Vec::new(),
            exit_reg_eq_steps: [None; 128],
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: Vec::new(),
        }))
    };
    let mk_blk = |inst_hints: Vec<InstCertHint>, term: OwnedTermCert| OwnedBlockCert {
        num_vars: 0,
        num_entry_vars: 0,
        num_entry_assumptions: 0,
        fresh_vars: Vec::new(),
        entry_node_len: 0,
        nodes: Vec::new(),
        assumptions: Vec::new(),
        entry_core: empty_core,
        entry_overrides: Vec::new(),
        steps: Vec::new(),
        inst_hints,
        term,
    };
    let mk_func = |name: &str, frame_len: u64, blocks: Vec<OwnedBlockCert>| OwnedFuncCert {
        name: name.to_string(),
        entry_rip: 0,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 0,
        num_exit_vars: 0,
        entry_func_node_len: 0,
        ret_addr_node: 0,
        func_nodes: vec![SymNode::Const(0), SymNode::Const(frame_len)],
        preconditions: Vec::new(),
        precond_steps: Vec::new(),
        postconditions: Vec::new(),
        regions: vec![MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 0,
            len_node: 1,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        }],
        region_invs: Vec::new(),
        entry_core: empty_core,
        entry_overrides: Vec::new(),
        exit_core: empty_core,
        exit_overrides: Vec::new(),
        alt_exit: None,
        blocks,
        uses_simd: false,
        block_entry_ymms: Vec::new(),
        exit_ymm: None,
    };

    let root = mk_func(
        "run_network",
        524_152,
        vec![
            mk_blk(
                vec![mk_hint_mem(mk_mem(0, Some(524_152 - 120)))],
                mk_call(1, Some(524_152 - 200)),
            ),
            mk_blk(Vec::new(), mk_call(2, Some(524_152 - 50))),
            mk_blk(
                Vec::new(),
                OwnedTermCert::Ud2Unreachable(Ud2Cert {
                    false_step: 0,
                    alt_step: None,
                }),
            ),
        ],
    );
    let mid = mk_func(
        "mid",
        4096,
        vec![mk_blk(
            vec![mk_hint_mem(mk_mem(0, Some(4096 - 300)))],
            mk_call(2, Some(4096 - 64)),
        )],
    );
    let leaf = mk_func(
        "leaf",
        1024,
        vec![mk_blk(
            vec![mk_hint_mem(mk_mem(0, Some(1024 - 512)))],
            mk_ret(),
        )],
    );
    let mut isr = mk_func("uws_irq_eoi_isr", 8, Vec::new());
    isr.isr_frame_region = Some(1);

    let bundle = vec![root, mid, leaf, isr];
    let (max_stack, path) =
        compute_certified_bundle_max_stack_bytes(&bundle, 3).expect("exact DAG stack");
    // 8 (root ret slot) + (200 + 64 + 512) + 56 (IRQ/ISR frame) = 840
    assert_eq!(max_stack, 8 + 200 + 64 + 512 + 56);
    assert_eq!(
        path,
        vec![
            ("run_network".to_string(), 200),
            ("mid".to_string(), 64),
            ("leaf".to_string(), 512),
        ]
    );

    // Conservative symbolic-offset fallback: `const_off: None` on StackFrame uses full `frame_len`.
    let mut sym_bundle = bundle.clone();
    sym_bundle[2].blocks[0]
        .inst_hints
        .push(mk_hint_mem(mk_mem(0, None)));
    let (sym_max_stack, sym_path) =
        compute_certified_bundle_max_stack_bytes(&sym_bundle, 3).expect("symbolic offset fallback");
    assert_eq!(sym_max_stack, 8 + 200 + 64 + 1024 + 56);
    assert_eq!(
        sym_path,
        vec![
            ("run_network".to_string(), 200),
            ("mid".to_string(), 64),
            ("leaf".to_string(), 1024),
        ]
    );

    // Cycle guard returns Err.
    let mut cyclic = bundle;
    cyclic[2].blocks[0].term = mk_call(1, Some(1024 - 8));
    let cyc_err =
        compute_certified_bundle_max_stack_bytes(&cyclic, 3).expect_err("cycle must fail");
    assert!(
        cyc_err.contains("cycle"),
        "unexpected cycle error: {cyc_err}"
    );
}
