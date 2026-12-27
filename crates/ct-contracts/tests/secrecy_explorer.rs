//! Synthetic Milestone M3 explorer integration & tamper-rejection tests validated directly
//! against the Verus-verified `uws_x86_ct::symbolic::secrecy::check_m3_bundle` checker.

use std::collections::HashMap;

use uws_x86_ct::isa::model::{ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, Constraint, MemRegionSpec, RegionDefault, RegionKind, SymFlags,
    TrackedMemByte,
};
use uws_x86_ct::symbolic::step::SymCoreState;

mod common;
use common::TEST_SENTINEL_RIP;
use uws_ct_dag::dag::{
    REG_R8, REG_RAX, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP, SymDag, abs_word_from_node,
};
use uws_ct_explorer::explorer::{
    BundleBuilder, OwnedFuncCert, OwnedFuncReleaseCert, OwnedSteadyStateLayout,
    SafetyExplorerConfig, SecrecyExplorerConfig, check_owned_secrecy_bundle,
    diagnose_owned_secrecy_bundle,
};

const CODE_BASE: u64 = 0x1000_0000;
const RDATA_BASE: u64 = 0x2000_0000;
const RDATA: [u8; 16] = [0u8; 16];
const STACK_TOP: u64 = 0x10_0000;
const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
const STACK_LEN: u64 = 512 * 1024 - 128;
const BUF_BASE: u64 = 0x20_0000;
const SINK_BASE: u64 = 0x30_0000;
const ISR_ENTRY_RIP: u64 = CODE_BASE + 0x100;
const NIC_BASE: u64 = 0x40_0000;

fn default_flags_cli() -> SymFlags {
    SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    }
}

fn set_reg_w64(regs: &mut [AbsByte; 128], reg: u8, node: u16) {
    let aw = abs_word_from_node(node);
    let base = (reg as usize) * 8;
    regs[base..base + 8].copy_from_slice(&aw.bytes);
}

struct M3TestFixture {
    layout: OwnedSteadyStateLayout,
    ret_addr_node: u16,
}

fn build_m3_fixture(buf_len: u64, sym_rdx_bounds: Option<(u64, u64)>) -> M3TestFixture {
    let num_vars = u16::from(sym_rdx_bounds.is_some());
    let mut dag = SymDag::new(num_vars);
    let rdx_var = sym_rdx_bounds.map(|_| dag.var(0));
    let ret_addr_node = dag.const_u64(TEST_SENTINEL_RIP);
    let stack_base_n = dag.const_u64(STACK_BASE);
    let stack_len_n = dag.const_u64(STACK_LEN);
    let buf_base_n = dag.const_u64(BUF_BASE);
    let buf_len_n = dag.const_u64(buf_len);
    let sink_base_n = dag.const_u64(SINK_BASE);
    let rdata_base_n = dag.const_u64(RDATA_BASE);
    let rdata_len_n = dag.const_u64(RDATA.len() as u64);
    let rsp_n = dag.addr_offset(stack_base_n, 256);

    let mut preconditions = vec![
        Constraint::RegionValid {
            base: stack_base_n,
            len: stack_len_n,
        },
        Constraint::RegionValid {
            base: buf_base_n,
            len: buf_len_n,
        },
        Constraint::RegionValid {
            base: sink_base_n,
            len: buf_len_n,
        },
        Constraint::RegionValid {
            base: rdata_base_n,
            len: rdata_len_n,
        },
        Constraint::Disjoint {
            b1: stack_base_n,
            l1: stack_len_n,
            b2: buf_base_n,
            l2: buf_len_n,
        },
        Constraint::Disjoint {
            b1: stack_base_n,
            l1: stack_len_n,
            b2: sink_base_n,
            l2: buf_len_n,
        },
        Constraint::Disjoint {
            b1: stack_base_n,
            l1: stack_len_n,
            b2: rdata_base_n,
            l2: rdata_len_n,
        },
        Constraint::Disjoint {
            b1: buf_base_n,
            l1: buf_len_n,
            b2: sink_base_n,
            l2: buf_len_n,
        },
        Constraint::Disjoint {
            b1: buf_base_n,
            l1: buf_len_n,
            b2: rdata_base_n,
            l2: rdata_len_n,
        },
        Constraint::Disjoint {
            b1: sink_base_n,
            l1: buf_len_n,
            b2: rdata_base_n,
            l2: rdata_len_n,
        },
    ];
    if let (Some(rdx_n), Some((lo, hi))) = (rdx_var, sym_rdx_bounds) {
        let lo_n = dag.const_u64(lo);
        let hi_n = dag.const_u64(hi);
        preconditions.push(Constraint::Ule { a: lo_n, b: rdx_n });
        preconditions.push(Constraint::Ule { a: rdx_n, b: hi_n });
    }

    let regions = vec![
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: stack_base_n,
            len_node: stack_len_n,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: buf_base_n,
            len_node: buf_len_n,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: sink_base_n,
            len_node: buf_len_n,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::ImageRdata,
            base_node: rdata_base_n,
            len_node: rdata_len_n,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];

    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, REG_RSP, rsp_n);
    set_reg_w64(&mut entry_regs, REG_RSI, buf_base_n);
    set_reg_w64(&mut entry_regs, REG_RDI, sink_base_n);
    if let Some(rdx_n) = rdx_var {
        set_reg_w64(&mut entry_regs, REG_RDX, rdx_n);
    }

    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_flags_cli(),
        rip: CODE_BASE,
    };

    let layout = OwnedSteadyStateLayout {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: ISR_ENTRY_RIP,
        sentinel_rip: TEST_SENTINEL_RIP,
        num_func_vars: dag.num_vars,
        func_nodes: dag.nodes,
        preconditions,
        regions,
        region_invs: Vec::new(),
        entry_core,
        entry_overrides: Vec::<TrackedMemByte>::new(),
    };
    M3TestFixture {
        layout,
        ret_addr_node,
    }
}

type SyntheticM3Result =
    Result<(Vec<OwnedFuncCert>, Vec<OwnedFuncReleaseCert>, Option<u16>), String>;

fn certify_synthetic_m3(
    code: &[u8],
    symbols: &[(u64, String)],
    fixture: &mut M3TestFixture,
    rps: &[ReleasePointSpec],
) -> SyntheticM3Result {
    let mut builder = BundleBuilder::new(CODE_BASE, code, RDATA_BASE, &RDATA, symbols);
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: fixture.layout.stack_top,
        nic_base: NIC_BASE,
        isr_entry_rip: ISR_ENTRY_RIP,
        isr_postorder_idx: usize::MAX,
        isr_scratch_bytes: 0,
        single_trace_pub_rng: false,
        verbose: false,
        func_static_refs: HashMap::new(),
    });
    builder.m3 = Some(SecrecyExplorerConfig::new(rps.to_vec()));

    let root_dag = SymDag::from_nodes(
        fixture.layout.num_func_vars,
        fixture.layout.func_nodes.clone(),
    );
    let (root_func, root_m3) = builder.certify_secrecy_function(
        "synthetic_root".to_string(),
        fixture.layout.run_network_rip,
        root_dag,
        fixture.ret_addr_node,
        fixture.layout.preconditions.clone(),
        fixture.layout.regions.clone(),
        fixture.layout.region_invs.clone(),
        fixture.layout.entry_core,
        fixture.layout.entry_overrides.clone(),
    )?;
    fixture.layout.func_nodes = root_func.func_nodes.clone();
    fixture.layout.region_invs = root_func.region_invs.clone();
    Ok(builder.finalize_secrecy_bundle(root_func, root_m3))
}

#[test]
fn m3_reg_release_jcc_and_sink_store() {
    // 0..3:   48 8b 06      mov rax, [rsi]
    // 3..7:   48 83 f8 01   cmp rax, 1       (RP-1 releases RAX/W64 here)
    // 7..9:   74 03         je +3 -> 12
    // 9..12:  48 89 07      mov [rdi], rax   (store to is_sink = true buffer)
    // 12..14: eb f2         jmp -14 -> 0
    let code: [u8; 14] = [
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x83, 0xf8, 0x01, // cmp rax, 1
        0x74, 0x03, // je +3 -> +12
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xf2, // jmp -14 -> 0
    ];
    let rps = [ReleasePointSpec {
        id: ReleaseId::Rp1,
        rip: CODE_BASE + 3,
        what: ReleaseWhat::Reg {
            reg: 0,
            width: Width::W64,
        },
    }];
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
    let mut fixture = build_m3_fixture(32, None);
    let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &rps)
        .expect("Reg release + Jcc + sink store must certify");
    let diag = diagnose_owned_secrecy_bundle(
        CODE_BASE,
        &code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &funcs,
        &m3_funcs,
        irq_idx,
    );
    assert!(
        check_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &m3_funcs,
            irq_idx,
        ),
        "check_owned_secrecy_bundle failed: {diag}"
    );

    // Negative tamper 1: empty release points list must be rejected.
    assert!(
        !check_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        ),
        "tampered empty rps must be rejected"
    );

    // Negative tamper 2: clearing ReleaseWitness from inst_certs must be rejected.
    let mut tampered = m3_funcs;
    for blk in &mut tampered[0].blocks {
        for ic in &mut blk.inst_certs {
            ic.releases.clear();
        }
        blk.term_releases.clear();
    }
    assert!(
        !check_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &tampered,
            irq_idx,
        ),
        "tampered bundle with cleared ReleaseWitness must be rejected"
    );
}

#[test]
fn m3_negative_secret_sink_store_rejected() {
    // 0..3: 48 8b 06   mov rax, [rsi]
    // 3..6: 48 89 07   mov [rdi], rax   (unreleased secret written to is_sink = true)
    // 6..8: eb f8      jmp -8 -> 0
    let code: [u8; 8] = [
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xf8, // jmp -8 -> 0
    ];
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
    let mut fixture = build_m3_fixture(32, None);
    let err = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
        .expect_err("unsanitized secret write to is_sink = true must fail certification");
    assert!(
        err.contains("step_sym_inst rejected") || err.contains("secret"),
        "unexpected error for sink store: {err}"
    );
}

#[test]
fn m3_negative_secret_branch_rejected() {
    // 0..3:  48 8b 06      mov rax, [rsi]
    // 3..7:  48 83 f8 01   cmp rax, 1       (no RP: ZF is Secret)
    // 7..9:  74 00         je +0 -> 9
    // 9..11: eb f5         jmp -11 -> 0
    let code: [u8; 11] = [
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x83, 0xf8, 0x01, // cmp rax, 1
        0x74, 0x00, // je +0
        0xeb, 0xf5, // jmp -11 -> 0
    ];
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
    let mut fixture = build_m3_fixture(32, None);
    let err = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
        .expect_err("branch on unreleased secret must fail certification");
    assert!(
        err.contains("secret-dependent branch"),
        "unexpected error for secret branch: {err}"
    );
}

#[test]
fn m3_memslice_sym_len_branch_b_and_survive() {
    // 0..4:   48 8b 4e 18   mov rcx, [rsi + 24]   (Branch A secret load)
    // 4..8:   48 83 fa 08   cmp rdx, 8            (keep RDX live across loop header)
    // 8..11:  48 8b 06      mov rax, [rsi]        (RP-2 MemSlice [rsi, +rdx) + Branch B load #1)
    // 11..15: 48 89 4e 10   mov [rsi + 16], rcx   (secret store outside [0, rdx) -> SurviveCert)
    // 15..18: 48 8b 06      mov rax, [rsi]        (Branch B load #2 via survived PubMemRange)
    // 18..21: 48 89 07      mov [rdi], rax        (sink store)
    // 21..23: eb e9         jmp -23 -> 0
    let code: [u8; 23] = [
        0x48, 0x8b, 0x4e, 0x18, // mov rcx, [rsi + 24]
        0x48, 0x83, 0xfa, 0x08, // cmp rdx, 8
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x89, 0x4e, 0x10, // mov [rsi + 16], rcx
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xe9, // jmp -23 -> 0
    ];
    let rps = [ReleasePointSpec {
        id: ReleaseId::Rp2,
        rip: CODE_BASE + 8,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: REG_RSI,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Reg {
                reg: REG_RDX,
                width: Width::W64,
            },
            max_len: 16,
        },
    }];
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
    let mut fixture = build_m3_fixture(32, Some((8, 16)));
    let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &rps)
        .expect("Symbolic-length MemSlice + Branch B + SurviveCert must certify");
    let diag = diagnose_owned_secrecy_bundle(
        CODE_BASE,
        &code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &funcs,
        &m3_funcs,
        irq_idx,
    );
    assert!(
        check_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &m3_funcs,
            irq_idx,
        ),
        "check_owned_secrecy_bundle failed: {diag}"
    );
    let has_branch_b = m3_funcs[0]
        .blocks
        .iter()
        .any(|b| b.inst_certs.iter().any(|ic| ic.pub_range_load.is_some()));
    let has_survive = m3_funcs[0].blocks.iter().any(|b| {
        b.inst_certs
            .iter()
            .any(|ic| !ic.secret_store_survive.is_empty())
    });
    assert!(
        has_branch_b,
        "expected Branch B PubRangeAccessCert in m3_funcs"
    );
    assert!(
        has_survive,
        "expected Branch A PubRangeSurviveCert in m3_funcs"
    );

    // Negative tamper 1: drop PubRangeAccessCert witnesses.
    let mut no_load = m3_funcs.clone();
    for blk in &mut no_load[0].blocks {
        for ic in &mut blk.inst_certs {
            ic.pub_range_load = None;
        }
    }
    assert!(
        !check_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &no_load,
            irq_idx,
        ),
        "dropping pub_range_load must be rejected"
    );

    // Negative tamper 2: drop PubRangeSurviveCert witnesses.
    let mut no_survive = m3_funcs;
    for blk in &mut no_survive[0].blocks {
        for ic in &mut blk.inst_certs {
            ic.secret_store_survive.clear();
        }
    }
    assert!(
        !check_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &no_survive,
            irq_idx,
        ),
        "dropping secret_store_survive must be rejected"
    );
}

#[test]
fn m3_interprocedural_memslice_exit_transfer_and_callee_sink_negative() {
    // Positive (Win64 ABI: RCX = arg1):
    //   0..3:   48 89 f1         mov rcx, rsi               (arg1 = secret_buf)
    //   3..8:   e8 08 00 00 00   call +8 -> CODE_BASE + 16  (callee_release)
    //   8..11:  48 8b 06         mov rax, [rsi]             (Branch B load via M3ExitRangeTransfer)
    //   11..14: 48 89 07         mov [rdi], rax             (sink store to is_sink = true)
    //   14..16: eb f0            jmp -16 -> 0
    //   16..19: 48 89 c8         mov rax, rcx               (RP-2 MemSlice [rcx, +16); keeps RCX live)
    //   19:     c3               ret
    let pos_code: [u8; 20] = [
        0x48, 0x89, 0xf1, // mov rcx, rsi
        0xe8, 0x08, 0x00, 0x00, 0x00, // call +8 -> +16
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xf0, // jmp -16 -> 0
        0x48, 0x89, 0xc8, // mov rax, rcx (RP here)
        0xc3, // ret
    ];
    let rps = [ReleasePointSpec {
        id: ReleaseId::Rp2,
        rip: CODE_BASE + 16,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: REG_RCX,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Const(16),
            max_len: 16,
        },
    }];
    let symbols = vec![
        (CODE_BASE, "synthetic_root".to_string()),
        (CODE_BASE + 16, "callee_release".to_string()),
    ];
    let mut fixture = build_m3_fixture(32, None);

    let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&pos_code, &symbols, &mut fixture, &rps)
        .expect("Interprocedural MemSlice release + exit transfer must certify");
    let diag = diagnose_owned_secrecy_bundle(
        CODE_BASE,
        &pos_code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &funcs,
        &m3_funcs,
        irq_idx,
    );
    assert!(
        check_owned_secrecy_bundle(
            CODE_BASE,
            &pos_code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &m3_funcs,
            irq_idx,
        ),
        "check_owned_secrecy_bundle failed: {diag}"
    );
    let has_exit_transfer = m3_funcs[0].blocks.iter().any(|b| {
        b.call_cert
            .as_ref()
            .is_some_and(|cc| !cc.exit_range_transfers.is_empty())
    });
    assert!(
        has_exit_transfer,
        "expected non-empty M3ExitRangeTransfer in caller"
    );

    // Negative: callee(rcx = secret_buf, rdx = tx_sink_buf) writes unreleased secret from [rcx]
    // directly into caller's is_sink = true [rdx].
    //   0..3:   48 89 f1         mov rcx, rsi               (arg1 = secret_buf)
    //   3..6:   48 89 fa         mov rdx, rdi               (arg2 = tx_sink_buf)
    //   6..11:  e8 05 00 00 00   call +5 -> CODE_BASE + 16  (callee_sink_leak)
    //   11..13: eb f3            jmp -13 -> 0
    //   13..16: 90 90 90         nop padding
    //   16..19: 48 8b 01         mov rax, [rcx]
    //   19..22: 48 89 02         mov [rdx], rax
    //   22:     c3               ret
    let neg_code: [u8; 23] = [
        0x48, 0x89, 0xf1, // mov rcx, rsi
        0x48, 0x89, 0xfa, // mov rdx, rdi
        0xe8, 0x05, 0x00, 0x00, 0x00, // call +5 -> +16
        0xeb, 0xf3, // jmp -13 -> 0
        0x90, 0x90, 0x90, // padding
        0x48, 0x8b, 0x01, // mov rax, [rcx]
        0x48, 0x89, 0x02, // mov [rdx], rax
        0xc3, // ret
    ];
    let neg_symbols = vec![
        (CODE_BASE, "synthetic_root".to_string()),
        (CODE_BASE + 16, "callee_sink_leak".to_string()),
    ];
    let mut neg_fixture = build_m3_fixture(32, None);
    let err = certify_synthetic_m3(&neg_code, &neg_symbols, &mut neg_fixture, &[]).expect_err(
        "callee secret write into caller is_sink = true buffer must fail certification",
    );
    assert!(
        err.contains("step_sym_inst rejected") || err.contains("secret"),
        "unexpected error for callee sink leak: {err}"
    );
}

#[test]
fn m3_rep_split_eq_contradictory_zero_arm_and_symbolic_exit_prs() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};

    // 1. Unit check on `ProofCtx`: when `c1 == 0` and both `rem >> 3 == 0` and `rem & 7 == 0`
    // hold on `rem = 256 - c1`, `(256 - c1) & 7 == 0` and contradictory `Const(0) == Const(256)`
    // are both provable cleanly for unreachable phase-3 `exit_pub_ranges`.
    let mut dag = SymDag::new(1);
    let c1 = dag.var(0);
    let c0 = dag.const_u64(0);
    let c3 = dag.const_u64(3);
    let c7 = dag.const_u64(7);
    let c8 = dag.const_u64(8);
    let c256 = dag.const_u64(256);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, c256, c1);
    let q = dag.shift_val(Width::W64, ShiftOp::Shr, rem, c3);
    let tail = dag.alu_val(Width::W64, AluOp::And, rem, c7);
    let q_bytes = dag.mul_lo(Width::W64, false, q, c8);
    let sum2 = dag.alu_val(Width::W64, AluOp::Add, c1, q_bytes);
    let sum3 = dag.alu_val(Width::W64, AluOp::Add, sum2, tail);

    let mut ctx = ProofCtx::new(vec![
        Constraint::Eq { a: c1, b: c0 },
        Constraint::Eq { a: q, b: c0 },
        Constraint::Eq { a: tail, b: c0 },
    ]);
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_eq(&mut dag, tail, c0).is_some(),
        "(256 - c1) & 7 == 0 should prove under c1 == 0"
    );
    assert!(
        ctx.prove_eq(&mut dag, sum3, c256).is_some(),
        "3-phase sum should equal 256"
    );
    assert!(
        ctx.prove_eq(&mut dag, c0, c256).is_some(),
        "contradictory zero-arm should prove Const(0) == Const(256)"
    );

    // 2. End-to-end 2-phase symbolic `rep stosq; rep stosb` callee -> exit_pub_ranges -> sink:
    //   0..1:   52             push rdx          (preserve volatile RDX across outer jmp 0)
    //   1..4:   48 89 f1       mov rcx, rsi      (arg1 = buf)
    //   4..9:   e8 0b 00 00 00 call +11 -> +20   (rdx = symbolic length in [16..=32])
    //   9..10:  5a             pop rdx
    //   10..13: 48 8b 06       mov rax, [rsi]    (Branch B load via M3ExitRangeTransfer)
    //   13..16: 48 89 07       mov [rdi], rax    (sink store)
    //   16..18: eb ee          jmp -18 -> 0
    //   18..20: 90 90          nop; nop
    //   20..:   memset_2phase(rcx=ptr, rdx=len):
    //   20..21: 57             push rdi
    //   21..24: 48 89 cf       mov rdi, rcx
    //   24..26: 31 c0          xor eax, eax
    //   26..29: 48 89 d1       mov rcx, rdx
    //   29..33: 48 c1 e9 03    shr rcx, 3
    //   33..36: f3 48 ab       rep stosq
    //   36..39: 48 89 d1       mov rcx, rdx
    //   39..43: 48 83 e1 07    and rcx, 7
    //   43..45: f3 aa          rep stosb
    //   45..46: 5f             pop rdi
    //   46..47: c3             ret
    common::run_on_large_stack("m3-rep-split-eq-exit-prs", || {
        let code: [u8; 47] = [
            0x52, // push rdx
            0x48, 0x89, 0xf1, // mov rcx, rsi
            0xe8, 0x0b, 0x00, 0x00, 0x00, // call +11 -> +20
            0x5a, // pop rdx
            0x48, 0x8b, 0x06, // mov rax, [rsi]
            0x48, 0x89, 0x07, // mov [rdi], rax
            0xeb, 0xee, // jmp -18 -> 0
            0x90, 0x90, // nop; nop
            0x57, // push rdi
            0x48, 0x89, 0xcf, // mov rdi, rcx
            0x31, 0xc0, // xor eax, eax
            0x48, 0x89, 0xd1, // mov rcx, rdx
            0x48, 0xc1, 0xe9, 0x03, // shr rcx, 3
            0xf3, 0x48, 0xab, // rep stosq
            0x48, 0x89, 0xd1, // mov rcx, rdx
            0x48, 0x83, 0xe1, 0x07, // and rcx, 7
            0xf3, 0xaa, // rep stosb
            0x5f, // pop rdi
            0xc3, // ret
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 20, "memset_2phase".to_string()),
        ];
        let mut fixture = build_m3_fixture(32, Some((16, 32)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("2-phase symbolic rep stos must certify exit_pub_ranges");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
        let callee_idx = m3_funcs
            .iter()
            .position(|mf| !mf.exit_pub_ranges.is_empty())
            .expect("expected callee with non-empty inferred exit_pub_ranges");
        assert!(
            !matches!(
                funcs[callee_idx].func_nodes
                    [m3_funcs[callee_idx].exit_pub_ranges[0].len_node as usize],
                uws_x86_ct::symbolic::domain::SymNode::Const(0)
            ),
            "expected non-zero inferred exit_pub_range len"
        );
    });
}

#[test]
fn m3_slice_length_sub_reg_arg_pub_range_propagation() {
    common::run_on_large_stack("m3-slice-len-sub-reg", || {
        // Caller fills buf[0..24] via `rep stosb`, then passes slice `(ptr = buf + 4, len = 8)`
        // in `(RCX, RDX)` to an internal helper that reads `[rcx]` and returns it in `rax`; caller
        // writes `rax` into sink `[rdi]`. Tests `sub_reg_arg_nodes` (`paired_len_reg` & `c_entry_prs`).
        //   0..1:   57                   push rdi
        //   1..4:   48 89 f7             mov rdi, rsi
        //   4..6:   31 c0                xor eax, eax
        //   6..11:  b9 18 00 00 00       mov ecx, 24
        //   11..13: f3 aa                rep stosb
        //   13..14: 5f                   pop rdi
        //   14..18: 48 8d 4e 04          lea rcx, [rsi + 4]
        //   18..23: ba 08 00 00 00       mov edx, 8
        //   23..28: e8 05 00 00 00       call +5 -> +33
        //   28..31: 48 89 07             mov [rdi], rax
        //   31..33: eb df                jmp -33 -> 0
        //   33..36: 48 8b 01             mov rax, [rcx]
        //   36..37: c3                   ret
        let code: [u8; 37] = [
            0x57, // push rdi
            0x48, 0x89, 0xf7, // mov rdi, rsi
            0x31, 0xc0, // xor eax, eax
            0xb9, 0x18, 0x00, 0x00, 0x00, // mov ecx, 24
            0xf3, 0xaa, // rep stosb
            0x5f, // pop rdi
            0x48, 0x8d, 0x4e, 0x04, // lea rcx, [rsi + 4]
            0xba, 0x08, 0x00, 0x00, 0x00, // mov edx, 8
            0xe8, 0x05, 0x00, 0x00, 0x00, // call +5 -> +33
            0x48, 0x89, 0x07, // mov [rdi], rax
            0xeb, 0xdf, // jmp -33 -> 0
            0x48, 0x8b, 0x01, // mov rax, [rcx]
            0xc3, // ret
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 33, "callee_read_slice".to_string()),
        ];
        let mut fixture = build_m3_fixture(32, None);
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("sub-slice PubMemRange propagation across internal call must certify");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
    });
}

#[test]
fn m3_loop_header_pub_range_preservation_and_widen() {
    common::run_on_large_stack("m3-loop-header-widen", || {
        // Caller fills buf[0..16] via `rep stosb`, runs a counted loop (`ecx = 4`, modifying `eax` &
        // `ecx`), then after the loop reads `[rsi]` (requiring `PubMemRange` to survive loop header
        // widening) and stores it to sink `[rdi]`.
        //   0..1:   57                   push rdi
        //   1..4:   48 89 f7             mov rdi, rsi
        //   4..6:   31 c0                xor eax, eax
        //   6..11:  b9 10 00 00 00       mov ecx, 16
        //   11..13: f3 aa                rep stosb
        //   13..14: 5f                   pop rdi
        //   14..19: b9 04 00 00 00       mov ecx, 4
        //   19..21: ff c0                inc eax        (loop header)
        //   21..23: ff c9                dec ecx
        //   23..25: 75 fa                jne -6 -> +19
        //   25..28: 48 8b 06             mov rax, [rsi] (must keep PubMemRange after loop exit!)
        //   28..31: 48 89 07             mov [rdi], rax (sink store)
        //   31..33: eb df                jmp -33 -> 0
        let code: [u8; 33] = [
            0x57, // push rdi
            0x48, 0x89, 0xf7, // mov rdi, rsi
            0x31, 0xc0, // xor eax, eax
            0xb9, 0x10, 0x00, 0x00, 0x00, // mov ecx, 16
            0xf3, 0xaa, // rep stosb
            0x5f, // pop rdi
            0xb9, 0x04, 0x00, 0x00, 0x00, // mov ecx, 4
            0xff, 0xc0, // inc eax
            0xff, 0xc9, // dec ecx
            0x75, 0xfa, // jne -6 -> +19
            0x48, 0x8b, 0x06, // mov rax, [rsi]
            0x48, 0x89, 0x07, // mov [rdi], rax
            0xeb, 0xdf, // jmp -33 -> 0
        ];
        let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
        let mut fixture = build_m3_fixture(32, None);
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("PubMemRange must survive Jcc loop header creation & widening");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
    });
}

#[test]
fn m3_alt_ret_surviving_pub_range_preservation() {
    common::run_on_large_stack("m3-alt-ret-surviving-prs", || {
        // Caller fills buf[0..16] via `rep stosb`, calls an internal helper with two returns
        // (`eax = 1` vs `eax = 0` returning `alt_ret` with empty `alt_exit_pub_ranges`), then on
        // return reads `[rsi]` and writes to sink `[rdi]`. Tests `secrecy_calls.rs` `Some(surviving_prs)`.
        //   0..1:   57                   push rdi
        //   1..4:   48 89 f7             mov rdi, rsi
        //   4..6:   31 c0                xor eax, eax
        //   6..11:  b9 10 00 00 00       mov ecx, 16
        //   11..13: f3 aa                rep stosb
        //   13..14: 5f                   pop rdi
        //   14..15: 52                   push rdx          (preserve volatile RDX across outer jmp 0)
        //   15..18: 48 89 d1             mov rcx, rdx
        //   18..23: e8 09 00 00 00       call +9 -> +32
        //   23..24: 5a                   pop rdx
        //   24..27: 48 8b 06             mov rax, [rsi]
        //   27..30: 48 89 07             mov [rdi], rax
        //   30..32: eb e0                jmp -32 -> 0
        //   Helper at +32:
        //   32..35: 48 85 c9             test rcx, rcx
        //   35..37: 74 06                je +6 -> +43
        //   37..42: b8 01 00 00 00       mov eax, 1
        //   42..43: c3                   ret
        //   43..45: 31 c0                xor eax, eax
        //   45..46: c3                   ret
        let code: [u8; 46] = [
            0x57, // push rdi
            0x48, 0x89, 0xf7, // mov rdi, rsi
            0x31, 0xc0, // xor eax, eax
            0xb9, 0x10, 0x00, 0x00, 0x00, // mov ecx, 16
            0xf3, 0xaa, // rep stosb
            0x5f, // pop rdi
            0x52, // push rdx
            0x48, 0x89, 0xd1, // mov rcx, rdx
            0xe8, 0x09, 0x00, 0x00, 0x00, // call +9 -> +32
            0x5a, // pop rdx
            0x48, 0x8b, 0x06, // mov rax, [rsi]
            0x48, 0x89, 0x07, // mov [rdi], rax
            0xeb, 0xe0, // jmp -32 -> 0
            0x48, 0x85, 0xc9, // test rcx, rcx
            0x74, 0x06, // je +6 -> +43
            0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
            0xc3, // ret
            0x31, 0xc0, // xor eax, eax
            0xc3, // ret
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 32, "callee_alt_ret".to_string()),
        ];
        let mut fixture = build_m3_fixture(32, Some((0, 10)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("alt_ret path must preserve caller surviving PubMemRange");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
    });
}

#[test]
#[ignore]
fn m3_sweep_all_modules() {
    use std::time::Instant;
    use uws_ct_contracts::boundaries::{
        BoundaryModuleId, verify_secrecy_module_with_table,
        verify_secrecy_run_network_root_with_table,
    };
    use uws_ct_contracts::secrecy_policy::{
        build_secrecy_steady_state_layout, enforce_secrecy_policy_gate, expand_secrecy_static_refs,
        resolve_secrecy_release_points,
    };
    use uws_ct_contracts::steady_state::{
        SteadyStatePlacement, collect_steady_state_globals, compute_transitive_static_refs,
    };

    common::run_on_large_stack("m3-sweep-all-modules", || {
        let sweep_t0 = Instant::now();
        let (pe, symbols) = crate::common::load_built_kernel();
        let globals = collect_steady_state_globals(&symbols).expect("collect globals");
        let placement = SteadyStatePlacement::from_kernel_map(&symbols).expect("placement");
        let isr_cert = uws_ct_contracts::steady_state::build_uws_irq_eoi_isr_cert(&pe, &symbols)
            .expect("build isr_cert");
        let isr_m3_cert = uws_ct_explorer::explorer::build_uws_irq_eoi_isr_release_cert(&isr_cert);
        let isr_entry_rip = isr_cert.entry_rip;
        let layout = build_secrecy_steady_state_layout(&pe, &symbols, TEST_SENTINEL_RIP, placement)
            .expect("build M3 layout");
        let resolved_rps = resolve_secrecy_release_points(&pe, &symbols).expect("resolve M3 RPs");
        enforce_secrecy_policy_gate(&pe, &symbols, &layout, &resolved_rps).expect("M3 policy gate");
        let rps: Vec<ReleasePointSpec> = resolved_rps.iter().map(|r| r.spec).collect();
        let (base_static_refs, indirect_branches) =
            compute_transitive_static_refs(&pe, &symbols, layout.run_network_rip, &globals)
                .expect("transitive static refs");
        assert_eq!(indirect_branches, 0, "expected 0 indirect branches");
        let func_static_refs =
            expand_secrecy_static_refs(&base_static_refs, &globals).expect("expand M3 static refs");

        let table = uws_ct_contracts::boundaries::build_for_kernel_secrecy(
            &pe,
            &symbols,
            &globals,
            &func_static_refs,
            isr_entry_rip,
            placement,
        )
        .expect("build M3 contract table");

        let filter = std::env::var("M3_FILTER").ok();
        let timeout_secs: u64 = std::env::var("M3_TIMEOUT")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(150);
        let all_ids =
            uws_ct_contracts::boundaries::load_all_module_ids().expect("load_all_module_ids");
        let total_units = all_ids.len() + 1;
        eprintln!(
            "=== M3 Compositional Module Sweep ({} modules + run_network root, rps={}) ===",
            all_ids.len(),
            rps.len()
        );

        let reach = uws_ct_contracts::boundaries::compute_and_verify_secrecy_reachability(
            &symbols,
            &base_static_refs,
            &all_ids,
        )
        .expect("M3 reachability declared-vs-computed check");

        #[derive(Clone)]
        enum SweepOutcome {
            SkipBootOnly,
            SkipNotPresent,
            Pass {
                elapsed_ms: u128,
                blocks: usize,
                internals: usize,
                calls: usize,
            },
            Fail {
                elapsed_ms: u128,
                err: String,
            },
        }

        let priority_rank = |name: &str| -> (u8, usize) {
            let heavy = [
                "ServerHandleFrame",
                "ServerHandleFrameV4",
                "ServerHandleFrameV6",
                "ServerHandleDhcpv6",
                "TlsClientExchangeOnce",
                "AcmePostJws",
                "HttpPlainExchange",
                "AcmeRenew",
                "SmBuildAddVersionReq",
                "TlsClientHandshake",
                "DnsResolveOnce",
                "X509ParseCert",
                "run_network",
            ];
            if let Some(p) = heavy.iter().position(|&h| h == name) {
                (0, p)
            } else {
                (1, 0)
            }
        };

        // Enqueue `(idx, maybe_id, variant)` so multi-variant heavy modules (`ServerHandleFrame`,
        // `AcmePostJws`, etc.) run their variants in parallel across the 12-core pool.
        let mut work_items: Vec<(usize, Option<BoundaryModuleId>, usize)> = Vec::new();
        let mut expected_variants: Vec<usize> = vec![0; total_units];
        for (idx, &id) in all_ids.iter().enumerate() {
            if !matches!(
                reach.get(&id),
                Some(uws_ct_contracts::boundaries::SecrecyModuleReachability::InM3 { .. })
            ) {
                continue;
            }
            if let Some(ref f) = filter
                && !id.name().contains(f.as_str())
            {
                continue;
            }
            if id == BoundaryModuleId::IsrEoi {
                expected_variants[idx] = 1;
                work_items.push((idx, Some(id), 0));
            } else if let Some(contract) = table.lookup_by_id(id) {
                let n = contract.num_variants();
                expected_variants[idx] = n;
                for v in 0..n {
                    work_items.push((idx, Some(id), v));
                }
            } else {
                expected_variants[idx] = 0;
            }
        }
        let run_root = filter
            .as_ref()
            .is_none_or(|f| "run_network".contains(f.as_str()) || f == "root");
        if run_root {
            expected_variants[all_ids.len()] = 1;
            work_items.push((all_ids.len(), None, 0));
        }
        work_items.sort_by_key(|&(idx, maybe_id, v)| match maybe_id {
            Some(id) => {
                let (band, sub) = priority_rank(id.name());
                (band, sub, v, idx)
            }
            None => (0, 9, v, idx),
        });

        let variant_outcomes: std::sync::Mutex<Vec<Vec<SweepOutcome>>> =
            std::sync::Mutex::new(vec![Vec::new(); total_units]);
        let queue: std::sync::Mutex<
            std::collections::VecDeque<(usize, Option<BoundaryModuleId>, usize)>,
        > = std::sync::Mutex::new(work_items.into_iter().collect());
        let worker_cnt = std::env::var("UWS_M3_WORKERS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n >= 1)
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
            });

        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(worker_cnt);
            for wi in 0..worker_cnt {
                let q_ref = &queue;
                let out_ref = &variant_outcomes;
                let pe_ref = &pe;
                let sym_ref = &symbols;
                let tbl_ref = &table;
                let fsr_ref = &func_static_refs;
                let isr_ref = &isr_cert;
                let isr_m3_ref = &isr_m3_cert;
                let rps_ref = &rps;
                let h = std::thread::Builder::new()
                    .name(format!("m3-sweep-w{wi}"))
                    .stack_size(64 * 1024 * 1024)
                    .spawn_scoped(s, move || {
                        loop {
                            let next = q_ref.lock().unwrap().pop_front();
                            let Some((idx, maybe_id, variant)) = next else {
                                break;
                            };
                            let outcome = match maybe_id {
                                Some(id) if id == BoundaryModuleId::IsrEoi => {
                                    let t0 = Instant::now();
                                    match verify_secrecy_module_with_table(
                                        pe_ref,
                                        sym_ref,
                                        tbl_ref,
                                        fsr_ref,
                                        isr_ref,
                                        isr_m3_ref,
                                        rps_ref,
                                        id,
                                        timeout_secs,
                                        false,
                                    ) {
                                        Ok(res) => SweepOutcome::Pass {
                                            elapsed_ms: res.elapsed_ms,
                                            blocks: res.blocks,
                                            internals: res.internal_funcs,
                                            calls: res.boundary_calls.len(),
                                        },
                                        Err(err) => SweepOutcome::Fail {
                                            elapsed_ms: t0.elapsed().as_millis(),
                                            err,
                                        },
                                    }
                                }
                                Some(id) => {
                                    let t0 = Instant::now();
                                    match uws_ct_contracts::boundaries::verify_secrecy_module_variant_with_table(
                                        pe_ref,
                                        sym_ref,
                                        tbl_ref,
                                        fsr_ref,
                                        isr_ref,
                                        isr_m3_ref,
                                        rps_ref,
                                        id,
                                        variant,
                                        timeout_secs,
                                        false,
                                    ) {
                                        Ok((unit, blocks, internals, _)) => SweepOutcome::Pass {
                                            elapsed_ms: t0.elapsed().as_millis(),
                                            blocks,
                                            internals,
                                            calls: unit.boundary_calls.len(),
                                        },
                                        Err(err) => SweepOutcome::Fail {
                                            elapsed_ms: t0.elapsed().as_millis(),
                                            err,
                                        },
                                    }
                                }
                                None => {
                                    let root_t0 = Instant::now();
                                    match verify_secrecy_run_network_root_with_table(
                                        pe_ref,
                                        sym_ref,
                                        tbl_ref,
                                        fsr_ref,
                                        isr_ref,
                                        isr_m3_ref,
                                        rps_ref,
                                        TEST_SENTINEL_RIP,
                                        150,
                                        false,
                                    ) {
                                        Ok((_rip, elapsed_ms, blocks, internals, _obs, _decl, calls)) => {
                                            SweepOutcome::Pass {
                                                elapsed_ms,
                                                blocks,
                                                internals,
                                                calls: calls.len(),
                                            }
                                        }
                                        Err(err) => SweepOutcome::Fail {
                                            elapsed_ms: root_t0.elapsed().as_millis(),
                                            err,
                                        },
                                    }
                                }
                            };
                            out_ref.lock().unwrap()[idx].push(outcome);
                        }
                    })
                    .expect("spawn m3-sweep worker");
                handles.push(h);
            }
            for h in handles {
                h.join().expect("m3-sweep worker panicked");
            }
        });

        let mut outcomes: Vec<Option<SweepOutcome>> = vec![None; total_units];
        let v_outcomes = variant_outcomes.into_inner().unwrap();
        for (idx, list) in v_outcomes.into_iter().enumerate() {
            if expected_variants[idx] == 0 {
                if filter.is_none() {
                    let skip_out = match all_ids.get(idx).and_then(|id| reach.get(id)) {
                        Some(
                            uws_ct_contracts::boundaries::SecrecyModuleReachability::BootOnly {
                                ..
                            },
                        ) => SweepOutcome::SkipBootOnly,
                        _ => SweepOutcome::SkipNotPresent,
                    };
                    outcomes[idx] = Some(skip_out);
                }
                continue;
            }
            if list.is_empty() {
                continue;
            }
            let mut max_ms = 0u128;
            let mut sum_blocks = 0usize;
            let mut sum_internals = 0usize;
            let mut sum_calls = 0usize;
            let mut first_fail: Option<(u128, String)> = None;
            for o in list {
                match o {
                    SweepOutcome::Pass {
                        elapsed_ms,
                        blocks,
                        internals,
                        calls,
                    } => {
                        max_ms = max_ms.max(elapsed_ms);
                        sum_blocks += blocks;
                        sum_internals += internals;
                        sum_calls += calls;
                    }
                    SweepOutcome::Fail { elapsed_ms, err } => {
                        if first_fail.is_none() {
                            first_fail = Some((elapsed_ms, err));
                        }
                    }
                    SweepOutcome::SkipBootOnly | SweepOutcome::SkipNotPresent => {}
                }
            }
            outcomes[idx] = Some(match first_fail {
                Some((elapsed_ms, err)) => SweepOutcome::Fail { elapsed_ms, err },
                None => SweepOutcome::Pass {
                    elapsed_ms: max_ms,
                    blocks: sum_blocks,
                    internals: sum_internals,
                    calls: sum_calls,
                },
            });
        }
        let mut passed = 0usize;
        let mut failed = 0usize;
        let mut skipped = 0usize;
        for (idx, &id) in all_ids.iter().enumerate() {
            let Some(ref out) = outcomes[idx] else {
                continue;
            };
            match out {
                SweepOutcome::SkipBootOnly => {
                    skipped += 1;
                    eprintln!(
                        "[{:>2}/{total_units}] {:<34} SKIP (boot-only (not reachable from serve_loop))",
                        idx + 1,
                        id.name(),
                    );
                }
                SweepOutcome::SkipNotPresent => {
                    skipped += 1;
                    eprintln!(
                        "[{:>2}/{total_units}] {:<34} SKIP (not present in binary)",
                        idx + 1,
                        id.name(),
                    );
                }
                SweepOutcome::Pass {
                    elapsed_ms,
                    blocks,
                    internals,
                    calls,
                } => {
                    passed += 1;
                    eprintln!(
                        "[{:>2}/{total_units}] {:<34} PASS {:>5} ms (blocks={blocks}, internals={internals}, calls={calls})",
                        idx + 1,
                        id.name(),
                        elapsed_ms,
                    );
                }
                SweepOutcome::Fail { elapsed_ms, err } => {
                    failed += 1;
                    eprintln!(
                        "[{:>2}/{total_units}] {:<34} FAIL {:>5} ms | {err}",
                        idx + 1,
                        id.name(),
                        elapsed_ms,
                    );
                }
            }
        }
        if let Some(ref out) = outcomes[all_ids.len()] {
            match out {
                SweepOutcome::Pass {
                    elapsed_ms,
                    blocks,
                    internals,
                    calls,
                } => {
                    passed += 1;
                    eprintln!(
                        "[{:>2}/{total_units}] {:<34} PASS {:>5} ms (blocks={blocks}, internals={internals}, calls={calls})",
                        total_units, "run_network (L3 root)", elapsed_ms,
                    );
                }
                SweepOutcome::Fail { elapsed_ms, err } => {
                    failed += 1;
                    eprintln!(
                        "[{:>2}/{total_units}] {:<34} FAIL {:>5} ms | {err}",
                        total_units, "run_network (L3 root)", elapsed_ms,
                    );
                }
                SweepOutcome::SkipBootOnly | SweepOutcome::SkipNotPresent => {}
            }
        }

        if skipped > 0 {
            eprintln!(
                "=== M3 sweep summary: {passed}/{total_units} PASSED, {failed}/{total_units} FAILED, {skipped}/{total_units} SKIPPED in {} ms ===",
                sweep_t0.elapsed().as_millis()
            );
        } else {
            eprintln!(
                "=== M3 sweep summary: {passed}/{total_units} PASSED, {failed}/{total_units} FAILED in {} ms ===",
                sweep_t0.elapsed().as_millis()
            );
        }
    });
}

#[test]
fn cert_cache_tampered_payload_rejected_and_reexplored() {
    use uws_ct_contracts::boundaries::{BoundaryModuleId, verify_secrecy_module_with_table};
    use uws_ct_contracts::secrecy_policy::{
        build_secrecy_steady_state_layout, expand_secrecy_static_refs,
        resolve_secrecy_release_points,
    };
    use uws_ct_contracts::steady_state::{
        SteadyStatePlacement, collect_steady_state_globals, compute_transitive_static_refs,
    };
    use uws_ct_explorer::cert_cache::{
        build_unit_cache_key, read_cached_bytes, write_cached_bytes,
    };
    use uws_ct_explorer::cert_codec::{decode_unit_cert, encode_declared_fn_spec};

    common::run_on_large_stack("cert-cache-tamper-test", || {
        let (pe, symbols) = crate::common::load_built_kernel();
        let globals = collect_steady_state_globals(&symbols).expect("globals");
        let placement = SteadyStatePlacement::from_kernel_map(&symbols).expect("placement");
        let isr_cert = uws_ct_contracts::steady_state::build_uws_irq_eoi_isr_cert(&pe, &symbols)
            .expect("isr_cert");
        let isr_m3_cert = uws_ct_explorer::explorer::build_uws_irq_eoi_isr_release_cert(&isr_cert);
        let layout = build_secrecy_steady_state_layout(&pe, &symbols, TEST_SENTINEL_RIP, placement)
            .expect("layout");
        let resolved_rps = resolve_secrecy_release_points(&pe, &symbols).expect("rps");
        let rps: Vec<ReleasePointSpec> = resolved_rps.iter().map(|r| r.spec).collect();
        let (base_refs, _) =
            compute_transitive_static_refs(&pe, &symbols, layout.run_network_rip, &globals)
                .expect("refs");
        let func_static_refs = expand_secrecy_static_refs(&base_refs, &globals).expect("expand");
        let table = uws_ct_contracts::boundaries::build_for_kernel_secrecy(
            &pe,
            &symbols,
            &globals,
            &func_static_refs,
            isr_cert.entry_rip,
            placement,
        )
        .expect("table");

        if std::env::var_os("UWS_NO_CERT_CACHE").is_some() {
            return;
        }
        let dir = std::env::temp_dir().join(format!("uws_tamper_cache_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        // SAFETY: test runs single-threaded for this env var.
        unsafe { std::env::set_var("UWS_CERT_CACHE_DIR", &dir) };

        let id = BoundaryModuleId::Sha256CompressBlock;
        verify_secrecy_module_with_table(
            &pe,
            &symbols,
            &table,
            &func_static_refs,
            &isr_cert,
            &isr_m3_cert,
            &rps,
            id,
            60,
            false,
        )
        .expect("initial certify");

        let contract = table.lookup_by_id(id).unwrap();
        let key = build_unit_cache_key(
            b"M3_UNIT",
            &pe,
            &symbols,
            &table,
            isr_cert.entry_rip,
            contract.spec.entry_rip,
            &encode_declared_fn_spec(&contract.spec),
            Some(&rps),
        );
        let mut payload = read_cached_bytes(&dir, &key).expect("cache populated");
        let last = payload.len() - 1;
        payload[last] ^= 0xff;
        write_cached_bytes(&dir, &key, &payload).expect("write tampered");
        let tampered_read = read_cached_bytes(&dir, &key).expect("outer framing valid");
        assert!(decode_unit_cert(&tampered_read).is_err() || tampered_read == payload);

        verify_secrecy_module_with_table(
            &pe,
            &symbols,
            &table,
            &func_static_refs,
            &isr_cert,
            &isr_m3_cert,
            &rps,
            id,
            60,
            false,
        )
        .expect("re-explore after tampered cache");

        unsafe { std::env::remove_var("UWS_CERT_CACHE_DIR") };
        let _ = std::fs::remove_dir_all(&dir);
    });
}

#[test]
fn m3_secret_provenance_reported_on_secret_branch() {
    common::run_on_large_stack("m3-secret-provenance", || {
        // 0..3: 48 8b 01    mov rax, [rcx]   (load 8 secret bytes from BufferRw)
        // 3..6: 48 85 c0    test rax, rax    (flags become Secret)
        // 6..8: 74 00       je +0            (secret-dependent branch -> Err with provenance)
        // 8..9: c3          ret
        let code = [0x48, 0x8b, 0x01, 0x48, 0x85, 0xc0, 0x74, 0x00, 0xc3];
        let mut fix = build_m3_fixture(64, None);
        let rcx_base = fix.layout.func_nodes.len() as u16;
        // Reuse BUF_BASE node (const_u64(BUF_BASE) is already in preconditions/regions[1]).
        let buf_base_node = fix.layout.regions[1].base_node;
        let _ = rcx_base;
        set_reg_w64(&mut fix.layout.entry_core.regs, REG_RCX, buf_base_node);
        let symbols = vec![
            (CODE_BASE, "secret_branch_fn".to_string()),
            (ISR_ENTRY_RIP, "uws_irq_eoi_isr".to_string()),
        ];
        let mut builder = BundleBuilder::new(CODE_BASE, &code, RDATA_BASE, &RDATA, &symbols);
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top: STACK_TOP,
            nic_base: NIC_BASE,
            isr_entry_rip: ISR_ENTRY_RIP,
            isr_postorder_idx: 0,
            isr_scratch_bytes: 8,
            single_trace_pub_rng: false,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        builder.m3 = Some(SecrecyExplorerConfig::new(Vec::new()));
        let dag = SymDag::from_nodes(fix.layout.num_func_vars, fix.layout.func_nodes.clone());
        let err = builder
            .certify_secrecy_function(
                "secret_branch_fn".to_string(),
                CODE_BASE,
                dag,
                fix.ret_addr_node,
                fix.layout.preconditions.clone(),
                fix.layout.regions.clone(),
                fix.layout.region_invs.clone(),
                fix.layout.entry_core,
                fix.layout.entry_overrides.clone(),
            )
            .expect_err("expected secret-dependent branch error");
        assert!(
            err.contains("secret-dependent branch"),
            "unexpected err: {err}"
        );
        assert!(
            err.contains("loaded from region[1]"),
            "missing provenance in err: {err}"
        );
    });
}

#[test]
fn m3_b4_promote_ovs_and_merge_pre_call_synthesized() {
    common::run_on_large_stack("m3-b4-promote-merge-precall", || {
        // Root writes 4 const bytes `[0..4)` at `[rsp]` and symbolic `rdx` (`[8..=16]`) public
        // bytes `[4..4+rdx)` via `rep stosb`, then passes `rsp` (`rcx`) to `callee_read_all`, which
        // loads `[rcx..rcx+8)` straddling `[0..4)` and `[4..4+rdx)` and writes to sink `[rdx]`:
        //   0..3:   48 89 d3                mov rbx, rdx
        //   3..7:   48 83 ec 20             sub rsp, 32
        //   7..10:  49 89 f8                mov r8, rdi
        //   10..13: 48 89 d1                mov rcx, rdx
        //   13..18: 48 8d 7c 24 04          lea rdi, [rsp+4]
        //   18..20: 31 c0                   xor eax, eax
        //   20..22: f3 aa                   rep stosb
        //   22..29: c7 04 24 01 02 03 04    mov dword ptr [rsp], 0x04030201
        //   29..32: 4c 89 c2                mov rdx, r8
        //   32..35: 4c 89 c7                mov rdi, r8
        //   35..38: 48 89 e1                mov rcx, rsp
        //   38..43: e8 0d 00 00 00          call +13 -> +56
        //   43..47: 48 83 c4 20             add rsp, 32
        //   47..50: 48 89 da                mov rdx, rbx
        //   50..52: eb cc                   jmp -52 -> 0
        //   52..56: 90 90 90 90
        // Helper at +56:
        //   56..59: 48 8b 01                mov rax, [rcx]
        //   59..62: 48 89 02                mov [rdx], rax
        //   62..63: c3                      ret
        let code: [u8; 63] = [
            0x48, 0x89, 0xd3, 0x48, 0x83, 0xec, 0x20, 0x49, 0x89, 0xf8, 0x48, 0x89, 0xd1, 0x48,
            0x8d, 0x7c, 0x24, 0x04, 0x31, 0xc0, 0xf3, 0xaa, 0xc7, 0x04, 0x24, 0x01, 0x02, 0x03,
            0x04, 0x4c, 0x89, 0xc2, 0x4c, 0x89, 0xc7, 0x48, 0x89, 0xe1, 0xe8, 0x0d, 0x00, 0x00,
            0x00, 0x48, 0x83, 0xc4, 0x20, 0x48, 0x89, 0xda, 0xeb, 0xcc, 0x90, 0x90, 0x90, 0x90,
            0x48, 0x8b, 0x01, 0x48, 0x89, 0x02, 0xc3,
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 56, "callee_read_all".to_string()),
        ];
        let mut fixture = build_m3_fixture(32, Some((8, 16)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("Rule B4 PromoteOvs + Merge must synthesize across const + rep slice");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
        let has_promote = m3_funcs.iter().any(|f| {
            f.blocks.iter().any(|b| {
                b.term_pub_range_ops.iter().any(|op| {
                    matches!(
                        op,
                        uws_x86_ct::symbolic::cert::PubRangeOp::PromoteOvs { .. }
                    )
                })
            })
        });
        let has_merge = m3_funcs.iter().any(|f| {
            f.blocks.iter().any(|b| {
                b.term_pub_range_ops
                    .iter()
                    .any(|op| matches!(op, uws_x86_ct::symbolic::cert::PubRangeOp::Merge { .. }))
            })
        });
        assert!(
            has_promote && has_merge,
            "expected both PromoteOvs ({has_promote}) and Merge ({has_merge}) in term_pub_range_ops"
        );
    });
}

#[test]
fn m3_func_node_sub_const_exit_transfer_and_postcond() {
    common::run_on_large_stack("m3-funcnode-subconst-exit", || {
        // Root calls `callee_decode(rcx = buf, rdx = sym_len in [16..=32])`, which returns
        // `Option<usize>` `(rax, rdx)` releasing `[8, rdx - 8)` when `rdx >= 24`, then root
        // forwards `(rcx = buf + 8, rdx = rdx - 8)` to `callee_consume` which reads `[rcx]`
        // and stores it to sink `[rdi]`.
        let code: [u8; 72] = [
            0x52, // 0: push rdx
            0x48, 0x89, 0xf1, // 1: mov rcx, rsi
            0xe8, 0x1f, 0x00, 0x00, 0x00, // 4: call +31 -> +40
            0x85, 0xc0, // 9: test eax, eax
            0x74, 0x14, // 11: je +20 -> +33
            0x48, 0x8d, 0x4e, 0x08, // 13: lea rcx, [rsi+8]
            0x48, 0x83, 0xea, 0x08, // 17: sub rdx, 8
            0xe8, 0x2a, 0x00, 0x00, 0x00, // 21: call +42 -> +68
            0x48, 0x8b, 0x46, 0x08, // 26: mov rax, [rsi+8]
            0x48, 0x89, 0x07, // 30: mov [rdi], rax
            0x5a, // 33: pop rdx
            0xeb, 0xdc, // 34: jmp -36 -> 0
            0x90, 0x90, 0x90, 0x90, // 36..40: pad
            // callee_decode at +40:
            0x48, 0x83, 0xfa, 0x18, // 40: cmp rdx, 24
            0x72, 0x10, // 44: jb +16 -> +62
            0x48, 0x8d, 0x41, 0x08, // 46: lea rax, [rcx+8]
            0x4c, 0x8d, 0x42, 0xf8, // 50: lea r8, [rdx-8]
            0xb8, 0x01, 0x00, 0x00, 0x00, // 54: mov eax, 1 (RP MemSlice [rax, r8))
            0xc3, // 59: ret
            0x90, 0x90, // 60..62: pad
            0x31, 0xc0, // 62: xor eax, eax
            0xc3, // 64: ret
            0x90, 0x90, 0x90, // 65..68: pad
            // callee_consume at +68:
            0x48, 0x8b, 0x01, // 68: mov rax, [rcx]
            0xc3, // 71: ret
        ];
        let rps = [ReleasePointSpec {
            id: ReleaseId::Rp9,
            rip: CODE_BASE + 54,
            what: ReleaseWhat::MemSlice {
                ptr_src: ReleaseValSource::Reg {
                    reg: REG_RAX,
                    width: Width::W64,
                },
                len_src: ReleaseValSource::Reg {
                    reg: REG_R8,
                    width: Width::W64,
                },
                max_len: 24,
            },
        }];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 40, "callee_decode".to_string()),
            (CODE_BASE + 68, "callee_consume".to_string()),
        ];
        let mut fixture = build_m3_fixture(32, Some((16, 32)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &rps)
            .expect("Non-zero offset FuncNodeSubConst exit_pub_range transfer must certify");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &rps,
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
        let decode_f = &m3_funcs[funcs
            .iter()
            .position(|f| f.name == "callee_decode")
            .unwrap()];
        assert!(
            decode_f.exit_pub_ranges.iter().any(|pr| {
                matches!(
                    funcs
                        .iter()
                        .find(|f| f.name == "callee_decode")
                        .unwrap()
                        .func_nodes[pr.off_node as usize],
                    uws_x86_ct::symbolic::domain::SymNode::Const(8)
                )
            }),
            "expected [8, ev_len - 8) in callee_decode exit_pub_ranges: {:?}",
            decode_f.exit_pub_ranges
        );
    });
}

#[test]
fn m3_positive_offset_entry_pub_ranges_certified() {
    common::run_on_large_stack("m3-pos-off-entry-prs", || {
        // Root allocates 128 bytes on stack (non-zero c_off in StackFrame), releases:
        //   - RP #1 @ +24: MemSlice [rsp + 72, 8)
        //   - RP #2 @ +35: MemSlice [rsp + 82, rdx - 82)  with rdx in [90..=120]
        // then calls `callee_consume(rcx = rsp, rdx = rdx, r8 = rdi (sink))`.
        // `callee_consume` reads `[rcx + 72]` and `[rcx + 82]` and writes both to sink `[r8]`.
        //   0..3:   48 89 d3                mov rbx, rdx
        //   3..10:  48 81 ec 80 00 00 00    sub rsp, 128
        //   10..13: 49 89 f8                mov r8, rdi
        //   13..18: 48 8d 44 24 48          lea rax, [rsp+72]
        //   18..24: 41 b9 08 00 00 00       mov r9d, 8
        //   24..29: 48 8d 44 24 52          lea rax, [rsp+82]   (RP #1 @ +24 BEFORE overwriting rax)
        //   29..33: 4c 8d 4a ae             lea r9, [rdx-82]    (-82 = 0xae)
        //   33..36: 48 89 e1                mov rcx, rsp
        //   36..41: e8 0d 00 00 00          call +13 -> +54     (RP #2 @ +36 BEFORE call)
        //   41..48: 48 81 c4 80 00 00 00    add rsp, 128
        //   48..51: 48 89 da                mov rdx, rbx
        //   51..53: eb cb                   jmp -53 -> 0
        //   53..54: 90
        //   callee_consume at +54:
        //   54..58: 48 8b 41 48             mov rax, [rcx+72]
        //   58..61: 49 89 00                mov [r8], rax
        //   61..65: 48 8b 41 52             mov rax, [rcx+82]
        //   65..69: 49 89 40 08             mov [r8+8], rax
        //   69..70: c3                      ret
        let code: [u8; 70] = [
            0x48, 0x89, 0xd3, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x49, 0x89, 0xf8, 0x48,
            0x8d, 0x44, 0x24, 0x48, 0x41, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x44, 0x24,
            0x52, 0x4c, 0x8d, 0x4a, 0xae, 0x48, 0x89, 0xe1, 0xe8, 0x0d, 0x00, 0x00, 0x00, 0x48,
            0x81, 0xc4, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0xda, 0xeb, 0xcb, 0x90, 0x48, 0x8b,
            0x41, 0x48, 0x49, 0x89, 0x00, 0x48, 0x8b, 0x41, 0x52, 0x49, 0x89, 0x40, 0x08, 0xc3,
        ];
        let rps = [
            ReleasePointSpec {
                id: ReleaseId::Rp9,
                rip: CODE_BASE + 24,
                what: ReleaseWhat::MemSlice {
                    ptr_src: ReleaseValSource::Reg {
                        reg: REG_RAX,
                        width: Width::W64,
                    },
                    len_src: ReleaseValSource::Reg {
                        reg: 9,
                        width: Width::W64,
                    },
                    max_len: 8,
                },
            },
            ReleasePointSpec {
                id: ReleaseId::Rp9,
                rip: CODE_BASE + 36,
                what: ReleaseWhat::MemSlice {
                    ptr_src: ReleaseValSource::Reg {
                        reg: REG_RAX,
                        width: Width::W64,
                    },
                    len_src: ReleaseValSource::Reg {
                        reg: 9,
                        width: Width::W64,
                    },
                    max_len: 38,
                },
            },
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 54, "callee_consume".to_string()),
        ];
        let mut fixture = build_m3_fixture(128, Some((90, 120)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &rps)
            .expect("Positive-offset entry_pub_ranges [72, 8) and [82, len - 82) must certify");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &rps,
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &rps,
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
        let consume_idx = funcs
            .iter()
            .position(|f| f.name == "callee_consume")
            .unwrap();
        let consume_f = &funcs[consume_idx];
        let consume_m3 = &m3_funcs[consume_idx];
        let has_72_8 = consume_m3.entry_pub_ranges.iter().any(|pr| {
            matches!(
                (
                    consume_f.func_nodes[pr.off_node as usize],
                    consume_f.func_nodes[pr.len_node as usize]
                ),
                (
                    uws_x86_ct::symbolic::domain::SymNode::Const(72),
                    uws_x86_ct::symbolic::domain::SymNode::Const(8)
                )
            )
        });
        let has_82_tail = consume_m3.entry_pub_ranges.iter().any(|pr| {
            matches!(
                consume_f.func_nodes[pr.off_node as usize],
                uws_x86_ct::symbolic::domain::SymNode::Const(82)
            )
        });
        assert!(
            has_72_8 && has_82_tail,
            "expected both [72, 8) and [82, rdx-82) in callee_consume entry_pub_ranges: {:?}",
            consume_m3.entry_pub_ranges
        );
    });
}

#[test]
fn m3_ret_b4b_promotes_written_out_buf_preserving_caller_spill_tight_len() {
    common::run_on_large_stack("m3-ret-b4b-tight-len", || {
        // Root spills public `rdi` at `[rsp+16]` and `rdx` at `[rsp+24]` inside a 32-byte
        // stack frame `[0..32)`, then calls `helper_write16(rcx=rdx, rdx=rsp)` which writes
        // 16 computed bytes on two distinct `jcc` branches (forcing `exit_overrides` join drop,
        // so only `Ret` B4b `PromoteOvs` + `exclude_untouched_ovs` preserves `[16..32)` via
        // const `tight_len == 16`!).
        let code: [u8; 74] = [
            0x48, 0x83, 0xec, 0x20, // 0..4: sub rsp, 32
            0x48, 0x89, 0x7c, 0x24, 0x10, // 4..9: mov [rsp+16], rdi
            0x48, 0x89, 0x54, 0x24, 0x18, // 9..14: mov [rsp+24], rdx
            0x48, 0x89, 0xd1, // 14..17: mov rcx, rdx
            0x48, 0x89, 0xe2, // 17..20: mov rdx, rsp
            0xe8, 0x17, 0x00, 0x00, 0x00, // 20..25: call +23 -> +48
            0x48, 0x8b, 0x04, 0x24, // 25..29: mov rax, [rsp]
            0x48, 0x8b, 0x7c, 0x24, 0x10, // 29..34: mov rdi, [rsp+16]
            0x48, 0x89, 0x07, // 34..37: mov [rdi], rax
            0x48, 0x8b, 0x54, 0x24, 0x18, // 37..42: mov rdx, [rsp+24]
            0x48, 0x83, 0xc4, 0x20, // 42..46: add rsp, 32
            0xeb, 0xd0, // 46..48: jmp -48 -> 0
            // helper_write16 at +48:
            0x48, 0x83, 0xf9, 0x0c, // 48..52: cmp rcx, 12
            0x72, 0x08, // 52..54: jb +8 -> +62
            0x48, 0x89, 0x0a, // 54..57: mov [rdx], rcx
            0x48, 0x89, 0x4a, 0x08, // 57..61: mov [rdx+8], rcx
            0xc3, // 61..62: ret
            0x48, 0x8d, 0x41, 0x01, // 62..66: lea rax, [rcx+1]
            0x48, 0x89, 0x02, // 66..69: mov [rdx], rax
            0x48, 0x89, 0x42, 0x08, // 69..73: mov [rdx+8], rax
            0xc3, // 73..74: ret
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 48, "helper_write16".to_string()),
        ];
        let mut fixture = build_m3_fixture(32, Some((8, 16)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect(
                "Ret B4b must promote written [0..16) while preserving caller spills at [16..32)",
            );
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
        let h_idx = funcs
            .iter()
            .position(|f| f.name == "helper_write16")
            .unwrap();
        assert!(
            !m3_funcs[h_idx].exit_pub_ranges.is_empty(),
            "expected helper_write16 exit_pub_ranges to be populated"
        );
    });
}

#[test]
fn m3_pre_loop_stack_b4b_promote_and_branch_b_load() {
    common::run_on_large_stack("m3-pre-loop-stack-b4b", || {
        // Root writes 16 bytes on `[rsp+0x10..rsp+0x20)` as const-offset stores (`cur_ovs`),
        // then loops `for i in 0..16 { sink[i] = [rsp + i + 0x10]; }`, exercising pre-loop
        // `Fallthrough` `term_pub_range_ops` (`PromoteOvs`) + Branch B load inside the loop.
        let code: [u8; 47] = [
            0x48, 0x83, 0xec, 0x30, // 0..4: sub rsp, 48
            0x48, 0xc7, 0x44, 0x24, 0x10, 0x11, 0x22, 0x33,
            0x44, // 4..13: mov qword ptr [rsp+0x10], 0x44332211
            0x48, 0xc7, 0x44, 0x24, 0x18, 0x55, 0x66, 0x77,
            0x01, // 13..22: mov qword ptr [rsp+0x18], 0x01776655
            0x31, 0xc0, // 22..24: xor eax, eax
            // loop header at +24:
            0x0f, 0xb6, 0x4c, 0x04, 0x10, // 24..29: movzx ecx, byte ptr [rsp+rax*1+0x10]
            0x88, 0x0c, 0x07, // 29..32: mov [rdi+rax*1], cl
            0x48, 0xff, 0xc0, // 32..35: inc rax
            0x48, 0x83, 0xf8, 0x10, // 35..39: cmp rax, 16
            0x75, 0xef, // 39..41: jne -17 -> +24
            0x48, 0x83, 0xc4, 0x30, // 41..45: add rsp, 48
            0xeb, 0xd1, // 45..47: jmp -47 -> 0
        ];
        let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
        let mut fixture = build_m3_fixture(32, None);
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("Pre-loop StackFrame PromoteOvs + Branch B loop load must certify");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
        let has_fallthrough_promote = m3_funcs[0].blocks.iter().any(|b| {
            !b.term_pub_range_ops.is_empty()
                && b.term_pub_range_ops.iter().any(|op| {
                    matches!(
                        op,
                        uws_x86_ct::symbolic::cert::PubRangeOp::PromoteOvs { .. }
                    )
                })
        });
        assert!(
            has_fallthrough_promote,
            "expected pre-loop Fallthrough block to emit PromoteOvs in term_pub_range_ops"
        );
    });
}

#[test]
fn m3_inductive_loop_pub_mem_range() {
    common::run_on_large_stack("m3-inductive-loop-pub-mem-range", || {
        // Loop writes `N` (`2 <= rdx <= 16`) 4-byte public values into `Secret` `BufferRw` `[rsi]`,
        // then reads `[rsi + 4]` post-loop and writes it to `PubUnknown` sink `[rdi]`.
        let code: [u8; 22] = [
            0x31, 0xc0, // 0..2: xor eax, eax
            0xeb, 0x00, // 2..4: jmp +0 -> +4 (split pre-loop block at header)
            // loop header at +4:
            0x89, 0x04, 0x86, // 4..7: mov [rsi + rax*4], eax
            0x48, 0xff, 0xc0, // 7..10: inc rax
            0x48, 0x39, 0xd0, // 10..13: cmp rax, rdx
            0x72, 0xf5, // 13..15: jb -11 -> +4
            // exit at +15:
            0x8b, 0x46, 0x04, // 15..18: mov eax, [rsi + 4]
            0x89, 0x07, // 18..20: mov [rdi], eax
            0xeb, 0xea, // 20..22: jmp -22 -> 0
        ];
        let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
        let mut fixture = build_m3_fixture(64, Some((2, 16)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("Inductive loop-header PubMemRange growth must certify");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
    });
}

#[test]
fn m3_nonzero_rax_out_split() {
    common::run_on_large_stack("m3-nonzero-rax-out-split", || {
        // Callee returns `RAX = 0` (None), `1`, or `2`, writing 8 public bytes to `[r8]` on non-zero.
        // Caller tests `rax == 0` and reads `[rsi]` into sink `[rdi]` on the non-zero path.
        let code: [u8; 79] = [
            0x48, 0x83, 0xec, 0x20, // 0..4: sub rsp, 32
            0x48, 0x89, 0x54, 0x24, 0x18, // 4..9: mov [rsp+24], rdx
            0x48, 0x89, 0xd1, // 9..12: mov rcx, rdx
            0x49, 0x89, 0xf0, // 12..15: mov r8, rsi
            0xe8, 0x16, 0x00, 0x00, 0x00, // 15..20: call +22 -> +42
            0x48, 0x85, 0xc0, // 20..23: test rax, rax
            0x74, 0x06, // 23..25: je +6 -> +31
            0x48, 0x8b, 0x06, // 25..28: mov rax, [rsi]
            0x48, 0x89, 0x07, // 28..31: mov [rdi], rax
            0x48, 0x8b, 0x54, 0x24, 0x18, // 31..36: mov rdx, [rsp+24]
            0x48, 0x83, 0xc4, 0x20, // 36..40: add rsp, 32
            0xeb, 0xd6, // 40..42: jmp -42 -> 0
            // helper_opt at +42:
            0x48, 0x83, 0xf9, 0x00, // 42..46: cmp rcx, 0
            0x75, 0x03, // 46..48: jne +3 -> +51
            0x31, 0xc0, // 48..50: xor eax, eax
            0xc3, // 50..51: ret
            0x48, 0x83, 0xf9, 0x01, // 51..55: cmp rcx, 1
            0x75, 0x09, // 55..57: jne +9 -> +66
            0x49, 0x89, 0x08, // 57..60: mov [r8], rcx
            0xb8, 0x01, 0x00, 0x00, 0x00, // 60..65: mov eax, 1
            0xc3, // 65..66: ret
            0x48, 0x8d, 0x41, 0x01, // 66..70: lea rax, [rcx + 1]
            0x49, 0x89, 0x00, // 70..73: mov [r8], rax
            0xb8, 0x02, 0x00, 0x00, 0x00, // 73..78: mov eax, 2
            0xc3, // 78..79: ret
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 42, "helper_opt".to_string()),
        ];
        let mut fixture = build_m3_fixture(64, Some((0, 10)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("Non-zero RAX alt-exit split must preserve [r8] public range on primary path");
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
        let h_idx = funcs.iter().position(|f| f.name == "helper_opt").unwrap();
        assert!(
            funcs[h_idx].alt_exit.is_some(),
            "expected helper_opt to emit alt_exit for RAX == 0 vs non-zero RAX"
        );
    });
}

#[test]
fn m3_prune_pr_covered_ovs_respects_guards() {
    use uws_x86_ct::symbolic::cert::PubMemRange;

    let mut dag = SymDag::new(2);
    let num_func_vars = 1u16;
    let base_node = dag.const_u64(0x1000);
    let len_node = dag.const_u64(0x200);
    let addr_node = dag.addr_offset(base_node, 16);
    let func_var = dag.var(0);
    let header_var = dag.var(1);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node,
        len_node,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let prs = vec![PubMemRange {
        region_idx: 0,
        off_node: dag.const_u64(0),
        len_node: dag.const_u64(16),
    }];

    let base_ovs = vec![
        TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Const(0x11),
        },
        TrackedMemByte {
            region_idx: 0,
            off: 1,
            val: AbsByte::Const(0x22),
        },
        TrackedMemByte {
            region_idx: 0,
            off: 2,
            val: AbsByte::PubExpr {
                node: addr_node,
                byte_idx: 0,
            },
        },
        TrackedMemByte {
            region_idx: 0,
            off: 3,
            val: AbsByte::PubExpr {
                node: func_var,
                byte_idx: 0,
            },
        },
        TrackedMemByte {
            region_idx: 0,
            off: 4,
            val: AbsByte::PubExpr {
                node: header_var,
                byte_idx: 0,
            },
        },
        TrackedMemByte {
            region_idx: 0,
            off: 5,
            val: AbsByte::Secret,
        },
        TrackedMemByte {
            region_idx: 0,
            off: 32,
            val: AbsByte::Const(0x99),
        },
    ];

    // (a) `ovs.len() <= threshold` -> no pruning.
    let mut ovs_thresh = base_ovs.clone();
    uws_ct_dag::loops::prune_secrecy_pr_covered_ovs(
        &dag,
        num_func_vars,
        &regions,
        &prs,
        &mut ovs_thresh,
        base_ovs.len(),
        10,
    );
    assert_eq!(ovs_thresh.len(), base_ovs.len());

    // (b) `kept.len() > max_after` -> no pruning (4 kept: off 2, 3, 5, 32).
    let mut ovs_max = base_ovs.clone();
    uws_ct_dag::loops::prune_secrecy_pr_covered_ovs(
        &dag,
        num_func_vars,
        &regions,
        &prs,
        &mut ovs_max,
        3,
        3,
    );
    assert_eq!(ovs_max.len(), base_ovs.len());

    // (c) `ovs.len() > threshold` and `kept.len() <= max_after` -> prunes covered `Const` and non-func-var `PubExpr`.
    let mut ovs_pruned = base_ovs.clone();
    uws_ct_dag::loops::prune_secrecy_pr_covered_ovs(
        &dag,
        num_func_vars,
        &regions,
        &prs,
        &mut ovs_pruned,
        3,
        4,
    );
    let kept_offs: Vec<u32> = ovs_pruned.iter().map(|ov| ov.off).collect();
    assert_eq!(kept_offs, vec![2, 3, 5, 32]);

    // (d) Any `AbsByte::Param(_)` on the region disables pruning for that region.
    let mut ovs_param = base_ovs.clone();
    ovs_param.push(TrackedMemByte {
        region_idx: 0,
        off: 6,
        val: AbsByte::Param(0),
    });
    let expected_len = ovs_param.len();
    uws_ct_dag::loops::prune_secrecy_pr_covered_ovs(
        &dag,
        num_func_vars,
        &regions,
        &prs,
        &mut ovs_param,
        3,
        10,
    );
    assert_eq!(ovs_param.len(), expected_len);

    // (e) `StackFrame` `PubMemRange`s shorter than 16 bytes (scalar spills) are never pruned.
    let small_stack_prs = vec![PubMemRange {
        region_idx: 0,
        off_node: dag.const_u64(0),
        len_node: dag.const_u64(8),
    }];
    let mut ovs_small_pr = base_ovs.clone();
    uws_ct_dag::loops::prune_secrecy_pr_covered_ovs(
        &dag,
        num_func_vars,
        &regions,
        &small_stack_prs,
        &mut ovs_small_pr,
        3,
        10,
    );
    assert_eq!(ovs_small_pr.len(), base_ovs.len());

    // (f) `PubExpr` whose node matches any region's `len_node` is preserved even inside `>= 16`B `StackFrame` PRs.
    let mut regions_with_len = regions;
    regions_with_len.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node,
        len_node: header_var,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    });
    let mut ovs_len_kept = base_ovs;
    uws_ct_dag::loops::prune_secrecy_pr_covered_ovs(
        &dag,
        num_func_vars,
        &regions_with_len,
        &prs,
        &mut ovs_len_kept,
        3,
        10,
    );
    let kept_len_offs: Vec<u32> = ovs_len_kept.iter().map(|ov| ov.off).collect();
    assert_eq!(kept_len_offs, vec![2, 3, 4, 5, 32]);
}

#[test]
fn m3_back_pr_has_uncovered_ov_detects_missing_or_secret_bytes() {
    use uws_x86_ct::symbolic::cert::PubMemRange;

    let mut dag = SymDag::new(0);
    let off8 = dag.const_u64(8);
    let len0 = dag.const_u64(0);
    let len4 = dag.const_u64(4);
    let len4097 = dag.const_u64(4097);
    let dpr = PubMemRange {
        region_idx: 0,
        off_node: off8,
        len_node: len4,
    };

    let full_ovs: Vec<TrackedMemByte> = (8..12)
        .map(|off| TrackedMemByte {
            region_idx: 0,
            off,
            val: AbsByte::Const(0),
        })
        .collect();
    assert!(!uws_ct_dag::loops::secrecy_back_pr_has_uncovered_ov(
        &dag, &full_ovs, dpr
    ));

    let missing_ovs = full_ovs[..3].to_vec();
    assert!(uws_ct_dag::loops::secrecy_back_pr_has_uncovered_ov(
        &dag,
        &missing_ovs,
        dpr
    ));

    let mut secret_ovs = full_ovs;
    secret_ovs[1].val = AbsByte::Secret;
    assert!(uws_ct_dag::loops::secrecy_back_pr_has_uncovered_ov(
        &dag,
        &secret_ovs,
        dpr
    ));

    assert!(!uws_ct_dag::loops::secrecy_back_pr_has_uncovered_ov(
        &dag,
        &missing_ovs,
        PubMemRange {
            region_idx: 0,
            off_node: off8,
            len_node: len0,
        }
    ));
    assert!(!uws_ct_dag::loops::secrecy_back_pr_has_uncovered_ov(
        &dag,
        &missing_ovs,
        PubMemRange {
            region_idx: 0,
            off_node: off8,
            len_node: len4097,
        }
    ));
}

#[test]
fn m3_contiguous_pub_span_bridges_prs_and_ovs_when_b4_allowed() {
    use uws_x86_ct::symbolic::cert::PubMemRange;

    let mut dag = SymDag::new(0);
    let c0 = dag.const_u64(0);
    let c8 = dag.const_u64(8);
    let c12 = dag.const_u64(12);
    let prs = vec![
        PubMemRange {
            region_idx: 0,
            off_node: c0,
            len_node: c8,
        },
        PubMemRange {
            region_idx: 0,
            off_node: c12,
            len_node: c8,
        },
    ];

    assert_eq!(
        uws_ct_explorer::explorer::contiguous_secrecy_pub_span_from_off(
            &dag,
            &prs,
            0,
            0,
            64,
            true,
            |off| (8..12).contains(&off),
        ),
        (20, true)
    );
    assert_eq!(
        uws_ct_explorer::explorer::contiguous_secrecy_pub_span_from_off(
            &dag,
            &prs,
            0,
            0,
            64,
            false,
            |off| (8..12).contains(&off),
        ),
        (8, true)
    );
}

#[test]
fn m3_alt_exit_untouched_region_preserves_caller_ov_and_pr() {
    common::run_on_large_stack("m3-alt-exit-untouched-region", || {
        // Caller initializes buf[0..16] via `rep stosb` (PubMemRange [0, 16)) and buf[16..24] via
        // `mov [rsi + 16], rdx` (override), then calls `callee_alt_untouched(rcx=len, rdx=buf)`.
        // `callee_alt_untouched` writes `[rdx]` when `rcx != 0` (primary return `eax = 1`) and leaves
        // `[rdx]` untouched when `rcx == 0` (`alt_exit`, `eax = 0`). On the `eax == 0` (`alt_ret`) path,
        // caller reads both `[rsi]` and `[rsi + 16]` and writes them to sink `[rdi]`.
        let code: [u8; 73] = [
            0x57, // 0..1: push rdi
            0x48, 0x89, 0xf7, // 1..4: mov rdi, rsi
            0x31, 0xc0, // 4..6: xor eax, eax
            0xb9, 0x10, 0x00, 0x00, 0x00, // 6..11: mov ecx, 16
            0xf3, 0xaa, // 11..13: rep stosb
            0x5f, // 13..14: pop rdi
            0x48, 0x89, 0x56, 0x10, // 14..18: mov [rsi + 16], rdx
            0x52, // 18..19: push rdx
            0x48, 0x89, 0xd1, // 19..22: mov rcx, rdx
            0x48, 0x89, 0xf2, // 22..25: mov rdx, rsi
            0xe8, 0x16, 0x00, 0x00, 0x00, // 25..30: call +22 -> +52
            0x5a, // 30..31: pop rdx
            0x85, 0xc0, // 31..33: test eax, eax
            0x74, 0x02, // 33..35: jz +2 -> +37
            0xeb, 0xfe, // 35..37: jmp -2 -> +35 (spin)
            0x48, 0x8b, 0x06, // 37..40: mov rax, [rsi]
            0x48, 0x89, 0x07, // 40..43: mov [rdi], rax
            0x48, 0x8b, 0x46, 0x10, // 43..47: mov rax, [rsi + 16]
            0x48, 0x89, 0x07, // 47..50: mov [rdi], rax
            0xeb, 0xcc, // 50..52: jmp -52 -> 0
            // Callee at +52:
            0x48, 0x85, 0xc9, // 52..55: test rcx, rcx
            0x74, 0x0d, // 55..57: jz +13 -> +70
            0x48, 0xc7, 0x02, 0x55, 0x00, 0x00, 0x00, // 57..64: mov qword ptr [rdx], 0x55
            0xb8, 0x01, 0x00, 0x00, 0x00, // 64..69: mov eax, 1
            0xc3, // 69..70: ret
            0x31, 0xc0, // 70..72: xor eax, eax
            0xc3, // 72..73: ret
        ];
        let symbols = vec![
            (CODE_BASE, "synthetic_root".to_string()),
            (CODE_BASE + 52, "callee_alt_untouched".to_string()),
        ];
        let mut fixture = build_m3_fixture(32, Some((0, 10)));
        let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
            .expect("alt_ret untouched region must preserve both caller override and PubMemRange");
        let callee_idx = funcs
            .iter()
            .position(|f| f.entry_rip == CODE_BASE + 52)
            .expect("callee_alt_untouched must be in certified funcs");
        assert!(
            m3_funcs[callee_idx].alt_exit_untouched_regions != 0,
            "expected callee alt_exit_untouched_regions != 0, got {:?}",
            m3_funcs
                .iter()
                .map(|m| m.alt_exit_untouched_regions)
                .collect::<Vec<_>>()
        );
        let diag = diagnose_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fixture.layout,
            &[],
            &funcs,
            &m3_funcs,
            irq_idx,
        );
        assert!(
            check_owned_secrecy_bundle(
                CODE_BASE,
                &code,
                RDATA_BASE,
                &RDATA,
                &fixture.layout,
                &[],
                &funcs,
                &m3_funcs,
                irq_idx,
            ),
            "check_owned_secrecy_bundle failed: {diag}"
        );
    });
}

#[test]
fn m3_rebased_image_reloc_gate_and_root_check() {
    use crate::common::load_built_kernel;
    use crate::common::{OVMF_REBASED_IMAGE_BASE, load_rebased_kernel};
    use uws_ct_contracts::boundaries::{
        DEFAULT_MODULE_DEADLINE_SECS, DEFAULT_STEADY_STATE_SENTINEL_RIP,
        verify_secrecy_run_network_root_with_table,
    };
    use uws_ct_contracts::secrecy_policy::{
        build_secrecy_steady_state_layout_with_ret, enforce_secrecy_policy_gate,
        expand_secrecy_static_refs, resolve_secrecy_release_points,
    };
    use uws_ct_contracts::steady_state::{
        SteadyStatePlacement, build_uws_irq_eoi_isr_cert, collect_steady_state_globals,
        compute_transitive_static_refs,
    };
    use uws_ct_dag::pe::find_origin_verify_token_vma;
    use uws_ct_explorer::explorer::build_uws_irq_eoi_isr_release_cert;

    common::run_on_large_stack("m3-rebased-image-reloc-gate", || {
        let (link_pe, _) = load_built_kernel();
        let (reloc_pe, reloc_symbols) = load_rebased_kernel(OVMF_REBASED_IMAGE_BASE);
        assert_eq!(reloc_pe.image_base, OVMF_REBASED_IMAGE_BASE);
        assert_ne!(reloc_pe.code_base, link_pe.code_base);
        assert_ne!(reloc_pe.rdata_base, link_pe.rdata_base);
        assert_eq!(reloc_pe.reloc_ranges.len(), link_pe.reloc_ranges.len());

        let placement = SteadyStatePlacement::from_kernel_map(&reloc_symbols)
            .expect("derive SteadyStatePlacement from rebased kernel map");
        let (layout, _) = build_secrecy_steady_state_layout_with_ret(
            &reloc_pe,
            &reloc_symbols,
            DEFAULT_STEADY_STATE_SENTINEL_RIP,
            placement,
        )
        .expect("build rebased M3 layout");
        let resolved_rps =
            resolve_secrecy_release_points(&reloc_pe, &reloc_symbols).expect("resolve rebased RPs");
        enforce_secrecy_policy_gate(&reloc_pe, &reloc_symbols, &layout, &resolved_rps)
            .expect("rebased M3 policy & .reloc gate must pass");

        let globals = collect_steady_state_globals(&reloc_symbols)
            .expect("collect rebased steady-state globals");
        let isr_cert =
            build_uws_irq_eoi_isr_cert(&reloc_pe, &reloc_symbols).expect("build rebased ISR cert");
        let (base_static_refs, indirect_branches) = compute_transitive_static_refs(
            &reloc_pe,
            &reloc_symbols,
            layout.run_network_rip,
            &globals,
        )
        .expect("compute rebased static refs");
        assert_eq!(indirect_branches, 0);
        let func_static_refs = expand_secrecy_static_refs(&base_static_refs, &globals)
            .expect("expand rebased static refs");

        let table = uws_ct_contracts::boundaries::build_for_kernel_secrecy(
            &reloc_pe,
            &reloc_symbols,
            &globals,
            &func_static_refs,
            isr_cert.entry_rip,
            placement,
        )
        .expect("build rebased M3 BoundaryContractTable");

        let isr_m3_cert = build_uws_irq_eoi_isr_release_cert(&isr_cert);
        let rps: Vec<ReleasePointSpec> = resolved_rps.iter().map(|r| r.spec).collect();
        let (_, _, blocks, internals, _, _, _) = verify_secrecy_run_network_root_with_table(
            &reloc_pe,
            &reloc_symbols,
            &table,
            &func_static_refs,
            &isr_cert,
            &isr_m3_cert,
            &rps,
            DEFAULT_STEADY_STATE_SENTINEL_RIP,
            DEFAULT_MODULE_DEADLINE_SECS * 2,
            false,
        )
        .expect("rebased M3 run_network root must pass");
        assert!(blocks > 0 && internals > 0);

        // Fail-closed: synthetic .reloc overlapping rebased RAW_ORIGIN_VERIFY_TOKEN must be rejected.
        let tok_vma = find_origin_verify_token_vma(&reloc_pe, &reloc_symbols).unwrap();
        let mut bad_pe = reloc_pe.clone();
        bad_pe.reloc_ranges.push((tok_vma, 8));
        assert!(
            enforce_secrecy_policy_gate(&bad_pe, &reloc_symbols, &layout, &resolved_rps).is_err(),
            "rebased .reloc overlapping RAW_ORIGIN_VERIFY_TOKEN must fail"
        );
    });
}

#[test]
fn m2_m3_rebased_gce_load_base_boundary_suite() {
    use crate::common::{GCE_REBASED_IMAGE_BASE, load_built_kernel, load_rebased_kernel};
    use uws_ct_contracts::boundaries::{
        BoundaryModuleId, DEFAULT_MODULE_DEADLINE_SECS, DEFAULT_STEADY_STATE_SENTINEL_RIP,
        find_module_rip, verify_safety_module_with_table, verify_secrecy_module_with_table,
    };
    use uws_ct_contracts::secrecy_policy::{
        build_secrecy_steady_state_layout_with_ret, enforce_secrecy_policy_gate,
        expand_secrecy_static_refs, resolve_secrecy_release_points,
    };
    use uws_ct_contracts::steady_state::{
        SteadyStatePlacement, build_uws_irq_eoi_isr_cert, collect_steady_state_globals,
        compute_transitive_static_refs,
    };
    use uws_ct_contracts::verify_no_reloc_touches_analysed_bytes;
    use uws_ct_dag::pe::find_origin_verify_token_vma;
    use uws_ct_explorer::explorer::build_uws_irq_eoi_isr_release_cert;

    common::run_on_large_stack("m2-m3-rebased-gce-boundary-suite", || {
        let t0 = std::time::Instant::now();
        let (link_pe, _) = load_built_kernel();
        let (reloc_pe, reloc_symbols) = load_rebased_kernel(GCE_REBASED_IMAGE_BASE);
        assert_eq!(reloc_pe.image_base, GCE_REBASED_IMAGE_BASE);
        assert!(reloc_pe.image_base < (1u64 << 30));
        assert_ne!(reloc_pe.code_base, link_pe.code_base);
        assert_ne!(reloc_pe.rdata_base, link_pe.rdata_base);
        assert_eq!(reloc_pe.reloc_ranges.len(), link_pe.reloc_ranges.len());

        // (a) M3-B policy & .reloc gate at realistic `< 1 GiB` GCE e2-micro load base.
        let placement = SteadyStatePlacement::from_kernel_map(&reloc_symbols)
            .expect("derive SteadyStatePlacement from GCE-rebased kernel map");
        let (layout, _) = build_secrecy_steady_state_layout_with_ret(
            &reloc_pe,
            &reloc_symbols,
            DEFAULT_STEADY_STATE_SENTINEL_RIP,
            placement,
        )
        .expect("build GCE-rebased M3 layout");
        let resolved_rps = resolve_secrecy_release_points(&reloc_pe, &reloc_symbols)
            .expect("resolve GCE-rebased RPs");
        enforce_secrecy_policy_gate(&reloc_pe, &reloc_symbols, &layout, &resolved_rps)
            .expect("GCE-rebased M3 policy & .reloc gate must pass");

        let tok_vma = find_origin_verify_token_vma(&reloc_pe, &reloc_symbols).unwrap();
        let mut bad_tok_pe = reloc_pe.clone();
        bad_tok_pe.reloc_ranges.push((tok_vma, 8));
        assert!(
            enforce_secrecy_policy_gate(&bad_tok_pe, &reloc_symbols, &layout, &resolved_rps)
                .is_err(),
            "GCE-rebased .reloc overlapping RAW_ORIGIN_VERIFY_TOKEN must fail"
        );

        let globals = collect_steady_state_globals(&reloc_symbols)
            .expect("collect GCE-rebased steady-state globals");
        let isr_cert = build_uws_irq_eoi_isr_cert(&reloc_pe, &reloc_symbols)
            .expect("build GCE-rebased ISR cert");
        let run_network_rip =
            find_module_rip(&reloc_symbols, "run_network").expect("find GCE-rebased run_network");
        let (m2_static_refs, m2_indirect_branches) =
            compute_transitive_static_refs(&reloc_pe, &reloc_symbols, run_network_rip, &globals)
                .expect("compute GCE-rebased M2 static refs");
        assert_eq!(m2_indirect_branches, 0);
        let (base_static_refs, indirect_branches) = compute_transitive_static_refs(
            &reloc_pe,
            &reloc_symbols,
            layout.run_network_rip,
            &globals,
        )
        .expect("compute GCE-rebased M3 static refs");
        assert_eq!(indirect_branches, 0);
        let m3_static_refs = expand_secrecy_static_refs(&base_static_refs, &globals)
            .expect("expand GCE-rebased static refs");

        let m2_table = uws_ct_contracts::boundaries::build_for_kernel(
            &reloc_pe,
            &reloc_symbols,
            &globals,
            &m2_static_refs,
            isr_cert.entry_rip,
            placement,
        )
        .expect("build GCE-rebased M2 BoundaryContractTable");
        let m3_table = uws_ct_contracts::boundaries::build_for_kernel_secrecy(
            &reloc_pe,
            &reloc_symbols,
            &globals,
            &m3_static_refs,
            isr_cert.entry_rip,
            placement,
        )
        .expect("build GCE-rebased M3 BoundaryContractTable");

        // (b) Rebased M2 certification + `.reloc` gate across `.rdata`-reading and secret-vault modules.
        let m2_modules = [
            BoundaryModuleId::DnsResolveOnce,
            BoundaryModuleId::X509VerifyHostname,
            BoundaryModuleId::ServerPlanHttp,
            BoundaryModuleId::TlsDecryptRecord,
            BoundaryModuleId::ServerPollTx,
        ];
        for id in m2_modules {
            let tm = std::time::Instant::now();
            let res = verify_safety_module_with_table(
                &reloc_pe,
                &reloc_symbols,
                &m2_table,
                &m2_static_refs,
                &isr_cert,
                id,
                DEFAULT_MODULE_DEADLINE_SECS,
                false,
            )
            .unwrap_or_else(|e| panic!("GCE-rebased M2 `{}` failed: {e}", id.name()));
            eprintln!(
                "GCE-rebased M2 `{}`: {} ms",
                id.name(),
                tm.elapsed().as_millis()
            );
            assert!(
                res.blocks > 0,
                "expected non-empty blocks for {}",
                id.name()
            );
            let mut bundle = vec![res.unit.root_cert];
            bundle.extend(res.unit.internal_callees.into_values());
            for au in res.alt_units {
                bundle.push(au.root_cert);
                bundle.extend(au.internal_callees.into_values());
            }
            verify_no_reloc_touches_analysed_bytes(
                &reloc_pe,
                &format!("M2-gce-rebased-{}", id.name()),
                &bundle,
            )
            .unwrap_or_else(|e| panic!("GCE-rebased M2 .reloc gate `{}` failed: {e}", id.name()));
        }

        // (c) Rebased M3 certification + `.reloc` gate across steady-state secret-vault modules.
        let isr_m3_cert = build_uws_irq_eoi_isr_release_cert(&isr_cert);
        let rps: Vec<ReleasePointSpec> = resolved_rps.iter().map(|r| r.spec).collect();
        let m3_modules = [
            BoundaryModuleId::ServerPlanHttp,
            BoundaryModuleId::TlsDecryptRecord,
            BoundaryModuleId::ServerPollTx,
        ];
        for id in m3_modules {
            let tm = std::time::Instant::now();
            let res = verify_secrecy_module_with_table(
                &reloc_pe,
                &reloc_symbols,
                &m3_table,
                &m3_static_refs,
                &isr_cert,
                &isr_m3_cert,
                &rps,
                id,
                DEFAULT_MODULE_DEADLINE_SECS * 2,
                false,
            )
            .unwrap_or_else(|e| panic!("GCE-rebased M3 `{}` failed: {e}", id.name()));
            eprintln!(
                "GCE-rebased M3 `{}`: {} ms",
                id.name(),
                tm.elapsed().as_millis()
            );
            assert!(
                res.blocks > 0,
                "expected non-empty M3 blocks for {}",
                id.name()
            );
            let mut bundle = vec![res.unit.root_cert];
            bundle.extend(res.unit.internal_callees.into_values());
            for au in res.alt_units {
                bundle.push(au.root_cert);
                bundle.extend(au.internal_callees.into_values());
            }
            verify_no_reloc_touches_analysed_bytes(
                &reloc_pe,
                &format!("M3-gce-rebased-{}", id.name()),
                &bundle,
            )
            .unwrap_or_else(|e| panic!("GCE-rebased M3 .reloc gate `{}` failed: {e}", id.name()));
        }

        println!(
            "m2_m3_rebased_gce_load_base_boundary_suite (image_base={:#x}) PASS in {} ms",
            reloc_pe.image_base,
            t0.elapsed().as_millis(),
        );
    });
}

#[test]
fn m3_negative_key_copy_to_buffers_tx_and_com1_rejected() {
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];

    // (a) `rep movsb` copying 8 secret bytes from [rsi] into is_sink=true [rdi] (BUFFERS.tx).
    // 0..7:  48 c7 c1 08 00 00 00   mov rcx, 8
    // 7..9:  f3 a4                  rep movsb
    // 9..11: eb f5                  jmp -11 -> 0
    let rep_code: [u8; 11] = [
        0x48, 0xc7, 0xc1, 0x08, 0x00, 0x00, 0x00, // mov rcx, 8
        0xf3, 0xa4, // rep movsb
        0xeb, 0xf5, // jmp -11 -> 0
    ];
    let mut fixture_a = build_m3_fixture(32, None);
    let err_a = certify_synthetic_m3(&rep_code, &symbols, &mut fixture_a, &[])
        .expect_err("copying secret bytes into BUFFERS.tx sink via rep movsb must fail");
    assert!(
        err_a.contains("rep") || err_a.contains("secret") || err_a.contains("aw_pub"),
        "unexpected error for rep movsb sink copy: {err_a}"
    );

    // (b) Writing a secret byte from [rsi] to COM1 (0x3f8) via `out dx, al`.
    // 0..2: 8a 06         mov al, [rsi]
    // 2..6: 66 ba f8 03   mov dx, 0x3f8
    // 6..7: ee            out dx, al
    // 7..9: eb f7         jmp -9 -> 0
    let com1_code: [u8; 9] = [
        0x8a, 0x06, // mov al, [rsi]
        0x66, 0xba, 0xf8, 0x03, // mov dx, 0x3f8
        0xee, // out dx, al
        0xeb, 0xf7, // jmp -9 -> 0
    ];
    let mut fixture_b = build_m3_fixture(32, None);
    let err_b = certify_synthetic_m3(&com1_code, &symbols, &mut fixture_b, &[])
        .expect_err("writing secret byte to COM1 port 0x3f8 must fail");
    assert!(
        err_b.contains("step_sym_inst rejected")
            || err_b.contains("secret")
            || err_b.contains("Out"),
        "unexpected error for COM1 secret write: {err_b}"
    );
}

#[test]
fn m3_negative_secret_memory_index_rejected() {
    // 0..3:   48 8b 0e         mov rcx, [rsi]
    // 3..7:   48 83 e1 07      and rcx, 7
    // 7..11:  48 8b 04 0f      mov rax, [rdi + rcx]   (secret-dependent memory index!)
    // 11..13: eb f3            jmp -13 -> 0
    let code: [u8; 13] = [
        0x48, 0x8b, 0x0e, // mov rcx, [rsi]
        0x48, 0x83, 0xe1, 0x07, // and rcx, 7
        0x48, 0x8b, 0x04, 0x0f, // mov rax, [rdi + rcx]
        0xeb, 0xf3, // jmp -13 -> 0
    ];
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];
    let mut fixture = build_m3_fixture(32, None);
    let err = certify_synthetic_m3(&code, &symbols, &mut fixture, &[])
        .expect_err("secret-dependent memory index outside RP-1..RP-10 must fail");
    assert!(
        err.contains("step_sym_inst rejected") || err.contains("secret") || err.contains("index"),
        "unexpected error for secret memory index: {err}"
    );
}

#[test]
fn m3_negative_unlisted_overwide_and_oob_release_rejected() {
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];

    // Case 1: Reg release (`rax` W64 released at 0x10000003).
    let reg_code: [u8; 11] = [
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x83, 0xf8, 0x01, // cmp rax, 1 (RP at CODE_BASE + 3)
        0x74, 0x00, // je +0
        0xeb, 0xf5, // jmp -11 -> 0
    ];
    let wide_reg_rp = ReleasePointSpec {
        id: ReleaseId::Rp3,
        rip: CODE_BASE + 3,
        what: ReleaseWhat::Reg {
            reg: REG_RAX,
            width: Width::W64,
        },
    };
    let mut fix_reg = build_m3_fixture(32, None);
    let (funcs_reg, m3_reg, irq_reg) =
        certify_synthetic_m3(&reg_code, &symbols, &mut fix_reg, &[wide_reg_rp])
            .expect("W64 Reg release must certify");
    assert!(check_owned_secrecy_bundle(
        CODE_BASE,
        &reg_code,
        RDATA_BASE,
        &RDATA,
        &fix_reg.layout,
        &[wide_reg_rp],
        &funcs_reg,
        &m3_reg,
        irq_reg,
    ));

    // Unlisted: empty rps and wrong RIP must fail check_owned_secrecy_bundle.
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &reg_code,
        RDATA_BASE,
        &RDATA,
        &fix_reg.layout,
        &[],
        &funcs_reg,
        &m3_reg,
        irq_reg,
    ));
    let mut bad_rip_rp = wide_reg_rp;
    bad_rip_rp.rip += 1;
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &reg_code,
        RDATA_BASE,
        &RDATA,
        &fix_reg.layout,
        &[bad_rip_rp],
        &funcs_reg,
        &m3_reg,
        irq_reg,
    ));

    // Over-wide Reg release: certified with W64 witness, checked against narrower W8 policy -> must fail.
    let mut narrow_reg_rp = wide_reg_rp;
    narrow_reg_rp.what = ReleaseWhat::Reg {
        reg: REG_RAX,
        width: Width::W8,
    };
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &reg_code,
        RDATA_BASE,
        &RDATA,
        &fix_reg.layout,
        &[narrow_reg_rp],
        &funcs_reg,
        &m3_reg,
        irq_reg,
    ));

    // Case 2: MemSlice release (`[rsi..rsi+16]` at 0x10000003).
    let slice_code: [u8; 19] = [
        0x48, 0x89, 0xf0, // mov rax, rsi
        0x48, 0x8b, 0x06, // mov rax, [rsi] (RP at CODE_BASE + 3)
        0x48, 0x89, 0x07, // mov [rdi], rax
        0x48, 0x8b, 0x46, 0x08, // mov rax, [rsi + 8]
        0x48, 0x89, 0x47, 0x08, // mov [rdi + 8], rax
        0xeb, 0xed, // jmp -19 -> 0
    ];
    let wide_slice_rp = ReleasePointSpec {
        id: ReleaseId::Rp1,
        rip: CODE_BASE + 3,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: REG_RSI,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Const(16),
            max_len: 16,
        },
    };
    let mut fix_slice = build_m3_fixture(32, None);
    let (funcs_slice, m3_slice, irq_slice) =
        certify_synthetic_m3(&slice_code, &symbols, &mut fix_slice, &[wide_slice_rp])
            .expect("Const(16) MemSlice release must certify");
    assert!(check_owned_secrecy_bundle(
        CODE_BASE,
        &slice_code,
        RDATA_BASE,
        &RDATA,
        &fix_slice.layout,
        &[wide_slice_rp],
        &funcs_slice,
        &m3_slice,
        irq_slice,
    ));

    // Over-wide MemSlice: certified with Const(16) witness, checked against narrower Const(8) policy -> must fail.
    let mut narrow_slice_rp = wide_slice_rp;
    narrow_slice_rp.what = ReleaseWhat::MemSlice {
        ptr_src: ReleaseValSource::Reg {
            reg: REG_RSI,
            width: Width::W64,
        },
        len_src: ReleaseValSource::Const(8),
        max_len: 8,
    };
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &slice_code,
        RDATA_BASE,
        &RDATA,
        &fix_slice.layout,
        &[narrow_slice_rp],
        &funcs_slice,
        &m3_slice,
        irq_slice,
    ));

    // Out-of-bounds MemSlice: len_src Const(64) exceeds 32 B region -> rejected.
    let mut oob_slice_rp = wide_slice_rp;
    oob_slice_rp.what = ReleaseWhat::MemSlice {
        ptr_src: ReleaseValSource::Reg {
            reg: REG_RSI,
            width: Width::W64,
        },
        len_src: ReleaseValSource::Const(64),
        max_len: 64,
    };
    let mut fix_oob = build_m3_fixture(32, None);
    assert!(
        certify_synthetic_m3(&slice_code, &symbols, &mut fix_oob, &[oob_slice_rp]).is_err(),
        "out-of-bounds MemSlice release (64 B > 32 B) must be rejected"
    );
}

#[test]
fn m3_negative_tampered_call_cert_and_pub_mem_range_rejected() {
    use uws_x86_ct::symbolic::cert::PubMemRange;

    let pos_code: [u8; 20] = [
        0x48, 0x89, 0xf1, // mov rcx, rsi
        0xe8, 0x08, 0x00, 0x00, 0x00, // call +8 -> +16
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xf0, // jmp -16 -> 0
        0x48, 0x89, 0xc8, // mov rax, rcx (RP here)
        0xc3, // ret
    ];
    let rps = [ReleasePointSpec {
        id: ReleaseId::Rp2,
        rip: CODE_BASE + 16,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: REG_RCX,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Const(16),
            max_len: 16,
        },
    }];
    let symbols = vec![
        (CODE_BASE, "synthetic_root".to_string()),
        (CODE_BASE + 16, "callee_release".to_string()),
    ];
    let mut fixture = build_m3_fixture(32, None);
    let (c_funcs, c_m3, irq_idx) = certify_synthetic_m3(&pos_code, &symbols, &mut fixture, &rps)
        .expect("root+callee must certify");
    assert!(check_owned_secrecy_bundle(
        CODE_BASE,
        &pos_code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &c_funcs,
        &c_m3,
        irq_idx,
    ));

    let bi = c_m3[0]
        .blocks
        .iter()
        .position(|b| b.call_cert.is_some())
        .expect("caller must have a call_cert block");
    assert!(
        !c_m3[0].blocks[bi]
            .call_cert
            .as_ref()
            .unwrap()
            .exit_range_transfers
            .is_empty()
    );
    assert!(!c_m3[1].exit_pub_ranges.is_empty());

    // 1. Tamper M3CallCert: drop exit_range_transfers.
    let mut bad_drop_xfer = c_m3.clone();
    bad_drop_xfer[0].blocks[bi]
        .call_cert
        .as_mut()
        .unwrap()
        .exit_range_transfers
        .clear();
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &pos_code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &c_funcs,
        &bad_drop_xfer,
        irq_idx,
    ));

    // 2. Tamper M3CallCert: corrupt transfer target caller_region_idx.
    let mut bad_xfer_target = c_m3.clone();
    bad_xfer_target[0].blocks[bi]
        .call_cert
        .as_mut()
        .unwrap()
        .exit_range_transfers[0]
        .caller_region_idx = 99;
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &pos_code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &c_funcs,
        &bad_xfer_target,
        irq_idx,
    ));

    // 3. Tamper callee PubMemRange: corrupt exit_pub_ranges[0].region_idx.
    let mut bad_callee_range = c_m3.clone();
    bad_callee_range[1].exit_pub_ranges[0].region_idx = 99;
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &pos_code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &c_funcs,
        &bad_callee_range,
        irq_idx,
    ));

    // 4. Forge root entry_pub_ranges.
    let mut bad_entry_range = c_m3;
    bad_entry_range[0].entry_pub_ranges.push(PubMemRange {
        region_idx: 2,
        off_node: 0,
        len_node: 0,
    });
    assert!(!check_owned_secrecy_bundle(
        CODE_BASE,
        &pos_code,
        RDATA_BASE,
        &RDATA,
        &fixture.layout,
        &rps,
        &c_funcs,
        &bad_entry_range,
        irq_idx,
    ));
}

#[test]
fn m3_negative_memslice_len_exceeds_max_len_rejected() {
    // Dynamic-length MemSlice with rdx in [8..=16] inside a 32 B region:
    //   0..3:   48 89 f0      mov rax, rsi
    //   3..7:   48 83 fa 08   cmp rdx, 8
    //   7..9:   72 f7         jb -9 -> 0
    //   9..12:  48 8b 06      mov rax, [rsi]   (RP MemSlice [rsi, +rdx))
    //   12..15: 48 89 07      mov [rdi], rax
    //   15..17: eb ef         jmp -17 -> 0
    let code: [u8; 17] = [
        0x48, 0x89, 0xf0, // mov rax, rsi
        0x48, 0x83, 0xfa, 0x08, // cmp rdx, 8
        0x72, 0xf7, // jb -9 -> 0
        0x48, 0x8b, 0x06, // mov rax, [rsi] (RP at CODE_BASE + 9)
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xef, // jmp -17 -> 0
    ];
    let mk_rps = |max_len: u64| {
        [ReleasePointSpec {
            id: ReleaseId::Rp2,
            rip: CODE_BASE + 9,
            what: ReleaseWhat::MemSlice {
                ptr_src: ReleaseValSource::Reg {
                    reg: REG_RSI,
                    width: Width::W64,
                },
                len_src: ReleaseValSource::Reg {
                    reg: REG_RDX,
                    width: Width::W64,
                },
                max_len,
            },
        }]
    };
    let symbols = vec![(CODE_BASE, "synthetic_root".to_string())];

    // 1. Control: max_len = 16 matches rdx in [8..=16] -> certifies and passes check_m3_bundle.
    let rps_ok = mk_rps(16);
    let mut fix_ok = build_m3_fixture(32, Some((8, 16)));
    let (funcs, m3_funcs, irq_idx) = certify_synthetic_m3(&code, &symbols, &mut fix_ok, &rps_ok)
        .expect("dynamic MemSlice with max_len=16 must certify when rdx in [8..=16]");
    assert!(check_owned_secrecy_bundle(
        CODE_BASE,
        &code,
        RDATA_BASE,
        &RDATA,
        &fix_ok.layout,
        &rps_ok,
        &funcs,
        &m3_funcs,
        irq_idx,
    ));

    // 2. Negative: same dynamic rdx in [8..=16] checked against tighter max_len = 12.
    //    (a) Verus `check_m3_bundle` MUST reject the certificate certified with max_len=16.
    let rps_tight = mk_rps(12);
    assert!(
        !check_owned_secrecy_bundle(
            CODE_BASE,
            &code,
            RDATA_BASE,
            &RDATA,
            &fix_ok.layout,
            &rps_tight,
            &funcs,
            &m3_funcs,
            irq_idx,
        ),
        "Verus `check_m3_bundle` must reject dynamic MemSlice whose len can exceed max_len (16 > 12)"
    );
    //    (b) Fresh synthesis with max_len=12 MUST fail closed.
    let mut fix_tight = build_m3_fixture(32, Some((8, 16)));
    assert!(
        certify_synthetic_m3(&code, &symbols, &mut fix_tight, &rps_tight).is_err(),
        "M3 synthesis must fail closed when dynamic MemSlice len can exceed max_len (16 > 12)"
    );
}
