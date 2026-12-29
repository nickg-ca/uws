#![allow(clippy::unusual_byte_groupings)]

//! Unit tests for interprocedural call synthesis, pointer classification, and M2 stack transfers.

use uws_ct_dag::dag::{SymDag, abs_word_from_node};
use uws_ct_dag::pe::PeSections;
use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::domain::*;
use uws_x86_ct::symbolic::step::SymCoreState;

fn on_large_stack<F: FnOnce() + Send + 'static>(f: F) {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(f)
        .expect("spawn test thread")
        .join()
        .expect("test thread panicked");
}

#[test]
fn test_static_const_region_skips_dyn_slice_live_net_memset() {
    use uws_ct_explorer::explorer::should_pull_ptr_region_into_static;
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{RegionValInv, RegionValInvKind};

    let inv = RegionValInv {
        region_idx: 5,
        start_off: 0x15d468,
        end_off: 0x15e028,
        stride: 0x5e0,
        field_off: 0x400,
        kind: RegionValInvKind::WordRange {
            width: Width::W64,
            lo: 0,
            hi: 1024,
        },
    };
    let invs = [inv];

    // Dynamic interior slice `&mut LIVE_NET.tls[i]` must stay out of `static_const_regions`.
    assert!(!should_pull_ptr_region_into_static(
        None,
        Some(42),
        5,
        &invs,
        Some(1_433_696),
        false,
    ));
    // Whole `&mut LIVE_NET` at offset 0 carries invariants and must still be pulled in.
    assert!(should_pull_ptr_region_into_static(
        Some(0),
        None,
        5,
        &invs,
        Some(1_433_696),
        false,
    ));
    // Static offset past all `RegionValInv` ranges does not pull the whole global in.
    assert!(!should_pull_ptr_region_into_static(
        Some(0x15e028),
        None,
        5,
        &invs,
        Some(1_433_696),
        false,
    ));
}

#[test]
fn test_byte_covered_by_region_inv() {
    use uws_ct_explorer::explorer::byte_covered_by_region_inv;
    use uws_x86_ct::symbolic::domain::{RegionValInv, RegionValInvKind};

    let invs = vec![
        RegionValInv {
            region_idx: 3,
            start_off: 0x20,
            end_off: 0x28,
            stride: 8,
            field_off: 0,
            kind: RegionValInvKind::PtrInRegion {
                target_region: 4,
                min_rem_len: 131_072,
                min_rem_const_node: 0,
                target_len_bound_step: 0,
            },
        },
        RegionValInv {
            region_idx: 3,
            start_off: 0x38,
            end_off: 0x40,
            stride: 8,
            field_off: 0,
            kind: RegionValInvKind::WordRange {
                width: Width::W64,
                lo: 0,
                hi: 81_920,
            },
        },
        RegionValInv {
            region_idx: 5,
            start_off: 0x15d468,
            end_off: 0x15da48,
            stride: 0x5e0,
            field_off: 0x400,
            kind: RegionValInvKind::WordRange {
                width: Width::W64,
                lo: 0,
                hi: 1024,
            },
        },
    ];

    // Single PtrInRegion field `0x20..0x28`.
    for off in 0x20..0x28 {
        assert!(byte_covered_by_region_inv(&invs, 3, off, false));
        assert!(byte_covered_by_region_inv(&invs, 3, off, true));
    }
    assert!(!byte_covered_by_region_inv(&invs, 3, 0x1f, false));
    assert!(!byte_covered_by_region_inv(&invs, 3, 0x28, false));
    assert!(!byte_covered_by_region_inv(&invs, 4, 0x20, false));

    // Single WordRange field `0x38..0x40`.
    for off in 0x38..0x40 {
        assert!(byte_covered_by_region_inv(&invs, 3, off, false));
        assert!(!byte_covered_by_region_inv(&invs, 3, off, true));
    }

    // Strided WordRange field (`0x15d468 + 0x400 = 0x15d868`, 8 bytes).
    for off in 0x15d868..0x15d870 {
        assert!(byte_covered_by_region_inv(&invs, 5, off, false));
        assert!(!byte_covered_by_region_inv(&invs, 5, off, true));
    }
    assert!(!byte_covered_by_region_inv(&invs, 5, 0x15d867, false));
    assert!(!byte_covered_by_region_inv(&invs, 5, 0x15d870, false));
}

#[test]
fn test_classify_caller_ptr_nested_inc_subslice() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_ct_explorer::explorer::classify_caller_ptr;
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    let mut dag = SymDag::new(4);
    let base = dag.var(0);
    let len = dag.var(1);
    let sp1 = dag.var(2);
    let sp2 = dag.var(3);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c1024 = dag.const_u64(1024);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: base,
        len_node: len,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];

    let len_minus_sp1 = dag.alu_val(Width::W64, AluOp::Sub, len, sp1);
    let sp1_plus_1 = dag.alu_val(Width::W64, AluOp::Add, sp1, c1);
    let rest1_len = dag.alu_val(Width::W64, AluOp::Sub, len, sp1_plus_1);
    let assumps = vec![
        Constraint::Ule { a: c1, b: len },
        Constraint::Ule { a: len, b: c1024 },
        Constraint::Ule { a: c1, b: sp1 },
        Constraint::Ult { a: sp1, b: len },
        Constraint::Ule {
            a: c2,
            b: len_minus_sp1,
        },
        Constraint::Ule { a: c1, b: sp2 },
        Constraint::Ult {
            a: sp2,
            b: rest1_len,
        },
    ];

    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let rbx0 = dag.addr_val(Some(base), Some(sp1), 1, 0, u64::MAX);
    let rbx1 = dag.unary_val(Width::W64, UnaryOp::Inc, rbx0);
    let r12_0 = dag.addr_val(Some(rbx1), Some(sp2), 1, 0, u64::MAX);
    let r12_1 = dag.unary_val(Width::W64, UnaryOp::Inc, r12_0);

    let res = classify_caller_ptr(&mut dag, &mut ctx, &regions, r12_1);
    let Some((hr, None, Some(dyn_off))) = res else {
        panic!("expected Some((0, None, Some(dyn_off))), got {res:?}");
    };
    assert_eq!(hr, 0);
    let base_plus_off = dag.alu_val(Width::W64, AluOp::Add, base, dyn_off);
    assert!(
        ctx.prove_eq(&mut dag, r12_1, base_plus_off).is_some(),
        "expected Eq(r12_1, base + dyn_off)"
    );
    assert!(
        ctx.prove_ule(&mut dag, dyn_off, len).is_some(),
        "expected Ule(dyn_off, len)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_classify_caller_ptr_const_region_nested_subslice() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_ct_explorer::explorer::classify_caller_ptr;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    let mut dag = SymDag::new(3);
    let req_line_len = dag.var(0);
    let sp1 = dag.var(1);
    let sp2 = dag.var(2);

    let rb = 0x1400d_51f8u64;
    let rl = 1_433_696u64;
    let rb_n = dag.const_u64(rb);
    let rl_n = dag.const_u64(rl);
    let c1 = dag.const_u64(1);
    let c8 = dag.const_u64(8);
    let c1020 = dag.const_u64(1020);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: rb_n,
        len_node: rl_n,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];

    let sp1_p1 = dag.addr_offset(sp1, 1);
    let rem1 = dag.alu_val(Width::W64, AluOp::Sub, req_line_len, sp1_p1);
    let assumps = vec![
        Constraint::Ule {
            a: req_line_len,
            b: c1020,
        },
        Constraint::Ule { a: c1, b: sp1 },
        Constraint::Ult {
            a: sp1,
            b: req_line_len,
        },
        Constraint::Ule { a: c1, b: sp2 },
        Constraint::Ult { a: sp2, b: rem1 },
    ];

    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let step1 = dag.addr_offset(sp1, rb + 1_432_137);
    let step2 = dag.addr_val(Some(step1), Some(sp2), 1, 0, u64::MAX);
    let r12 = dag.addr_offset(step2, 1);

    let res = classify_caller_ptr(&mut dag, &mut ctx, &regions, r12);
    let Some((hr, None, Some(off))) = res else {
        panic!("expected Some((0, None, Some(off))), got {res:?}");
    };
    assert_eq!(hr, 0);
    let rb_plus_off = dag.alu_val(Width::W64, AluOp::Add, rb_n, off);
    assert!(
        ctx.prove_eq(&mut dag, r12, rb_plus_off).is_some(),
        "expected Eq(r12, rb + off)"
    );
    let rem_len = dag.alu_val(Width::W64, AluOp::Sub, rl_n, off);
    assert!(
        ctx.prove_ule_depth(&mut dag, c8, rem_len, 2).is_some(),
        "expected Ule(8, 1433696 - off)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_classify_caller_ptr_right_assoc_nested_offset() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    let mut dag = SymDag::new(4);
    let dst = dag.var(0);
    let n0 = dag.var(1);
    let n1 = dag.var(2);
    let n3 = dag.var(3);
    let c320 = dag.const_u64(320);
    let c1311 = dag.const_u64(1311);
    let c24514 = dag.const_u64(24514);
    let c36 = dag.const_u64(36);

    let off2 = dag.addr_val(Some(n0), Some(n1), 1, 0, u64::MAX);
    let off3 = dag.addr_val(Some(n0), Some(n1), 1, 24, u64::MAX);
    let total = dag.addr_val(Some(n3), Some(off3), 1, 0, u64::MAX);
    let ptr = dag.alu_val(Width::W64, AluOp::Add, off2, dst);

    let regions = [MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: dst,
        len_node: c320,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let assumps = vec![
        Constraint::Ule { a: n0, b: c1311 },
        Constraint::Ule { a: n1, b: c24514 },
        Constraint::Ule { a: n3, b: c36 },
        Constraint::Ule { a: total, b: c320 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let classified =
        uws_ct_explorer::explorer::classify_caller_ptr(&mut dag, &mut ctx, &regions, ptr);
    let (hr, const_off, dyn_off_opt) =
        classified.expect("expected classify_caller_ptr to classify right-assoc nested offset");
    assert_eq!(hr, 0);
    assert_eq!(const_off, None);
    let dyn_off = dyn_off_opt.expect("expected dyn_off");
    assert!(ctx.prove_ule(&mut dag, dyn_off, c320).is_some());
    let sub_base = dag.alu_val(Width::W64, AluOp::Add, dst, dyn_off);
    assert!(ctx.prove_eq(&mut dag, ptr, sub_base).is_some());
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "check_proof_steps"
    );
}

#[test]
fn test_callee_reg_opt_split_rdata_slice() {
    on_large_stack(|| {
        use std::collections::HashMap;
        use uws_ct_dag::dag::{REG_R8, REG_RCX, REG_RDX, REG_RSP, SymDag, write_reg_local};
        use uws_ct_explorer::explorer::{
            BundleBuilder, SafetyExplorerConfig, check_owned_bundle, diagnose_owned_bundle,
        };
        use uws_x86_ct::isa::model::AluOp;

        let code_base: u64 = 0x14000_1000;
        let sentinel_rip: u64 = 0xDEAD_BEEF_0000_0001;
        let rdata_base: u64 = 0x14006_0000;
        let rdata = [0x41u8; 64];
        let stack_top: u64 = 0x0000_0000_8000_0000;
        let stack_floor: u64 = stack_top - 256 * 1024;
        let buf_base_vma: u64 = 0x0000_0000_3000_0000;

        // caller @ +0x00 (rcx=buf_ptr, rdx=rdata_ptr, r8=len)
        // opt_slice @ +0x34 (rcx=rdata_ptr, rdx=len) -> Option<&[u8]> in (RAX, RDX)
        // reader @ +0x48 (rcx=buf_ptr, rdx=len, r8=ptr, r9=len)
        #[rustfmt::skip]
    let code: Vec<u8> = vec![
        // +0x00 caller:
        0x48, 0x83, 0xec, 0x28,             // +0x00: sub $0x28, %rsp
        0x48, 0x89, 0x4c, 0x24, 0x20,       // +0x04: mov %rcx, 0x20(%rsp)
        0x48, 0x89, 0xd1,                   // +0x09: mov %rdx, %rcx
        0x4c, 0x89, 0xc2,                   // +0x0c: mov %r8, %rdx
        0xe8, 0x20, 0x00, 0x00, 0x00,       // +0x0f: call opt_slice (+0x34)
        0x48, 0x85, 0xc0,                   // +0x14: test %rax, %rax
        0x74, 0x12,                         // +0x17: je done (+0x2b)
        0x48, 0x8b, 0x4c, 0x24, 0x20,       // +0x19: mov 0x20(%rsp), %rcx
        0x49, 0x89, 0xc0,                   // +0x1e: mov %rax, %r8
        0x49, 0x89, 0xd1,                   // +0x21: mov %rdx, %r9
        0xe8, 0x1f, 0x00, 0x00, 0x00,       // +0x24: call reader (+0x48)
        0xeb, 0x02,                         // +0x29: jmp ret (+0x2d)
        0x31, 0xc0,                         // +0x2b: xor %eax, %eax
        0x48, 0x83, 0xc4, 0x28,             // +0x2d: add $0x28, %rsp
        0xc3,                               // +0x31: ret
        0x90, 0x90,                         // +0x32: nop; nop
        // +0x34 opt_slice:
        0x48, 0x83, 0xfa, 0x02,             // +0x34: cmp $2, %rdx
        0x72, 0x08,                         // +0x38: jb none (+0x42)
        0x48, 0x8d, 0x41, 0x01,             // +0x3a: lea 1(%rcx), %rax
        0x48, 0xff, 0xca,                   // +0x3e: dec %rdx
        0xc3,                               // +0x41: ret
        0x31, 0xc0,                         // +0x42: xor %eax, %eax
        0x4c, 0x89, 0xea,                   // +0x44: mov %r13, %rdx
        0xc3,                               // +0x47: ret
        // +0x48 reader:
        0x43, 0x0f, 0xb6, 0x44, 0x08, 0xff, // +0x48: movzbl -1(%r8,%r9,1), %eax
        0xc3,                               // +0x4e: ret
    ];
        for off in [
            0x00u64, 0x04, 0x09, 0x0c, 0x14, 0x19, 0x1e, 0x21, 0x34, 0x3a, 0x3e, 0x42, 0x44, 0x48,
        ] {
            assert!(
                decode_x86_64(&code, off as usize, code_base + off).is_some(),
                "decode failed at +0x{off:x}"
            );
        }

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
            (code_base, "test_reg_opt_caller".to_string()),
            (code_base + 0x34, "test_reg_opt_slice".to_string()),
            (code_base + 0x48, "test_reg_opt_reader".to_string()),
        ];

        let mut dag = SymDag::new(0);
        let _c0 = dag.const_u64(0);
        let _c1 = dag.const_u64(1);
        let ret_addr_node = dag.const_u64(sentinel_rip);
        let sb_node = dag.const_u64(stack_floor);
        let stack_len_n = dag.const_u64((stack_top - 8) - stack_floor);
        let ret_slot_base = dag.const_u64(stack_top - 8);
        let eight_n = dag.const_u64(8);
        let _rsp_plus_8 = dag.addr_offset(ret_slot_base, 8);
        let _stack_top_c = dag.const_u64(stack_top);

        let rb_n = dag.const_u64(rdata_base);
        let rl_n = dag.const_u64(rdata.len() as u64);
        let buf_b = dag.const_u64(buf_base_vma);
        let buf_l = dag.const_u64(64);

        let v_rptr = dag.alloc_var();
        let n_rptr = dag.var(v_rptr);
        let v_len = dag.alloc_var();
        let n_len = dag.var(v_len);
        let c64 = dag.const_u64(64);
        let off_n = dag.alu_val(Width::W64, AluOp::Sub, n_rptr, rb_n);
        let end_n = dag.alu_val(Width::W64, AluOp::Add, off_n, n_len);

        let regions = vec![
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: sb_node,
                len_node: stack_len_n,
                default_class: RegionDefault::Secret,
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
                base_node: rb_n,
                len_node: rl_n,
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

        let total_stack_span = dag.const_u64(256 * 1024);
        let preconditions = vec![
            Constraint::NoOverflowAdd {
                a: sb_node,
                b: total_stack_span,
            },
            Constraint::Ule { a: rb_n, b: n_rptr },
            Constraint::Ule { a: off_n, b: rl_n },
            Constraint::NoOverflowAdd { a: off_n, b: n_len },
            Constraint::Ule { a: end_n, b: rl_n },
            Constraint::Ule { a: n_len, b: c64 },
        ];

        let mut regs = [AbsByte::Const(0); 128];
        write_reg_local(
            &mut regs,
            REG_RCX,
            Width::W64,
            true,
            abs_word_from_node(buf_b),
        );
        write_reg_local(
            &mut regs,
            REG_RDX,
            Width::W64,
            true,
            abs_word_from_node(n_rptr),
        );
        write_reg_local(
            &mut regs,
            REG_R8,
            Width::W64,
            true,
            abs_word_from_node(n_len),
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
            rip: code_base,
        };

        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top,
            nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
            isr_entry_rip: 0,
            isr_postorder_idx: 0,
            isr_scratch_bytes: 0,
            single_trace_pub_rng: true,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        let root_cert = builder
            .certify_function(
                "test_reg_opt_caller".to_string(),
                code_base,
                dag,
                ret_addr_node,
                preconditions,
                regions,
                entry_core,
                Vec::new(),
            )
            .expect("caller -> opt_slice -> reader should certify cleanly");
        let mut bundle = builder.finalize_bundle(root_cert);

        let opt_cert = bundle
            .iter()
            .find(|f| f.entry_rip == code_base + 0x34)
            .expect("opt_slice certificate present");
        let alt = opt_cert
            .alt_exit
            .as_ref()
            .expect("opt_slice must have alt_exit for None branch");
        assert_eq!(
            &alt.exit_core.regs[0..8],
            &[AbsByte::Const(0); 8],
            "alt_exit RAX must be Const(0)"
        );
        assert!(
            opt_cert
                .postconditions
                .iter()
                .any(|c| matches!(c, Constraint::Ule { .. })),
            "opt_slice postconditions must include ImageRdata Ule bounds"
        );

        for f in &mut bundle {
            f.expected_irq_rip = None;
        }
        assert!(
            check_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            ),
            "check_owned_bundle failed: {}",
            diagnose_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            )
        );
    });
}

fn run_m2_pub_unknown_stack_rep_movsq_test(
    qwords: u32,
    frame_bytes: u32,
    expect_inductive_header: bool,
) {
    use std::collections::HashMap;
    use uws_ct_dag::dag::{REG_RCX, REG_RSP, SymDag, write_reg_local};
    use uws_ct_explorer::explorer::{
        BundleBuilder, OwnedTermCert, SafetyExplorerConfig, check_owned_bundle,
        diagnose_owned_bundle,
    };

    let code_base: u64 = 0x14000_1000;
    let sentinel_rip: u64 = 0x0000_dead_beef_0000;
    let rdata_base: u64 = 0x14006_0000;
    let rdata = vec![0x41u8; 64];
    let stack_top: u64 = 0x0000_0000_8000_0000;
    let stack_floor: u64 = stack_top - 4096;
    let dst_base: u64 = 0x0000_0000_3000_0000;

    let fb = frame_bytes.to_le_bytes();
    let qw = qwords.to_le_bytes();
    #[rustfmt::skip]
    let code: Vec<u8> = vec![
        // +0x00 caller (rcx = dst_base):
        0x48, 0x81, 0xec, fb[0], fb[1], fb[2], fb[3], // +0x00: sub $frame_bytes, %rsp
        0x48, 0x8d, 0x54, 0x24, 0x20,                 // +0x07: lea 0x20(%rsp), %rdx
        0x41, 0xb8, qw[0], qw[1], qw[2], qw[3],       // +0x0c: mov $qwords, %r8d
        0xe8, 0x0f, 0x00, 0x00, 0x00,                 // +0x12: call memcpy_qwords (+0x26)
        0x31, 0xc0,                                   // +0x17: xor %eax, %eax
        0x48, 0x81, 0xc4, fb[0], fb[1], fb[2], fb[3], // +0x19: add $frame_bytes, %rsp
        0xc3,                                         // +0x20: ret
        0x90, 0x90, 0x90, 0x90, 0x90,                 // +0x21..+0x26: nop padding
        // +0x26 memcpy_qwords (rcx = dst, rdx = src_stack, r8 = qwords):
        0x53,                                         // +0x26: push %rbx
        0x56,                                         // +0x27: push %rsi
        0x57,                                         // +0x28: push %rdi
        0x48, 0x89, 0xcf,                             // +0x29: mov %rcx, %rdi
        0x48, 0x89, 0xd6,                             // +0x2c: mov %rdx, %rsi
        0x4c, 0x89, 0xc1,                             // +0x2f: mov %r8, %rcx
        0xf3, 0x48, 0xa5,                             // +0x32: rep movsq
        0x5f,                                         // +0x35: pop %rdi
        0x5e,                                         // +0x36: pop %rsi
        0x5b,                                         // +0x37: pop %rbx
        0xc3,                                         // +0x38: ret
    ];
    for off in [
        0x00u64, 0x07, 0x0c, 0x12, 0x17, 0x19, 0x20, 0x26, 0x27, 0x28, 0x29, 0x2c, 0x2f, 0x32,
        0x35, 0x36, 0x37, 0x38,
    ] {
        assert!(
            decode_x86_64(&code, off as usize, code_base + off).is_some(),
            "decode failed at +0x{off:x}"
        );
    }

    let pe = PeSections {
        image_base: 0x14000_0000,
        code_base,
        code,
        rdata_base,
        rdata: rdata.clone(),
        reloc_ranges: Vec::new(),
        rw_ranges: Vec::new(),
        entry_point: 0,
        section_rvas: Vec::new(),
    };
    let symbols = vec![
        (code_base, "test_pub_stack_caller".to_string()),
        (code_base + 0x26, "test_pub_stack_memcpy_qwords".to_string()),
    ];

    let mut dag = SymDag::new(0);
    let _c0 = dag.const_u64(0);
    let _c1 = dag.const_u64(1);
    let ret_addr_node = dag.const_u64(sentinel_rip);
    let sb_node = dag.const_u64(stack_floor);
    let stack_len_n = dag.const_u64((stack_top - 8) - stack_floor);
    let ret_slot_base = dag.const_u64(stack_top - 8);
    let eight_n = dag.const_u64(8);
    let rb_n = dag.const_u64(rdata_base);
    let rl_n = dag.const_u64(rdata.len() as u64);
    let dst_b = dag.const_u64(dst_base);
    let dst_l = dag.const_u64((qwords as u64) * 8 + 16);
    let _rsp_plus_8 = dag.addr_offset(ret_slot_base, 8);
    let _stack_top_c = dag.const_u64(stack_top);

    let regions = vec![
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: sb_node,
            len_node: stack_len_n,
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
            base_node: rb_n,
            len_node: rl_n,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: dst_b,
            len_node: dst_l,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
    ];

    let mut regs = [AbsByte::Const(0); 128];
    write_reg_local(
        &mut regs,
        REG_RCX,
        Width::W64,
        true,
        abs_word_from_node(dst_b),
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
        rip: code_base,
    };

    let mut builder =
        BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top,
        nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
        isr_entry_rip: 0,
        isr_postorder_idx: 0,
        isr_scratch_bytes: 0,
        single_trace_pub_rng: true,
        verbose: false,
        func_static_refs: HashMap::new(),
    });
    let root_cert = builder
        .certify_function(
            "test_pub_stack_caller".to_string(),
            code_base,
            dag,
            ret_addr_node,
            Vec::new(),
            regions,
            entry_core,
            Vec::new(),
        )
        .expect("caller -> memcpy_qwords over PubUnknown stack should certify");
    let mut bundle = builder.finalize_bundle(root_cert);

    let callee_cert = bundle
        .iter()
        .find(|f| f.entry_rip == code_base + 0x26)
        .expect("memcpy_qwords certificate present");
    assert_eq!(
        callee_cert.regions[0].default_class,
        RegionDefault::PubUnknown,
        "callee StackFrame must inherit PubUnknown"
    );
    if expect_inductive_header {
        assert!(
            callee_cert.blocks.iter().any(|b| matches!(
                b.term,
                OwnedTermCert::Rep(ref r)
                    if r.done_edge.is_some() && r.loop_edge.is_some()
            )),
            "expected inductive RepCert header block with both done_edge and loop_edge"
        );
    }

    for f in &mut bundle {
        f.expected_irq_rip = None;
    }
    assert!(
        check_owned_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            sentinel_rip,
            &bundle,
        ),
        "check_owned_bundle failed: {}",
        diagnose_owned_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            sentinel_rip,
            &bundle,
        )
    );
}

#[test]
fn test_m2_pub_unknown_stack_rep_movsq_to_pub_global() {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| run_m2_pub_unknown_stack_rep_movsq_test(2, 0x38, false))
        .expect("spawn test thread")
        .join()
        .expect("test thread panicked");
}

#[test]
fn test_m2_pub_unknown_stack_rep_movsq_inductive_to_pub_global() {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| run_m2_pub_unknown_stack_rep_movsq_test(80, 0x300, true))
        .expect("spawn test thread")
        .join()
        .expect("test thread panicked");
}

#[test]
fn test_m2_pub_unknown_stack_save_floor_preserves_callee_saved_reg() {
    on_large_stack(|| {
        use std::collections::HashMap;
        use uws_ct_dag::dag::{REG_RCX, REG_RDX, REG_RSI, REG_RSP, SymDag, write_reg_local};
        use uws_ct_explorer::explorer::{
            BundleBuilder, SafetyExplorerConfig, check_owned_bundle, diagnose_owned_bundle,
        };

        let code_base: u64 = 0x14000_1000;
        let sentinel_rip: u64 = 0x0000_dead_beef_0000;
        let rdata_base: u64 = 0x14006_0000;
        let rdata = vec![0x41u8; 64];
        let stack_top: u64 = 0x0000_0000_8000_0000;
        let stack_floor: u64 = stack_top - 4096;
        let dst_base: u64 = 0x0000_0000_3000_0000;

        #[rustfmt::skip]
    let code: Vec<u8> = vec![
        // +0x00 caller (rcx = dst_ptr, rdx = n_sym):
        0x56,                         // +0x00: push %rsi
        0x48, 0x83, 0xec, 0x20,       // +0x01: sub $0x20, %rsp
        0x48, 0x89, 0xce,             // +0x05: mov %rcx, %rsi
        0x49, 0x89, 0xd0,             // +0x08: mov %rdx, %r8
        0x48, 0x83, 0xfa, 0x08,       // +0x0b: cmp $8, %rdx
        0x77, 0x08,                   // +0x0f: ja .Ldone (+0x19)
        0xe8, 0x1a, 0x00, 0x00, 0x00, // +0x11: call middle (+0x30)
        0x48, 0x89, 0x06,             // +0x16: mov %rax, (%rsi)
        // .Ldone (+0x19):
        0x31, 0xc0,                   // +0x19: xor %eax, %eax
        0x48, 0x83, 0xc4, 0x20,       // +0x1b: add $0x20, %rsp
        0x5e,                         // +0x1f: pop %rsi
        0xc3,                         // +0x20: ret
        0x90, 0x90, 0x90, 0x90, 0x90, // +0x21..+0x26
        0x90, 0x90, 0x90, 0x90, 0x90, // +0x26..+0x2b
        0x90, 0x90, 0x90, 0x90, 0x90, // +0x2b..+0x30
        // +0x30 middle (r8 = n_sym <= 8):
        0x56,                         // +0x30: push %rsi
        0x48, 0x83, 0xec, 0x28,       // +0x31: sub $0x28, %rsp
        0x4d, 0x85, 0xc0,             // +0x35: test %r8, %r8
        0x74, 0x0a,                   // +0x38: je .Lret (+0x44)
        0x48, 0x8d, 0x4c, 0x24, 0x20, // +0x3a: lea 0x20(%rsp), %rcx
        0xe8, 0x1c, 0x00, 0x00, 0x00, // +0x3f: call leaf_zero_n (+0x60)
        // .Lret (+0x44):
        0xb8, 0x42, 0x00, 0x00, 0x00, // +0x44: mov $0x42, %eax
        0x48, 0x83, 0xc4, 0x28,       // +0x49: add $0x28, %rsp
        0x5e,                         // +0x4d: pop %rsi
        0xc3,                         // +0x4e: ret
        0x90, 0x90, 0x90, 0x90, 0x90, // +0x4f..+0x54
        0x90, 0x90, 0x90, 0x90, 0x90, // +0x54..+0x59
        0x90, 0x90, 0x90, 0x90, 0x90, // +0x59..+0x5e
        0x90, 0x90,                   // +0x5e..+0x60
        // +0x60 leaf_zero_n (rcx = dst, r8 = n):
        0x57,                         // +0x60: push %rdi
        0x48, 0x89, 0xcf,             // +0x61: mov %rcx, %rdi
        0x4c, 0x89, 0xc1,             // +0x64: mov %r8, %rcx
        0x31, 0xc0,                   // +0x67: xor %eax, %eax
        0xf3, 0xaa,                   // +0x69: rep stosb
        0x5f,                         // +0x6b: pop %rdi
        0xc3,                         // +0x6c: ret
    ];
        for off in [
            0x00u64, 0x01, 0x05, 0x08, 0x0b, 0x0f, 0x11, 0x16, 0x19, 0x1b, 0x1f, 0x20, 0x30, 0x31,
            0x35, 0x38, 0x3a, 0x3f, 0x44, 0x49, 0x4d, 0x4e, 0x60, 0x61, 0x64, 0x67, 0x69, 0x6b,
            0x6c,
        ] {
            assert!(
                decode_x86_64(&code, off as usize, code_base + off).is_some(),
                "decode failed at +0x{off:x}"
            );
        }

        let pe = PeSections {
            image_base: 0x14000_0000,
            code_base,
            code,
            rdata_base,
            rdata: rdata.clone(),
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            entry_point: 0,
            section_rvas: Vec::new(),
        };
        let symbols = vec![
            (code_base, "test_save_floor_caller".to_string()),
            (code_base + 0x30, "test_save_floor_middle".to_string()),
            (code_base + 0x60, "test_save_floor_leaf_zero_n".to_string()),
        ];

        let mut dag = SymDag::new(1);
        let v_n = dag.var(0);
        let _c0 = dag.const_u64(0);
        let _c1 = dag.const_u64(1);
        let ret_addr_node = dag.const_u64(sentinel_rip);
        let sb_node = dag.const_u64(stack_floor);
        let stack_len_n = dag.const_u64((stack_top - 8) - stack_floor);
        let ret_slot_base = dag.const_u64(stack_top - 8);
        let eight_n = dag.const_u64(8);
        let rb_n = dag.const_u64(rdata_base);
        let rl_n = dag.const_u64(rdata.len() as u64);
        let dst_b = dag.const_u64(dst_base);
        let dst_l = dag.const_u64(16);
        let _rsp_plus_8 = dag.addr_offset(ret_slot_base, 8);
        let _stack_top_c = dag.const_u64(stack_top);

        let regions = vec![
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: sb_node,
                len_node: stack_len_n,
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
                base_node: rb_n,
                len_node: rl_n,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: dst_b,
                len_node: dst_l,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            },
        ];

        let mut regs = [AbsByte::Const(0); 128];
        write_reg_local(
            &mut regs,
            REG_RCX,
            Width::W64,
            true,
            abs_word_from_node(dst_b),
        );
        write_reg_local(
            &mut regs,
            REG_RDX,
            Width::W64,
            true,
            abs_word_from_node(v_n),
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
            rip: code_base,
        };

        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top,
            nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
            isr_entry_rip: 0,
            isr_postorder_idx: 0,
            isr_scratch_bytes: 0,
            single_trace_pub_rng: true,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        let root_cert = builder
            .certify_function(
                "test_save_floor_caller".to_string(),
                code_base,
                dag,
                ret_addr_node,
                Vec::new(),
                regions,
                entry_core,
                Vec::new(),
            )
            .expect("caller -> middle -> leaf_zero_n should preserve RSI across PubUnknown stack");
        let mut bundle = builder.finalize_bundle(root_cert);

        let middle_cert = bundle
            .iter()
            .find(|f| f.entry_rip == code_base + 0x30)
            .expect("middle certificate present");
        let rsi_base = (REG_RSI as usize) * 8;
        for k in 0..8 {
            assert!(
                matches!(
                    middle_cert.exit_core.regs[rsi_base + k],
                    AbsByte::PubExpr { .. }
                ),
                "middle exit_core RSI byte {k} should remain PubExpr, got {:?}",
                middle_cert.exit_core.regs[rsi_base + k]
            );
        }

        for f in &mut bundle {
            f.expected_irq_rip = None;
        }
        assert!(
            check_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            ),
            "check_owned_bundle failed: {}",
            diagnose_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            )
        );
    });
}

#[test]
fn test_tighten_store_sub_range_for_invs_exact_rx_buf_bound() {
    use uws_ct_dag::dag::{ProofCtx, REG_RAX, REG_RDI, SymDag, write_reg_local};
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, RegionValInv, RegionValInvKind,
    };
    use uws_x86_ct::symbolic::step::{MAX_OVERRIDES, word_from_const_u64, write_mem_abs_exec};

    let live_net_base: u64 = 0x14007_57d8;
    let live_net_len: u64 = 0x15_e060;
    let rdata_base: u64 = 0x14005_0000;
    let rdata = vec![0u8; 64];

    // Case 1: exact TcpConn::handle_segment @ 0x14002a44f 1-byte overshoot.
    for &(tcp_off, expected_hi) in &[(0x15d468u32, 0x15d868u32), (0x15da48u32, 0x15de48u32)] {
        let mut dag = SymDag::new(3);
        let r10 = dag.var(0);
        let v_rx_len = dag.var(1);
        let r8 = dag.var(2);
        let c_1024 = dag.const_u64(1024);
        let rem = dag.alu_val(Width::W64, AluOp::Sub, c_1024, v_rx_len);
        let rax = dag.addr_val(Some(r10), Some(v_rx_len), 1, 0, u64::MAX);
        let c_base = dag.const_u64(live_net_base);
        let c_len = dag.const_u64(live_net_len);
        let c_tcp_ptr = dag.const_u64(live_net_base + (tcp_off as u64));
        let rdi_n = dag.alu_val(Width::W64, AluOp::Add, v_rx_len, c_tcp_ptr);

        let regions = vec![MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: c_base,
            len_node: c_len,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        }];
        let region_invs = vec![
            RegionValInv {
                region_idx: 0,
                start_off: 0x15d468,
                end_off: 0x15da48,
                stride: 0x5e0,
                field_off: 0x400,
                kind: RegionValInvKind::WordRange {
                    width: Width::W64,
                    lo: 0,
                    hi: 1024,
                },
            },
            RegionValInv {
                region_idx: 0,
                start_off: 0x15da48,
                end_off: 0x15e028,
                stride: 0x5e0,
                field_off: 0x400,
                kind: RegionValInvKind::WordRange {
                    width: Width::W64,
                    lo: 0,
                    hi: 1024,
                },
            },
        ];

        let prems = vec![
            Constraint::Ule {
                a: v_rx_len,
                b: c_1024,
            },
            Constraint::Ule { a: r8, b: rem },
            Constraint::Ult { a: r10, b: r8 },
            Constraint::Ule { a: rax, b: c_1024 },
        ];
        let mut ctx = ProofCtx::new(prems);
        ctx.import_premises_and_saturate(&mut dag);

        let mut regs = [AbsByte::Const(0); 128];
        write_reg_local(&mut regs, 10, Width::W64, true, abs_word_from_node(r10));
        write_reg_local(
            &mut regs,
            REG_RDI,
            Width::W64,
            true,
            abs_word_from_node(rdi_n),
        );

        let addr = MemAddr {
            base: Some(10),
            index: Some((REG_RDI, 1)),
            disp: 0,
            rip_rel: false,
        };
        let mut mc = ctx
            .prove_mem_access(
                &mut dag,
                &regions,
                rdata_base,
                &rdata,
                &regs,
                addr,
                0x14002_a453,
                Width::W8,
                false,
            )
            .expect("prove_mem_access should succeed on loop-header rx_buf sum");
        let sr_before = mc
            .sub_range
            .expect("expected initial MemSubRangeCert before tightening");
        assert_eq!(sr_before.lo, tcp_off);
        assert_eq!(
            sr_before.hi,
            expected_hi + 1,
            "expected initial 1-byte overshoot before tightening"
        );

        let mut ovs = [TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Const(0),
        }; MAX_OVERRIDES];
        let mut ov_len = 0usize;
        assert!(
            !write_mem_abs_exec(
                &dag.nodes,
                dag.num_vars,
                &regions,
                &region_invs,
                &ctx.steps,
                rdata_base,
                &rdata,
                &mut ovs,
                &mut ov_len,
                Width::W8,
                word_from_const_u64(0x41),
                &mc,
            ),
            "write_mem_abs_exec should reject untightened 1-byte overshoot"
        );

        uws_ct_explorer::explorer::tighten_store_sub_range_for_invs(
            &mut dag,
            &mut ctx,
            &regions,
            &region_invs,
            Width::W8,
            &mut mc,
        );
        let sr_after = mc
            .sub_range
            .expect("expected narrowed MemSubRangeCert after tightening");
        assert_eq!(sr_after.lo, tcp_off);
        assert_eq!(sr_after.hi, expected_hi);

        let mut ov_len_after = 0usize;
        assert!(
            write_mem_abs_exec(
                &dag.nodes,
                dag.num_vars,
                &regions,
                &region_invs,
                &ctx.steps,
                rdata_base,
                &rdata,
                &mut ovs,
                &mut ov_len_after,
                Width::W8,
                word_from_const_u64(0x41),
                &mc,
            ),
            "write_mem_abs_exec failed after tightening for tcp_off=0x{tcp_off:x} sub_range={sr_after:?}"
        );
    }

    // Case 2: `lo` tightening from `None` sub_range.
    {
        let mut dag = SymDag::new(1);
        let off_var = dag.var(0);
        let c_base = dag.const_u64(0x2000_0000);
        let c_len = dag.const_u64(0x2000);
        let c_0x200 = dag.const_u64(0x200);
        let c_8 = dag.const_u64(8);
        let sum_wb = dag.alu_val(Width::W64, AluOp::Add, off_var, c_8);

        let regions = vec![MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: c_base,
            len_node: c_len,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        }];
        let region_invs = vec![RegionValInv {
            region_idx: 0,
            start_off: 0x100,
            end_off: 0x200,
            stride: 0x100,
            field_off: 0x80,
            kind: RegionValInvKind::WordRange {
                width: Width::W64,
                lo: 0,
                hi: 1024,
            },
        }];
        let prems = vec![
            Constraint::Ule {
                a: c_0x200,
                b: off_var,
            },
            Constraint::NoOverflowAdd { a: off_var, b: c_8 },
            Constraint::Ule {
                a: sum_wb,
                b: c_len,
            },
        ];
        let mut ctx = ProofCtx::new(prems);
        ctx.import_premises_and_saturate(&mut dag);

        let mut regs = [AbsByte::Const(0); 128];
        write_reg_local(
            &mut regs,
            REG_RDI,
            Width::W64,
            true,
            abs_word_from_node(c_base),
        );
        write_reg_local(
            &mut regs,
            REG_RAX,
            Width::W64,
            true,
            abs_word_from_node(off_var),
        );

        let addr = MemAddr {
            base: Some(REG_RDI),
            index: Some((REG_RAX, 1)),
            disp: 0,
            rip_rel: false,
        };
        let mut mc = ctx
            .prove_mem_access(
                &mut dag,
                &regions,
                rdata_base,
                &rdata,
                &regs,
                addr,
                0x14002_b000,
                Width::W64,
                false,
            )
            .expect("prove_mem_access should succeed for [rdi + rax]");
        assert!(
            mc.sub_range.is_none(),
            "expected initial sub_range to be None, got {:?}",
            mc.sub_range
        );

        let mut ovs = [TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Const(0),
        }; MAX_OVERRIDES];
        let mut ov_len = 0usize;
        assert!(
            !write_mem_abs_exec(
                &dag.nodes,
                dag.num_vars,
                &regions,
                &region_invs,
                &ctx.steps,
                rdata_base,
                &rdata,
                &mut ovs,
                &mut ov_len,
                Width::W64,
                word_from_const_u64(0x41),
                &mc,
            ),
            "write_mem_abs_exec should reject unnarrowed store above region_inv"
        );

        uws_ct_explorer::explorer::tighten_store_sub_range_for_invs(
            &mut dag,
            &mut ctx,
            &regions,
            &region_invs,
            Width::W64,
            &mut mc,
        );
        let sr = mc.sub_range.expect("expected lo-tightened MemSubRangeCert");
        assert_eq!(sr.lo, 0x200);
        assert_eq!(sr.hi, 0x2000);

        let mut ov_len_after = 0usize;
        assert!(
            write_mem_abs_exec(
                &dag.nodes,
                dag.num_vars,
                &regions,
                &region_invs,
                &ctx.steps,
                rdata_base,
                &rdata,
                &mut ovs,
                &mut ov_len_after,
                Width::W64,
                word_from_const_u64(0x41),
                &mc,
            ),
            "write_mem_abs_exec failed after lo tightening: sub_range={sr:?}"
        );
    }
}

#[test]
fn test_callee_scalar_ub_cands_sub_cancellation_and_find_header_end() {
    use uws_ct_dag::dag::{ProofCtx, REG_RCX, REG_RDX, SymDag, write_reg_local};
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind, SymFlags,
    };

    // Part A: `collect_callee_scalar_ub_cands` on `Add(v_rx_len, r8)` and `AddrVal(v_rx_len, r8, 1, 0)`.
    {
        let mut dag = SymDag::new(3);
        let v_rx_len = dag.var(0);
        let _payload_len = dag.var(1);
        let r8 = dag.var(2);
        let c_1024 = dag.const_u64(1024);
        let rem = dag.alu_val(Width::W64, AluOp::Sub, c_1024, v_rx_len);

        let prems = vec![
            Constraint::Ule {
                a: v_rx_len,
                b: c_1024,
            },
            Constraint::Ule { a: r8, b: rem },
            Constraint::Ule { a: r8, b: c_1024 },
        ];
        let mut ctx = ProofCtx::new(prems);
        ctx.import_premises_and_saturate(&mut dag);

        let sum_alu = dag.alu_val(Width::W64, AluOp::Add, r8, v_rx_len);
        let sum_addr = dag.addr_val(Some(v_rx_len), Some(r8), 1, 0, u64::MAX);

        assert_eq!(
            ctx.tight_const_max_of(&dag, sum_alu),
            Some(2048),
            "compositional tight_const_max_of should over-approximate sum_alu as 2048"
        );
        assert_eq!(
            ctx.tight_const_max_of(&dag, sum_addr),
            Some(2048),
            "compositional tight_const_max_of should over-approximate sum_addr as 2048"
        );
        assert_eq!(
            uws_ct_explorer::explorer::collect_callee_scalar_ub_cands(&dag, &ctx, sum_alu, None),
            vec![(1024, 3), (2048, 2)]
        );
        assert!(
            ctx.prove_ule_depth(&mut dag, sum_alu, c_1024, 3).is_some(),
            "prove_ule_depth(sum_alu, 1024, 3) should succeed via Sub-cancellation"
        );

        let addr_cands =
            uws_ct_explorer::explorer::collect_callee_scalar_ub_cands(&dag, &ctx, sum_addr, None);
        assert_eq!(addr_cands.first().copied(), Some((1024, 3)));
        assert!(
            ctx.prove_ule_depth(&mut dag, sum_addr, c_1024, 3).is_some(),
            "prove_ule_depth(sum_addr, 1024, 3) should succeed via Sub-cancellation"
        );

        assert_eq!(
            uws_ct_explorer::explorer::collect_callee_scalar_ub_cands(&dag, &ctx, v_rx_len, None),
            vec![(1024, 2)]
        );
    }

    // Part B: `find_header_end @ 0x140026518..0x14002652c` on `LIVE_NET.tcp1`.
    {
        let live_net_base: u64 = 0x14007_51f8;
        let live_net_len: u64 = 0x15_e060;
        let rdata_base: u64 = 0x14005_0000;
        let rdata = vec![0u8; 64];

        let check_with_ub = |ub: u64| -> bool {
            let mut dag = SymDag::new(2);
            let len = dag.var(0);
            let idx = dag.var(1);
            let c_1 = dag.const_u64(1);
            let c_4 = dag.const_u64(4);
            let c_ub = dag.const_u64(ub);
            let c_base = dag.const_u64(live_net_base);
            let c_len = dag.const_u64(live_net_len);
            let rcx_ptr = dag.const_u64(0x1401d_2c40); // LIVE_NET + 0x15da48
            let c_m3 = dag.const_u64(0xffff_ffff_ffff_fffdu64);
            let r8 = dag.alu_val(Width::W64, AluOp::Add, len, c_m3);
            let cf_cmp4 = dag.alu_flag(
                Width::W64,
                AluOp::Cmp,
                FlagId::Cf,
                len,
                c_4,
                AbsFlagPub::Const(false),
            );
            let cc_ae = dag.cond_code(
                0x3,
                SymFlags {
                    cf: AbsFlag::Sym(cf_cmp4),
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag: AbsFlag::Secret,
                },
            );

            let regions = vec![MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: c_base,
                len_node: c_len,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            }];
            let prems = vec![
                Constraint::Ule { a: c_1, b: len },
                Constraint::Ule { a: len, b: c_ub },
                Constraint::FlagEq {
                    flag_node: cc_ae,
                    val: true,
                },
                Constraint::Ult { a: idx, b: r8 },
            ];
            let mut ctx = ProofCtx::new(prems);
            ctx.import_premises_and_saturate(&mut dag);

            let mut regs = [AbsByte::Const(0); 128];
            write_reg_local(
                &mut regs,
                REG_RCX,
                Width::W64,
                true,
                abs_word_from_node(rcx_ptr),
            );
            write_reg_local(
                &mut regs,
                REG_RDX,
                Width::W64,
                true,
                abs_word_from_node(idx),
            );

            for disp in [0i64, 1, 2, 3] {
                let addr = MemAddr {
                    base: Some(REG_RCX),
                    index: Some((REG_RDX, 1)),
                    disp,
                    rip_rel: false,
                };
                if ctx
                    .prove_mem_access(
                        &mut dag,
                        &regions,
                        rdata_base,
                        &rdata,
                        &regs,
                        addr,
                        0x14002_651c,
                        Width::W8,
                        true,
                    )
                    .is_none()
                {
                    return false;
                }
            }
            true
        };

        assert!(
            !check_with_ub(2048),
            "ub=2048 should fail on LIVE_NET.tcp1 (2045 > 1560)"
        );
        assert!(
            check_with_ub(1024),
            "ub=1024 should satisfy all 4 find_header_end loads on LIVE_NET.tcp1"
        );
    }
}

#[test]
fn test_dyn_cap_var_shares_callee_cache_across_offsets() {
    on_large_stack(|| {
        use std::collections::HashMap;
        use uws_ct_dag::dag::{
            REG_RCX, REG_RDX, REG_RSP, SymDag, abs_word_from_node, write_reg_local,
        };
        use uws_ct_explorer::explorer::{
            BundleBuilder, SafetyExplorerConfig, check_owned_bundle, diagnose_owned_bundle,
        };
        use uws_x86_ct::isa::model::Width;
        use uws_x86_ct::symbolic::domain::{
            AbsFlag, Constraint, MemRegionSpec, RegionDefault, RegionKind, SymFlags,
        };

        let code_base: u64 = 0x14000_1000;
        let sentinel_rip: u64 = 0x0000_dead_beef_0000;
        let rdata_base: u64 = 0x14005_0000;
        let rdata = vec![0u8; 64];
        let stack_top: u64 = 0x0000_7000_0008_0000;
        let stack_floor: u64 = stack_top - 4096;
        let buf_base_val: u64 = 0x3000_0000;

        // Caller (+0x00, rdx = idx <= 32): calls leaf (+0x60) twice at two different constant
        // offsets inside the 4096-byte buffer (`buf + idx + 100`, len 64) and (`buf + idx + 2500`, len 64).
        // Without `dyn_cap_vars`, the two dynamic sub-slice capacities (max 3996 vs 1596) miss cache!
        let mut code = vec![
            0x56, // +0x00: push %rsi
            0x48, 0x89, 0xd6, // +0x01: mov %rdx, %rsi
            0x48, 0x83, 0xec, 0x20, // +0x04: sub $0x20, %rsp
            // Call 1: rcx = 0x30000000 + rsi + 100, rdx = 64; call +0x60 (fallthrough = +0x1d -> rel = 0x43)
            0x48, 0xc7, 0xc1, 0x00, 0x00, 0x00, 0x30, // +0x08: mov $0x30000000, %rcx
            0x48, 0x01, 0xf1, // +0x0f: add %rsi, %rcx
            0x48, 0x83, 0xc1, 0x64, // +0x12: add $100, %rcx
            0xba, 0x40, 0x00, 0x00, 0x00, // +0x16: mov $64, %edx
            0xe8, 0x40, 0x00, 0x00, 0x00, // +0x1b: call +0x60 (+0x20 + 0x40 = +0x60)
            // Call 2: rcx = 0x30000000 + rsi + 2500, rdx = 64; call +0x60 (fallthrough = +0x3a -> rel = 0x26)
            0x48, 0xc7, 0xc1, 0x00, 0x00, 0x00, 0x30, // +0x20: mov $0x30000000, %rcx
            0x48, 0x01, 0xf1, // +0x27: add %rsi, %rcx
            0x48, 0x81, 0xc1, 0xc4, 0x09, 0x00, 0x00, // +0x2a: add $2500, %rcx
            0xba, 0x40, 0x00, 0x00, 0x00, // +0x31: mov $64, %edx
            0xe8, 0x25, 0x00, 0x00, 0x00, // +0x36: call +0x60 (+0x3b + 0x25 = +0x60)
            0x48, 0x83, 0xc4, 0x20, // +0x3b: add $0x20, %rsp
            0x5e, // +0x3f: pop %rsi
            0xc3, // +0x40: ret
        ];
        while code.len() < 0x60 {
            code.push(0x90);
        }
        // Leaf (+0x60): reads 1 byte at [rcx + 63] so it uses the slice region (no write -> StackArgRo on refine).
        code.extend_from_slice(&[
            0x0f, 0xb6, 0x41, 0x3f, // +0x60: movzbl 0x3f(%rcx), %eax
            0xc3, // +0x64: ret
        ]);
        for off in [
            0x00usize, 0x01, 0x04, 0x08, 0x0f, 0x12, 0x16, 0x1b, 0x20, 0x27, 0x2a, 0x31, 0x36,
            0x3b, 0x3f, 0x40, 0x60, 0x64,
        ] {
            assert!(
                decode_x86_64(&code, off, code_base + (off as u64)).is_some(),
                "decode failed at +0x{off:x}"
            );
        }

        let pe = PeSections {
            image_base: 0x14000_0000,
            code_base,
            code,
            rdata_base,
            rdata: rdata.clone(),
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            entry_point: 0,
            section_rvas: Vec::new(),
        };
        let symbols = vec![
            (code_base, "test_dyn_cap_caller".to_string()),
            (code_base + 0x60, "test_dyn_cap_leaf".to_string()),
        ];

        let mut dag = SymDag::new(1);
        let v_idx = dag.var(0);
        let c_32 = dag.const_u64(32);
        let ret_addr_node = dag.const_u64(sentinel_rip);
        let sb_node = dag.const_u64(stack_floor);
        let stack_len_n = dag.const_u64((stack_top - 8) - stack_floor);
        let ret_slot_base = dag.const_u64(stack_top - 8);
        let eight_n = dag.const_u64(8);
        let rb_n = dag.const_u64(rdata_base);
        let rl_n = dag.const_u64(rdata.len() as u64);
        let buf_b = dag.const_u64(buf_base_val);
        let buf_l = dag.const_u64(4096);

        let regions = vec![
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: sb_node,
                len_node: stack_len_n,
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
                base_node: rb_n,
                len_node: rl_n,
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
            REG_RCX,
            Width::W64,
            true,
            abs_word_from_node(buf_b),
        );
        write_reg_local(
            &mut regs,
            REG_RDX,
            Width::W64,
            true,
            abs_word_from_node(v_idx),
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
            rip: code_base,
        };

        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top,
            nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
            isr_entry_rip: 0,
            isr_postorder_idx: 0,
            isr_scratch_bytes: 0,
            single_trace_pub_rng: true,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        let root_cert = builder
            .certify_function(
                "test_dyn_cap_caller".to_string(),
                code_base,
                dag,
                ret_addr_node,
                vec![Constraint::Ule { a: v_idx, b: c_32 }],
                regions,
                entry_core,
                Vec::new(),
            )
            .expect("test_dyn_cap_caller certification should succeed");
        let mut bundle = builder.finalize_bundle(root_cert);
        assert_eq!(
            bundle.len(),
            2,
            "expected 1 caller + 1 shared callee cert across different dynamic offsets, got {}",
            bundle.len()
        );
        for f in &mut bundle {
            f.expected_irq_rip = None;
        }
        assert!(
            check_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            ),
            "check_owned_bundle failed: {}",
            diagnose_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            )
        );
    });
}

#[test]
fn test_strided_dyn_const_sub_len() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_ct_explorer::explorer::strided_dyn_const_sub_len;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::Constraint;

    let mut dag = SymDag::new(2);
    let v_slot = dag.var(0);
    let v_other = dag.var(1);

    let c64 = dag.const_u64(64);
    let c100 = dag.const_u64(100);
    let c127 = dag.const_u64(127);
    let c128 = dag.const_u64(128);
    let c_stride = dag.const_u64(0x2ba8);
    let c_0x68 = dag.const_u64(0x68);
    let c_0x28a8 = dag.const_u64(0x28a8);
    let c_0x2910 = dag.const_u64(0x2910);
    let live_net_len: u64 = 1_433_696;

    let mul_slot = dag.mul_lo(Width::W64, true, v_slot, c_stride);
    let off_slot_0x68 = dag.alu_val(Width::W64, AluOp::Add, mul_slot, c_0x68);
    let off_resumable_single = dag.alu_val(Width::W64, AluOp::Add, mul_slot, c_0x2910);
    let off_slot_addr = dag.addr_val(Some(mul_slot), None, 1, 0x68, u64::MAX);
    let off_resumable_chain = dag.alu_val(Width::W64, AluOp::Add, off_slot_addr, c_0x28a8);
    let off_unstrided = dag.alu_val(Width::W64, AluOp::Add, v_slot, c100);
    let mul_small = dag.mul_lo(Width::W64, false, v_slot, c64);
    let mul_other = dag.mul_lo(Width::W64, true, v_other, c_stride);
    let off_other_0x2910 = dag.alu_val(Width::W64, AluOp::Add, mul_other, c_0x2910);

    let assumps = vec![
        Constraint::Ule { a: v_slot, b: c127 },
        Constraint::Ule {
            a: v_other,
            b: c128,
        },
    ];
    let mut ctx = ProofCtx::new(assumps);
    ctx.import_premises_and_saturate(&mut dag);

    // 1. MulLo(true, W64, v_slot, 0x2ba8) + 0x68 with Ule(v_slot, 127) -> 0x2ba8 (or clamped 512)
    assert_eq!(
        strided_dyn_const_sub_len(&dag, &ctx, off_slot_0x68, live_net_len, None),
        Some(0x2ba8)
    );
    assert_eq!(
        strided_dyn_const_sub_len(&dag, &ctx, off_slot_0x68, live_net_len, Some(512)),
        Some(512)
    );

    // 2. +0x2910 (single Add and chained AddrVal(..., 0x68) + 0x28a8) -> 3832
    assert_eq!(
        strided_dyn_const_sub_len(&dag, &ctx, off_resumable_single, live_net_len, None),
        Some(3832)
    );
    assert_eq!(
        strided_dyn_const_sub_len(&dag, &ctx, off_resumable_chain, live_net_len, None),
        Some(3832)
    );

    // 3. Unstrided and small stride -> None
    assert_eq!(
        strided_dyn_const_sub_len(&dag, &ctx, off_unstrided, live_net_len, None),
        None
    );
    assert_eq!(
        strided_dyn_const_sub_len(&dag, &ctx, mul_small, live_net_len, None),
        None
    );

    // 4. Out-of-range Ule(v_other, 128) -> None (128 * 0x2ba8 + 0x2910 > 1433696)
    assert_eq!(
        strided_dyn_const_sub_len(&dag, &ctx, off_other_0x2910, live_net_len, None),
        None
    );
}

#[test]
fn test_dyn_rw_pair_provably_separated_and_limit_clamp() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_ct_explorer::explorer::{
        PtrArgInfo, clamp_dyn_sub_region_limit, dyn_rw_pair_provably_separated,
        same_base_dyn_const_gap,
    };
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    let mut dag = SymDag::new(4);
    let v_base = dag.var(0);
    let v_start = dag.var(1);
    let v_unbounded = dag.var(2);
    let v_slot = dag.var(3);
    let c_hs_cap = dag.const_u64(0x1c00);
    let c_0xc00 = dag.const_u64(0xc00);
    let c_reg_len = dag.const_u64(0x2bb0);
    let c_128 = dag.const_u64(128);
    let c_stride = dag.const_u64(0x2c00);
    let c_0x2bf8 = dag.const_u64(0x2bf8);

    let dyn_below = dag.alu_val(Width::W64, AluOp::Add, v_start, c_0xc00);
    let dyn_unbounded = dag.alu_val(Width::W64, AluOp::Add, v_unbounded, c_0xc00);
    let mul_slot = dag.mul_lo(Width::W64, false, v_slot, c_stride);
    let dyn_slot_ip = dag.addr_offset(mul_slot, 0x2be8);
    let dyn_slot_mac = dag.alu_val(Width::W64, AluOp::Add, mul_slot, c_0x2bf8);

    let assumps = vec![
        Constraint::NoOverflowAdd {
            a: v_base,
            b: c_reg_len,
        },
        Constraint::Ult {
            a: v_start,
            b: c_hs_cap,
        },
        Constraint::Ult {
            a: v_slot,
            b: c_128,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    // 1. Separated dynamic-below-const (`start < 0x1c00` => `start + 0xc00 <= 0x2b80`).
    assert!(dyn_rw_pair_provably_separated(
        &mut dag,
        &mut ctx,
        c_reg_len,
        Some(0x2b80),
        None,
        None,
        Some(dyn_below),
    ));
    assert!(dyn_rw_pair_provably_separated(
        &mut dag,
        &mut ctx,
        c_reg_len,
        None,
        Some(dyn_below),
        Some(0x2b80),
        None,
    ));

    // 2. Separated dynamic-above-const (`const_off = 0x100`, `dyn_off = unbounded + 0xc00` with `0xc00 <= unbounded + 0xc00 < 0x2bb0`?
    // Only holds if `NoOverflowAdd(unbounded, 0xc00)` is proved! With `v_start + 0xc00` (`v_start < 0x1c00`), `0xc00 <= dyn_below` holds.)
    assert!(dyn_rw_pair_provably_separated(
        &mut dag,
        &mut ctx,
        c_reg_len,
        Some(0x100),
        None,
        None,
        Some(dyn_below),
    ));

    // 3. Unseparated dynamic vs const (no upper bound `<= 0x2b80` and no lower bound `> 0x2b80`).
    assert!(!dyn_rw_pair_provably_separated(
        &mut dag,
        &mut ctx,
        c_reg_len,
        Some(0x2b80),
        None,
        None,
        Some(dyn_unbounded),
    ));

    // 4. Distinct dynamic bases -> `None` / `false`.
    assert_eq!(
        same_base_dyn_const_gap(&mut dag, &mut ctx, dyn_below, dyn_unbounded),
        None
    );
    assert!(!dyn_rw_pair_provably_separated(
        &mut dag,
        &mut ctx,
        c_reg_len,
        None,
        Some(dyn_below),
        None,
        Some(dyn_unbounded),
    ));

    // 4b. Same-base strided dynamic offsets (`mul_slot + 0x2be8` vs `mul_slot + 0x2bf8`) -> gap 16.
    assert_eq!(
        same_base_dyn_const_gap(&mut dag, &mut ctx, dyn_slot_ip, dyn_slot_mac),
        Some(16)
    );
    assert_eq!(
        same_base_dyn_const_gap(&mut dag, &mut ctx, dyn_slot_mac, dyn_slot_ip),
        None
    );
    assert!(dyn_rw_pair_provably_separated(
        &mut dag,
        &mut ctx,
        c_reg_len,
        None,
        Some(dyn_slot_ip),
        None,
        Some(dyn_slot_mac),
    ));
    assert!(dyn_rw_pair_provably_separated(
        &mut dag,
        &mut ctx,
        c_reg_len,
        None,
        Some(dyn_slot_mac),
        None,
        Some(dyn_slot_ip),
    ));

    // 5. `clamp_dyn_sub_region_limit` clamps `0x2bb0` to the tightest sibling const offset `0x2b80`.
    let h_reg = MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: v_base,
        len_node: c_reg_len,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    };
    let ptr_infos = vec![
        PtrArgInfo {
            hr: 0,
            const_off: Some(0x2b90),
            dyn_off: None,
            ptr_caller_node: v_base,
        },
        PtrArgInfo {
            hr: 0,
            const_off: Some(0x2b80),
            dyn_off: None,
            ptr_caller_node: v_base,
        },
        PtrArgInfo {
            hr: 0,
            const_off: None,
            dyn_off: Some(dyn_below),
            ptr_caller_node: v_base,
        },
    ];
    let clamped = clamp_dyn_sub_region_limit(
        &mut dag, &mut ctx, h_reg, 0, 2, &ptr_infos, dyn_below, c_reg_len,
    );
    assert_eq!(dag.const_of(clamped), Some(0x2b80));

    // 6. Reversed same-base dynamic `Disjoint` proof (`ptr_hi` = `ptr_lo + 8` vs `ptr_lo` of len `8`).
    let c_8 = dag.const_u64(8);
    let ptr_lo = dag.alu_val(Width::W64, AluOp::Add, v_base, dyn_below);
    let ptr_hi = dag.alu_val(Width::W64, AluOp::Add, ptr_lo, c_8);
    assert!(
        ctx.prove_disjoint(&mut dag, ptr_hi, c_8, ptr_lo, c_8)
            .is_some()
    );

    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_analyze_callee_region_usage_proven_dyn_end_tight_len() {
    use uws_ct_explorer::explorer::{BundleBuilder, OwnedBlockCert, OwnedFuncCert, OwnedTermCert};
    use uws_x86_ct::symbolic::cert::Ud2Cert;
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind,
        SymFlags, SymNode, VerifiedStep,
    };
    use uws_x86_ct::symbolic::step::{InstCertHint, MemAccessCert, MemSubRangeCert, SymCoreState};

    // Instructions at 0x1000:
    //   0x1000: 88 0c 10       mov byte ptr [rax + rdx], cl   (dynamic write)
    //   0x1003: 48 89 57 60    mov qword ptr [rdi + 0x60], rdx (const write at 96..104)
    let code: [u8; 8] = [0x88, 0x0c, 0x10, 0x48, 0x89, 0x57, 0x60, 0xc3];
    let symbols: Vec<(u64, String)> = Vec::new();
    let builder = BundleBuilder::new(0x1000, &code, 0, &[], &symbols);

    let flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let entry_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags,
        rip: 0x1000,
    };
    let func_nodes = vec![SymNode::Var(0), SymNode::Const(712), SymNode::Const(0)];
    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: 0,
        len_node: 1,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let empty_hint = InstCertHint {
        mem_dst: None,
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
    let make_mc = |const_off: Option<u32>,
                   off_node: u16,
                   wb_add_node: u16,
                   sub_range: Option<MemSubRangeCert>| MemAccessCert {
        base_node: Some(0),
        index_node: None,
        raw_addr_node: 0,
        addr_node: 0,
        addr_eq_step: None,
        region_idx: 0,
        const_off,
        off_node,
        off_add_node: 0,
        off_eq_step: None,
        wb_add_node,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range,
        stride_slot: None,
        inv_val_cert: None,
    };
    let make_func =
        |b_nodes: Vec<SymNode>, b_steps: Vec<VerifiedStep>, dyn_mc: MemAccessCert| OwnedFuncCert {
            name: String::from("test_callee"),
            entry_rip: 0x1000,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 1,
            num_exit_vars: 1,
            entry_func_node_len: func_nodes.len() as u16,
            ret_addr_node: 2,
            func_nodes: func_nodes.clone(),
            preconditions: Vec::new(),
            precond_steps: Vec::new(),
            postconditions: Vec::new(),
            regions: regions.clone(),
            region_invs: Vec::new(),
            entry_core,
            entry_overrides: Vec::new(),
            exit_core: entry_core,
            exit_overrides: Vec::new(),
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: Vec::new(),
            exit_ymm: None,
            blocks: vec![OwnedBlockCert {
                num_vars: 2,
                num_entry_vars: 2,
                num_entry_assumptions: 0,
                fresh_vars: Vec::new(),
                entry_node_len: b_nodes.len() as u16,
                nodes: b_nodes,
                assumptions: Vec::new(),
                entry_core,
                entry_overrides: Vec::new(),
                steps: b_steps,
                inst_hints: vec![
                    InstCertHint {
                        mem_dst: Some(dyn_mc),
                        ..empty_hint
                    },
                    InstCertHint {
                        mem_dst: Some(make_mc(Some(0x60), 1, 1, None)),
                        ..empty_hint
                    },
                ],
                term: OwnedTermCert::Ud2Unreachable(Ud2Cert {
                    false_step: 0,
                    alt_step: None,
                }),
            }],
        };

    // Case 1: Dynamic write with `sub_range = [0, 64)` + const write `96..104` => `tight_len == Some(104)`.
    let f_sr = make_func(
        vec![SymNode::Var(0), SymNode::Var(1)],
        Vec::new(),
        make_mc(
            None,
            1,
            1,
            Some(MemSubRangeCert {
                lo: 0,
                hi: 64,
                lo_const_node: 0,
                hi_const_node: 0,
                lo_step: None,
                hi_step: 0,
            }),
        ),
    );
    let (_, refs_sr) = builder.analyze_callee_region_usage(
        &uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(f_sr),
    );
    assert!(refs_sr[0].written);
    assert_eq!(refs_sr[0].tight_len, Some(104));

    // Case 2: Dynamic write bounded by `Ule(wb_add_node, Const(112))` in `b.steps` => `tight_len == Some(112)`.
    let f_step = make_func(
        vec![SymNode::Var(0), SymNode::Var(1), SymNode::Const(112)],
        vec![VerifiedStep {
            out: Constraint::Ule { a: 1, b: 2 },
            rule: ProofRule::Premise { idx: 0 },
        }],
        make_mc(None, 1, 1, None),
    );
    let (_, refs_step) = builder.analyze_callee_region_usage(
        &uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(f_step),
    );
    assert!(refs_step[0].written);
    assert_eq!(refs_step[0].tight_len, Some(112));

    // Case 3: Unbounded dynamic write (no bound `< rl`) => `tight_len == None`.
    let f_unb = make_func(
        vec![SymNode::Var(0), SymNode::Var(1)],
        Vec::new(),
        make_mc(None, 1, 1, None),
    );
    let (_, refs_unb) = builder.analyze_callee_region_usage(
        &uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(f_unb),
    );
    assert!(refs_unb[0].written);
    assert_eq!(refs_unb[0].tight_len, None);
}

#[test]
fn test_analyze_callee_region_usage_rep_tight_len() {
    use uws_ct_explorer::explorer::{
        BundleBuilder, OwnedBlockCert, OwnedFuncCert, OwnedRepCert, OwnedTermCert,
    };
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind,
        SymFlags, SymNode, VerifiedStep,
    };
    use uws_x86_ct::symbolic::step::{MemAccessCert, PubOpHint, SymCoreState};

    // 0x1000: f3 a4   rep movsb
    let code: [u8; 3] = [0xf3, 0xa4, 0xc3];
    let symbols: Vec<(u64, String)> = Vec::new();
    let builder = BundleBuilder::new(0x1000, &code, 0, &[], &symbols);

    let flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let entry_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags,
        rip: 0x1000,
    };
    let func_nodes = vec![
        SymNode::Var(0),
        SymNode::Const(728),
        SymNode::Var(1),
        SymNode::Const(512),
        SymNode::Const(0),
    ];
    let regions = vec![
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 0,
            len_node: 1,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::SecretRo,
            base_node: 2,
            len_node: 3,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let mk_mc = |region_idx: u8, off_node: u16, wb_add_node: u16| MemAccessCert {
        base_node: Some(if region_idx == 0 { 0 } else { 2 }),
        index_node: None,
        raw_addr_node: 0,
        addr_node: 0,
        addr_eq_step: None,
        region_idx,
        const_off: None,
        off_node,
        off_add_node: 0,
        off_eq_step: None,
        wb_add_node,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    // Nodes: 0=dst_base, 1=Const(728), 2=src_base, 3=Const(512), 4=wb, 5=n_sym, 6=Const(72)
    let b_nodes = vec![
        SymNode::Var(0),
        SymNode::Const(728),
        SymNode::Var(1),
        SymNode::Const(512),
        SymNode::Var(2),
        SymNode::Var(3),
        SymNode::Const(72),
    ];
    let rep_cert = OwnedRepCert {
        rcx_hint: PubOpHint {
            node: 5,
            eq_step: None,
        },
        zero_node: 4,
        done_edge: None,
        body_hyps: vec![
            Constraint::Ule { a: 4, b: 5 },
            Constraint::Ule { a: 5, b: 6 },
        ],
        body_hyp_sources: vec![None, None],
        body_steps: vec![
            VerifiedStep {
                out: Constraint::Ule { a: 4, b: 5 },
                rule: ProofRule::Premise { idx: 0 },
            },
            VerifiedStep {
                out: Constraint::Ule { a: 5, b: 6 },
                rule: ProofRule::Premise { idx: 1 },
            },
        ],
        rsi_hint: None,
        rdi_hint: None,
        src_mem: Some(mk_mc(1, 4, 4)),
        dst_mem: Some(mk_mc(0, 4, 4)),
        new_rsi_raw_node: 0,
        new_rsi_node: 0,
        new_rsi_eq_step: None,
        new_rdi_raw_node: 0,
        new_rdi_node: 0,
        new_rdi_eq_step: None,
        new_rcx_raw_node: 0,
        new_rcx_node: 0,
        new_rcx_eq_step: None,
        loop_edge: None,
    };
    let func = OwnedFuncCert {
        name: String::from("test_rep_memcpy"),
        entry_rip: 0x1000,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 2,
        num_exit_vars: 2,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 4,
        func_nodes,
        preconditions: Vec::new(),
        precond_steps: Vec::new(),
        postconditions: Vec::new(),
        regions,
        region_invs: Vec::new(),
        entry_core,
        entry_overrides: Vec::new(),
        exit_core: entry_core,
        exit_overrides: Vec::new(),
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: Vec::new(),
        exit_ymm: None,
        blocks: vec![OwnedBlockCert {
            num_vars: 4,
            num_entry_vars: 4,
            num_entry_assumptions: 0,
            fresh_vars: Vec::new(),
            entry_node_len: b_nodes.len() as u16,
            nodes: b_nodes,
            assumptions: Vec::new(),
            entry_core,
            entry_overrides: Vec::new(),
            steps: Vec::new(),
            inst_hints: Vec::new(),
            term: OwnedTermCert::Rep(Box::new(rep_cert)),
        }],
    };

    let (_, refs) = builder.analyze_callee_region_usage(
        &uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(func.clone()),
    );
    assert!(refs[0].written);
    // `dst_mem` uses 1-hop `wb <= n_sym <= 72` => `tight_len == Some(72)` (< 728).
    assert_eq!(refs[0].tight_len, Some(72));
    // `src_mem` does not use indirect 1-hop UB (`allow_indirect_ub = false`) => `tight_len == None`.
    assert!(!refs[1].written);
    assert_eq!(refs[1].tight_len, None);
}

#[test]
fn test_merge_target_refinements() {
    use uws_ct_explorer::explorer::{RegionRefinement, merge_target_refinements};

    let c1 = vec![
        RegionRefinement {
            written: false,
            tight_len: Some(32),
            needed_pub_offs: Some(vec![0, 4]),
        },
        RegionRefinement {
            written: true,
            tight_len: Some(37),
            needed_pub_offs: Some(vec![8]),
        },
        RegionRefinement {
            written: false,
            tight_len: Some(6),
            needed_pub_offs: Some(vec![0, 1]),
        },
    ];
    let c2 = vec![
        RegionRefinement {
            written: false,
            tight_len: Some(32),
            needed_pub_offs: Some(vec![4, 12]),
        },
        RegionRefinement {
            written: true,
            tight_len: Some(72),
            needed_pub_offs: None,
        },
        RegionRefinement {
            written: true,
            tight_len: Some(6157),
            needed_pub_offs: Some(vec![2]),
        },
    ];
    let merged = merge_target_refinements(&[c1, c2]);
    assert_eq!(merged.len(), 3);
    assert!(!merged[0].written);
    assert_eq!(merged[0].tight_len, Some(32));
    assert_eq!(merged[0].needed_pub_offs, Some(vec![0, 4, 12]));
    assert!(merged[1].written);
    assert_eq!(merged[1].tight_len, None);
    assert_eq!(merged[1].needed_pub_offs, None);
    assert!(merged[2].written);
    assert_eq!(merged[2].tight_len, None);
    assert_eq!(merged[2].needed_pub_offs, Some(vec![0, 1, 2]));
}

#[test]
fn test_scan_callee_arg_usage_leave_and_bh_and_param_callee_saved() {
    use uws_ct_explorer::explorer::BundleBuilder;
    // Function at 0x1000: `mov %bh, %al; leave; ret` => reads RBX (via %bh) & RBP (via leave),
    // does NOT touch R12..R15 / RSI / RDI.
    // 88 f8 = mov %bh, %al; c9 = leave; c3 = ret
    let code: [u8; 4] = [0x88, 0xf8, 0xc9, 0xc3];
    let symbols: Vec<(u64, String)> = Vec::new();
    let mut builder = BundleBuilder::new(0x1000, &code, 0, &[], &symbols);
    let (live, _win) = builder.scan_callee_arg_usage(0x1000);
    assert!(live[3], "RBX must be live-in via %bh");
    assert!(live[5], "RBP must be live-in via leave");
    assert!(!live[6], "RSI untouched");
    assert!(!live[7], "RDI untouched");
    assert!(!live[12], "R12 untouched");
}

#[test]
fn test_ite_ptr_bounds_disjoint_and_classify_caller_ptr() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_ct_explorer::explorer::classify_caller_ptr;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    // `build_server_handshake_flight_resumable @ 0x14003c9a5` `cmovne %rsi, %r8` pattern:
    // `ikm = Ite(cond, v_sb + 0x201a8, v_sb + 0x20100)` inside a 196608-byte StackFrame,
    // `out = v_sb + 0x21e28` (32 bytes).
    let mut dag = SymDag::new(2);
    let v_sb = dag.var(0);
    let flag_v = dag.var(1);
    let stack_len = dag.const_u64(196608);
    let c0 = dag.const_u64(0);
    let c32 = dag.const_u64(32);
    let cond_fn = dag.alu_flag(
        Width::W8,
        AluOp::And,
        FlagId::Zf,
        flag_v,
        flag_v,
        AbsFlagPub::Const(false),
    );
    let arm_t = dag.addr_offset(v_sb, 0x201a8);
    let arm_f = dag.addr_offset(v_sb, 0x20100);
    let ikm = dag.ite(AbsFlagPub::Sym(cond_fn), arm_t, arm_f);
    let out = dag.addr_offset(v_sb, 0x21e28);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: v_sb,
        len_node: stack_len,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let assumps = vec![
        Constraint::RegionValid {
            base: v_sb,
            len: stack_len,
        },
        Constraint::NoOverflowAdd {
            a: v_sb,
            b: stack_len,
        },
        Constraint::Ule { a: c0, b: flag_v },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let cls = classify_caller_ptr(&mut dag, &mut ctx, &regions, ikm);
    let (hr, co, dyn_off_opt) = cls.expect("Ite of same-region stack ptrs must classify");
    assert_eq!(hr, 0);
    assert_eq!(co, None);
    let dyn_off = dyn_off_opt.expect("expected dynamic offset Sub(Ite, v_sb)");
    assert_eq!(ctx.tight_const_max_of(&dag, dyn_off), Some(0x201a8));
    let lo_c = dag.const_u64(0x20100);
    assert!(ctx.prove_ule(&mut dag, lo_c, dyn_off).is_some());
    assert!(ctx.prove_no_overflow_add(&mut dag, ikm, c32).is_some());
    assert!(ctx.prove_region_valid(&mut dag, ikm, c32).is_some());
    assert!(ctx.prove_disjoint(&mut dag, ikm, c32, out, c32).is_some());
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ite_static_const_and_var_base_ptr_separation() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_ct_explorer::explorer::{classify_caller_ptr, dyn_rw_pair_provably_separated};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    for is_static_const in [false, true] {
        let mut dag = SymDag::new(2);
        let flag_v = dag.var(1);
        let c0 = dag.const_u64(0);
        let c32 = dag.const_u64(32);
        let c_off_cb = dag.const_u64(0x18cb);
        let reg_len = dag.const_u64(0x18f0);
        let base = if is_static_const {
            dag.const_u64(0x1_4007_0000)
        } else {
            dag.var(0)
        };
        let arm_t = if is_static_const {
            dag.const_u64(0x1_4007_0000 + 0x18cb)
        } else {
            dag.alu_val(Width::W64, AluOp::Add, base, c_off_cb)
        };
        let arm_f = if is_static_const {
            dag.const_u64(0x1_4007_0000 + 0x18aa)
        } else {
            dag.addr_offset(base, 0x18aa)
        };
        let cond_fn = dag.alu_flag(
            Width::W8,
            AluOp::And,
            FlagId::Zf,
            flag_v,
            flag_v,
            AbsFlagPub::Const(false),
        );
        let ite = dag.ite(AbsFlagPub::Sym(cond_fn), arm_t, arm_f);

        let regions = vec![MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: base,
            len_node: reg_len,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        }];
        let assumps = vec![
            Constraint::RegionValid { base, len: reg_len },
            Constraint::NoOverflowAdd {
                a: base,
                b: reg_len,
            },
            Constraint::Ule { a: c0, b: flag_v },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        let (hr, co, dyn_off_opt) = classify_caller_ptr(&mut dag, &mut ctx, &regions, ite)
            .expect("Ite interior pointer must classify");
        assert_eq!(hr, 0);
        assert_eq!(co, None);
        let dyn_off = dyn_off_opt.expect("expected dynamic offset Sub(Ite, base)");
        assert_eq!(ctx.tight_const_max_of(&dag, dyn_off), Some(0x18cb));
        assert_eq!(ctx.proven_const_lb_of(&dag, dyn_off), Some(0x18aa));
        assert!(
            dyn_rw_pair_provably_separated(
                &mut dag,
                &mut ctx,
                reg_len,
                Some(0x1840),
                None,
                None,
                Some(dyn_off),
            ),
            "is_static_const={is_static_const}: sibling 0x1840 must be provably separated from Ite [0x18aa..=0x18cb]"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, ite, c32).is_some(),
            "is_static_const={is_static_const}: NoOverflowAdd(Ite, 32)"
        );
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps,
            &ctx.steps
        ));
    }
}

#[test]
fn test_rebuild_shape_key_and_callee_stack_budget_and_pre_call_vcs() {
    use uws_ct_explorer::explorer::{BundleBuilder, rebuild_shape_key_with_regions};
    use uws_x86_ct::symbolic::domain::{MemRegionSpec, RegionDefault, RegionKind};

    // 1. `rebuild_shape_key_with_regions` replaces only the `;regs=...` segment cleanly.
    let regs = vec![MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: 0,
        len_node: 1,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let orig = "vars=2;enodes=[Var(0)];regs=[OLD];invs=[];ec=E;eo=[]";
    let rebuilt = rebuild_shape_key_with_regions(orig, &regs).expect("rebuild succeeds");
    assert!(rebuilt.starts_with("vars=2;enodes=[Var(0)];regs=[MemRegionSpec"));
    assert!(rebuilt.ends_with("];invs=[];ec=E;eo=[]"));
    assert!(rebuild_shape_key_with_regions("no_regs_key", &regs).is_none());

    // 2. `estimate_callee_stack_budget` accumulates direct `sub rsp, imm` + push + nested call frame.
    //    Code layout at 0x1000:
    //      0x1000: push rbx (0x53)
    //      0x1001: sub rsp, 0x40 (48 83 ec 40)
    //      0x1005: call +0x10 -> 0x101a (e8 10 00 00 00)
    //      0x100a: add rsp, 0x40 (48 83 c4 40)
    //      0x100e: pop rbx (0x5b)
    //      0x100f: ret (0xc3)
    //      ... padding nops to 0x101a ...
    //      0x101a: sub rsp, 0x80 (48 81 ec 80 00 00 00)
    //      0x1021: add rsp, 0x80 (48 81 c4 80 00 00 00)
    //      0x1028: ret (0xc3)
    let code_base = 0x1000u64;
    let mut code = vec![0x90u8; 0x30];
    code[0x00] = 0x53; // push rbx
    code[0x01..0x05].copy_from_slice(&[0x48, 0x83, 0xec, 0x40]); // sub rsp, 0x40
    code[0x05..0x0a].copy_from_slice(&[0xe8, 0x10, 0x00, 0x00, 0x00]); // call 0x101a
    code[0x0a..0x0e].copy_from_slice(&[0x48, 0x83, 0xc4, 0x40]); // add rsp, 0x40
    code[0x0e] = 0x5b; // pop rbx
    code[0x0f] = 0xc3; // ret
    code[0x1a..0x21].copy_from_slice(&[0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00]); // sub rsp, 0x80
    code[0x21..0x28].copy_from_slice(&[0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00]); // add rsp, 0x80
    code[0x28] = 0xc3; // ret
    let rdata = [0u8; 16];
    let syms = vec![
        (0x1000u64, "caller_fn".to_string()),
        (0x101au64, "leaf_fn".to_string()),
    ];
    let mut builder = BundleBuilder::new(code_base, &code, 0x2000, &rdata, &syms);
    let leaf_budget = builder.estimate_callee_stack_budget(0x101a);
    let caller_budget = builder.estimate_callee_stack_budget(0x1000);
    assert_eq!(
        leaf_budget, 8192,
        "small leaf rounds to canonical 8 KiB floor"
    );
    assert!(
        caller_budget >= leaf_budget,
        "expected caller_budget ({caller_budget}) >= leaf_budget ({leaf_budget})"
    );

    // 3. `straight_line_call_target` & `pre_call_cached_vcs_masks` detect direct straight-line call
    //    to a cached callee and report its cached `vcs_mask` plus `dead_after_call` mask (M2 only).
    //    Add `0x101a` to `target_vcs_masks` requiring `rbx` (`1 << 3`) and `r12` (`1 << 12`).
    builder
        .target_vcs_masks
        .insert(0x101a, vec![(1u16 << 3) | (1u16 << 12)]);
    assert_eq!(
        builder.pre_call_cached_vcs_masks(0x1000),
        (0, 0),
        "M1 mode must not emit M2 pre-call promotions"
    );
    builder.m2 = Some(uws_ct_explorer::explorer::SafetyExplorerConfig {
        stack_top: 0x8000_0000,
        nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
        isr_entry_rip: 0,
        isr_postorder_idx: 0,
        isr_scratch_bytes: 0,
        single_trace_pub_rng: true,
        verbose: false,
        func_static_refs: std::collections::HashMap::new(),
    });
    let (tgt, ft, touched) = builder
        .straight_line_call_target(0x1000)
        .expect("should reach call 0x101a from 0x1000");
    assert_eq!(tgt, 0x101a);
    assert_eq!(ft, 0x100a);
    assert_ne!(touched & (1u16 << 3), 0, "push rbx touches rbx");
    assert_eq!(touched & (1u16 << 12), 0, "r12 untouched before call");
    let (need_mask, dead_after) = builder.pre_call_cached_vcs_masks(0x1000);
    // `rbx` is popped (`pop rbx` kills prior rbx before `ret`), `r12` is untouched and live-out at `ret`.
    assert_ne!(
        need_mask & (1u16 << 12),
        0,
        "r12 should be in pre-call promote mask"
    );
    assert_eq!(
        dead_after & (1u16 << 12),
        0,
        "r12 is live-out at ret, not dead"
    );
}

#[test]
fn test_classify_caller_ptr_existential_subslice_plus_dynamic_delta() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_ct_explorer::explorer::classify_caller_ptr;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    // Part A: constant-base RX ring `[rb, rb + rl)` + `ev_ptr + tcp_hdr_len`.
    {
        let mut dag = SymDag::new(3);
        let ev_ptr = dag.var(0);
        let ip_len = dag.var(1);
        let tcp_hdr_len = dag.var(2);
        let rb = dag.const_u64(0x1402a_0000);
        let rl = dag.const_u64(65536);
        let c60 = dag.const_u64(60);
        let ev_off = dag.alu_val(Width::W64, AluOp::Sub, ev_ptr, rb);
        let ev_end = dag.alu_val(Width::W64, AluOp::Add, ev_off, ip_len);
        let payload_ptr = dag.alu_val(Width::W64, AluOp::Add, ev_ptr, tcp_hdr_len);
        let payload_len = dag.alu_val(Width::W64, AluOp::Sub, ip_len, tcp_hdr_len);

        let regions = vec![MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: rb,
            len_node: rl,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        }];
        let assumps = vec![
            Constraint::NoOverflowAdd { a: rb, b: rl },
            Constraint::Ule { a: rb, b: ev_ptr },
            Constraint::Ule { a: ev_end, b: rl },
            Constraint::NoOverflowAdd {
                a: ev_off,
                b: ip_len,
            },
            Constraint::Ule {
                a: tcp_hdr_len,
                b: ip_len,
            },
            Constraint::Ule {
                a: tcp_hdr_len,
                b: c60,
            },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        let (hr, co, doff) = classify_caller_ptr(&mut dag, &mut ctx, &regions, payload_ptr)
            .expect("expected ev_ptr + tcp_hdr_len to classify into RX ring");
        assert_eq!(hr, 0);
        assert_eq!(co, None);
        let off = doff.expect("expected dynamic offset node");
        let recon = dag.alu_val(Width::W64, AluOp::Add, rb, off);
        assert!(
            ctx.prove_eq(&mut dag, payload_ptr, recon).is_some(),
            "expected ev_ptr + tcp_hdr_len == rb + off"
        );
        let total_end = dag.alu_val(Width::W64, AluOp::Add, off, payload_len);
        assert!(
            ctx.prove_ule_depth(&mut dag, total_end, rl, 3).is_some(),
            "expected off + (ip_len - tcp_hdr_len) <= rl"
        );
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps,
            &ctx.steps
        ));
    }

    // Part B: `StackFrame` (`region 0`) displaced sub-slice `rx_buf @ 0x326(%rsp)` (exact
    // `http_plain_exchange -> Ipv4Packet::parse -> ClientTcpAssembler::ingest` shape).
    {
        let mut dag = SymDag::new(4);
        let sb = dag.var(0);
        let ev_ptr = dag.var(1);
        let ip_len = dag.var(2);
        let tcp_hdr_len = dag.var(3);
        let frame_len = dag.const_u64(16384);
        let sd = 0x326u64;
        let sub_base = dag.addr_offset(sb, sd);
        let rx_max = dag.const_u64(2034);
        let c60 = dag.const_u64(60);
        let ev_rel = dag.alu_val(Width::W64, AluOp::Sub, ev_ptr, sub_base);
        let ev_end = dag.alu_val(Width::W64, AluOp::Add, ev_rel, ip_len);
        let payload_ptr = dag.alu_val(Width::W64, AluOp::Add, ev_ptr, tcp_hdr_len);
        let payload_len = dag.alu_val(Width::W64, AluOp::Sub, ip_len, tcp_hdr_len);

        let regions = vec![MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: sb,
            len_node: frame_len,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        }];
        let assumps = vec![
            Constraint::NoOverflowAdd {
                a: sb,
                b: frame_len,
            },
            Constraint::Ule {
                a: sub_base,
                b: ev_ptr,
            },
            Constraint::Ule {
                a: ev_rel,
                b: rx_max,
            },
            Constraint::Ule {
                a: ev_end,
                b: rx_max,
            },
            Constraint::NoOverflowAdd {
                a: ev_rel,
                b: ip_len,
            },
            Constraint::Ule {
                a: tcp_hdr_len,
                b: ip_len,
            },
            Constraint::Ule {
                a: tcp_hdr_len,
                b: c60,
            },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        let ev_cls = classify_caller_ptr(&mut dag, &mut ctx, &regions, ev_ptr);
        assert!(
            ev_cls.is_some(),
            "expected StackFrame ev_ptr alone to classify into region 0, got {ev_cls:?}"
        );
        let (hr, co, doff) = classify_caller_ptr(&mut dag, &mut ctx, &regions, payload_ptr)
            .expect("expected StackFrame ev_ptr + tcp_hdr_len to classify into region 0");
        assert_eq!(hr, 0);
        assert_eq!(co, None);
        let off = doff.expect("expected dynamic offset node");
        let recon = dag.alu_val(Width::W64, AluOp::Add, sb, off);
        assert!(
            ctx.prove_eq(&mut dag, payload_ptr, recon).is_some(),
            "expected StackFrame ev_ptr + tcp_hdr_len == sb + off"
        );
        let sd_n = dag.const_u64(sd);
        assert!(
            ctx.prove_ule_depth(&mut dag, sd_n, off, 3).is_some(),
            "expected off >= sd (for out_len disjointness)"
        );
        let asm_off = dag.const_u64(0x1108);
        let total_end = dag.alu_val(Width::W64, AluOp::Add, off, payload_len);
        assert!(
            ctx.prove_ule_depth(&mut dag, off, asm_off, 3).is_some(),
            "expected off <= asm_off (0x1108)"
        );
        assert!(
            ctx.prove_ule_depth(&mut dag, total_end, asm_off, 3)
                .is_some(),
            "expected off + payload_len <= asm_off (0x1108)"
        );
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps,
            &ctx.steps
        ));
    }

    // Part C: Exact `http_plain_exchange` shape — symbolic `data_len = AddrVal(r13, -14)` with
    // `14 <= r13 <= 2048`, large `StackFrame` `sd = 0x10326`, W32 `tcp_hdr_len = (byte >> 2) & 0xfffffffc`,
    // and `tcp_hdr_len <= ip_len` without a separate `Const(2034)` premise on `ev_rel` / `ev_end`.
    {
        use uws_x86_ct::isa::model::ShiftOp;
        use uws_x86_ct::symbolic::domain::AbsBytePub;

        let mut dag = SymDag::new(5);
        let sb = dag.var(0);
        let ev_ptr = dag.var(1);
        let ip_len = dag.var(2);
        let raw_byte_var = dag.var(3);
        let r13 = dag.var(4);
        let frame_len = dag.const_u64(81920);
        let c14 = dag.const_u64(14);
        let c2048 = dag.const_u64(2048);
        let data_len = dag.addr_offset(r13, 0u64.wrapping_sub(14));
        let sd = 0x10326u64;
        let sub_base = dag.addr_offset(sb, sd);
        let ev_rel = dag.alu_val(Width::W64, AluOp::Sub, ev_ptr, sub_base);
        let ev_end = dag.alu_val(Width::W64, AluOp::Add, ev_rel, ip_len);
        // `movzbl 0xc(%r9), %ecx; shr $2, %ecx; and $0xfffffffc, %ecx`
        let b_zext = dag.pack_bytes([
            AbsBytePub::SymByte {
                node: raw_byte_var,
                byte_idx: 0,
            },
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
        ]);
        let c2 = dag.const_u64(2);
        let shr_w32 = dag.shift_val(Width::W32, ShiftOp::Shr, b_zext, c2);
        let mask_fc = dag.const_u64(0xffff_fffc);
        let tcp_hdr_len = dag.alu_val(Width::W32, AluOp::And, shr_w32, mask_fc);
        let payload_ptr = dag.alu_val(Width::W64, AluOp::Add, ev_ptr, tcp_hdr_len);
        let payload_len = dag.alu_val(Width::W64, AluOp::Sub, ip_len, tcp_hdr_len);

        let regions = vec![MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: sb,
            len_node: frame_len,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        }];
        let assumps = vec![
            Constraint::NoOverflowAdd {
                a: sb,
                b: frame_len,
            },
            Constraint::Ule { a: c14, b: r13 },
            Constraint::Ule { a: r13, b: c2048 },
            Constraint::Ule {
                a: sub_base,
                b: ev_ptr,
            },
            Constraint::Ule {
                a: ev_rel,
                b: data_len,
            },
            Constraint::Ule {
                a: ev_end,
                b: data_len,
            },
            Constraint::NoOverflowAdd {
                a: ev_rel,
                b: ip_len,
            },
            Constraint::Ule {
                a: tcp_hdr_len,
                b: ip_len,
            },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        let ev_cls = classify_caller_ptr(&mut dag, &mut ctx, &regions, ev_ptr);
        assert!(
            ev_cls.is_some(),
            "Part C: expected StackFrame ev_ptr (symbolic data_len) to classify, got {ev_cls:?}"
        );
        let (hr, co, doff) = classify_caller_ptr(&mut dag, &mut ctx, &regions, payload_ptr).expect(
            "Part C: expected StackFrame ev_ptr + tcp_hdr_len (symbolic data_len) to classify",
        );
        assert_eq!(hr, 0);
        assert_eq!(co, None);
        let off = doff.expect("Part C: expected dynamic offset node");
        let recon = dag.alu_val(Width::W64, AluOp::Add, sb, off);
        assert!(
            ctx.prove_eq(&mut dag, payload_ptr, recon).is_some(),
            "Part C: expected ev_ptr + tcp_hdr_len == sb + off"
        );
        let sd_n = dag.const_u64(sd);
        assert!(
            ctx.prove_ule_depth(&mut dag, sd_n, off, 3).is_some(),
            "Part C: expected off >= sd"
        );
        let asm_off = dag.const_u64(0x11108);
        let asm_ptr = dag.addr_offset(sb, 0x11108);
        let asm_len = dag.const_u64(6080);
        let dyn_rem = dag.alu_val(Width::W64, AluOp::Sub, asm_off, off);
        let total_end = dag.alu_val(Width::W64, AluOp::Add, off, payload_len);
        assert!(
            ctx.prove_ule_depth(&mut dag, off, asm_off, 3).is_some(),
            "Part C: expected off <= asm_off"
        );
        assert!(
            ctx.prove_ule_depth(&mut dag, total_end, asm_off, 3)
                .is_some(),
            "Part C: expected off + payload_len <= asm_off"
        );
        assert!(
            ctx.prove_disjoint(&mut dag, asm_ptr, asm_len, payload_ptr, dyn_rem)
                .is_some(),
            "Part C: expected Disjoint(sb + asm_off, 6080, payload_ptr, asm_off - off)"
        );
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps,
            &ctx.steps
        ));
    }
}

#[test]
fn test_prove_mem_access_regroups_tight_pair_in_3term_sum() {
    use uws_ct_dag::dag::{ProofCtx, REG_R9, REG_RBP, SymDag, abs_word_from_node, write_reg_local};
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    let mut dag = SymDag::new(5);
    let self_ptr = dag.var(0);
    let slot_idx = dag.var(1);
    let slot_len = dag.var(2);
    let skip = dag.var(3);
    let rbp = dag.var(4);
    let c4 = dag.const_u64(4);
    let c1500 = dag.const_u64(1500);
    let c1520 = dag.const_u64(1520);
    let c6080 = dag.const_u64(6080);

    let slot_off = dag.mul_lo(Width::W64, true, slot_idx, c1520);
    let slot_data_off = dag.addr_offset(slot_off, 12);
    let slot_data = dag.alu_val(Width::W64, AluOp::Add, self_ptr, slot_data_off);
    let slot_rem = dag.alu_val(Width::W64, AluOp::Sub, slot_len, skip);
    let r9_ptr = dag.addr_val(Some(skip), Some(slot_data), 1, 0, u64::MAX);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: self_ptr,
        len_node: c6080,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let assumps = vec![
        Constraint::NoOverflowAdd {
            a: self_ptr,
            b: c6080,
        },
        Constraint::Ult { a: slot_idx, b: c4 },
        Constraint::Ule {
            a: slot_len,
            b: c1500,
        },
        Constraint::Ult {
            a: skip,
            b: slot_len,
        },
        Constraint::Ult {
            a: rbp,
            b: slot_rem,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs,
        REG_R9,
        Width::W64,
        true,
        abs_word_from_node(r9_ptr),
    );
    write_reg_local(
        &mut regs,
        REG_RBP,
        Width::W64,
        true,
        abs_word_from_node(rbp),
    );
    let addr = MemAddr {
        base: Some(REG_R9),
        index: Some((REG_RBP, 1)),
        disp: 0,
        rip_rel: false,
    };
    let mc = ctx
        .prove_mem_access(
            &mut dag,
            &regions,
            0x14006_6000,
            &[],
            &regs,
            addr,
            0x14003_2de1,
            Width::W8,
            true,
        )
        .expect("expected 3-term slot.data[skip + rbp] load to certify");
    assert_eq!(mc.region_idx, 0);
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_contradiction_neg_cap_add_base_out_rbp_eq_zero() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    // Exact `ClientTcpAssembler::ingest @ 0x140032dd6` shape:
    // - `base_out = min(out_len, 4096)`
    // - `rem = 4096 - base_out`
    // - `copy = min(slot_rem, rem)`
    // - `rbp < copy`
    // - `0x140032dd6: je 0x1400331d7` checks `((neg 4096) + base_out) + rbp == 0` -> must prove `FlagEq(cc3, false)`!
    let mut dag = SymDag::new(3);
    let out_len = dag.var(0);
    let slot_rem = dag.var(1);
    let rbp = dag.var(2);
    let cap = dag.const_u64(4096);

    let make_flags = |dag: &mut SymDag, op: AluOp, a: u16, b: u16| -> SymFlags {
        let cf = dag.alu_flag(Width::W64, op, FlagId::Cf, a, b, AbsFlagPub::Const(false));
        let pf = dag.alu_flag(Width::W64, op, FlagId::Pf, a, b, AbsFlagPub::Const(false));
        let zf = dag.alu_flag(Width::W64, op, FlagId::Zf, a, b, AbsFlagPub::Const(false));
        let sf = dag.alu_flag(Width::W64, op, FlagId::Sf, a, b, AbsFlagPub::Const(false));
        let of = dag.alu_flag(Width::W64, op, FlagId::Of, a, b, AbsFlagPub::Const(false));
        SymFlags {
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
            af: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        }
    };
    let f1 = make_flags(&mut dag, AluOp::Cmp, out_len, cap);
    let cc1 = dag.cond_code(2, f1);
    let base_out = dag.ite(AbsFlagPub::Sym(cc1), out_len, cap);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, cap, base_out);

    let f2 = make_flags(&mut dag, AluOp::Cmp, slot_rem, rem);
    let cc2 = dag.cond_code(2, f2);
    let copy = dag.ite(AbsFlagPub::Sym(cc2), slot_rem, rem);

    let neg_cap = dag.unary_val(Width::W64, UnaryOp::Neg, cap);
    let neg_rem = dag.alu_val(Width::W64, AluOp::Add, neg_cap, base_out);
    let f3 = make_flags(&mut dag, AluOp::Add, neg_rem, rbp);

    let assumps = vec![Constraint::Ult { a: rbp, b: copy }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let cond = ctx.prove_cond_pub(&mut dag, f3, 4);
    assert!(
        matches!(cond, Some((AbsFlagPub::Const(false), _, _))),
        "expected ((neg cap) + base_out) + rbp != 0 (Const(false)) when rbp < min(slot_rem, cap - base_out), got {cond:?}"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_prove_word_pub_masked_w32_sub_normalizes_for_subslice() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, AbsFlagPub, AbsWord, Constraint, FlagId, MemRegionSpec, RegionDefault,
        RegionKind, SymFlags, check_proof_steps,
    };

    // Mirrors `http_plain_exchange @ 0x140010a95..0x140010bda`:
    //   sub 0x98(%rsp), %eax      ; rax = zero-extended AluVal(Sub, W32, snd_una, req_base)
    //   mov $143, %rcx            ; req_len
    //   sub %rax, %rcx; jbe skip  ; fallthrough asserts acked < 143
    //   add req_base_ptr, %rax    ; payload_ptr = acked + req_base_ptr
    let mut dag = SymDag::new(3);
    let req_base = dag.var(0);
    let snd_una = dag.var(1);
    let req_seq0 = dag.var(2);
    let req_cap = dag.const_u64(13096);
    let req_len = dag.const_u64(143);
    let acked_w32 = dag.alu_val(Width::W32, AluOp::Sub, snd_una, req_seq0);

    let rax_word = AbsWord {
        bytes: [
            AbsByte::PubExpr {
                node: acked_w32,
                byte_idx: 0,
            },
            AbsByte::PubExpr {
                node: acked_w32,
                byte_idx: 1,
            },
            AbsByte::PubExpr {
                node: acked_w32,
                byte_idx: 2,
            },
            AbsByte::PubExpr {
                node: acked_w32,
                byte_idx: 3,
            },
            AbsByte::Const(0),
            AbsByte::Const(0),
            AbsByte::Const(0),
            AbsByte::Const(0),
        ],
    };

    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: req_base,
        len_node: req_cap,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];

    let mut ctx = ProofCtx::new(Vec::new());
    ctx.import_premises_and_saturate(&mut dag);
    let h = ctx
        .prove_word_pub_masked(&mut dag, &rax_word, Width::W64)
        .expect("zero-extended W32 Sub must be public W64");
    assert_eq!(
        h.node, acked_w32,
        "zero-extended W32 Sub must normalize directly to acked_w32"
    );

    let cf = dag.alu_flag(
        Width::W64,
        AluOp::Sub,
        FlagId::Cf,
        req_len,
        h.node,
        AbsFlagPub::Const(false),
    );
    let zf = dag.alu_flag(
        Width::W64,
        AluOp::Sub,
        FlagId::Zf,
        req_len,
        h.node,
        AbsFlagPub::Const(false),
    );
    let sf = dag.alu_flag(
        Width::W64,
        AluOp::Sub,
        FlagId::Sf,
        req_len,
        h.node,
        AbsFlagPub::Const(false),
    );
    let of = dag.alu_flag(
        Width::W64,
        AluOp::Sub,
        FlagId::Of,
        req_len,
        h.node,
        AbsFlagPub::Const(false),
    );
    let pf = dag.alu_flag(
        Width::W64,
        AluOp::Sub,
        FlagId::Pf,
        req_len,
        h.node,
        AbsFlagPub::Const(false),
    );
    let cc_be = dag.cond_code(
        0x6,
        SymFlags {
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
    );
    let assumps = vec![Constraint::FlagEq {
        flag_node: cc_be,
        val: false,
    }];
    let mut ctx2 = ProofCtx::new(assumps.clone());
    ctx2.import_premises_and_saturate(&mut dag);

    let payload_ptr = dag.alu_val(Width::W64, AluOp::Add, acked_w32, req_base);
    let cls =
        uws_ct_explorer::explorer::classify_caller_ptr(&mut dag, &mut ctx2, &regions, payload_ptr);
    assert_eq!(
        cls,
        Some((0, None, Some(acked_w32))),
        "payload_ptr = acked_w32 + req_base must classify as dynamic subslice of req region"
    );
    let rem_payload = dag.alu_val(Width::W64, AluOp::Sub, req_len, acked_w32);
    let rem_cap = dag.alu_val(Width::W64, AluOp::Sub, req_cap, acked_w32);
    assert!(
        ctx2.prove_ule(&mut dag, rem_payload, rem_cap).is_some(),
        "req_len - acked must be provably <= req_cap - acked"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx2.steps
    ));
}

#[test]
fn test_opt_usize_split_symbolic_bool_tag_setne() {
    on_large_stack(|| {
        use std::collections::HashMap;
        use uws_ct_dag::dag::{REG_RCX, REG_RDX, REG_RSP, SymDag, write_reg_local};
        use uws_ct_explorer::explorer::{
            BundleBuilder, SafetyExplorerConfig, check_owned_bundle, diagnose_owned_bundle,
        };

        // Mirrors `fetch_metadata_oauth_token -> http_plain_exchange`:
        // Callee returns `Option<usize>` in `(rax, rdx)` with 3 return sites:
        //   1) early None (`rcx == 0`): `xor %eax, %eax; ret` (leaves `rdx` stale/unbounded!)
        //   2) direct Some (`rcx == 1`): `mov $1, %eax; mov $42, %edx; ret`
        //   3) branchless end-of-loop (`rcx > 1`, `rdx <= 4096`):
        //      `test %rdx, %rdx; setne %al; movzbl %al, %eax; ret`
        // Caller checks `cmp $1, %rax; jne done; cmp $4097, %rdx; jae ud2`!
        let code_base: u64 = 0x14000_1000;
        let sentinel_rip: u64 = 0x0000_dead_beef_0000;
        let rdata_base: u64 = 0x14006_0000;
        let rdata = vec![0u8; 64];
        let stack_top: u64 = 0x0000_0000_8000_0000;
        let stack_floor: u64 = stack_top - 4096;

        #[rustfmt::skip]
    let code: Vec<u8> = vec![
        // +0x00 caller (rcx = mode, rdx = raw_n):
        0x48, 0x83, 0xec, 0x28,             // +0x00: sub $0x28, %rsp
        0xe8, 0x27, 0x00, 0x00, 0x00,       // +0x04: call callee (+0x30)
        0x48, 0x83, 0xf8, 0x01,             // +0x09: cmp $1, %rax
        0x75, 0x0b,                         // +0x0d: jne .Ldone (+0x1a)
        0x48, 0x81, 0xfa, 0x01, 0x10, 0x00, 0x00, // +0x0f: cmp $0x1001, %rdx
        0x73, 0x07,                         // +0x16: jae .Ltrap (+0x1f)
        0x48, 0x89, 0xd0,                   // +0x18: mov %rdx, %rax
        // .Ldone (+0x1b? wait: +0x18 is 3 bytes -> +0x1b):
        // Wait: recompute offsets carefully!
        0x48, 0x83, 0xc4, 0x28,             // +0x1b: add $0x28, %rsp
        0xc3,                               // +0x1f: ret
        // .Ltrap (+0x20):
        0x0f, 0x0b,                         // +0x20: ud2
        0x90, 0x90, 0x90, 0x90, 0x90, 0x90, // +0x22..+0x28
        0x90, 0x90, 0x90, 0x90, 0x90, 0x90, // +0x28..+0x2e
        0x90, 0x90,                         // +0x2e..+0x30
        // +0x30 callee (rcx = mode, rdx = raw_n):
        // Mirrors `http_plain_exchange`:
        //   mode == 0 -> early None (`xor eax, eax; ret`, rdx stale/unbounded)
        //   mode == 1 -> `mov $1, %al; jmp .Lepilogue` with bounded rbx = 42 (`rax[1..8]` secret!)
        //   mode == 2 -> `xor %ebx, %ebx; jmp .Lsetne` (shared 1-hop `Jmp -> Ret` at `.Lsetne`!)
        //   mode > 2  -> `and $0xfff, %rdx; mov %rdx, %rbx; jmp .Lsetne` (joins `.Lsetne` with mode == 2!)
        //   .Lsetne: `test %rbx, %rbx; setne %al; jmp .Lepilogue`
        //   .Lepilogue: `movzbl %al, %eax; mov %rbx, %rdx; pop %rbx; ret`
        0x53,                               // +0x30: push %rbx
        0x48, 0x85, 0xc9,                   // +0x31: test %rcx, %rcx
        0x75, 0x04,                         // +0x34: jne +0x3a
        0x31, 0xc0,                         // +0x36: xor %eax, %eax
        0x5b,                               // +0x38: pop %rbx
        0xc3,                               // +0x39: ret (site 1: None, rdx stale!)
        0x48, 0x83, 0xf9, 0x01,             // +0x3a: cmp $1, %rcx
        0x75, 0x09,                         // +0x3e: jne +0x49
        0xbb, 0x2a, 0x00, 0x00, 0x00,       // +0x40: mov $42, %ebx
        0xb0, 0x01,                         // +0x45: mov $1, %al (upper bytes stay Secret!)
        0xeb, 0x1c,                         // +0x47: jmp .Lepilogue (+0x65)
        0x48, 0x83, 0xf9, 0x02,             // +0x49: cmp $2, %rcx
        0x75, 0x04,                         // +0x4d: jne +0x53
        0x31, 0xdb,                         // +0x4f: xor %ebx, %ebx
        0xeb, 0x0a,                         // +0x51: jmp .Lsetne (+0x5d)
        0x48, 0x81, 0xe2, 0xff, 0x0f, 0x00, 0x00, // +0x53: and $0xfff, %rdx
        0x48, 0x89, 0xd3,                   // +0x5a: mov %rdx, %rbx
        // .Lsetne (+0x5d): 1-hop `Jmp -> Ret` reached by BOTH `rbx=0` AND `rbx=raw_n&0xfff`!
        0x48, 0x85, 0xdb,                   // +0x5d: test %rbx, %rbx
        0x0f, 0x95, 0xc0,                   // +0x60: setne %al
        0xeb, 0x00,                         // +0x63: jmp .Lepilogue (+0x65)
        // .Lepilogue (+0x65): shared `Ret` block reached by BOTH `.Lsetne` AND `mode == 1`!
        0x0f, 0xb6, 0xc0,                   // +0x65: movzbl %al, %eax
        0x48, 0x89, 0xda,                   // +0x68: mov %rbx, %rdx
        0x5b,                               // +0x6b: pop %rbx
        0xc3,                               // +0x6c: ret
    ];
        // Fix relative offsets in caller (+0x0d jne -> +0x1b is +0x0c; +0x16 jae -> +0x20 is +0x08):
        let mut code = code;
        code[0x0e] = 0x0c; // +0x0f + 0x0c = +0x1b (.Ldone)
        code[0x17] = 0x08; // +0x18 + 0x08 = +0x20 (.Ltrap)

        for off in [
            0x00u64, 0x04, 0x09, 0x0d, 0x0f, 0x16, 0x18, 0x1b, 0x1f, 0x20, 0x30, 0x31, 0x34, 0x36,
            0x38, 0x39, 0x3a, 0x3e, 0x40, 0x45, 0x47, 0x49, 0x4d, 0x4f, 0x51, 0x53, 0x5a, 0x5d,
            0x60, 0x63, 0x65, 0x68, 0x6b, 0x6c,
        ] {
            assert!(
                decode_x86_64(&code, off as usize, code_base + off).is_some(),
                "decode failed at +0x{off:x}"
            );
        }

        let pe = PeSections {
            image_base: 0x14000_0000,
            code_base,
            code,
            rdata_base,
            rdata: rdata.clone(),
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            entry_point: 0,
            section_rvas: Vec::new(),
        };
        let symbols = vec![
            (code_base, "test_sym_opt_caller".to_string()),
            (code_base + 0x30, "test_sym_opt_callee".to_string()),
        ];

        let mut dag = SymDag::new(2);
        let v_mode = dag.var(0);
        let v_raw = dag.var(1);
        let ret_addr_node = dag.const_u64(sentinel_rip);
        let sb_node = dag.const_u64(stack_floor);
        let stack_len_n = dag.const_u64((stack_top - 8) - stack_floor);
        let ret_slot_base = dag.const_u64(stack_top - 8);
        let eight_n = dag.const_u64(8);
        let rb_n = dag.const_u64(rdata_base);
        let rl_n = dag.const_u64(rdata.len() as u64);

        let regions = vec![
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: sb_node,
                len_node: stack_len_n,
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
                base_node: rb_n,
                len_node: rl_n,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
        ];

        let mut regs = [AbsByte::Const(0); 128];
        write_reg_local(
            &mut regs,
            REG_RCX,
            Width::W64,
            true,
            abs_word_from_node(v_mode),
        );
        write_reg_local(
            &mut regs,
            REG_RDX,
            Width::W64,
            true,
            abs_word_from_node(v_raw),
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
            rip: code_base,
        };

        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, &symbols);
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top,
            nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
            isr_entry_rip: 0,
            isr_postorder_idx: 0,
            isr_scratch_bytes: 0,
            single_trace_pub_rng: true,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        let root_cert = builder
            .certify_function(
                "test_sym_opt_caller".to_string(),
                code_base,
                dag,
                ret_addr_node,
                Vec::new(),
                regions,
                entry_core,
                Vec::new(),
            )
            .expect(
                "caller -> Option<usize> callee with symbolic setne tag must prove rdx <= 4096",
            );
        let mut bundle = builder.finalize_bundle(root_cert);
        for f in &mut bundle {
            f.expected_irq_rip = None;
        }
        assert!(
            check_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            ),
            "check_owned_bundle failed: {}",
            diagnose_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            )
        );
    });
}

#[test]
fn test_decrypt_tls13_record_xor_hoist_disp5_offset() {
    // Mirrors `decrypt_tls13_record @ 0x14003577f`:
    //   `r10 = (record + 5) + offset`, `r11 = j`, access `(%r10, %r11, 1)` (1 byte)
    //   with `5 + rec_len <= record.len`, `inner_len = rec_len - 16`,
    //   `offset < inner_len`, `j < inner_len - offset`.
    use uws_ct_dag::dag::{
        ProofCtx, REG_R10, REG_R11, SymDag, abs_word_from_node, write_reg_local,
    };
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    let mut dag = SymDag::new(5);
    let rec_ptr = dag.var(0);
    let rec_len = dag.var(1);
    let body_len = dag.var(2);
    let off = dag.var(3);
    let j = dag.var(4);
    let c5 = dag.const_u64(5);
    let c16 = dag.const_u64(16);
    let c16645 = dag.const_u64(16645);
    let c65535 = dag.const_u64(65535);
    let body_plus_5 = dag.addr_offset(body_len, 5);
    let inner_len = dag.addr_offset(body_len, (-16i64) as u64);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, inner_len, off);
    let r10_ptr = dag.addr_val(Some(rec_ptr), Some(off), 1, 5, u64::MAX);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: rec_ptr,
        len_node: rec_len,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let assumps = vec![
        Constraint::NoOverflowAdd {
            a: rec_ptr,
            b: rec_len,
        },
        Constraint::Ule {
            a: rec_len,
            b: c16645,
        },
        Constraint::Ule {
            a: body_len,
            b: c65535,
        },
        Constraint::Ule {
            a: c16,
            b: body_len,
        },
        Constraint::Ule {
            a: body_plus_5,
            b: rec_len,
        },
        Constraint::Ule { a: c5, b: rec_len },
        Constraint::Ult {
            a: off,
            b: inner_len,
        },
        Constraint::Ult { a: j, b: rem },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs,
        REG_R10,
        Width::W64,
        true,
        abs_word_from_node(r10_ptr),
    );
    write_reg_local(&mut regs, REG_R11, Width::W64, true, abs_word_from_node(j));
    let addr = MemAddr {
        base: Some(REG_R10),
        index: Some((REG_R11, 1)),
        disp: 0,
        rip_rel: false,
    };
    let mc = ctx.prove_mem_access(
        &mut dag,
        &regions,
        0,
        &[],
        &regs,
        addr,
        0x1000,
        Width::W8,
        true,
    );
    assert!(
        mc.is_some(),
        "expected prove_mem_access to hoist disp=5 outside (offset + j)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Also verify the 2-hop sub-slice case (`5 + body_len <= arg_len <= rec_len`, matching
    // `https_tls13_exchange @ 0x140012ccc -> decrypt_tls13_record @ 0x14003577f`):
    let mut dag2 = SymDag::new(6);
    let rec_ptr2 = dag2.var(0);
    let rec_len2 = dag2.var(1);
    let arg_len2 = dag2.var(2);
    let body_len2 = dag2.var(3);
    let off2 = dag2.var(4);
    let j2 = dag2.var(5);
    let c5_2 = dag2.const_u64(5);
    let c16_2 = dag2.const_u64(16);
    let c65535_2 = dag2.const_u64(65535);
    let body_plus_5_2 = dag2.addr_offset(body_len2, 5);
    let inner_len2 = dag2.addr_offset(body_len2, (-16i64) as u64);
    let rem2 = dag2.alu_val(Width::W64, AluOp::Sub, inner_len2, off2);
    let r10_ptr2 = dag2.addr_val(Some(rec_ptr2), Some(off2), 1, 5, u64::MAX);
    let regions2 = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: rec_ptr2,
        len_node: rec_len2,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let assumps2 = vec![
        Constraint::NoOverflowAdd {
            a: rec_ptr2,
            b: rec_len2,
        },
        Constraint::Ule {
            a: arg_len2,
            b: rec_len2,
        },
        Constraint::Ule {
            a: body_len2,
            b: c65535_2,
        },
        Constraint::Ule {
            a: c16_2,
            b: body_len2,
        },
        Constraint::Ule {
            a: body_plus_5_2,
            b: arg_len2,
        },
        Constraint::Ule {
            a: c5_2,
            b: arg_len2,
        },
        Constraint::Ult {
            a: off2,
            b: inner_len2,
        },
        Constraint::Ult { a: j2, b: rem2 },
    ];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    let mut regs2 = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs2,
        REG_R10,
        Width::W64,
        true,
        abs_word_from_node(r10_ptr2),
    );
    write_reg_local(
        &mut regs2,
        REG_R11,
        Width::W64,
        true,
        abs_word_from_node(j2),
    );
    let mc2 = ctx2.prove_mem_access(
        &mut dag2,
        &regions2,
        0,
        &[],
        &regs2,
        addr,
        0x1000,
        Width::W8,
        true,
    );
    assert!(
        mc2.is_some(),
        "expected prove_mem_access to prove (offset + j) + 5 < body_len + 5 <= arg_len <= rec_len"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));

    // Variant 3: exact `decrypt_tls13_record` shape with `ShiftVal(Rol, W16)`, `FlagEq`s,
    // extra `Ule(arg_len, 16645)` / `Ule(arg_len, 24240)` bounds, `Ult(arg_len, 24240)`,
    // and `cmovb` `Ite` on `rem`.
    use uws_x86_ct::isa::model::ShiftOp;
    use uws_x86_ct::symbolic::domain::{AbsFlag, AbsFlagPub, FlagId, SymFlags};
    let mk_sf = |cf: u16, zf: u16| SymFlags {
        cf: AbsFlag::Sym(cf),
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Sym(zf),
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let mut dag3 = SymDag::new(7);
    let rec_ptr3 = dag3.var(0);
    let rec_len3 = dag3.var(1);
    let arg_len3 = dag3.var(2);
    let raw_len3 = dag3.var(3);
    let off3 = dag3.var(4);
    let j3 = dag3.var(5);
    let cap_big3 = dag3.const_u64(110080);
    let cap_pt3 = dag3.const_u64(24240);
    let cap_rec3 = dag3.const_u64(16645);
    let c1_3 = dag3.const_u64(1);
    let c5_3 = dag3.const_u64(5);
    let c8_3 = dag3.const_u64(8);
    let c16_3 = dag3.const_u64(16);
    let c21_3 = dag3.const_u64(21);
    let c0_3 = dag3.const_u64(0);
    let body_len3 = dag3.shift_val(Width::W16, ShiftOp::Rol, raw_len3, c8_3);
    let body_plus_5_3 = dag3.addr_offset(body_len3, 5);
    let inner_len3 = dag3.addr_offset(body_len3, (-16i64) as u64);
    let sub_rem3 = dag3.alu_val(Width::W64, AluOp::Sub, inner_len3, off3);
    let cf_sub3 = dag3.alu_flag(
        Width::W64,
        AluOp::Sub,
        FlagId::Cf,
        inner_len3,
        off3,
        AbsFlagPub::Const(false),
    );
    let rem3 = dag3.ite(AbsFlagPub::Sym(cf_sub3), c0_3, sub_rem3);
    let r10_ptr3 = dag3.addr_val(Some(rec_ptr3), Some(off3), 1, 5, u64::MAX);

    // FlagEq 1: `cmp $0x15, %rax ; jbe` not taken -> `arg_len > 21`
    let cf_21 = dag3.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        arg_len3,
        c21_3,
        AbsFlagPub::Const(false),
    );
    let zf_21 = dag3.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        arg_len3,
        c21_3,
        AbsFlagPub::Const(false),
    );
    let cc_jbe = dag3.cond_code(0x6, mk_sf(cf_21, zf_21));
    // FlagEq 2: `cmp $0x10, %r10w ; jb` not taken -> `body_len >= 16`
    let cf_16 = dag3.alu_flag(
        Width::W16,
        AluOp::Cmp,
        FlagId::Cf,
        body_len3,
        c16_3,
        AbsFlagPub::Const(false),
    );
    // FlagEq 3: `cmp %rax, %r8 ; ja` not taken -> `body_len + 5 <= arg_len`
    let cf_len = dag3.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        body_plus_5_3,
        arg_len3,
        AbsFlagPub::Const(false),
    );
    let zf_len = dag3.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        body_plus_5_3,
        arg_len3,
        AbsFlagPub::Const(false),
    );
    let cc_ja = dag3.cond_code(0x7, mk_sf(cf_len, zf_len));
    // FlagEq 4: `test %rsi, %rsi ; je` not taken -> `inner_len != 0`
    let zf_nz = dag3.alu_flag(
        Width::W64,
        AluOp::Test,
        FlagId::Zf,
        inner_len3,
        inner_len3,
        AbsFlagPub::Const(false),
    );

    let regions3 = vec![MemRegionSpec {
        kind: RegionKind::SecretRo,
        base_node: rec_ptr3,
        len_node: rec_len3,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let assumps3 = vec![
        Constraint::RegionValid {
            base: rec_ptr3,
            len: rec_len3,
        },
        Constraint::NoOverflowAdd {
            a: rec_ptr3,
            b: rec_len3,
        },
        Constraint::Ule {
            a: c1_3,
            b: rec_len3,
        },
        Constraint::Ule {
            a: c5_3,
            b: arg_len3,
        },
        Constraint::Ule {
            a: arg_len3,
            b: cap_big3,
        },
        Constraint::Ule {
            a: arg_len3,
            b: cap_pt3,
        },
        Constraint::Ule {
            a: arg_len3,
            b: cap_rec3,
        },
        Constraint::Ule {
            a: arg_len3,
            b: rec_len3,
        },
        Constraint::FlagEq {
            flag_node: cc_jbe,
            val: false,
        },
        Constraint::Ult {
            a: arg_len3,
            b: cap_big3,
        },
        Constraint::Ult {
            a: arg_len3,
            b: cap_pt3,
        },
        Constraint::FlagEq {
            flag_node: cf_16,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc_ja,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: zf_nz,
            val: false,
        },
        Constraint::Ult {
            a: off3,
            b: inner_len3,
        },
        Constraint::Ult { a: j3, b: rem3 },
        Constraint::Ult {
            a: j3,
            b: inner_len3,
        },
        Constraint::Ult {
            a: j3,
            b: body_len3,
        },
    ];
    let mut ctx3 = ProofCtx::new(assumps3.clone());
    ctx3.import_premises_and_saturate(&mut dag3);
    let mut regs3 = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs3,
        REG_R10,
        Width::W64,
        true,
        abs_word_from_node(r10_ptr3),
    );
    write_reg_local(
        &mut regs3,
        REG_R11,
        Width::W64,
        true,
        abs_word_from_node(j3),
    );
    let mc3 = ctx3.prove_mem_access(
        &mut dag3,
        &regions3,
        0,
        &[],
        &regs3,
        addr,
        0x1000,
        Width::W8,
        true,
    );
    assert!(
        mc3.is_some(),
        "expected prove_mem_access on exact decrypt_tls13_record FlagEq + Ite + 2-hop shape"
    );
    assert!(check_proof_steps(
        &dag3.nodes,
        dag3.num_vars,
        &assumps3,
        &ctx3.steps
    ));
}

#[test]
fn test_ordered_dyn_pair_separated_and_clamped_in_stack_frame() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_ct_explorer::explorer::{
        PtrArgInfo, clamp_dyn_sub_region_limit, dyn_rw_pair_provably_separated,
    };
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    // Exact `try_complete_client_handshake @ 0x140018272 -> verify_tls13_server_cert_and_cv`:
    // `cert_body` at `hs_stream + cert_start` (`AddrVal(cert_start, 65536)`) with len `cert_end - cert_start`,
    // `cv_body` at `hs_stream + m_off + 4` (`AddrVal(m_off, 65540)`),
    // with `cert_start <= cert_end <= m_off` and `m_off + 4 <= hs_len <= 12288`.
    let mut dag = SymDag::new(4);
    let sb = dag.var(0);
    let cert_start = dag.var(1);
    let cert_end = dag.var(2);
    let m_off = dag.var(3);

    let frame_len = dag.const_u64(77824);
    let c12288 = dag.const_u64(12288);
    let cert_off = dag.addr_offset(cert_start, 65536);
    let cv_off = dag.addr_offset(m_off, 65540);
    let m_off_p4 = dag.addr_offset(m_off, 4);
    let cert_ptr = dag.alu_val(Width::W64, AluOp::Add, sb, cert_off);
    let cv_ptr = dag.alu_val(Width::W64, AluOp::Add, sb, cv_off);
    let cert_len = dag.alu_val(Width::W64, AluOp::Sub, cert_end, cert_start);

    let assumps = vec![
        Constraint::Ule {
            a: cert_start,
            b: cert_end,
        },
        Constraint::Ule {
            a: cert_end,
            b: m_off,
        },
        Constraint::Ule {
            a: m_off_p4,
            b: c12288,
        },
        Constraint::Ult {
            a: m_off,
            b: c12288,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        dyn_rw_pair_provably_separated(
            &mut dag,
            &mut ctx,
            frame_len,
            None,
            Some(cert_off),
            None,
            Some(cv_off)
        ),
        "expected ordered dynamic pair (cert_off < cv_off) to be provably separated"
    );
    let h_reg = MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: sb,
        len_node: frame_len,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    };
    let ptr_infos = vec![
        PtrArgInfo {
            hr: 0,
            const_off: None,
            dyn_off: Some(cert_off),
            ptr_caller_node: cert_ptr,
        },
        PtrArgInfo {
            hr: 0,
            const_off: None,
            dyn_off: Some(cv_off),
            ptr_caller_node: cv_ptr,
        },
    ];
    let clamped = clamp_dyn_sub_region_limit(
        &mut dag, &mut ctx, h_reg, 0, 0, &ptr_infos, cert_off, frame_len,
    );
    assert_eq!(
        clamped, cv_off,
        "expected cert_body limit clamped to cv_off"
    );
    let cert_cap = dag.alu_val(Width::W64, AluOp::Sub, clamped, cert_off);
    assert!(
        ctx.prove_ule_depth(&mut dag, cert_len, cert_cap, 3)
            .is_some(),
        "expected cert_len = Sub(cert_end, cert_start) <= Sub(cv_off, cert_off)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_verify_cert_chain_nested_subslice_ptr_bounds() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_ct_explorer::explorer::classify_caller_ptr;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    // Exact `verify_tls13_server_cert_and_cv @ 0x1400540f0` `%r8` arg to `slices_eq`:
    // `next_s <= next_e <= clen`, `subject_start <= subject_end <= Sub(next_e, next_s)`,
    // `%r8 = Add(AddrVal(base, next_s, 1, 0), subject_start)`.
    let mut dag = SymDag::new(6);
    let base = dag.var(0);
    let clen = dag.var(1);
    let next_s = dag.var(2);
    let next_e = dag.var(3);
    let subj_s = dag.var(4);
    let subj_e = dag.var(5);
    let c12288 = dag.const_u64(12288);
    let next_len = dag.alu_val(Width::W64, AluOp::Sub, next_e, next_s);
    let next_ptr = dag.addr_val(Some(base), Some(next_s), 1, 0, u64::MAX);
    let r8 = dag.alu_val(Width::W64, AluOp::Add, next_ptr, subj_s);

    let assumps = vec![
        Constraint::RegionValid { base, len: clen },
        Constraint::NoOverflowAdd { a: base, b: clen },
        Constraint::Ule { a: clen, b: c12288 },
        Constraint::Ule {
            a: next_s,
            b: next_e,
        },
        Constraint::Ule { a: next_e, b: clen },
        Constraint::Ule {
            a: subj_s,
            b: subj_e,
        },
        Constraint::Ule {
            a: subj_e,
            b: next_len,
        },
    ];
    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: base,
        len_node: clen,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let classified = classify_caller_ptr(&mut dag, &mut ctx, &regions, r8);
    assert!(
        classified.is_some(),
        "expected Add(AddrVal(base, next_s, 1, 0), subj_s) to classify inside region 0"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Part 2: Normalized unrolled 2-cert chain offset where `next_der.ptr` holds normalized
    // `next_s_norm = Add(v179, Add(v155, AddrVal(v102, +12)))` while `next_len = Sub(next_e, next_s)`
    // holds un-normalized `next_s = Add(Add(v179, Add(v155, AddrVal(v102, +9))), 3)` with
    // `Eq(next_s, next_s_norm)`.
    let mut dag2 = SymDag::new(9);
    let base2 = dag2.var(0);
    let rlen2 = dag2.var(1);
    let clen2 = dag2.var(2);
    let v102 = dag2.var(3);
    let v155 = dag2.var(4);
    let v179 = dag2.var(5);
    let v207 = dag2.var(6);
    let subj_s2 = dag2.var(7);
    let subj_e2 = dag2.var(8);
    let c3 = dag2.const_u64(3);
    let c12288_2 = dag2.const_u64(12288);
    let n139 = dag2.addr_offset(v102, 9);
    let n169 = dag2.alu_val(Width::W64, AluOp::Add, v155, n139);
    let n180 = dag2.alu_val(Width::W64, AluOp::Add, v179, n169);
    let next_s2 = dag2.alu_val(Width::W64, AluOp::Add, n180, c3);
    let next_e2 = dag2.alu_val(Width::W64, AluOp::Add, v207, next_s2);
    let next_len2 = dag2.alu_val(Width::W64, AluOp::Sub, next_e2, next_s2);
    let n353 = dag2.addr_offset(v102, 12);
    let n354 = dag2.alu_val(Width::W64, AluOp::Add, v155, n353);
    let next_s_norm = dag2.alu_val(Width::W64, AluOp::Add, v179, n354);
    let next_ptr2 = dag2.addr_val(Some(base2), Some(next_s_norm), 1, 0, u64::MAX);
    let r8_2 = dag2.alu_val(Width::W64, AluOp::Add, next_ptr2, subj_s2);
    let subj_len2 = dag2.alu_val(Width::W64, AluOp::Sub, subj_e2, subj_s2);

    let assumps2 = vec![
        Constraint::RegionValid {
            base: base2,
            len: rlen2,
        },
        Constraint::NoOverflowAdd { a: base2, b: rlen2 },
        Constraint::Ule { a: clen2, b: rlen2 },
        Constraint::Ule {
            a: clen2,
            b: c12288_2,
        },
        Constraint::Ule {
            a: next_s2,
            b: next_e2,
        },
        Constraint::Ule {
            a: next_e2,
            b: clen2,
        },
        Constraint::Ule {
            a: subj_s2,
            b: subj_e2,
        },
        Constraint::Ule {
            a: subj_e2,
            b: next_len2,
        },
    ];
    let regions2 = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: base2,
        len_node: rlen2,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    assert!(
        ctx2.prove_eq(&mut dag2, next_s2, next_s_norm).is_some(),
        "expected Eq(next_s2, next_s_norm)"
    );
    let (_, _, dyn_off_opt) = classify_caller_ptr(&mut dag2, &mut ctx2, &regions2, r8_2)
        .expect("expected normalized nested sub-slice ptr to classify");
    let dyn_off = dyn_off_opt.expect("expected dynamic offset");
    let sub_base_add = dag2.alu_val(Width::W64, AluOp::Add, base2, dyn_off);
    assert!(
        ctx2.prove_eq(&mut dag2, r8_2, sub_base_add).is_some(),
        "expected Eq(r8_2, Add(base2, dyn_off))"
    );
    let rem_len = dag2.alu_val(Width::W64, AluOp::Sub, rlen2, dyn_off);
    assert!(
        ctx2.prove_ule(&mut dag2, subj_len2, rem_len).is_some(),
        "expected Ule(subj_len2, Sub(rlen2, dyn_off))"
    );
    assert!(
        ctx2.prove_no_overflow_add(&mut dag2, dyn_off, rem_len)
            .is_some(),
        "expected NoOverflowAdd(dyn_off, rem_len)"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));

    // Part 3: Direct sub-slice `Add(base2, next_s_norm)` (as passed to
    // `x509_is_signed_by_pinned_root` at `0x140053de1` on iter 1 of the unrolled 2-cert path).
    let cur_der_add = dag2.alu_val(Width::W64, AluOp::Add, base2, next_s_norm);
    let (_, _, cur_dyn_opt) = classify_caller_ptr(&mut dag2, &mut ctx2, &regions2, cur_der_add)
        .expect("expected Add(base2, next_s_norm) to classify");
    let cur_dyn = cur_dyn_opt.expect("expected dynamic offset for cur_der_add");
    let cur_base_add = dag2.alu_val(Width::W64, AluOp::Add, base2, cur_dyn);
    assert!(
        ctx2.prove_eq(&mut dag2, cur_der_add, cur_base_add)
            .is_some(),
        "expected Eq(cur_der_add, Add(base2, cur_dyn))"
    );
    let cur_rem = dag2.alu_val(Width::W64, AluOp::Sub, rlen2, cur_dyn);
    assert!(
        ctx2.prove_ule(&mut dag2, next_len2, cur_rem).is_some(),
        "expected Ule(next_len2, Sub(rlen2, cur_dyn))"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_scalar_caller_to_looping_avx2_leaf_m1_m2_m3() {
    use std::collections::HashMap;
    use uws_ct_dag::dag::{REG_RCX, REG_RSP, write_reg_local};
    use uws_ct_explorer::explorer::{
        BundleBuilder, OwnedSteadyStateLayout, SafetyExplorerConfig, SecrecyExplorerConfig,
        check_owned_bundle, check_owned_safety_bundle, check_owned_secrecy_bundle,
        diagnose_owned_bundle, diagnose_owned_secrecy_bundle,
    };

    on_large_stack(|| {
        let code_base = 0x1_0000u64;
        let rdata_base = 0x2_0000u64;
        let buf_base = 0x3_0000u64;
        let buf_len = 64u64;
        let stack_base = 0x10_0000u64;
        let stack_len = 512 * 1024u64;
        let stack_top = stack_base + stack_len;
        let sentinel_rip = 0x9_0000u64;

        let mut code = vec![0xCCu8; 0x98];
        // +0x00: scalar_caller_m1 (ret, IF=Secret; exercises M1 caller -> SIMD leaf)
        let caller_m1: [u8; 19] = [
            0x48, 0x83, 0xEC, 0x20, // sub rsp, 0x20
            0xE8, 0x37, 0x00, 0x00, 0x00, // call +0x40
            0xB8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
            0x48, 0x83, 0xC4, 0x20, // add rsp, 0x20
            0xC3, // ret
        ];
        code[..caller_m1.len()].copy_from_slice(&caller_m1);

        // +0x20: scalar_caller_m2m3 (hlt loop, IF=false)
        let caller_m2m3: [u8; 25] = [
            0x48, 0x83, 0xEC, 0x20, // sub rsp, 0x20
            0xE8, 0x17, 0x00, 0x00, 0x00, // call +0x40
            0x31, 0xC0, // xor eax, eax
            0x8A, 0x01, // mov al, [rcx]
            0x84, 0xC0, // test al, al
            0x74, 0x05, // je +0x36
            0xB8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
            0xF4, // hlt
            0xEB, 0xFD, // jmp -3 (back to hlt)
        ];
        code[0x20..0x20 + caller_m2m3.len()].copy_from_slice(&caller_m2m3);

        // +0x40: avx2_leaf: spills xmm6 to [rsp], leaves xmm7..15 untouched,
        // clobbers ymm6 inside a jb loop reading/XORing/writing a PubUnknown buffer,
        // restores xmm6, zeroes ymm0..5, executes vzeroupper, returns.
        let avx2_leaf: [u8; 80] = [
            0x48, 0x83, 0xEC, 0x28, // sub rsp, 0x28
            0xC5, 0xFA, 0x7F, 0x34, 0x24, // vmovdqu [rsp], xmm6
            0x31, 0xC0, // xor eax, eax
            // loop_hdr (+0x0B):
            0xC5, 0xFE, 0x6F, 0x31, // vmovdqu ymm6, [rcx] (clobbers ymm6 inside loop)
            0xC5, 0xFE, 0x6F, 0x0C, 0x01, // vmovdqu ymm1, [rcx + rax]
            0xC5, 0xF5, 0xEF, 0xCE, // vpxor ymm1, ymm1, ymm6
            0xC5, 0xFE, 0x7F, 0x0C, 0x01, // vmovdqu [rcx + rax], ymm1
            0x48, 0x83, 0xC0, 0x20, // add rax, 32
            0x48, 0x83, 0xF8, 0x21, // cmp rax, 33 (2 iterations: rax = 0, 32)
            0x72, 0xE4, // jb loop_hdr (-28 -> +0x0B)
            0xC5, 0xFA, 0x6F, 0x34, 0x24, // vmovdqu xmm6, [rsp]
            0xC5, 0xFD, 0xEF, 0xC0, // vpxor ymm0, ymm0, ymm0
            0xC5, 0xF5, 0xEF, 0xC9, // vpxor ymm1, ymm1, ymm1
            0xC5, 0xED, 0xEF, 0xD2, // vpxor ymm2, ymm2, ymm2
            0xC5, 0xE5, 0xEF, 0xDB, // vpxor ymm3, ymm3, ymm3
            0xC5, 0xDD, 0xEF, 0xE4, // vpxor ymm4, ymm4, ymm4
            0xC5, 0xD5, 0xEF, 0xED, // vpxor ymm5, ymm5, ymm5
            0xC5, 0xF8, 0x77, // vzeroupper
            0x48, 0x83, 0xC4, 0x28, // add rsp, 0x28
            0xC3, // ret
            0xCC, 0xCC, 0xCC, 0xCC, // padding (keeps code length 0x90)
        ];
        code[0x40..0x40 + avx2_leaf.len()].copy_from_slice(&avx2_leaf);
        // +0x90: minimal `iretq` stub ISR (`isr_scratch_bytes = 0`) for M2 `check_irq_cert_idx_exec`.
        code[0x90] = 0x48;
        code[0x91] = 0xCF;
        let isr_rip = code_base + 0x90;

        let symbols: Vec<(u64, String)> = vec![
            (code_base, "scalar_caller_m1".to_string()),
            (code_base + 0x20, "scalar_caller_m2m3".to_string()),
            (code_base + 0x40, "avx2_leaf".to_string()),
            (isr_rip, "stub_isr".to_string()),
        ];

        let make_entry = |rip: u64, if_flag: AbsFlag| {
            let mut dag = SymDag::new(0);
            let sb_n = dag.const_u64(stack_base + 128);
            let sl_n = dag.const_u64(stack_len - 128 - 8);
            let bb_n = dag.const_u64(buf_base);
            let bl_n = dag.const_u64(buf_len);
            let rsp_n = dag.const_u64(stack_top - 8);
            let eight_n = dag.const_u64(8);
            let ret_n = dag.const_u64(sentinel_rip);
            let rb_n = dag.const_u64(rdata_base);
            let rl_n = dag.const_u64(0);
            // Pre-intern nodes used by `certify_function_inner` so `func_nodes` matches `layout.func_nodes`.
            let _rsp_plus_8 = dag.addr_offset(rsp_n, 8);
            let _stack_top_c = dag.const_u64(stack_top);
            let _zero_c = dag.const_u64(0);
            let _one_c = dag.const_u64(1);
            let regions = vec![
                MemRegionSpec {
                    base_node: sb_n,
                    len_node: sl_n,
                    kind: RegionKind::StackFrame,
                    default_class: RegionDefault::Secret,
                    is_dma: false,
                    is_sink: false,
                },
                MemRegionSpec {
                    base_node: rsp_n,
                    len_node: eight_n,
                    kind: RegionKind::StackRetAddr { ret_node: ret_n },
                    default_class: RegionDefault::Secret,
                    is_dma: false,
                    is_sink: false,
                },
                MemRegionSpec {
                    base_node: rb_n,
                    len_node: rl_n,
                    kind: RegionKind::ImageRdata,
                    default_class: RegionDefault::Secret,
                    is_dma: false,
                    is_sink: false,
                },
                MemRegionSpec {
                    base_node: bb_n,
                    len_node: bl_n,
                    kind: RegionKind::BufferRw,
                    default_class: RegionDefault::PubUnknown,
                    is_dma: false,
                    is_sink: false,
                },
            ];
            let mut regs = [AbsByte::Secret; 128];
            write_reg_local(
                &mut regs,
                REG_RSP,
                Width::W64,
                true,
                abs_word_from_node(rsp_n),
            );
            write_reg_local(
                &mut regs,
                REG_RCX,
                Width::W64,
                true,
                abs_word_from_node(bb_n),
            );
            let ovs: Vec<TrackedMemByte> = Vec::new();
            let mut preconditions: Vec<Constraint> = Vec::new();
            for r in &regions {
                if !matches!(
                    r.kind,
                    RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
                ) {
                    preconditions.push(Constraint::RegionValid {
                        base: r.base_node,
                        len: r.len_node,
                    });
                }
                preconditions.push(Constraint::NoOverflowAdd {
                    a: r.base_node,
                    b: r.len_node,
                });
            }
            for i in 0..regions.len() {
                for j in (i + 1)..regions.len() {
                    preconditions.push(Constraint::Disjoint {
                        b1: regions[i].base_node,
                        l1: regions[i].len_node,
                        b2: regions[j].base_node,
                        l2: regions[j].len_node,
                    });
                }
            }
            let core = SymCoreState {
                regs,
                flags: SymFlags {
                    cf: AbsFlag::Secret,
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag,
                },
                rip,
            };
            (dag, ret_n, preconditions, regions, core, ovs)
        };

        // 1) M1: scalar caller (IF=Secret, ret) -> looping AVX2 leaf -> check_m1_cert_bundle.
        let (dag1, ret1, pre1, regions1, core1, ovs1) = make_entry(code_base, AbsFlag::Secret);
        let mut b1 = BundleBuilder::new(code_base, &code, rdata_base, &[], &symbols);
        let root1 = b1
            .certify_function(
                "scalar_caller_m1".to_string(),
                code_base,
                dag1,
                ret1,
                pre1,
                regions1,
                core1,
                ovs1,
            )
            .expect("M1 scalar_caller_m1 -> avx2_leaf certification failed");
        let mut bundle1 = b1.finalize_bundle(root1);
        for f in &mut bundle1 {
            f.expected_irq_rip = None;
        }
        assert!(
            !bundle1[0].uses_simd
                && bundle1
                    .iter()
                    .any(|f| f.entry_rip == code_base + 0x40 && f.uses_simd),
            "expected scalar root and SIMD leaf in M1 bundle"
        );
        assert!(
            check_owned_bundle(code_base, &code, rdata_base, &[], sentinel_rip, &bundle1),
            "check_m1_cert_bundle failed: {}",
            diagnose_owned_bundle(code_base, &code, rdata_base, &[], sentinel_rip, &bundle1)
        );

        // 2) M2: scalar caller (IF=false, hlt loop) -> looping AVX2 leaf -> check_m2_bundle.
        let build_stub_isr = |rip: u64| -> uws_ct_explorer::explorer::OwnedFuncCert {
            use uws_x86_ct::isa::model::{KERNEL_CS_SEL, KERNEL_SS_SEL};
            use uws_x86_ct::symbolic::step::{MemAccessCert, PubOpHint};
            let isr_fn_nodes = vec![
                SymNode::Var(0),
                SymNode::Var(1),
                SymNode::Var(2),
                SymNode::Const(0),
                SymNode::AddrVal {
                    base: Some(1),
                    index: None,
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                },
                SymNode::Const(40),
                SymNode::Const(KERNEL_CS_SEL),
                SymNode::Const(KERNEL_SS_SEL),
            ];
            let isr_preconds = vec![
                Constraint::RegionValid { base: 4, len: 3 },
                Constraint::RegionValid { base: 1, len: 5 },
                Constraint::Disjoint {
                    b1: 4,
                    l1: 3,
                    b2: 1,
                    l2: 5,
                },
            ];
            let isr_precond_steps: Vec<VerifiedStep> = isr_preconds
                .iter()
                .enumerate()
                .map(|(i, &out)| VerifiedStep {
                    out,
                    rule: ProofRule::Premise { idx: i as u16 },
                })
                .collect();
            let isr_regions = vec![
                MemRegionSpec {
                    kind: RegionKind::StackFrame,
                    base_node: 4,
                    len_node: 3,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                },
                MemRegionSpec {
                    kind: RegionKind::StackArgRo,
                    base_node: 1,
                    len_node: 5,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                },
            ];
            let isr_entry_regs: [AbsByte; 128] = core::array::from_fn(|i| {
                if (32..40).contains(&i) {
                    AbsByte::PubExpr {
                        node: 1,
                        byte_idx: (i - 32) as u8,
                    }
                } else {
                    AbsByte::Param(i as u8)
                }
            });
            let isr_exit_regs: [AbsByte; 128] = core::array::from_fn(|i| {
                if (32..40).contains(&i) {
                    AbsByte::PubExpr {
                        node: 2,
                        byte_idx: (i - 32) as u8,
                    }
                } else {
                    AbsByte::Param(i as u8)
                }
            });
            let isr_flags_in = SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            };
            let isr_flags_out = SymFlags {
                if_flag: AbsFlag::Const(true),
                ..isr_flags_in
            };
            let isr_entry_core = SymCoreState {
                regs: isr_entry_regs,
                flags: isr_flags_in,
                rip,
            };
            let isr_exit_core = SymCoreState {
                regs: isr_exit_regs,
                flags: isr_flags_out,
                rip: 0,
            };
            let isr_entry_ovs: Vec<TrackedMemByte> = (0..32usize)
                .map(|idx| {
                    if idx < 8 {
                        TrackedMemByte {
                            region_idx: 1,
                            off: idx as u32,
                            val: AbsByte::PubExpr {
                                node: 0,
                                byte_idx: idx as u8,
                            },
                        }
                    } else if idx < 16 {
                        TrackedMemByte {
                            region_idx: 1,
                            off: idx as u32,
                            val: AbsByte::PubExpr {
                                node: 6,
                                byte_idx: (idx - 8) as u8,
                            },
                        }
                    } else if idx < 24 {
                        TrackedMemByte {
                            region_idx: 1,
                            off: (idx + 8) as u32,
                            val: AbsByte::PubExpr {
                                node: 2,
                                byte_idx: (idx - 16) as u8,
                            },
                        }
                    } else {
                        TrackedMemByte {
                            region_idx: 1,
                            off: (idx + 8) as u32,
                            val: AbsByte::PubExpr {
                                node: 7,
                                byte_idx: (idx - 24) as u8,
                            },
                        }
                    }
                })
                .collect();
            let mut isr_b0_nodes = isr_fn_nodes.clone();
            for disp in [0u64, 8, 16, 24, 32] {
                isr_b0_nodes.push(SymNode::AddrVal {
                    base: Some(1),
                    index: None,
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                });
            }
            let frame_slot = |addr_node: u16, off: u32| MemAccessCert {
                base_node: Some(1),
                index_node: None,
                raw_addr_node: addr_node,
                addr_node,
                addr_eq_step: None,
                region_idx: 1,
                const_off: Some(off),
                off_node: 0,
                off_add_node: addr_node,
                off_eq_step: None,
                wb_add_node: 0,
                no_ovf_step: None,
                bound_step: None,
                load_pub_node: None,
                sub_range: None,
                stride_slot: None,
                inv_val_cert: None,
            };
            let b0 = uws_ct_explorer::explorer::OwnedBlockCert {
                num_vars: 3,
                num_entry_vars: 3,
                num_entry_assumptions: 3,
                fresh_vars: Vec::new(),
                entry_node_len: 8,
                nodes: isr_b0_nodes,
                assumptions: isr_preconds.clone(),
                entry_core: isr_entry_core,
                entry_overrides: isr_entry_ovs.clone(),
                steps: isr_precond_steps.clone(),
                inst_hints: Vec::new(),
                term: uws_ct_explorer::explorer::OwnedTermCert::Iretq(Box::new(
                    uws_ct_explorer::explorer::OwnedIretqCert {
                        rsp_hint: PubOpHint {
                            node: 1,
                            eq_step: None,
                        },
                        cs_const_node: 6,
                        ss_const_node: 7,
                        frame_rip_mem: frame_slot(1, 0),
                        rip_val_eq_step: None,
                        frame_cs_mem: frame_slot(9, 8),
                        cs_val_eq_step: None,
                        frame_rflags_mem: frame_slot(10, 16),
                        frame_rsp_mem: frame_slot(11, 24),
                        new_rsp_hint: PubOpHint {
                            node: 2,
                            eq_step: None,
                        },
                        frame_ss_mem: frame_slot(12, 32),
                        ss_val_eq_step: None,
                        exit_postcond_proofs: Vec::new(),
                        exit_reg_eq_steps: [None; 128],
                        exit_flag_eq_steps: [None; 8],
                        exit_ov_eq_steps: Vec::new(),
                    },
                )),
            };
            uws_ct_explorer::explorer::OwnedFuncCert {
                name: "stub_isr".to_string(),
                entry_rip: rip,
                expected_irq_rip: None,
                isr_frame_region: Some(1),
                num_func_vars: 3,
                num_exit_vars: 3,
                entry_func_node_len: 8,
                ret_addr_node: 0,
                func_nodes: isr_fn_nodes,
                preconditions: isr_preconds,
                precond_steps: isr_precond_steps,
                postconditions: Vec::new(),
                regions: isr_regions,
                region_invs: Vec::new(),
                entry_core: isr_entry_core,
                entry_overrides: isr_entry_ovs,
                exit_core: isr_exit_core,
                exit_overrides: Vec::new(),
                alt_exit: None,
                blocks: vec![b0],
                uses_simd: false,
                block_entry_ymms: Vec::new(),
                exit_ymm: None,
            }
        };
        let (dag_m2, ret_m2, pre_m2, mut regions_m2, core_m2, ovs_m2) =
            make_entry(code_base + 0x20, AbsFlag::Const(false));
        // Real M2 (`check_m2_bundle`) requires root StackFrame = PubUnknown.
        regions_m2[0].default_class = RegionDefault::PubUnknown;
        let layout_m2 = OwnedSteadyStateLayout {
            stack_top,
            run_network_rip: code_base + 0x20,
            isr_entry_rip: isr_rip,
            sentinel_rip,
            num_func_vars: dag_m2.num_vars,
            func_nodes: dag_m2.nodes.clone(),
            preconditions: pre_m2.clone(),
            regions: regions_m2.clone(),
            region_invs: Vec::new(),
            entry_core: core_m2,
            entry_overrides: ovs_m2.clone(),
        };
        let mut bm2 = BundleBuilder::new(code_base, &code, rdata_base, &[], &symbols);
        bm2.m2 = Some(SafetyExplorerConfig {
            stack_top,
            nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
            isr_entry_rip: isr_rip,
            isr_postorder_idx: 0,
            isr_scratch_bytes: 0,
            single_trace_pub_rng: false,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        let root_m2 = bm2
            .certify_function(
                "scalar_caller_m2".to_string(),
                code_base + 0x20,
                dag_m2,
                ret_m2,
                pre_m2,
                regions_m2,
                core_m2,
                ovs_m2,
            )
            .expect("M2 scalar_caller_m2 -> avx2_leaf certification failed");
        let mut funcs_m2 = bm2.finalize_bundle(root_m2);
        let isr_idx = funcs_m2.len() as u16;
        funcs_m2.push(build_stub_isr(isr_rip));
        let pe_m2 = PeSections {
            image_base: code_base,
            code_base,
            code: code.clone(),
            rdata_base,
            rdata: Vec::new(),
            entry_point: code_base + 0x20,
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            section_rvas: Vec::new(),
        };
        for f in &mut funcs_m2 {
            uws_ct_explorer::contracts::rsp_bounds::ensure_safety_rsp_bounds_in_func(&pe_m2, f)
                .expect("ensure_safety_rsp_bounds_in_func failed");
        }
        assert!(
            !funcs_m2[0].uses_simd
                && funcs_m2
                    .iter()
                    .any(|f| f.entry_rip == code_base + 0x40 && f.uses_simd),
            "expected scalar root and SIMD leaf in M2 bundle"
        );
        assert!(
            check_owned_safety_bundle(
                code_base,
                &code,
                rdata_base,
                &[],
                &layout_m2,
                &funcs_m2,
                Some(isr_idx),
            ),
            "check_m2_bundle failed: {}",
            diagnose_owned_bundle(code_base, &code, rdata_base, &[], sentinel_rip, &funcs_m2),
        );

        // 3) M3: scalar caller (IF=false, hlt loop) -> looping AVX2 leaf -> check_m3_bundle.
        let (dag2, ret2, pre2, regions2, core2, ovs2) =
            make_entry(code_base + 0x20, AbsFlag::Const(false));
        let layout = OwnedSteadyStateLayout {
            stack_top,
            run_network_rip: code_base + 0x20,
            isr_entry_rip: 0,
            sentinel_rip,
            num_func_vars: dag2.num_vars,
            func_nodes: dag2.nodes.clone(),
            preconditions: pre2.clone(),
            regions: regions2.clone(),
            region_invs: Vec::new(),
            entry_core: core2,
            entry_overrides: ovs2.clone(),
        };
        let mut b2 = BundleBuilder::new(code_base, &code, rdata_base, &[], &symbols);
        b2.m2 = Some(SafetyExplorerConfig {
            stack_top,
            nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
            isr_entry_rip: 0,
            isr_postorder_idx: 0,
            isr_scratch_bytes: 0,
            single_trace_pub_rng: false,
            verbose: false,
            func_static_refs: HashMap::new(),
        });
        b2.m3 = Some(SecrecyExplorerConfig {
            rps: Vec::new(),
            rps_by_rip: HashMap::new(),
        });
        let (root2, root2_m3) = b2
            .certify_secrecy_function_with_entry_prs(
                "scalar_caller_m2m3".to_string(),
                code_base + 0x20,
                dag2,
                ret2,
                pre2,
                regions2,
                Vec::new(),
                core2,
                ovs2,
                Vec::new(),
            )
            .expect("M2/M3 scalar_caller_m2m3 -> avx2_leaf certification failed");
        let (funcs2, m3_funcs2, _) = b2.finalize_secrecy_bundle(root2, root2_m3);
        assert!(
            !funcs2[0].uses_simd
                && funcs2
                    .iter()
                    .any(|f| f.entry_rip == code_base + 0x40 && f.uses_simd),
            "expected scalar root and SIMD leaf in M2/M3 bundle"
        );
        assert!(
            check_owned_secrecy_bundle(
                code_base,
                &code,
                rdata_base,
                &[],
                &layout,
                &[],
                &funcs2,
                &m3_funcs2,
                None,
            ),
            "check_m3_bundle failed: {}",
            diagnose_owned_secrecy_bundle(
                code_base,
                &code,
                rdata_base,
                &[],
                &layout,
                &[],
                &funcs2,
                &m3_funcs2,
                None,
            )
        );
    });
}
