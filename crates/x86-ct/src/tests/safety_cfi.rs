use super::{CODE_BASE, RDATA_BASE, SENTINEL_RIP};
use crate::isa::decoder::decode_x86_64;
use crate::isa::model::{AluOp, Width, X86Inst};
use crate::symbolic::cert::{
    BlockCert, BlockTermCert, CallCert, CalleeRegionBind, CertBundle, EdgeCert, FuncCert, HltCert,
    HltIrqCert, IretqCert, Ud2Cert,
};
use crate::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, FreshVarDecl, MemRegionSpec, ProofRule,
    RegionDefault, RegionKind, RegionValInv, RegionValInvKind, SecRange, SecRangeTable, SymFlags,
    SymNode, TrackedMemByte, VerifiedStep,
};
use crate::symbolic::step::{
    InstCertHint, MemAccessCert, MemSubRangeCert, PubOpHint, StoreInvValCert, SymCoreState,
};
use crate::symbolic::theorems::leaf_ct::check_m1_cert_bundle;

use super::symbolic::{
    default_sym_flags, empty_hint, premise_steps, ret_mem_cert, set_reg_const_u64, set_reg_w64,
};

/// Milestone M2 (P6-B) end-to-end tests for `check_m2_bundle`:
/// - Positive: diverging steady-state loop (`mov byte ptr [rsi + 15], 0x42; sti; hlt; cli; jmp loop`)
///   with `uws_irq_eoi_isr` (`push rax; mov al, 0x20; out 0xa0, al; out 0x20, al; pop rax; iretq`)
///   and 512 KiB stack layout.
/// - Negative 1 (required): store 1 byte past end of 16-byte buffer (`[rsi + 16]`) -> rejected!
/// - Negative 2 (required): jump into the middle of a multi-byte instruction (`CODE_BASE + 1`) -> rejected!
/// - Negative 3: indirect branch (`jmp rax`, `0xff 0xe0`) -> rejected!
/// - Negative 4: call-graph cycle (`callee_idx == 0`) -> rejected!
/// - Negative 5: stack base 1 byte below `stack_top - 512 KiB + 128` -> rejected!
/// - Negative 6: root `run_network` contains a `Ret` block -> rejected!
#[test]
fn p6_b_m2_verifier_positive_and_negative_tests() {
    use crate::isa::model::{KERNEL_CS_SEL, KERNEL_SS_SEL};
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{
        BlockCert, BlockTermCert, CallCert, CertBundle, EdgeCert, FuncCert, HltCert, HltIrqCert,
        IretqCert,
    };
    use crate::symbolic::domain::{
        AbsByte, AbsFlag, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind,
        SymFlags, SymNode, TrackedMemByte, VerifiedStep,
    };
    use crate::symbolic::step::{MemAccessCert, PubOpHint, SymCoreState};
    use crate::symbolic::theorems::safety_cfi::check_m2_bundle;

    const STACK_TOP: u64 = 0x10_0000; // 1 MiB (> 512 KiB)
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128; // exact non-ISR floor
    const STACK_LEN: u64 = 512 * 1024 - 128; // ends exactly at STACK_TOP
    const BUF_BASE: u64 = 0x20_0000;
    const BUF_LEN: u64 = 16;
    const ISR_RIP: u64 = CODE_BASE + 16;

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Steady-state loop (`0..9`) + padding (`9..16`) + `uws_irq_eoi_isr` (`16..26`):
    //   0..4: c6 46 0f 42   mov byte ptr [rsi + 15], 0x42
    //   4..5: fb            sti
    //   5..6: f4            hlt
    //   6..7: fa            cli
    //   7..9: eb f7         jmp -9 -> 0
    let ok_code: [u8; 26] = [
        0xc6, 0x46, 0x0f, 0x42, // 0..4: mov byte ptr [rsi + 15], 0x42
        0xfb, // 4..5: sti
        0xf4, // 5..6: hlt
        0xfa, // 6..7: cli
        0xeb, 0xf7, // 7..9: jmp CODE_BASE + 0
        0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, // 9..16: nop pad
        // `uws_irq_eoi_isr` (`16..26`):
        0x50, // 16..17: push rax
        0xb0, 0x20, // 17..19: mov al, 0x20
        0xe6, 0xa0, // 19..21: out 0xa0, al
        0xe6, 0x20, // 21..23: out 0x20, al
        0x58, // 23..24: pop rax
        0x48, 0xcf, // 24..26: iretq
    ];

    // --- Build `uws_irq_eoi_isr` FuncCert (func idx 1, `isr_scratch_bytes = 8`) ---
    let neg_8 = 0u64.wrapping_sub(8);
    let isr_fn_nodes = [
        SymNode::Var(0),
        SymNode::Var(1),
        SymNode::Var(2),
        SymNode::Const(8),
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: neg_8,
            mask: u64::MAX,
        },
        SymNode::Const(40),
        SymNode::Const(KERNEL_CS_SEL),
        SymNode::Const(KERNEL_SS_SEL),
    ];
    let isr_preconds = [
        Constraint::RegionValid { base: 4, len: 3 },
        Constraint::RegionValid { base: 1, len: 5 },
        Constraint::Disjoint {
            b1: 4,
            l1: 3,
            b2: 1,
            l2: 5,
        },
    ];
    let isr_precond_steps = premise_steps(&isr_preconds);
    let isr_regions = [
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
    let isr_entry_core = SymCoreState {
        regs: isr_entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: ISR_RIP,
    };
    let isr_exit_core = SymCoreState {
        regs: isr_exit_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(true),
            ..default_sym_flags()
        },
        rip: 0,
    };
    let isr_entry_ovs: [TrackedMemByte; 32] = core::array::from_fn(|idx| {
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
    });
    let isr_b0_nodes = [
        isr_fn_nodes[0],
        isr_fn_nodes[1],
        isr_fn_nodes[2],
        isr_fn_nodes[3],
        isr_fn_nodes[4],
        isr_fn_nodes[5],
        isr_fn_nodes[6],
        isr_fn_nodes[7],
        SymNode::Const(0x20),
        SymNode::AddrVal {
            base: Some(4),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 16,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 24,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 32,
            mask: u64::MAX,
        },
    ];
    let isr_b0_steps = [
        isr_precond_steps[0],
        isr_precond_steps[1],
        isr_precond_steps[2],
        VerifiedStep {
            out: Constraint::Eq { a: 9, b: 10 },
            rule: ProofRule::RingAddrId { aux_node: None },
        },
        VerifiedStep {
            out: Constraint::Eq { a: 10, b: 1 },
            rule: ProofRule::RingAddrId { aux_node: None },
        },
        VerifiedStep {
            out: Constraint::Eq { a: 9, b: 1 },
            rule: ProofRule::EqTrans { idx1: 3, idx2: 4 },
        },
        VerifiedStep {
            out: Constraint::Eq { a: 1, b: 9 },
            rule: ProofRule::EqSym { idx: 5 },
        },
    ];
    let mc_scratch = MemAccessCert {
        base_node: Some(4),
        index_node: None,
        raw_addr_node: 4,
        addr_node: 4,
        addr_eq_step: None,
        region_idx: 0,
        const_off: Some(0),
        off_node: 0,
        off_add_node: 0,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let mut h_push = empty_hint();
    h_push.op1_pub = Some(PubOpHint {
        node: 1,
        eq_step: None,
    });
    h_push.mem_dst = Some(mc_scratch);
    let mut h_out = empty_hint();
    h_out.op2_pub = Some(PubOpHint {
        node: 8,
        eq_step: None,
    });
    let mut h_pop = empty_hint();
    h_pop.op1_pub = Some(PubOpHint {
        node: 4,
        eq_step: None,
    });
    h_pop.mem_src = Some(mc_scratch);
    h_pop.aux_node = Some(9);
    h_pop.res_node = Some(1);
    h_pop.aux_step = Some(5);
    let isr_hints = [h_push, empty_hint(), h_out, h_out, h_pop];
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
    let isr_b0 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: 3,
        fresh_vars: &[],
        entry_node_len: 8,
        nodes: &isr_b0_nodes,
        assumptions: &isr_preconds,
        entry_core: isr_entry_core,
        entry_overrides: &isr_entry_ovs,
        steps: &isr_b0_steps,
        inst_hints: &isr_hints,
        term: BlockTermCert::Iretq(IretqCert {
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            cs_const_node: 6,
            ss_const_node: 7,
            frame_rip_mem: frame_slot(1, 0),
            rip_val_eq_step: None,
            frame_cs_mem: frame_slot(11, 8),
            cs_val_eq_step: None,
            frame_rflags_mem: frame_slot(12, 16),
            frame_rsp_mem: frame_slot(13, 24),
            new_rsp_hint: PubOpHint {
                node: 2,
                eq_step: None,
            },
            frame_ss_mem: frame_slot(14, 32),
            ss_val_eq_step: None,
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        }),
    };
    let isr_blocks = [isr_b0];
    let isr_func = FuncCert {
        entry_rip: ISR_RIP,
        expected_irq_rip: None,
        isr_frame_region: Some(1),
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: 8,
        ret_addr_node: 0,
        func_nodes: &isr_fn_nodes,
        preconditions: &isr_preconds,
        precond_steps: &isr_precond_steps,
        postconditions: &[],
        regions: &isr_regions,
        region_invs: &[],
        entry_core: isr_entry_core,
        entry_overrides: &isr_entry_ovs,
        exit_core: isr_exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &isr_blocks,
    };

    // --- Build Root `run_network` FuncCert (func idx 0) ---
    // Regions:
    //   0: StackFrame `[STACK_BASE, STACK_BASE + STACK_LEN)` (ends at `STACK_TOP`)
    //   1: BufferRw `[BUF_BASE, BUF_BASE + 16)` (Secret)
    let root_fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0: sentinel_rip
        SymNode::Const(STACK_BASE),   // 1: stack_base
        SymNode::Const(STACK_LEN),    // 2: stack_len
        SymNode::Const(BUF_BASE),     // 3: buf_base
        SymNode::Const(BUF_LEN),      // 4: buf_len (16)
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 5: RSP = STACK_BASE + 128 (sp_off = 128 >= 63)
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 15,
            mask: u64::MAX,
        }, // 6: BUF_BASE + 15
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 16,
            mask: u64::MAX,
        }, // 7: BUF_BASE + 16 (OOB negative test)
        SymNode::Const(0x42),         // 8: imm8 0x42
    ];
    let root_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
    ];
    let root_precond_steps = premise_steps(&root_preconds);
    let root_regions = [
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 1,
            len_node: 2,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 3,
            len_node: 4,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let mut root_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut root_entry_regs, 4, 5); // RSP = STACK_BASE + 128
    set_reg_w64(&mut root_entry_regs, 6, 3); // RSI = BUF_BASE
    let root_entry_core = SymCoreState {
        regs: root_entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: CODE_BASE,
    };
    let root_exit_core = SymCoreState {
        regs: root_entry_regs,
        flags: root_entry_core.flags,
        rip: 0,
    };
    let root_nm: [u16; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];
    let edge_hyp_srcs: [Option<u16>; 3] = [Some(0), Some(1), Some(2)];
    let assum_proofs: [u16; 3] = [0, 1, 2];
    let edge_to = |target_block: u16| EdgeCert {
        target_block,
        var_subst: &[],
        node_map: &root_nm,
        edge_hyps: &root_preconds,
        edge_hyp_sources: &edge_hyp_srcs,
        edge_steps: &root_precond_steps,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let mut h_store_15 = empty_hint();
    h_store_15.mem_dst = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 6,
        addr_node: 6,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(15),
        off_node: 0,
        off_add_node: 6,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let root_hlt_cert = HltCert {
        stay_edge: edge_to(1),
        irq: Some(HltIrqCert {
            isr_idx: 1,
            isr_scratch_bytes: 8,
            stack_region_idx: 0,
            sp_off: 128,
            rsp_hint: PubOpHint {
                node: 5,
                eq_step: None,
            },
            sp_off_raw_node: 5,
            sp_off_eq_step: None,
            sp_bound_const_node: 0,
            sp_bound_ule_step: None,
            no_wrap_step: None,
            resume_edge: edge_to(2),
        }),
    };
    let b0_hints = [h_store_15, empty_hint()]; // mov [rsi+15], 0x42; sti
    let root_b0 = BlockCert {
        num_vars: 0,
        num_entry_vars: 0,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: root_fn_nodes.len() as u16,
        nodes: &root_fn_nodes,
        assumptions: &root_preconds,
        entry_core: root_entry_core,
        entry_overrides: &[],
        steps: &root_precond_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Hlt(root_hlt_cert),
    };
    let root_b1_core = SymCoreState {
        regs: root_entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(true),
            ..default_sym_flags()
        },
        rip: CODE_BASE + 5, // hlt
    };
    let root_b1 = BlockCert {
        entry_core: root_b1_core,
        inst_hints: &[],
        term: BlockTermCert::Hlt(root_hlt_cert),
        ..root_b0
    };
    let root_b2_core = SymCoreState {
        regs: root_entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(true),
            ..default_sym_flags()
        },
        rip: CODE_BASE + 6, // cli; jmp CODE_BASE + 0
    };
    let b2_hints = [empty_hint()]; // cli
    let root_b2 = BlockCert {
        entry_core: root_b2_core,
        inst_hints: &b2_hints,
        term: BlockTermCert::Jmp { edge: edge_to(0) },
        ..root_b0
    };
    let root_blocks = [root_b0, root_b1, root_b2];
    let root_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(ISR_RIP),
        isr_frame_region: None,
        num_func_vars: 0,
        num_exit_vars: 0,
        entry_func_node_len: root_fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &root_fn_nodes,
        preconditions: &root_preconds,
        precond_steps: &root_precond_steps,
        postconditions: &[],
        regions: &root_regions,
        region_invs: &[],
        entry_core: root_entry_core,
        entry_overrides: &[],
        exit_core: root_exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &root_blocks,
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: ISR_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 0,
        func_nodes: &root_fn_nodes,
        preconditions: &root_preconds,
        regions: &root_regions,
        region_invs: &[],
        entry_core: root_entry_core,
        entry_overrides: &[],
    };

    // 1. Positive test: valid steady-state loop + `uws_irq_eoi_isr` MUST pass `check_m2_bundle`!
    let ok_funcs = [root_func, isr_func];
    let ok_bundle = CertBundle {
        funcs: &ok_funcs,
        irq_cert_idx: Some(1),
        m3_funcs: None,
    };
    assert!(check_m2_bundle(
        &ok_bundle, &layout, &ok_code, CODE_BASE, &rdata, RDATA_BASE
    ));

    // 2. Required Negative 1: store 1 byte past end of 16-byte buffer (`[rsi + 16]`) -> MUST fail!
    let mut oob_code = ok_code;
    oob_code[2] = 0x10; // [rsi + 16] instead of [rsi + 15]
    let mut h_store_16 = empty_hint();
    h_store_16.mem_dst = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 7,
        addr_node: 7,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(16),
        off_node: 0,
        off_add_node: 7,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let oob_b0_hints = [h_store_16, empty_hint()];
    let oob_blocks = [
        BlockCert {
            inst_hints: &oob_b0_hints,
            ..root_b0
        },
        root_b1,
        root_b2,
    ];
    let oob_funcs = [
        FuncCert {
            blocks: &oob_blocks,
            ..root_func
        },
        isr_func,
    ];
    assert!(!check_m2_bundle(
        &CertBundle {
            funcs: &oob_funcs,
            irq_cert_idx: Some(1),
            m3_funcs: None,
        },
        &layout,
        &oob_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 3. Required Negative 2: jump into the middle of an instruction (`CODE_BASE + 1`,
    //    inside `c6 46 0f 42`) -> MUST fail!
    let mut mid_code = ok_code;
    mid_code[8] = 0xf8; // jmp -8 -> CODE_BASE + 1 (middle of 4-byte mov!)
    assert!(!check_m2_bundle(
        &ok_bundle, &layout, &mid_code, CODE_BASE, &rdata, RDATA_BASE
    ));

    // 4. Negative 3: indirect branch (`jmp rax`, `0xff 0xe0`) -> MUST fail!
    let mut ind_code = ok_code;
    ind_code[7] = 0xff;
    ind_code[8] = 0xe0;
    assert!(!check_m2_bundle(
        &ok_bundle, &layout, &ind_code, CODE_BASE, &rdata, RDATA_BASE
    ));

    // 5. Negative 4: call-graph cycle (root function calls itself, `callee_idx == 0`) -> MUST fail!
    let cyc_b2 = BlockCert {
        term: BlockTermCert::Call(CallCert {
            callee_idx: 0,
            rsp_hint: PubOpHint {
                node: 5,
                eq_step: None,
            },
            new_rsp_raw_node: 5,
            new_rsp_node: 5,
            new_rsp_eq_step: None,
            push_mem: mc_scratch,
            ret_addr_const_node: 0,
            ret_addr_eq_step: None,
            callee_var_subst: &[],
            callee_node_map: &[],
            callee_precond_proofs: &[],
            entry_reg_eq_steps: &reg_eq,
            entry_flag_eq_steps: [None; 8],
            entry_ov_eq_steps: &[],
            region_binds: &[],
            exit_mem_transfers: &[],
            callee_exit_var_nodes: &[],
            callee_exit_node_map: &[],
            ret_edge: edge_to(0),
            alt_ret: None,
        }),
        ..root_b2
    };
    let cyc_blocks = [root_b0, root_b1, cyc_b2];
    let cyc_funcs = [
        FuncCert {
            blocks: &cyc_blocks,
            ..root_func
        },
        isr_func,
    ];
    assert!(!check_m2_bundle(
        &CertBundle {
            funcs: &cyc_funcs,
            irq_cert_idx: Some(1),
            m3_funcs: None,
        },
        &layout,
        &ok_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 6. Negative 5: stack base 1 byte below `STACK_TOP - 512 KiB + 128` -> MUST fail!
    let mut low_fn_nodes = root_fn_nodes;
    low_fn_nodes[1] = SymNode::Const(STACK_BASE - 1);
    let low_b0 = BlockCert {
        nodes: &low_fn_nodes,
        ..root_b0
    };
    let low_b1 = BlockCert {
        nodes: &low_fn_nodes,
        ..root_b1
    };
    let low_b2 = BlockCert {
        nodes: &low_fn_nodes,
        ..root_b2
    };
    let low_blocks = [low_b0, low_b1, low_b2];
    let low_funcs = [
        FuncCert {
            func_nodes: &low_fn_nodes,
            blocks: &low_blocks,
            ..root_func
        },
        isr_func,
    ];
    let low_layout = SteadyStateLayoutExec {
        func_nodes: &low_fn_nodes,
        ..layout
    };
    assert!(!check_m2_bundle(
        &CertBundle {
            funcs: &low_funcs,
            irq_cert_idx: Some(1),
            m3_funcs: None,
        },
        &low_layout,
        &ok_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}
