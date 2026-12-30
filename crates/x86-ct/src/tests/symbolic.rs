pub(super) use super::{CODE_BASE, RDATA_BASE, SENTINEL_RIP};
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

pub(super) fn empty_hint() -> InstCertHint {
    InstCertHint {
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
    }
}

pub(super) fn default_sym_flags() -> SymFlags {
    SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    }
}

pub(super) fn set_reg_w64(regs: &mut [AbsByte; 128], reg: usize, node: u16) {
    for b in 0..8 {
        regs[reg * 8 + b] = AbsByte::PubExpr {
            node,
            byte_idx: b as u8,
        };
    }
}

pub(super) fn set_reg_const_u64(regs: &mut [AbsByte; 128], reg: usize, val: u64) {
    for b in 0..8 {
        regs[reg * 8 + b] = AbsByte::Const(((val >> (b * 8)) & 0xff) as u8);
    }
}

pub(super) fn premise_steps<const N: usize>(preconds: &[Constraint; N]) -> [VerifiedStep; N] {
    core::array::from_fn(|i| VerifiedStep {
        out: preconds[i],
        rule: ProofRule::Premise { idx: i as u16 },
    })
}

pub(super) fn ret_mem_cert(rsp_node: u16) -> MemAccessCert {
    MemAccessCert {
        base_node: Some(rsp_node),
        index_node: None,
        raw_addr_node: rsp_node,
        addr_node: rsp_node,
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
    }
}

/// 1. Dynamic subrange store `[lo, hi)` (`MemSubRangeCert`):
///    - Preserves tracked public override at offset `40` outside `[0, 16)`;
///    - Without `sub_range`, wiping the whole region rejects claiming `rax == Const(0x42)`;
///    - Claiming an unproven tighter subrange `[0, 8)` is rejected.
#[test]
fn p3_dynamic_subrange_store_preserves_outside_overrides_and_rejects_escape() {
    // Machine code:
    //   44 88 04 11       mov [rcx + rdx], r8b
    //   0f b6 41 28       movzx eax, byte ptr [rcx + 40]
    //   c3                ret
    let code: &[u8] = &[0x44, 0x88, 0x04, 0x11, 0x0f, 0xb6, 0x41, 0x28, 0xc3];
    let rdata = [0u8; 16];

    // Vars: v0 = rsp, v1 = rcx (buf), v2 = rdx (idx)
    // Nodes:
    // 0: Const(SENTINEL_RIP)
    // 1: Var(0) (rsp)
    // 2: Const(8)
    // 3: Var(1) (buf)
    // 4: Const(64)
    // 5: Var(2) (idx)
    // 6: Const(16)
    // 7: Const(8) -- tighter bound node for negative test
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0),
        SymNode::Const(8),
        SymNode::Var(1),
        SymNode::Const(64),
        SymNode::Var(2),
        SymNode::Const(16),
        SymNode::Const(8),
    ];
    // Block nodes extend func_nodes with:
    // 8: AddrVal(rcx + rdx)
    // 9: AddrVal(rcx + 40)
    // 10: AddrVal(rsp + 8)
    let block_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        func_nodes[7],
        SymNode::AddrVal {
            base: Some(3),
            index: Some(5),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 40,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];

    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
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

    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
        Constraint::Ult { a: 5, b: 6 }, // idx < 16
        Constraint::Ult { a: 5, b: 4 }, // idx < 64
    ];
    let precond_steps = premise_steps(&preconds);

    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1); // rsp = Var(0)
    set_reg_w64(&mut entry_regs, 1, 3); // rcx = Var(1)
    set_reg_w64(&mut entry_regs, 2, 5); // rdx = Var(2)
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };

    let mut exit_regs = [AbsByte::Secret; 128];
    set_reg_const_u64(&mut exit_regs, 0, 0x42); // rax == 0x42
    let exit_core = SymCoreState {
        regs: exit_regs,
        flags: default_sym_flags(),
        rip: 0,
    };

    let entry_ovs = [TrackedMemByte {
        region_idx: 1,
        off: 40,
        val: AbsByte::Const(0x42),
    }];

    let build_and_check = |sr: Option<MemSubRangeCert>| -> bool {
        let mut h0 = empty_hint();
        h0.mem_dst = Some(MemAccessCert {
            base_node: Some(3),
            index_node: Some(5),
            raw_addr_node: 8,
            addr_node: 8,
            addr_eq_step: None,
            region_idx: 1,
            const_off: None,
            off_node: 5,
            off_add_node: 8,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: Some(4), // Ult(idx, 64)
            load_pub_node: None,
            sub_range: sr,
            stride_slot: None,
            inv_val_cert: None,
        });
        let mut h1 = empty_hint();
        h1.mem_src = Some(MemAccessCert {
            base_node: Some(3),
            index_node: None,
            raw_addr_node: 9,
            addr_node: 9,
            addr_eq_step: None,
            region_idx: 1,
            const_off: Some(40),
            off_node: 0,
            off_add_node: 9,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: None,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        });
        let hints = [h0, h1];
        let reg_eq = [None; 128];
        let blk = BlockCert {
            num_vars: 3,
            num_entry_vars: 3,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &block_nodes,
            assumptions: &preconds,
            entry_core,
            entry_overrides: &entry_ovs,
            steps: &precond_steps,
            inst_hints: &hints,
            term: BlockTermCert::Ret {
                use_alt_exit: false,
                rsp_hint: PubOpHint {
                    node: 1,
                    eq_step: None,
                },
                ret_mem: ret_mem_cert(1),
                ret_val_eq_step: None,
                new_rsp_raw_node: 10,
                new_rsp_node: 10,
                new_rsp_eq_step: None,
                exit_extra_var_subst: &[],
                exit_extra_node_map: &[],
                exit_postcond_proofs: &[],
                exit_reg_eq_steps: &reg_eq,
                exit_flag_eq_steps: [None; 8],
                exit_ov_eq_steps: &[],
            },
        };
        let blocks = [blk];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 3,
            num_exit_vars: 3,
            entry_func_node_len: func_nodes.len() as u16,
            ret_addr_node: 0,
            func_nodes: &func_nodes,
            preconditions: &preconds,
            precond_steps: &precond_steps,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            entry_core,
            entry_overrides: &entry_ovs,
            exit_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let funcs = [func];
        let bundle = CertBundle {
            funcs: &funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        };
        check_m1_cert_bundle(&bundle, code, CODE_BASE, &rdata, RDATA_BASE, SENTINEL_RIP)
    };

    // Positive: proven subrange `[0, 16)` preserves override at offset `40`!
    assert!(build_and_check(Some(MemSubRangeCert {
        lo: 0,
        hi: 16,
        lo_const_node: 0,
        hi_const_node: 6,
        lo_step: None,
        hi_step: 3, // Ult(idx, 16)
    })));

    // Negative 1: omitting `sub_range` wipes offset `40` to `Secret`, failing `rax == 0x42`!
    assert!(!build_and_check(None));

    // Negative 2: claiming unproven subrange `[0, 8)` fails `check_mem_sub_range`!
    assert!(!build_and_check(Some(MemSubRangeCert {
        lo: 0,
        hi: 8,
        lo_const_node: 0,
        hi_const_node: 7,
        lo_step: None,
        hi_step: 3,
    })));
}

/// 2. `PubUnknown` load (`FreshVarDecl::Unconstrained`) + explicit bounds check accepted,
///    vs missing bounds check rejected!
#[test]
fn p3_pub_unknown_load_requires_explicit_bounds_check() {
    let rdata = [0u8; 16];
    // Vars: v0 = rsp, v1 = rcx (PubUnknown buf [64]), v2 = rdx (PublicRo table [16])
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Const(8),            // 2
        SymNode::Var(1),              // 3: rcx
        SymNode::Const(64),           // 4
        SymNode::Var(2),              // 5: rdx
        SymNode::Const(16),           // 6
    ];
    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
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
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::PublicRo,
            base_node: 5,
            len_node: 6,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 6 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 5,
            l2: 6,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 6,
        },
    ];
    let precond_steps = premise_steps(&preconds);

    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1); // rsp
    set_reg_w64(&mut entry_regs, 1, 3); // rcx
    set_reg_w64(&mut entry_regs, 2, 5); // rdx
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };

    // Positive code:
    //   0x00: 8b 01          mov eax, [rcx]
    //   0x02: 83 f8 10       cmp eax, 16
    //   0x05: 73 04          jae +4 (to 0x0b)
    //   0x07: 0f b6 04 02    movzx eax, byte ptr [rdx + rax]
    //   0x0b: c3             ret
    let ok_code: &[u8] = &[
        0x8b, 0x01, 0x83, 0xf8, 0x10, 0x73, 0x04, 0x0f, 0xb6, 0x04, 0x02, 0xc3,
    ];

    // Block 0: loads `v3` from `[rcx]`, runs `cmp eax, 16; jae blk2` (not-taken -> blk1).
    let b0_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        SymNode::Var(3),             // 7: fresh loaded u32 `v_idx`
        SymNode::Const(0xffff_ffff), // 8: W32 mask for FlagBridge
        SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W32,
            a: 7,
            b: 6,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        }, // 9: CF of `cmp eax, 16`
        SymNode::CondCode {
            cc: 0x3, // jae = !CF
            cf: AbsFlag::Sym(9),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
        }, // 10: jae condition
    ];
    let mut h_load = empty_hint();
    h_load.mem_src = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(0),
        off_node: 0,
        off_add_node: 0,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: Some(7),
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let mut h_cmp = empty_hint();
    h_cmp.op1_pub = Some(PubOpHint {
        node: 7,
        eq_step: None,
    });
    h_cmp.op2_pub = Some(PubOpHint {
        node: 6,
        eq_step: None,
    });
    h_cmp.flag_nodes[0] = Some(9);
    let b0_hints = [h_load, h_cmp];
    let b0_fresh = [FreshVarDecl::Unconstrained];

    // Block 1 (`0x09`, not-taken of `jae`, so `v_idx < 16`): `movzx eax, byte ptr [rdx + rax]; ret`
    let b1_entry_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        SymNode::Var(3), // 7: v_idx
        SymNode::AddrVal {
            base: Some(5),
            index: Some(7),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 8: rdx + rax
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 9: rsp + 8
    ];
    let b1_assumps = [Constraint::Ult { a: 7, b: 6 }]; // v_idx < 16
    let b1_steps = [VerifiedStep {
        out: b1_assumps[0],
        rule: ProofRule::Premise { idx: 0 },
    }];
    let mut b1_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b1_regs, 4, 1);
    set_reg_w64(&mut b1_regs, 2, 5);
    set_reg_w64(&mut b1_regs, 0, 7);
    let b1_core = SymCoreState {
        regs: b1_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 7,
    };
    let mut h_idx_load = empty_hint();
    h_idx_load.mem_src = Some(MemAccessCert {
        base_node: Some(5),
        index_node: Some(7),
        raw_addr_node: 8,
        addr_node: 8,
        addr_eq_step: None,
        region_idx: 2,
        const_off: None,
        off_node: 7,
        off_add_node: 8,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: Some(0), // Ult(v_idx, 16)
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let b1_hints = [h_idx_load];

    // Block 2 (`0x0b`): `ret`
    let b2_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 7: rsp + 8
    ];
    let mut b2_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b2_regs, 4, 1);
    let b2_core = SymCoreState {
        regs: b2_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 0x0b,
    };

    // Not-taken edge from Block 0 -> Block 1 proves `Ult(7, 6)` from `FlagEq(10, false)`!
    // Note: `read_mem_abs_exec` zero-extends W32 load? No: `v_idx` is a fresh `u64` variable, and `read_mem_abs_exec`
    // for W32 produces `[PubExpr(7,0)..PubExpr(7,3), Const(0)..Const(0)]`! Wait: let's load W64 (`48 8b 01; 48 83 f8 10`)
    // so `rax` is `word_from_node_abs(7)` and `cmp rax, 16` needs `ule_a: None` on W64!
    let ok_code_w64: &[u8] = &[
        0x48, 0x8b, 0x01, // 0x00..0x03: mov rax, [rcx]
        0x48, 0x83, 0xf8, 0x10, // 0x03..0x07: cmp rax, 16
        0x73, 0x04, // 0x07..0x09: jae +4 (to 0x0d)
        0x0f, 0xb6, 0x04, 0x02, // 0x09..0x0d: movzx eax, byte ptr [rdx + rax]
        0xc3, // 0x0d: ret
    ];
    let b0_nodes_w64 = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        SymNode::Var(3), // 7
        SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a: 7,
            b: 6,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        }, // 8
        SymNode::CondCode {
            cc: 0x3,
            cf: AbsFlag::Sym(8),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
        }, // 9
    ];
    let mut h_cmp_w64 = empty_hint();
    h_cmp_w64.op1_pub = Some(PubOpHint {
        node: 7,
        eq_step: None,
    });
    h_cmp_w64.op2_pub = Some(PubOpHint {
        node: 6,
        eq_step: None,
    });
    h_cmp_w64.flag_nodes[0] = Some(8);
    let b0_hints_w64 = [h_load, h_cmp_w64];

    let mut b1_core_w64 = b1_core;
    b1_core_w64.rip = CODE_BASE + 0x09;
    let mut b2_core_w64 = b2_core;
    b2_core_w64.rip = CODE_BASE + 0x0d;

    let nt_hyps = [Constraint::FlagEq {
        flag_node: 9,
        val: false,
    }];
    let nt_hyp_srcs = [None];
    let nt_steps = [
        VerifiedStep {
            out: nt_hyps[0],
            rule: ProofRule::Premise { idx: 0 },
        },
        VerifiedStep {
            out: Constraint::Ult { a: 7, b: 6 },
            rule: ProofRule::FlagBridge {
                p_idx: Some(0),
                ule_a: None,
                ule_b: None,
            },
        },
    ];
    let nt_assump_proofs = [1u16];
    let reg_eq = [None; 128];
    let id_vs_3 = [1u16, 3, 5];
    let id_nm_7 = [0u16, 1, 2, 3, 4, 5, 6];
    let id_vs_4 = [1u16, 3, 5, 7];
    let id_nm_8 = [0u16, 1, 2, 3, 4, 5, 6, 7];

    let b0_cert = BlockCert {
        num_vars: 4,
        num_entry_vars: 3,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b0_fresh,
        entry_node_len: func_nodes.len() as u16,
        nodes: &b0_nodes_w64,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &b0_hints_w64,
        term: BlockTermCert::Jcc {
            cond_node: Some(9),
            flag_eq_step: None,
            taken_edge: Some(EdgeCert {
                target_block: 2,
                var_subst: &id_vs_3,
                node_map: &id_nm_7,
                edge_hyps: &[],
                edge_hyp_sources: &[],
                edge_steps: &[],
                assumption_proofs: &[],
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            }),
            not_taken_edge: Some(EdgeCert {
                target_block: 1,
                var_subst: &id_vs_4,
                node_map: &id_nm_8,
                edge_hyps: &nt_hyps,
                edge_hyp_sources: &nt_hyp_srcs,
                edge_steps: &nt_steps,
                assumption_proofs: &nt_assump_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            }),
        },
    };
    let b1_cert = BlockCert {
        num_vars: 4,
        num_entry_vars: 4,
        num_entry_assumptions: 1,
        fresh_vars: &[],
        entry_node_len: 8,
        nodes: &b1_entry_nodes,
        assumptions: &b1_assumps,
        entry_core: b1_core_w64,
        entry_overrides: &[],
        steps: &b1_steps,
        inst_hints: &b1_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 9,
            new_rsp_node: 9,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let b2_cert = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &b2_nodes,
        assumptions: &[],
        entry_core: b2_core_w64,
        entry_overrides: &[],
        steps: &[],
        inst_hints: &[],
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 7,
            new_rsp_node: 7,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let ok_blocks = [b0_cert, b1_cert, b2_cert];
    let ok_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &ok_blocks,
    };
    let ok_funcs = [ok_func];
    assert!(check_m1_cert_bundle(
        &CertBundle {
            funcs: &ok_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        ok_code_w64,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative: missing bounds check (`mov rax, [rcx]; movzx eax, byte ptr [rdx + rax]; ret`) MUST fail!
    let bad_code: &[u8] = &[0x48, 0x8b, 0x01, 0x0f, 0xb6, 0x04, 0x02, 0xc3];
    let bad_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        SymNode::Var(3), // 7: unconstrained v_idx
        SymNode::AddrVal {
            base: Some(5),
            index: Some(7),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 8: rdx + rax
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 9: rsp + 8
    ];
    let bad_hints = [h_load, h_idx_load];
    let bad_blk = BlockCert {
        num_vars: 4,
        num_entry_vars: 3,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b0_fresh,
        entry_node_len: func_nodes.len() as u16,
        nodes: &bad_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &bad_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 9,
            new_rsp_node: 9,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let bad_blocks = [bad_blk];
    let bad_func = FuncCert {
        blocks: &bad_blocks,
        ..ok_func
    };
    let bad_funcs = [bad_func];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &bad_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        bad_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

/// 3. `RegionValInv` (`WordRange` & `PtrInRegion`):
///    - `FreshVarDecl::RegionInv` load assumptions accepted;
///    - Invariant-preserving stores accepted;
///    - Invariant-violating stores rejected.
#[test]
fn p3_region_val_inv_word_range_and_ptr_in_region_load_and_store() {
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // --- Part A: `WordRange { W64, lo: 0, hi: 15 }` on region 1 ---
    // Code:
    //   48 8b 01             mov rax, [rcx]                 (load v_idx in [0, 15])
    //   0f b6 04 02          movzx eax, byte ptr [rdx + rax] (safe without runtime branch!)
    //   48 c7 01 XX 00 00 00 mov qword ptr [rcx], imm32      (XX = 7 accepted, XX = 99 rejected!)
    //   c3                   ret
    let make_word_range_code = |imm: u8| -> [u8; 15] {
        [
            0x48, 0x8b, 0x01, 0x0f, 0xb6, 0x04, 0x02, 0x48, 0xc7, 0x01, imm, 0x00, 0x00, 0x00, 0xc3,
        ]
    };
    let wr_func_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Const(8),            // 2
        SymNode::Var(1),              // 3: rcx
        SymNode::Const(64),           // 4
        SymNode::Var(2),              // 5: rdx
        SymNode::Const(16),           // 6
        SymNode::Const(0),            // 7
        SymNode::Const(15),           // 8
    ];
    let wr_block_nodes = [
        wr_func_nodes[0],
        wr_func_nodes[1],
        wr_func_nodes[2],
        wr_func_nodes[3],
        wr_func_nodes[4],
        wr_func_nodes[5],
        wr_func_nodes[6],
        wr_func_nodes[7],
        wr_func_nodes[8],
        SymNode::Var(3), // 9: fresh loaded v_idx
        SymNode::AddrVal {
            base: Some(5),
            index: Some(9),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 10: rdx + rax
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 11: rsp + 8
    ];
    let wr_regions = [
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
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
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::PublicRo,
            base_node: 5,
            len_node: 6,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let wr_invs = [RegionValInv {
        region_idx: 1,
        start_off: 0,
        end_off: 64,
        stride: 8,
        field_off: 0,
        kind: RegionValInvKind::WordRange {
            width: Width::W64,
            lo: 0,
            hi: 15,
        },
    }];
    let wr_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 6 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 5,
            l2: 6,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 6,
        },
    ];
    let wr_precond_steps = premise_steps(&wr_preconds);
    let wr_fresh = [FreshVarDecl::RegionInv {
        inv_idx: 0,
        var_node: 9,
        lo_const_node: 7,
        hi_const_node: 8,
        ptr_off_node: 0,
        ptr_end_node: 0,
    }];
    let wr_assumps = [
        wr_preconds[0],
        wr_preconds[1],
        wr_preconds[2],
        wr_preconds[3],
        wr_preconds[4],
        wr_preconds[5],
        Constraint::Ule { a: 7, b: 9 }, // 0 <= v_idx (idx 6)
        Constraint::Ule { a: 9, b: 8 }, // v_idx <= 15 (idx 7)
    ];
    let wr_steps = [
        VerifiedStep {
            out: wr_assumps[7], // Ule(v_idx, 15)
            rule: ProofRule::Premise { idx: 7 },
        },
        VerifiedStep {
            out: Constraint::Ult { a: 8, b: 6 }, // Ult(15, 16)
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        },
        VerifiedStep {
            out: Constraint::Ult { a: 9, b: 6 }, // v_idx <= 15 && 15 < 16 ==> v_idx < 16!
            rule: ProofRule::OrderBasic {
                p1: Some(0),
                p2: Some(1),
            },
        },
    ];

    let mut wr_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut wr_entry_regs, 4, 1);
    set_reg_w64(&mut wr_entry_regs, 1, 3);
    set_reg_w64(&mut wr_entry_regs, 2, 5);
    let wr_entry_core = SymCoreState {
        regs: wr_entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let wr_exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };

    let mut wr_h0 = empty_hint();
    wr_h0.mem_src = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(0),
        off_node: 0,
        off_add_node: 0,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: Some(9),
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let mut wr_h1 = empty_hint();
    wr_h1.mem_src = Some(MemAccessCert {
        base_node: Some(5),
        index_node: Some(9),
        raw_addr_node: 10,
        addr_node: 10,
        addr_eq_step: None,
        region_idx: 2,
        const_off: None,
        off_node: 9,
        off_add_node: 10,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: Some(2), // Ult(v_idx, 16)
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let mut wr_h2 = empty_hint();
    wr_h2.mem_dst = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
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
    });
    let wr_hints = [wr_h0, wr_h1, wr_h2];
    let wr_blk = BlockCert {
        num_vars: 4,
        num_entry_vars: 3,
        num_entry_assumptions: wr_preconds.len() as u16,
        fresh_vars: &wr_fresh,
        entry_node_len: wr_func_nodes.len() as u16,
        nodes: &wr_block_nodes,
        assumptions: &wr_assumps,
        entry_core: wr_entry_core,
        entry_overrides: &[],
        steps: &wr_steps,
        inst_hints: &wr_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 11,
            new_rsp_node: 11,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let wr_blocks = [wr_blk];
    let wr_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: wr_func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &wr_func_nodes,
        preconditions: &wr_preconds,
        precond_steps: &wr_precond_steps,
        postconditions: &[],
        regions: &wr_regions,
        region_invs: &wr_invs,
        entry_core: wr_entry_core,
        entry_overrides: &[],
        exit_core: wr_exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &wr_blocks,
    };
    let wr_funcs = [wr_func];
    // Storing `7` (`<= 15`) preserves `WordRange`!
    assert!(check_m1_cert_bundle(
        &CertBundle {
            funcs: &wr_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        &make_word_range_code(7),
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
    // Storing `99` (`> 15`) violates `WordRange` and MUST fail!
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &wr_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        &make_word_range_code(99),
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // --- Part B: `PtrInRegion { target_region: 2, min_rem_len: 8 }` ---
    // Code (ok):
    //   48 8b 01       mov rax, [rcx]    (load pointer `v_ptr` into region 2)
    //   4c 8b 00       mov r8, [rax]     (safe 8-byte dereference via `PtrInRegion`!)
    //   48 89 01       mov [rcx], rax    (store `v_ptr` back into `[rcx]` with `StoreInvValCert`!)
    //   c3             ret
    let ptr_ok_code: &[u8] = &[0x48, 0x8b, 0x01, 0x4c, 0x8b, 0x00, 0x48, 0x89, 0x01, 0xc3];
    // Bad code stores secret `r8` into `[rcx]`: `4c 89 01` (`mov [rcx], r8`)!
    let ptr_bad_code: &[u8] = &[0x48, 0x8b, 0x01, 0x4c, 0x8b, 0x00, 0x4c, 0x89, 0x01, 0xc3];

    let ptr_func_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Const(8),            // 2: len 8 (also min_rem_const_node!)
        SymNode::Var(1),              // 3: rcx (ptr slot region [16])
        SymNode::Const(16),           // 4
        SymNode::Var(2),              // 5: rdx (target region [64])
        SymNode::Const(64),           // 6
    ];
    let ptr_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 6 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 5,
            l2: 6,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 6,
        },
        Constraint::Ule { a: 2, b: 6 }, // 8 <= 64 (idx 6)
    ];
    let ptr_precond_steps = premise_steps(&ptr_preconds);
    let ptr_regions = [
        wr_regions[0],
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 3,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 6,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let ptr_invs = [RegionValInv {
        region_idx: 1,
        start_off: 0,
        end_off: 16,
        stride: 8,
        field_off: 0,
        kind: RegionValInvKind::PtrInRegion {
            target_region: 2,
            min_rem_len: 8,
            min_rem_const_node: 2,
            target_len_bound_step: 6,
        },
    }];

    let ptr_block_nodes = [
        ptr_func_nodes[0],
        ptr_func_nodes[1],
        ptr_func_nodes[2],
        ptr_func_nodes[3],
        ptr_func_nodes[4],
        ptr_func_nodes[5],
        ptr_func_nodes[6],
        SymNode::Var(3), // 7: loaded `v_ptr`
        SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: 7,
            b: 5,
            cf_in: AbsFlagPub::Const(false),
        }, // 8: ptr_off = v_ptr - rdx
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 8,
            b: 2,
            cf_in: AbsFlagPub::Const(false),
        }, // 9: ptr_end = ptr_off + 8
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 8,
            b: 5,
            cf_in: AbsFlagPub::Const(false),
        }, // 10: (v_ptr - rdx) + rdx == v_ptr
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 11: rsp + 8
    ];
    let ptr_fresh = [FreshVarDecl::RegionInv {
        inv_idx: 0,
        var_node: 7,
        lo_const_node: 0,
        hi_const_node: 0,
        ptr_off_node: 8,
        ptr_end_node: 9,
    }];
    let ptr_assumps = [
        ptr_preconds[0],
        ptr_preconds[1],
        ptr_preconds[2],
        ptr_preconds[3],
        ptr_preconds[4],
        ptr_preconds[5],
        ptr_preconds[6],
        Constraint::Ule { a: 5, b: 7 }, // idx 7: rdx <= v_ptr
        Constraint::NoOverflowAdd { a: 8, b: 2 }, // idx 8: NoOverflowAdd(ptr_off, 8)
        Constraint::Ule { a: 9, b: 6 }, // idx 9: ptr_end <= 64
    ];
    let ptr_steps = [
        // 0: NoOverflowAdd(ptr_off, 8)
        VerifiedStep {
            out: ptr_assumps[8],
            rule: ProofRule::Premise { idx: 8 },
        },
        // 1: ptr_end <= 64
        VerifiedStep {
            out: ptr_assumps[9],
            rule: ProofRule::Premise { idx: 9 },
        },
        // 2: rdx <= v_ptr
        VerifiedStep {
            out: ptr_assumps[7],
            rule: ProofRule::Premise { idx: 7 },
        },
        // 3: (v_ptr - rdx) + rdx == v_ptr via RingAddrId!
        VerifiedStep {
            out: Constraint::Eq { a: 10, b: 7 },
            rule: ProofRule::RingAddrId { aux_node: None },
        },
        // 4: v_ptr == (v_ptr - rdx) + rdx via EqSym(3)!
        VerifiedStep {
            out: Constraint::Eq { a: 7, b: 10 },
            rule: ProofRule::EqSym { idx: 3 },
        },
    ];

    let mut ptr_h0 = empty_hint();
    ptr_h0.mem_src = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(0),
        off_node: 0,
        off_add_node: 0,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: Some(7),
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let mut ptr_h1 = empty_hint();
    ptr_h1.mem_src = Some(MemAccessCert {
        base_node: Some(7),
        index_node: None,
        raw_addr_node: 7,
        addr_node: 7,
        addr_eq_step: None,
        region_idx: 2,
        const_off: None,
        off_node: 8,
        off_add_node: 10,
        off_eq_step: Some(4),
        wb_add_node: 9,
        no_ovf_step: Some(0),
        bound_step: Some(1),
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let mut ptr_h2 = empty_hint();
    ptr_h2.mem_dst = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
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
        inv_val_cert: Some(StoreInvValCert {
            val_node: 7,
            lo_const_node: 0,
            hi_const_node: 0,
            lo_step: Some(2),
            hi_step: Some(1),
            ptr_off_node: 8,
            ptr_end_node: 9,
            no_ovf_step: Some(0),
        }),
    });
    let ptr_hints = [ptr_h0, ptr_h1, ptr_h2];
    let ptr_blk = BlockCert {
        num_vars: 4,
        num_entry_vars: 3,
        num_entry_assumptions: ptr_preconds.len() as u16,
        fresh_vars: &ptr_fresh,
        entry_node_len: ptr_func_nodes.len() as u16,
        nodes: &ptr_block_nodes,
        assumptions: &ptr_assumps,
        entry_core: wr_entry_core,
        entry_overrides: &[],
        steps: &ptr_steps,
        inst_hints: &ptr_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 11,
            new_rsp_node: 11,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let ptr_blocks = [ptr_blk];
    let ptr_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: ptr_func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &ptr_func_nodes,
        preconditions: &ptr_preconds,
        precond_steps: &ptr_precond_steps,
        postconditions: &[],
        regions: &ptr_regions,
        region_invs: &ptr_invs,
        entry_core: wr_entry_core,
        entry_overrides: &[],
        exit_core: wr_exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &ptr_blocks,
    };
    let ptr_funcs = [ptr_func];
    assert!(check_m1_cert_bundle(
        &CertBundle {
            funcs: &ptr_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        ptr_ok_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &ptr_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        ptr_bad_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

/// 4. Sink region (`is_sink: true`) rejects `Secret` writes while accepting public writes!
#[test]
fn p3_sink_region_rejects_secret_store_and_accepts_public_store() {
    let pub_code: &[u8] = &[0xc7, 0x01, 0x78, 0x56, 0x34, 0x12, 0xc3]; // mov dword ptr [rcx], 0x12345678; ret
    let sec_code: &[u8] = &[0x4c, 0x89, 0x01, 0xc3]; // mov [rcx], r8 (Secret); ret
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    let func_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Const(8),            // 2
        SymNode::Var(1),              // 3: rcx (sink buffer)
        SymNode::Const(64),           // 4
    ];
    let block_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 5: rsp + 8
    ];
    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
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
            is_sink: true,
            is_dma: false,
        },
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);

    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1);
    set_reg_w64(&mut entry_regs, 1, 3);
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };

    let mut h_store = empty_hint();
    h_store.mem_dst = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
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
    });
    let hints = [h_store];
    let blk = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &block_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 5,
            new_rsp_node: 5,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let blocks = [blk];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 2,
        num_exit_vars: 2,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &blocks,
    };
    let funcs = [func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };

    assert!(check_m1_cert_bundle(
        &bundle,
        pub_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
    assert!(!check_m1_cert_bundle(
        &bundle,
        sec_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

#[test]
fn p4_1_port_io_decode_all_forms() {
    use crate::isa::decoder::decode_x86_64;
    use crate::isa::model::{PortOperand, X86Inst};

    assert_eq!(
        decode_x86_64(&[0xe4, 0x70], 0, CODE_BASE),
        Some((
            X86Inst::PortIn {
                width: Width::W8,
                port: PortOperand::Imm(0x70),
            },
            2
        ))
    );
    assert_eq!(
        decode_x86_64(&[0xe5, 0x80], 0, CODE_BASE),
        Some((
            X86Inst::PortIn {
                width: Width::W32,
                port: PortOperand::Imm(0x80),
            },
            2
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x66, 0xe5, 0x80], 0, CODE_BASE),
        Some((
            X86Inst::PortIn {
                width: Width::W16,
                port: PortOperand::Imm(0x80),
            },
            3
        ))
    );
    // `0x66` + `REX.W` on `in`/`out` is fail-closed rejected (`REX.W` is ignored by hardware for port I/O).
    assert_eq!(decode_x86_64(&[0x66, 0x48, 0xe5, 0x80], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0x66, 0x48, 0xe7, 0x80], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0x66, 0x48, 0xed], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0x66, 0x48, 0xef], 0, CODE_BASE), None);
    assert_eq!(
        decode_x86_64(&[0xe6, 0x20], 0, CODE_BASE),
        Some((
            X86Inst::PortOut {
                width: Width::W8,
                port: PortOperand::Imm(0x20),
            },
            2
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x66, 0xe7, 0xa0], 0, CODE_BASE),
        Some((
            X86Inst::PortOut {
                width: Width::W16,
                port: PortOperand::Imm(0xa0),
            },
            3
        ))
    );
    assert_eq!(
        decode_x86_64(&[0xec], 0, CODE_BASE),
        Some((
            X86Inst::PortIn {
                width: Width::W8,
                port: PortOperand::Dx,
            },
            1
        ))
    );
    assert_eq!(
        decode_x86_64(&[0xed], 0, CODE_BASE),
        Some((
            X86Inst::PortIn {
                width: Width::W32,
                port: PortOperand::Dx,
            },
            1
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x66, 0xed], 0, CODE_BASE),
        Some((
            X86Inst::PortIn {
                width: Width::W16,
                port: PortOperand::Dx,
            },
            2
        ))
    );
    assert_eq!(
        decode_x86_64(&[0xee], 0, CODE_BASE),
        Some((
            X86Inst::PortOut {
                width: Width::W8,
                port: PortOperand::Dx,
            },
            1
        ))
    );
    assert_eq!(
        decode_x86_64(&[0xef], 0, CODE_BASE),
        Some((
            X86Inst::PortOut {
                width: Width::W32,
                port: PortOperand::Dx,
            },
            1
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x66, 0xef], 0, CODE_BASE),
        Some((
            X86Inst::PortOut {
                width: Width::W16,
                port: PortOperand::Dx,
            },
            2
        ))
    );
}

#[test]
fn p4_1_port_io_cert_accepts_public_branch_and_rejects_secret_port_or_val() {
    // Block 0 (CODE_BASE + 0..11):
    //   ba fd 03 00 00    mov edx, 0x3fd
    //   ec                in al, dx           (binds FreshVarDecl::Unconstrained Var(1))
    //   f6 c0 20          test al, 0x20
    //   74 08             jz b2 (+8 -> offset 19)
    // Block 1 (CODE_BASE + 11..19):
    //   b8 41 00 00 00    mov eax, 0x41
    //   ee                out dx, al
    //   e6 20             out 0x20, al
    // Block 2 (CODE_BASE + 19..20):
    //   c3                ret
    // Wait: make Block 1 end with `c3` at offset 19 (11 + 5 + 1 + 2 = 19 -> +1 = 20), so `jz` +9 -> offset 20 (`c3`)!
    let good_code: &[u8] = &[
        0xba, 0xfd, 0x03, 0x00, 0x00, // 0..5: mov edx, 0x3fd
        0xec, // 5..6: in al, dx
        0xf6, 0xc0, 0x20, // 6..9: test al, 0x20
        0x74, 0x09, // 9..11: jz +9 -> 20
        0xb8, 0x41, 0x00, 0x00, 0x00, // 11..16: mov eax, 0x41
        0xee, // 16..17: out dx, al
        0xe6, 0x20, // 17..19: out 0x20, al
        0xc3, // 19..20: ret (b1 term)
        0xc3, // 20..21: ret (b2 term)
    ];
    let rdata = [0u8; 16];

    // Vars: Var(0) = rsp
    // func_nodes:
    // 0: Const(SENTINEL_RIP)
    // 1: Var(0) (rsp)
    // 2: Const(8)
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0),
        SymNode::Const(8),
    ];
    // Block 0 nodes (num_entry_vars = 1, fresh_vars = [Unconstrained] -> Var(1)):
    // 0..3: func_nodes
    // 3: Const(0x3fd)
    // 4: Var(1) (fresh PortIn byte)
    // 5: Const(0x20)
    // 6: AluVal(And, W8, 4, 5, false)  -- test al, 0x20 result
    // 7: AluVal(Sub, W8, 6, 8?? wait: ZF of test is `res == 0` -> SetccVal or FlagNode!)
    // Wait: check_term_jcc uses `cond_node`! What node is `zf` after `AluBin(Test, W8)`?
    // Let's check: in step_sym_alu_bin, `hint.flag_nodes`! If `flag_nodes[3]` (`zf`) is `Some(zfn)`,
    // let's check what node `step_sym_alu_bin` expects for `zf`: `FlagVal` or `SetccVal`?
    // Even simpler: `and eax, 0x20` or let's check `SymNode` for flags!
    // Actually, let's check how `p3_cert_tests` builds `Jcc` at line 1015!
    let regions = [MemRegionSpec {
        kind: RegionKind::StackRetAddr { ret_node: 0 },
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let preconds = [Constraint::RegionValid { base: 1, len: 2 }];
    let precond_steps = premise_steps(&preconds);

    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1);
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };
    let reg_eq = [None; 128];

    // Nodes for b0:
    // 0: Const(SENTINEL_RIP)
    // 1: Var(0) (rsp)
    // 2: Const(8)
    // 3: Const(0x3fd)
    // 4: Var(1) (fresh PortIn byte)
    // 5: Const(0x20)
    // 6: AluFlag(Test, W8, 4, 5, false, Zf)
    // 7: CondCode(cc = 0x4 (JZ/JE), zf = Sym(6))
    let b0_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::Const(0x3fd),
        SymNode::Var(1),
        SymNode::Const(0x20),
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 4,
            b: 5,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        },
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(6),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        },
    ];
    let b0_fresh = [FreshVarDecl::Unconstrained];

    let h_mov_dx = empty_hint();
    let mut h_port_in = empty_hint();
    h_port_in.op1_pub = Some(PubOpHint {
        node: 3,
        eq_step: None,
    });
    h_port_in.res_node = Some(4);

    let mut h_test = empty_hint();
    h_test.op1_pub = Some(PubOpHint {
        node: 4,
        eq_step: None,
    });
    h_test.op2_pub = Some(PubOpHint {
        node: 5,
        eq_step: None,
    });
    h_test.flag_nodes[3] = Some(6);
    let b0_hints = [h_mov_dx, h_port_in, h_test];

    // Block 1 (`CODE_BASE + 11`): `mov eax, 0x41; out dx, al; out 0x20, al; ret`
    // Nodes:
    // 0..3: func_nodes
    // 3: Const(0x3fd)
    // 4: Const(0x41)
    // 5: AddrVal(rsp + 8)
    let b1_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::Const(0x3fd),
        SymNode::Const(0x41),
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];
    let mut b1_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b1_regs, 4, 1);
    set_reg_const_u64(&mut b1_regs, 2, 0x3fd);
    let b1_core = SymCoreState {
        regs: b1_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 11,
    };
    let h_mov_ax = empty_hint();
    let mut h_out_dx = empty_hint();
    h_out_dx.op1_pub = Some(PubOpHint {
        node: 3,
        eq_step: None,
    });
    h_out_dx.op2_pub = Some(PubOpHint {
        node: 4,
        eq_step: None,
    });
    let mut h_out_imm = empty_hint();
    h_out_imm.op2_pub = Some(PubOpHint {
        node: 4,
        eq_step: None,
    });
    let b1_hints = [h_mov_ax, h_out_dx, h_out_imm];

    // Block 2 (`CODE_BASE + 20`): `ret`
    let b2_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];
    let mut b2_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b2_regs, 4, 1);
    let b2_core = SymCoreState {
        regs: b2_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 20,
    };

    let id_vs_1 = [1u16];
    let id_nm_3 = [0u16, 1, 2];

    let b0_cert = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b0_fresh,
        entry_node_len: func_nodes.len() as u16,
        nodes: &b0_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Jcc {
            cond_node: Some(7),
            flag_eq_step: None,
            taken_edge: Some(EdgeCert {
                target_block: 2,
                var_subst: &id_vs_1,
                node_map: &id_nm_3,
                edge_hyps: &[],
                edge_hyp_sources: &[],
                edge_steps: &[],
                assumption_proofs: &[],
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            }),
            not_taken_edge: Some(EdgeCert {
                target_block: 1,
                var_subst: &id_vs_1,
                node_map: &id_nm_3,
                edge_hyps: &[],
                edge_hyp_sources: &[],
                edge_steps: &[],
                assumption_proofs: &[],
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            }),
        },
    };
    let b1_cert = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &b1_nodes,
        assumptions: &[],
        entry_core: b1_core,
        entry_overrides: &[],
        steps: &[],
        inst_hints: &b1_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 5,
            new_rsp_node: 5,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let b2_cert = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &b2_nodes,
        assumptions: &[],
        entry_core: b2_core,
        entry_overrides: &[],
        steps: &[],
        inst_hints: &[],
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 3,
            new_rsp_node: 3,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let blocks = [b0_cert, b1_cert, b2_cert];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &blocks,
    };
    let funcs = [func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(check_m1_cert_bundle(
        &bundle,
        good_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 1: Secret output value on `out 0x20, al` (`e6 20; c3`) with RAX secret at entry.
    let sec_val_out_code: &[u8] = &[0xe6, 0x20, 0xc3];
    let neg_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::Const(0),
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];
    let mut h_bad_out_val = empty_hint();
    h_bad_out_val.op2_pub = Some(PubOpHint {
        node: 3,
        eq_step: None,
    });
    let neg1_hints = [h_bad_out_val];
    let neg1_blk = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &neg_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &neg1_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 4,
            new_rsp_node: 4,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let neg1_blocks = [neg1_blk];
    let neg1_funcs = [FuncCert {
        blocks: &neg1_blocks,
        ..func
    }];
    let neg1_bundle = CertBundle {
        funcs: &neg1_funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(!check_m1_cert_bundle(
        &neg1_bundle,
        sec_val_out_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 2: Secret `DX` port on `in al, dx` (`ec; c3`) with RDX secret at entry.
    let sec_port_in_code: &[u8] = &[0xec, 0xc3];
    let mut h_bad_in_port = empty_hint();
    h_bad_in_port.op1_pub = Some(PubOpHint {
        node: 3,
        eq_step: None,
    });
    let neg2_hints = [h_bad_in_port];
    let neg2_blk = BlockCert {
        inst_hints: &neg2_hints,
        ..neg1_blk
    };
    let neg2_blocks = [neg2_blk];
    let neg2_funcs = [FuncCert {
        blocks: &neg2_blocks,
        ..func
    }];
    let neg2_bundle = CertBundle {
        funcs: &neg2_funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(!check_m1_cert_bundle(
        &neg2_bundle,
        sec_port_in_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

#[test]
fn p4_2_rdrand_rdseed_decode_and_cert_public_cf_secret_output() {
    use crate::isa::decoder::decode_x86_64;
    use crate::isa::model::X86Inst;

    // Decode `rdrand` / `rdseed` across W16, W32, W64 + REX.B, and reject memory / F3 forms.
    assert_eq!(
        decode_x86_64(&[0x0f, 0xc7, 0xf0], 0, CODE_BASE),
        Some((
            X86Inst::Rdrand {
                width: Width::W32,
                dst_reg: 0,
            },
            3
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x48, 0x0f, 0xc7, 0xf0], 0, CODE_BASE),
        Some((
            X86Inst::Rdrand {
                width: Width::W64,
                dst_reg: 0,
            },
            4
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x66, 0x0f, 0xc7, 0xf1], 0, CODE_BASE),
        Some((
            X86Inst::Rdrand {
                width: Width::W16,
                dst_reg: 1,
            },
            4
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x49, 0x0f, 0xc7, 0xf8], 0, CODE_BASE),
        Some((
            X86Inst::Rdseed {
                width: Width::W64,
                dst_reg: 8,
            },
            4
        ))
    );
    // Reject memory ModRM (`vmptrld [rax]`: `0f c7 30`) and `f3 0f c7 f8` (`rdpid`).
    assert_eq!(decode_x86_64(&[0x0f, 0xc7, 0x30], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf3, 0x0f, 0xc7, 0xf8], 0, CODE_BASE), None);

    // Positive M1 certificate:
    //   0..4:  48 0f c7 f0   rdrand rax   (RAX := Secret, CF := Sym(Var(1)))
    //   4..6:  73 01         jae +1 (jnc -> offset 7)
    //   6..7:  c3            ret
    //   7..8:  c3            ret
    let ok_rng_code: &[u8] = &[
        0x48, 0x0f, 0xc7, 0xf0, // 0..4: rdrand rax
        0x73, 0x01, // 4..6: jnc +1 -> 7
        0xc3, // 6..7: ret
        0xc3, // 7..8: ret
    ];
    let rdata = [0u8; 16];
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0),
        SymNode::Const(8),
    ];
    let regions = [MemRegionSpec {
        kind: RegionKind::StackRetAddr { ret_node: 0 },
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let preconds = [Constraint::RegionValid { base: 1, len: 2 }];
    let precond_steps = premise_steps(&preconds);
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1);
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };
    let reg_eq = [None; 128];

    let b0_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::Var(1),
        SymNode::CondCode {
            cc: 0x3,
            cf: AbsFlag::Sym(3),
            pf: AbsFlag::Const(false),
            zf: AbsFlag::Const(false),
            sf: AbsFlag::Const(false),
            of: AbsFlag::Const(false),
        },
    ];
    let b0_fresh = [FreshVarDecl::Unconstrained];
    let mut h_rdrand = empty_hint();
    h_rdrand.res_node = Some(3);
    let b0_hints = [h_rdrand];

    let ret_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];
    let b1_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 6,
    };
    let b2_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 7,
    };
    let id_vs_1 = [1u16];
    let id_nm_3 = [0u16, 1, 2];

    let b0_cert = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b0_fresh,
        entry_node_len: func_nodes.len() as u16,
        nodes: &b0_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Jcc {
            cond_node: Some(4),
            flag_eq_step: None,
            taken_edge: Some(EdgeCert {
                target_block: 2,
                var_subst: &id_vs_1,
                node_map: &id_nm_3,
                edge_hyps: &[],
                edge_hyp_sources: &[],
                edge_steps: &[],
                assumption_proofs: &[],
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            }),
            not_taken_edge: Some(EdgeCert {
                target_block: 1,
                var_subst: &id_vs_1,
                node_map: &id_nm_3,
                edge_hyps: &[],
                edge_hyp_sources: &[],
                edge_steps: &[],
                assumption_proofs: &[],
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            }),
        },
    };
    let b1_cert = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &ret_nodes,
        assumptions: &[],
        entry_core: b1_core,
        entry_overrides: &[],
        steps: &[],
        inst_hints: &[],
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 3,
            new_rsp_node: 3,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let b2_cert = BlockCert {
        entry_core: b2_core,
        ..b1_cert
    };
    let blocks = [b0_cert, b1_cert, b2_cert];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &blocks,
    };
    let funcs = [func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(check_m1_cert_bundle(
        &bundle,
        ok_rng_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative: branching on `rdrand` output (`rdrand rax; test al, 1; jz +1; ret; ret`) must fail!
    let leak_rng_code: &[u8] = &[
        0x48, 0x0f, 0xc7, 0xf0, // 0..4: rdrand rax
        0xf6, 0xc0, 0x01, // 4..7: test al, 1
        0x74, 0x01, // 7..9: jz +1 -> 10
        0xc3, // 9..10: ret
        0xc3, // 10..11: ret
    ];
    let leak_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::Var(1),
        SymNode::Const(1),
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 3,
            b: 4,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        },
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(5),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        },
    ];
    let mut h_leak_test = empty_hint();
    h_leak_test.op1_pub = Some(PubOpHint {
        node: 3,
        eq_step: None,
    });
    h_leak_test.op2_pub = Some(PubOpHint {
        node: 4,
        eq_step: None,
    });
    h_leak_test.flag_nodes[3] = Some(5);
    let leak_hints = [h_rdrand, h_leak_test];
    let leak_b1 = BlockCert {
        entry_core: SymCoreState {
            rip: CODE_BASE + 9,
            ..b1_core
        },
        ..b1_cert
    };
    let leak_b2 = BlockCert {
        entry_core: SymCoreState {
            rip: CODE_BASE + 10,
            ..b2_core
        },
        ..b1_cert
    };
    let taken_e = EdgeCert {
        target_block: 2,
        var_subst: &id_vs_1,
        node_map: &id_nm_3,
        edge_hyps: &[],
        edge_hyp_sources: &[],
        edge_steps: &[],
        assumption_proofs: &[],
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let not_taken_e = EdgeCert {
        target_block: 1,
        ..taken_e
    };
    let leak_b0 = BlockCert {
        nodes: &leak_nodes,
        inst_hints: &leak_hints,
        term: BlockTermCert::Jcc {
            cond_node: Some(6),
            flag_eq_step: None,
            taken_edge: Some(taken_e),
            not_taken_edge: Some(not_taken_e),
        },
        ..b0_cert
    };
    let leak_blocks = [leak_b0, leak_b1, leak_b2];
    let leak_funcs = [FuncCert {
        blocks: &leak_blocks,
        ..func
    }];
    let leak_bundle = CertBundle {
        funcs: &leak_funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(!check_m1_cert_bundle(
        &leak_bundle,
        leak_rng_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

#[test]
fn p4_3_xchg_xadd_cmpxchg_and_lock_tests() {
    use crate::isa::decoder::decode_x86_64;
    use crate::isa::model::{MemAddr, Operand, RegOrMem, X86Inst};

    const BUF_BASE: u64 = 0x3000;

    // 1. Decoder positive & negative tests for `xchg`, `xadd`, `cmpxchg`, and `0xf0` (`lock`):
    // Kernel form: `86 05 f1 1b 2e 00` (`xchg BYTE PTR [rip+0x2e1bf1], al`)
    assert_eq!(
        decode_x86_64(&[0x86, 0x05, 0xf1, 0x1b, 0x2e, 0x00], 0, CODE_BASE),
        Some((
            X86Inst::Xchg {
                width: Width::W8,
                has_rex: false,
                reg: 0,
                rm: RegOrMem::Mem(MemAddr {
                    base: None,
                    index: None,
                    disp: 0x2e1bf1,
                    rip_rel: true,
                }),
            },
            6
        ))
    );
    // Short `0x90` vs `0x41 0x90` (`xchg eax, r8d`) vs `0x66 0x90` / `0x48 0x90` (`nop`):
    assert_eq!(
        decode_x86_64(&[0x90], 0, CODE_BASE),
        Some((X86Inst::Nop, 1))
    );
    assert_eq!(
        decode_x86_64(&[0x66, 0x90], 0, CODE_BASE),
        Some((X86Inst::Nop, 2))
    );
    assert_eq!(
        decode_x86_64(&[0x48, 0x90], 0, CODE_BASE),
        Some((X86Inst::Nop, 2))
    );
    assert_eq!(
        decode_x86_64(&[0x41, 0x90], 0, CODE_BASE),
        Some((
            X86Inst::Xchg {
                width: Width::W32,
                has_rex: true,
                reg: 0,
                rm: RegOrMem::Reg(8),
            },
            2
        ))
    );
    // Kernel form: `f0 4c 0f c1 0d 10 20 00 00` (`lock xadd QWORD PTR [rip+0x2010], r9`)
    assert_eq!(
        decode_x86_64(
            &[0xf0, 0x4c, 0x0f, 0xc1, 0x0d, 0x10, 0x20, 0x00, 0x00],
            0,
            CODE_BASE
        ),
        Some((
            X86Inst::Xadd {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Mem(MemAddr {
                    base: None,
                    index: None,
                    disp: 0x2010,
                    rip_rel: true,
                }),
                src_reg: 9,
            },
            9
        ))
    );
    // Kernel form: `f0 83 0c 24 00` (`lock or DWORD PTR [rsp], 0x0`)
    assert_eq!(
        decode_x86_64(&[0xf0, 0x83, 0x0c, 0x24, 0x00], 0, CODE_BASE),
        Some((
            X86Inst::AluBin {
                bin_op: AluOp::Or,
                width: Width::W32,
                has_rex: true,
                dst: RegOrMem::Mem(MemAddr {
                    base: Some(4),
                    index: None,
                    disp: 0,
                    rip_rel: false,
                }),
                src_op: Operand::Imm(0),
            },
            5
        ))
    );
    // `f0 0f b1 0f` (`lock cmpxchg DWORD PTR [rdi], ecx`)
    assert_eq!(
        decode_x86_64(&[0xf0, 0x0f, 0xb1, 0x0f], 0, CODE_BASE),
        Some((
            X86Inst::Cmpxchg {
                width: Width::W32,
                has_rex: true,
                dst: RegOrMem::Mem(MemAddr {
                    base: Some(7),
                    index: None,
                    disp: 0,
                    rip_rel: false,
                }),
                src_reg: 1,
            },
            4
        ))
    );
    // Illegal `lock` forms (#UD per Intel SDM) MUST fail decoding:
    assert_eq!(decode_x86_64(&[0xf0, 0x01, 0xd8], 0, CODE_BASE), None); // `lock add eax, ebx` (reg dst)
    assert_eq!(decode_x86_64(&[0xf0, 0x89, 0x04, 0x24], 0, CODE_BASE), None); // `lock mov [rsp], eax`
    assert_eq!(
        decode_x86_64(&[0xf0, 0x83, 0x3c, 0x24, 0x00], 0, CODE_BASE),
        None
    ); // `lock cmp [rsp], 0`
    assert_eq!(decode_x86_64(&[0xf0, 0xf3, 0xa4], 0, CODE_BASE), None); // `lock rep movsb`
    assert_eq!(decode_x86_64(&[0xf0, 0x0f, 0xc1, 0xc8], 0, CODE_BASE), None); // `lock xadd eax, ecx` (reg dst)

    // 2. Positive M1 certificate certifying `xchg`, `lock xadd`, `lock or`, and `lock cmpxchg`:
    //   0..2:   86 17               xchg BYTE PTR [rdi], dl            (secret DL <-> [rdi+0])
    //   2..8:   f0 48 0f c1 4f 08   lock xadd QWORD PTR [rdi+8], rcx   ([rdi+8] += rcx)
    //   8..13:  f0 83 4f 10 00      lock or DWORD PTR [rdi+16], 0      ([rdi+16] |= 0)
    //   13..18: f0 0f b1 4f 14      lock cmpxchg DWORD PTR [rdi+20], ecx (public EAX vs public [rdi+20])
    //   18..19: c3                  ret
    let ok_rmw_code: &[u8] = &[
        0x86, 0x17, // 0..2: xchg [rdi], dl
        0xf0, 0x48, 0x0f, 0xc1, 0x4f, 0x08, // 2..8: lock xadd [rdi+8], rcx
        0xf0, 0x83, 0x4f, 0x10, 0x00, // 8..13: lock or [rdi+16], 0
        0xf0, 0x0f, 0xb1, 0x4f, 0x14, // 13..18: lock cmpxchg [rdi+20], ecx
        0xc3, // 18..19: ret
    ];
    let rdata = [0u8; 16];
    // func_nodes:
    //   0: Const(SENTINEL_RIP)
    //   1: Var(0) (rsp)
    //   2: Const(8)
    //   3: Const(BUF_BASE)
    //   4: Const(32)
    //   5: Const(0x1234_5678) (initial EAX & [rdi+20])
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0),
        SymNode::Const(8),
        SymNode::Const(BUF_BASE),
        SymNode::Const(32),
        SymNode::Const(0x1234_5678),
    ];
    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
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
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1); // RSP = Var(0)
    set_reg_w64(&mut entry_regs, 7, 3); // RDI = Const(BUF_BASE)
    set_reg_const_u64(&mut entry_regs, 0, 0x1234_5678); // RAX = Const(0x1234_5678)
    let entry_overrides = [
        TrackedMemByte {
            region_idx: 1,
            off: 20,
            val: AbsByte::Const(0x78),
        },
        TrackedMemByte {
            region_idx: 1,
            off: 21,
            val: AbsByte::Const(0x56),
        },
        TrackedMemByte {
            region_idx: 1,
            off: 22,
            val: AbsByte::Const(0x34),
        },
        TrackedMemByte {
            region_idx: 1,
            off: 23,
            val: AbsByte::Const(0x12),
        },
    ];
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };
    let reg_eq = [None; 128];

    // Block nodes:
    //   0..6: func_nodes
    //   6: AddrVal { base: Some(3), disp: 8 }
    //   7: AddrVal { base: Some(3), disp: 16 }
    //   8: AddrVal { base: Some(3), disp: 20 }
    //   9: AddrVal { base: Some(1), disp: 8 } (new_rsp)
    let b0_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 16,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 20,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];

    let const_mem_cert = |addr_node: u16, const_off: u32| MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: addr_node,
        addr_node,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(const_off),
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

    let mut h0 = empty_hint();
    h0.mem_dst = Some(const_mem_cert(3, 0));
    let mut h1 = empty_hint();
    h1.mem_dst = Some(const_mem_cert(6, 8));
    let mut h2 = empty_hint();
    h2.mem_dst = Some(const_mem_cert(7, 16));
    let mut h3 = empty_hint();
    h3.mem_dst = Some(const_mem_cert(8, 20));
    h3.op1_pub = Some(PubOpHint {
        node: 5,
        eq_step: None,
    });
    h3.op2_pub = Some(PubOpHint {
        node: 5,
        eq_step: None,
    });
    let b0_hints = [h0, h1, h2, h3];

    let b0_cert = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &b0_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &entry_overrides,
        steps: &precond_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 9,
            new_rsp_node: 9,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let blocks = [b0_cert];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &entry_overrides,
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &blocks,
    };
    let funcs = [func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(check_m1_cert_bundle(
        &bundle,
        ok_rmw_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 3. Negative M1 test: storing secret DL via `xchg [rdi], dl` into a SINK region (`is_sink: true`) MUST fail!
    let sink_regions = [
        regions[0],
        MemRegionSpec {
            is_sink: true,
            default_class: RegionDefault::PubUnknown,
            ..regions[1]
        },
    ];
    let sink_b0 = BlockCert {
        entry_overrides: &[],
        ..b0_cert
    };
    let sink_blocks = [sink_b0];
    let sink_funcs = [FuncCert {
        regions: &sink_regions,
        entry_overrides: &[],
        blocks: &sink_blocks,
        ..func
    }];
    let sink_bundle = CertBundle {
        funcs: &sink_funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(!check_m1_cert_bundle(
        &sink_bundle,
        ok_rmw_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

#[test]
fn p4_4_cpuid_and_rdtsc_decode_and_cert_tests() {
    use crate::isa::decoder::decode_x86_64;
    use crate::isa::model::X86Inst;

    // 1. Decoder checks:
    assert_eq!(
        decode_x86_64(&[0x0f, 0xa2], 0, CODE_BASE),
        Some((X86Inst::Cpuid, 2))
    );
    assert_eq!(
        decode_x86_64(&[0x0f, 0x31], 0, CODE_BASE),
        Some((X86Inst::Rdtsc, 2))
    );
    assert_eq!(decode_x86_64(&[0x66, 0x0f, 0xa2], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf3, 0x0f, 0xa2], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf0, 0x0f, 0xa2], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0x66, 0x0f, 0x31], 0, CODE_BASE), None);

    // 2. Positive M1 certificate matching kernel `fill_entropy` pattern:
    //   0..2:   0f 31               rdtsc
    //   2..7:   b8 01 00 00 00      mov eax, 1   (ECX left Secret; leaf 1 ignores ECX!)
    //   7..9:   0f a2               cpuid
    //   9..15:  f7 c1 00 00 00 40   test ecx, 0x4000_0000
    //   15..17: 74 01               jz +1 -> 18
    //   17..18: c3                  ret
    //   18..19: c3                  ret
    let ok_code: &[u8] = &[
        0x0f, 0x31, // 0..2: rdtsc
        0xb8, 0x01, 0x00, 0x00, 0x00, // 2..7: mov eax, 1
        0x0f, 0xa2, // 7..9: cpuid
        0xf7, 0xc1, 0x00, 0x00, 0x00, 0x40, // 9..15: test ecx, 0x4000_0000
        0x74, 0x01, // 15..17: jz +1 -> 18
        0xc3, // 17..18: ret
        0xc3, // 18..19: ret
    ];
    let rdata = [0u8; 16];
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0),
        SymNode::Const(8),
    ];
    let regions = [MemRegionSpec {
        kind: RegionKind::StackRetAddr { ret_node: 0 },
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let preconds = [Constraint::RegionValid { base: 1, len: 2 }];
    let precond_steps = premise_steps(&preconds);
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1); // RSP = Var(0); ECX is Secret!
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };
    let reg_eq = [None; 128];

    // Block 0 nodes:
    //   0..3: func_nodes
    //   3: Var(1) (rdtsc lo)
    //   4: Var(2) (rdtsc hi)
    //   5: Const(1) (mov eax, 1)
    //   6: Var(3) (cpuid eax)
    //   7: Var(4) (cpuid ebx)
    //   8: Var(5) (cpuid ecx)
    //   9: Var(6) (cpuid edx)
    //   10: Const(0x4000_0000)
    //   11: AluFlag { Test, W32, a: 8, b: 10, Zf }
    //   12: CondCode { cc: 0x4 (E/Z), zf: Sym(11) }
    let b0_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::Var(1),
        SymNode::Var(2),
        SymNode::Const(1),
        SymNode::Var(3),
        SymNode::Var(4),
        SymNode::Var(5),
        SymNode::Var(6),
        SymNode::Const(0x4000_0000),
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W32,
            a: 8,
            b: 10,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        },
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(11),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        },
    ];
    let b0_fresh = [FreshVarDecl::Unconstrained; 6];
    let mut h_rdtsc = empty_hint();
    h_rdtsc.res_node = Some(3);
    h_rdtsc.res_hi_node = Some(4);
    let h_mov = empty_hint();
    let mut h_cpuid = empty_hint();
    h_cpuid.op1_pub = Some(PubOpHint {
        node: 5,
        eq_step: None,
    });
    h_cpuid.flag_nodes = [Some(6), Some(7), Some(8), Some(9), None, None];
    let mut h_test = empty_hint();
    h_test.op1_pub = Some(PubOpHint {
        node: 8,
        eq_step: None,
    });
    h_test.op2_pub = Some(PubOpHint {
        node: 10,
        eq_step: None,
    });
    h_test.flag_nodes[3] = Some(11);
    let b0_hints = [h_rdtsc, h_mov, h_cpuid, h_test];

    let ret_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];
    let b1_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 17,
    };
    let b2_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE + 18,
    };
    let id_vs_1 = [1u16];
    let id_nm_3 = [0u16, 1, 2];
    let taken_e = EdgeCert {
        target_block: 2,
        var_subst: &id_vs_1,
        node_map: &id_nm_3,
        edge_hyps: &[],
        edge_hyp_sources: &[],
        edge_steps: &[],
        assumption_proofs: &[],
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let not_taken_e = EdgeCert {
        target_block: 1,
        ..taken_e
    };
    let b0_cert = BlockCert {
        num_vars: 7,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b0_fresh,
        entry_node_len: func_nodes.len() as u16,
        nodes: &b0_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Jcc {
            cond_node: Some(12),
            flag_eq_step: None,
            taken_edge: Some(taken_e),
            not_taken_edge: Some(not_taken_e),
        },
    };
    let b1_cert = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &ret_nodes,
        assumptions: &[],
        entry_core: b1_core,
        entry_overrides: &[],
        steps: &[],
        inst_hints: &[],
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 3,
            new_rsp_node: 3,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let b2_cert = BlockCert {
        entry_core: b2_core,
        ..b1_cert
    };
    let blocks = [b0_cert, b1_cert, b2_cert];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &blocks,
    };
    let funcs = [func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(check_m1_cert_bundle(
        &bundle,
        ok_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 3. Negative M1 check: subleaf-indexed `cpuid` leaf `7` (`mov eax, 7; cpuid`) with
    //    `ECX == Secret` MUST be rejected!
    let bad_leaf7_code: &[u8] = &[
        0x0f, 0x31, // rdtsc
        0xb8, 0x07, 0x00, 0x00, 0x00, // mov eax, 7 (ECX still Secret!)
        0x0f, 0xa2, // cpuid
        0xf7, 0xc1, 0x00, 0x00, 0x00, 0x40, // test ecx, 0x4000_0000
        0x74, 0x01, // jz +1
        0xc3, // ret
        0xc3, // ret
    ];
    let mut bad_nodes = b0_nodes;
    bad_nodes[5] = SymNode::Const(7);
    let bad_b0 = BlockCert {
        nodes: &bad_nodes,
        ..b0_cert
    };
    let bad_blocks = [bad_b0, b1_cert, b2_cert];
    let bad_funcs = [FuncCert {
        blocks: &bad_blocks,
        ..func
    }];
    let bad_bundle = CertBundle {
        funcs: &bad_funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(!check_m1_cert_bundle(
        &bad_bundle,
        bad_leaf7_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

#[test]
fn p4_5_hlt_sti_cli_pause_iretq_tests() {
    use crate::isa::decoder::decode_x86_64;
    use crate::isa::model::{KERNEL_CS_SEL, KERNEL_SS_SEL, X86Inst};

    // 1. Decoder checks for `pause`, `sti`, `cli`, `hlt`, `iretq`, and invalid forms:
    assert_eq!(
        decode_x86_64(&[0xf3, 0x90], 0, CODE_BASE),
        Some((X86Inst::Nop, 2))
    );
    assert_eq!(
        decode_x86_64(&[0xfb], 0, CODE_BASE),
        Some((X86Inst::Sti, 1))
    );
    assert_eq!(
        decode_x86_64(&[0xfa], 0, CODE_BASE),
        Some((X86Inst::Cli, 1))
    );
    assert_eq!(
        decode_x86_64(&[0xf4], 0, CODE_BASE),
        Some((X86Inst::Hlt, 1))
    );
    assert_eq!(
        decode_x86_64(&[0x48, 0xcf], 0, CODE_BASE),
        Some((X86Inst::Iretq, 2))
    );
    // Reject 32-bit `iretd` (`cf`), 16-bit `iretw` (`66 cf`), and `lock`-prefixed forms:
    assert_eq!(decode_x86_64(&[0xcf], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0x66, 0xcf], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf0, 0xf4], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf0, 0xfb], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf0, 0xfa], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf0, 0x48, 0xcf], 0, CODE_BASE), None);

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // 2. Positive M1 check A: uninterruptible `cli; hlt` self-loop (`fa f4`, `irq: None`).
    let unint_code: &[u8] = &[0xfa, 0xf4];
    let unint_fn_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0),
        SymNode::Const(8),
    ];
    let unint_regions = [MemRegionSpec {
        kind: RegionKind::StackRetAddr { ret_node: 0 },
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let unint_preconds = [Constraint::RegionValid { base: 1, len: 2 }];
    let unint_precond_steps = premise_steps(&unint_preconds);
    let mut unint_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut unint_regs, 4, 1);
    let unint_b0_core = SymCoreState {
        regs: unint_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let unint_b1_core = SymCoreState {
        regs: unint_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: CODE_BASE + 1,
    };
    let unint_vs = [1u16];
    let unint_nm = [0u16, 1, 2];
    let unint_stay_e = EdgeCert {
        target_block: 1,
        var_subst: &unint_vs,
        node_map: &unint_nm,
        edge_hyps: &[],
        edge_hyp_sources: &[],
        edge_steps: &[],
        assumption_proofs: &[],
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let unint_b0_hints = [empty_hint()];
    let unint_b0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: unint_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: unint_fn_nodes.len() as u16,
        nodes: &unint_fn_nodes,
        assumptions: &unint_preconds,
        entry_core: unint_b0_core,
        entry_overrides: &[],
        steps: &unint_precond_steps,
        inst_hints: &unint_b0_hints,
        term: BlockTermCert::Hlt(HltCert {
            stay_edge: unint_stay_e,
            irq: None,
        }),
    };
    let unint_b1 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: unint_fn_nodes.len() as u16,
        nodes: &unint_fn_nodes,
        assumptions: &[],
        entry_core: unint_b1_core,
        entry_overrides: &[],
        steps: &[],
        inst_hints: &[],
        term: BlockTermCert::Hlt(HltCert {
            stay_edge: unint_stay_e,
            irq: None,
        }),
    };
    let unint_blocks = [unint_b0, unint_b1];
    let unint_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: unint_fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &unint_fn_nodes,
        preconditions: &unint_preconds,
        precond_steps: &unint_precond_steps,
        postconditions: &[],
        regions: &unint_regions,
        region_invs: &[],
        entry_core: unint_b0_core,
        entry_overrides: &[],
        exit_core: SymCoreState {
            regs: [AbsByte::Secret; 128],
            flags: default_sym_flags(),
            rip: 0,
        },
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &unint_blocks,
    };
    let unint_funcs = [unint_func];
    assert!(check_m1_cert_bundle(
        &CertBundle {
            funcs: &unint_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        unint_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 1: `hlt` with `if_flag == Secret` MUST be rejected!
    let bad_sec_if_code: &[u8] = &[0xf4];
    let bad_sec_b0 = BlockCert {
        inst_hints: &[],
        term: BlockTermCert::Hlt(HltCert {
            stay_edge: EdgeCert {
                target_block: 0,
                assumption_proofs: &[0],
                ..unint_stay_e
            },
            irq: None,
        }),
        ..unint_b0
    };
    let bad_sec_blocks = [bad_sec_b0];
    let bad_sec_funcs = [FuncCert {
        blocks: &bad_sec_blocks,
        ..unint_func
    }];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &bad_sec_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        bad_sec_if_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 3. Positive M1 check B: interruptible `pause; sti; hlt; cli; movzx eax, [rsp]; lea rsp, [rsp+8]; ret`
    //    caller at `CODE_BASE + 0..15` + `uws_irq_eoi_isr` (`50 b0 20 e6 a0 e6 20 58 48 cf`)
    //    at `CODE_BASE + 16..26`, preserving caller GPRs (`RBX = Param(24..32)`), `DF = Const(false)`,
    //    and caller stack local `[rsp]` (`Const(0x77)`) above `old_rsp`!
    const ISR_RIP: u64 = CODE_BASE + 16;
    let combined_code: &[u8] = &[
        // Caller (`0..15`):
        0xf3, 0x90, // 0..2: pause
        0xfb, // 2..3: sti
        0xf4, // 3..4: hlt
        0xfa, // 4..5: cli
        0x0f, 0xb6, 0x04, 0x24, // 5..9: movzx eax, byte ptr [rsp]
        0x48, 0x8d, 0x64, 0x24, 0x08, // 9..14: lea rsp, [rsp + 8]
        0xc3, // 14..15: ret
        0x90, // 15..16: padding
        // `uws_irq_eoi_isr` (`16..26`):
        0x50, // 16..17: push rax
        0xb0, 0x20, // 17..19: mov al, 0x20
        0xe6, 0xa0, // 19..21: out 0xa0, al
        0xe6, 0x20, // 21..23: out 0x20, al
        0x58, // 23..24: pop rax
        0x48, 0xcf, // 24..26: iretq
    ];

    // --- Build `uws_irq_eoi_isr` FuncCert (`isr_scratch_bytes = 8`) ---
    let neg_8 = 0u64.wrapping_sub(8);
    let isr_fn_nodes = [
        SymNode::Var(0),   // 0: ret_rip
        SymNode::Var(1),   // 1: frame_rsp
        SymNode::Var(2),   // 2: old_rsp
        SymNode::Const(8), // 3: isr_scratch_bytes
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: neg_8,
            mask: u64::MAX,
        }, // 4: isr_low = frame_rsp - 8
        SymNode::Const(40), // 5: 40
        SymNode::Const(KERNEL_CS_SEL), // 6: CS
        SymNode::Const(KERNEL_SS_SEL), // 7: SS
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
    let mut isr_entry_regs: [AbsByte; 128] = core::array::from_fn(|i| {
        if (32..40).contains(&i) {
            AbsByte::PubExpr {
                node: 1,
                byte_idx: (i - 32) as u8,
            }
        } else {
            AbsByte::Param(i as u8)
        }
    });
    let _ = &mut isr_entry_regs;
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
                off: (idx + 8) as u32, // 24..32
                val: AbsByte::PubExpr {
                    node: 2,
                    byte_idx: (idx - 16) as u8,
                },
            }
        } else {
            TrackedMemByte {
                region_idx: 1,
                off: (idx + 8) as u32, // 32..40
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
        SymNode::Const(0x20), // 8: 0x20 EOI byte
        SymNode::AddrVal {
            base: Some(4),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 9: (frame_rsp - 8) + 8
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 10: frame_rsp + 0
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 11: frame_rsp + 8
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 16,
            mask: u64::MAX,
        }, // 12: frame_rsp + 16
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 24,
            mask: u64::MAX,
        }, // 13: frame_rsp + 24
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 32,
            mask: u64::MAX,
        }, // 14: frame_rsp + 32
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
    let h_mov_al = empty_hint();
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
    let isr_hints = [h_push, h_mov_al, h_out, h_out, h_pop];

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

    // --- Build Caller FuncCert ---
    // Regions:
    //   0: StackFrame `[hb, hb + 72)` (`hb = Var(0)`, `len = 72`).
    //      At entry, `RSP = hb + 64` (`sp_off = 64 >= 8 + 55 = 63`), and `[hb + 64]` holds `Const(0x77)`.
    //   1: StackRetAddr `[hb + 72, hb + 80)` (`ret_node = 0`).
    let cal_fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: hb
        SymNode::Const(72),           // 2: frame len 72
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 72,
            mask: u64::MAX,
        }, // 3: hb + 72 (ret slot)
        SymNode::Const(8),            // 4: ret len 8
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 64,
            mask: u64::MAX,
        }, // 5: hb + 64 (entry & hlt RSP)
    ];
    let cal_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
    ];
    let cal_precond_steps = premise_steps(&cal_preconds);
    let cal_regions = [
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 1,
            len_node: 2,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
            base_node: 3,
            len_node: 4,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let mut cal_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_entry_regs, 4, 5); // RSP = hb + 64
    for b in 0..8 {
        cal_entry_regs[3 * 8 + b] = AbsByte::Param((3 * 8 + b) as u8); // RBX = Param(24..32)
    }
    let cal_entry_core = SymCoreState {
        regs: cal_entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let cal_entry_ovs = [TrackedMemByte {
        region_idx: 0,
        off: 64,
        val: AbsByte::Const(0x77),
    }];
    let mut cal_exit_regs = [AbsByte::Secret; 128];
    set_reg_const_u64(&mut cal_exit_regs, 0, 0x77); // RAX == 0x77 preserved across hlt + ISR!
    for b in 0..8 {
        cal_exit_regs[3 * 8 + b] = AbsByte::Param((3 * 8 + b) as u8); // RBX == Param(24..32) preserved!
    }
    let cal_exit_core = SymCoreState {
        regs: cal_exit_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: 0,
    };

    let cal_vs = [1u16];
    let cal_nm = [0u16, 1, 2, 3, 4, 5];
    let cal_ov_eq = [None];
    let cal_stay_e = EdgeCert {
        target_block: 1,
        var_subst: &cal_vs,
        node_map: &cal_nm,
        edge_hyps: &[],
        edge_hyp_sources: &[],
        edge_steps: &[],
        assumption_proofs: &[],
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &cal_ov_eq,
    };
    let cal_resume_e = EdgeCert {
        target_block: 2,
        ..cal_stay_e
    };
    let cal_hlt_cert = HltCert {
        stay_edge: cal_stay_e,
        irq: Some(HltIrqCert {
            isr_idx: 1,
            isr_scratch_bytes: 8,
            stack_region_idx: 0,
            sp_off: 64,
            rsp_hint: PubOpHint {
                node: 5,
                eq_step: None,
            },
            sp_off_raw_node: 5,
            sp_off_eq_step: None,
            sp_bound_const_node: 0,
            sp_bound_ule_step: None,
            no_wrap_step: None,
            resume_edge: cal_resume_e,
        }),
    };

    let cal_b0_hints = [empty_hint(), empty_hint()]; // pause, sti
    let cal_b0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: cal_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: cal_fn_nodes.len() as u16,
        nodes: &cal_fn_nodes,
        assumptions: &cal_preconds,
        entry_core: cal_entry_core,
        entry_overrides: &cal_entry_ovs,
        steps: &cal_precond_steps,
        inst_hints: &cal_b0_hints,
        term: BlockTermCert::Hlt(cal_hlt_cert),
    };
    let cal_b1_core = SymCoreState {
        regs: cal_entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(true),
            ..default_sym_flags()
        },
        rip: CODE_BASE + 3,
    };
    let cal_b1 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: cal_fn_nodes.len() as u16,
        nodes: &cal_fn_nodes,
        assumptions: &[],
        entry_core: cal_b1_core,
        entry_overrides: &cal_entry_ovs,
        steps: &[],
        inst_hints: &[],
        term: BlockTermCert::Hlt(cal_hlt_cert),
    };

    // Block 2 (`CODE_BASE + 4`): `cli; movzx eax, byte ptr [rsp]; lea rsp, [rsp + 8]; ret`
    let cal_b2_nodes = [
        cal_fn_nodes[0],
        cal_fn_nodes[1],
        cal_fn_nodes[2],
        cal_fn_nodes[3],
        cal_fn_nodes[4],
        cal_fn_nodes[5],
        SymNode::AddrVal {
            base: Some(5),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 6: AddrVal(hb + 64, +8) == hb + 72
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 7: (hb + 72) + 8 = new_rsp after ret
    ];
    let cal_b2_steps = [VerifiedStep {
        out: Constraint::Eq { a: 6, b: 3 },
        rule: ProofRule::RingAddrId { aux_node: None },
    }];
    let mut h_movzx = empty_hint();
    h_movzx.mem_src = Some(MemAccessCert {
        base_node: Some(5),
        index_node: None,
        raw_addr_node: 5,
        addr_node: 5,
        addr_eq_step: None,
        region_idx: 0,
        const_off: Some(64),
        off_node: 0,
        off_add_node: 5,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let mut h_lea_rsp = empty_hint();
    h_lea_rsp.mem_src = Some(MemAccessCert {
        base_node: Some(5),
        index_node: None,
        raw_addr_node: 6,
        addr_node: 3,
        addr_eq_step: Some(0),
        region_idx: 0,
        const_off: None,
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
    });
    let cal_b2_hints = [empty_hint(), h_movzx, h_lea_rsp];
    let cal_b2_core = SymCoreState {
        regs: cal_entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(true),
            ..default_sym_flags()
        },
        rip: CODE_BASE + 4,
    };
    let cal_b2 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: cal_fn_nodes.len() as u16,
        nodes: &cal_b2_nodes,
        assumptions: &[],
        entry_core: cal_b2_core,
        entry_overrides: &cal_entry_ovs,
        steps: &cal_b2_steps,
        inst_hints: &cal_b2_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 3,
                eq_step: None,
            },
            ret_mem: MemAccessCert {
                base_node: Some(3),
                index_node: None,
                raw_addr_node: 3,
                addr_node: 3,
                addr_eq_step: None,
                region_idx: 1,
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
            },
            ret_val_eq_step: None,
            new_rsp_raw_node: 7,
            new_rsp_node: 7,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let cal_blocks = [cal_b0, cal_b1, cal_b2];
    let cal_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(ISR_RIP),
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: cal_fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &cal_fn_nodes,
        preconditions: &cal_preconds,
        precond_steps: &cal_precond_steps,
        postconditions: &[],
        regions: &cal_regions,
        region_invs: &[],
        entry_core: cal_entry_core,
        entry_overrides: &cal_entry_ovs,
        exit_core: cal_exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &cal_blocks,
    };
    let ok_funcs = [cal_func, isr_func];
    assert!(check_m1_cert_bundle(
        &CertBundle {
            funcs: &ok_funcs,
            irq_cert_idx: Some(1),
            m3_funcs: None,
        },
        combined_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 2: `irq_cert_idx: None` when caller sets `expected_irq_rip: Some(ISR_RIP)` MUST fail!
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &ok_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        combined_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 3: `IF == true` at `hlt` with `irq: None` MUST fail!
    let bad_no_irq_b0 = BlockCert {
        term: BlockTermCert::Hlt(HltCert {
            stay_edge: cal_stay_e,
            irq: None,
        }),
        ..cal_b0
    };
    let bad_no_irq_blocks = [bad_no_irq_b0, cal_b1, cal_b2];
    let bad_no_irq_funcs = [
        FuncCert {
            blocks: &bad_no_irq_blocks,
            ..cal_func
        },
        isr_func,
    ];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &bad_no_irq_funcs,
            irq_cert_idx: Some(1),
            m3_funcs: None,
        },
        combined_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 4: Insufficient stack headroom (`sp_off = 56 < 8 + 55 = 63`) MUST fail!
    let small_hlt = HltCert {
        stay_edge: cal_stay_e,
        irq: Some(HltIrqCert {
            sp_off: 56,
            ..cal_hlt_cert.irq.unwrap()
        }),
    };
    let bad_sp_b0 = BlockCert {
        term: BlockTermCert::Hlt(small_hlt),
        ..cal_b0
    };
    let bad_sp_blocks = [bad_sp_b0, cal_b1, cal_b2];
    let bad_sp_funcs = [
        FuncCert {
            blocks: &bad_sp_blocks,
            ..cal_func
        },
        isr_func,
    ];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &bad_sp_funcs,
            irq_cert_idx: Some(1),
            m3_funcs: None,
        },
        combined_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

#[test]
fn p4_6_ud2_unreachable_cert_tests() {
    const CODE_BASE: u64 = 0x1000;
    const RDATA_BASE: u64 = 0x9000_0000;
    const SENTINEL_RIP: u64 = 0xdead_0000;
    let rdata = [0u8; 8];

    // 1. Decoder checks: plain `0f 0b` -> `Ud2`, prefixed `66`/`REX`/`LOCK` -> `None`.
    assert_eq!(
        decode_x86_64(&[0x0f, 0x0b], 0, CODE_BASE),
        Some((X86Inst::Ud2, 2))
    );
    assert_eq!(decode_x86_64(&[0x66, 0x0f, 0x0b], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0x48, 0x0f, 0x0b], 0, CODE_BASE), None);
    assert_eq!(decode_x86_64(&[0xf0, 0x0f, 0x0b], 0, CODE_BASE), None);

    // 2. Positive M1 bundle:
    //   0x1000: 48 83 f9 10   cmp rcx, 0x10
    //   0x1004: 73 01         jae 0x1007
    //   0x1006: c3            ret
    //   0x1007: 0f 0b         ud2
    // Under precondition `rcx < 16`, `0x1007` (`ud2`) is dynamically unreachable and
    // certified via `BlockTermCert::Ud2Unreachable`.
    let code: &[u8] = &[0x48, 0x83, 0xf9, 0x10, 0x73, 0x01, 0xc3, 0x0f, 0x0b];

    // Vars: 0 = rsp, 1 = rcx
    let fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Var(1),              // 2: rcx
        SymNode::Const(8),            // 3: 8
        SymNode::Const(16),           // 4: 16
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 5: rsp + 8
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 3 },
        Constraint::Ult { a: 2, b: 4 }, // rcx < 16
    ];
    let precond_steps = premise_steps(&preconds);
    let regions = [MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: 1,
        len_node: 3,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let entry_ovs: [TrackedMemByte; 8] = core::array::from_fn(|k| TrackedMemByte {
        region_idx: 0,
        off: k as u32,
        val: AbsByte::PubExpr {
            node: 0,
            byte_idx: k as u8,
        },
    });

    let mut entry_regs: [AbsByte; 128] = core::array::from_fn(|i| {
        if (8..16).contains(&i) {
            AbsByte::PubExpr {
                node: 2,
                byte_idx: (i - 8) as u8,
            }
        } else if (32..40).contains(&i) {
            AbsByte::PubExpr {
                node: 1,
                byte_idx: (i - 32) as u8,
            }
        } else {
            AbsByte::Param(i as u8)
        }
    });
    let _ = &mut entry_regs;
    let exit_regs: [AbsByte; 128] = core::array::from_fn(|i| {
        if (32..40).contains(&i) {
            AbsByte::PubExpr {
                node: 5,
                byte_idx: (i - 32) as u8,
            }
        } else if matches!(i / 8, 3 | 5 | 6 | 7 | 12 | 13 | 14 | 15) {
            AbsByte::Param(i as u8)
        } else {
            AbsByte::Secret
        }
    });
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: exit_regs,
        flags: SymFlags {
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
            ..SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Secret,
            }
        },
        rip: 0,
    };

    let b0_nodes = [
        fn_nodes[0],
        fn_nodes[1],
        fn_nodes[2],
        fn_nodes[3],
        fn_nodes[4],
        fn_nodes[5],
        SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a: 2,
            b: 4,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        }, // 6
        SymNode::CondCode {
            cc: 0x3, // jae = !CF
            cf: AbsFlag::Sym(6),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
        }, // 7
    ];
    let mut h_cmp = empty_hint();
    h_cmp.op1_pub = Some(PubOpHint {
        node: 2,
        eq_step: None,
    });
    h_cmp.op2_pub = Some(PubOpHint {
        node: 4,
        eq_step: None,
    });
    h_cmp.flag_nodes[0] = Some(6);
    let b0_hints = [h_cmp];

    let id_vs = [1u16, 2];
    let id_nm = [0u16, 1, 2, 3, 4, 5];
    let reg_eq = [None; 128];
    let ov_eq = [None; 8];

    // Taken edge -> Block 2 (`0x1007: ud2`), carrying `Ult(rcx, 16)` + `Ule(16, rcx)`!
    let tk_hyps = [
        Constraint::FlagEq {
            flag_node: 7,
            val: true,
        },
        Constraint::Ult { a: 2, b: 4 },
    ];
    let tk_hyp_srcs = [None, Some(1u16)];
    let tk_steps = [
        VerifiedStep {
            out: tk_hyps[0],
            rule: ProofRule::Premise { idx: 0 },
        },
        VerifiedStep {
            out: tk_hyps[1],
            rule: ProofRule::Premise { idx: 1 },
        },
        VerifiedStep {
            out: Constraint::Ule { a: 4, b: 2 },
            rule: ProofRule::FlagBridge {
                p_idx: Some(0),
                ule_a: None,
                ule_b: None,
            },
        },
    ];
    let tk_assump_proofs = [1u16, 2u16];

    let b0_cert = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &b0_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &entry_ovs,
        steps: &precond_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Jcc {
            cond_node: Some(7),
            flag_eq_step: None,
            taken_edge: Some(EdgeCert {
                target_block: 2,
                var_subst: &id_vs,
                node_map: &id_nm,
                edge_hyps: &tk_hyps,
                edge_hyp_sources: &tk_hyp_srcs,
                edge_steps: &tk_steps,
                assumption_proofs: &tk_assump_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &ov_eq,
            }),
            not_taken_edge: Some(EdgeCert {
                target_block: 1,
                var_subst: &id_vs,
                node_map: &id_nm,
                edge_hyps: &[],
                edge_hyp_sources: &[],
                edge_steps: &[],
                assumption_proofs: &[],
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &ov_eq,
            }),
        },
    };

    // Block 1 (`0x1006: ret`):
    let b1_core = SymCoreState {
        regs: entry_regs,
        flags: exit_core.flags,
        rip: CODE_BASE + 6,
    };
    let b1_cert = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        num_entry_assumptions: 0,
        fresh_vars: &[],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &fn_nodes,
        assumptions: &[],
        entry_core: b1_core,
        entry_overrides: &entry_ovs,
        steps: &[],
        inst_hints: &[],
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: MemAccessCert {
                base_node: Some(1),
                index_node: None,
                raw_addr_node: 1,
                addr_node: 1,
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
            },
            ret_val_eq_step: None,
            new_rsp_raw_node: 5,
            new_rsp_node: 5,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };

    // Block 2 (`0x1007: ud2`): unreachable via `Ult(rcx, 16)` && `Ule(16, rcx)`.
    let b2_assumps = [
        Constraint::Ult { a: 2, b: 4 },
        Constraint::Ule { a: 4, b: 2 },
    ];
    let b2_steps = premise_steps(&b2_assumps);
    let b2_core = SymCoreState {
        regs: entry_regs,
        flags: exit_core.flags,
        rip: CODE_BASE + 7,
    };
    let b2_cert = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        num_entry_assumptions: 2,
        fresh_vars: &[],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &fn_nodes,
        assumptions: &b2_assumps,
        entry_core: b2_core,
        entry_overrides: &entry_ovs,
        steps: &b2_steps,
        inst_hints: &[],
        term: BlockTermCert::Ud2Unreachable(Ud2Cert {
            false_step: 0,
            alt_step: Some(1),
        }),
    };

    let ok_blocks = [b0_cert, b1_cert, b2_cert];
    let ok_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 2,
        num_exit_vars: 2,
        entry_func_node_len: fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &entry_ovs,
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &ok_blocks,
    };
    assert!(check_m1_cert_bundle(
        &CertBundle {
            funcs: &[ok_func],
            irq_cert_idx: None,
            m3_funcs: None,
        },
        code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 3. Negative 1: without `rcx < 16` precondition, `ud2` is reachable -> MUST fail!
    let weak_preconds = [Constraint::RegionValid { base: 1, len: 3 }];
    let weak_precond_steps = premise_steps(&weak_preconds);
    let bad_b0 = BlockCert {
        num_entry_assumptions: 1,
        assumptions: &weak_preconds,
        steps: &weak_precond_steps,
        ..b0_cert
    };
    let bad_blocks_1 = [bad_b0, b1_cert, b2_cert];
    let bad_func_1 = FuncCert {
        preconditions: &weak_preconds,
        precond_steps: &weak_precond_steps,
        blocks: &bad_blocks_1,
        ..ok_func
    };
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &[bad_func_1],
            irq_cert_idx: None,
            m3_funcs: None,
        },
        code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 4. Negative 2: missing contradiction proof (`alt_step: None`) on `Ud2Cert` -> MUST fail!
    let bad_b2 = BlockCert {
        term: BlockTermCert::Ud2Unreachable(Ud2Cert {
            false_step: 0,
            alt_step: None,
        }),
        ..b2_cert
    };
    let bad_blocks_2 = [b0_cert, b1_cert, bad_b2];
    let bad_func_2 = FuncCert {
        blocks: &bad_blocks_2,
        ..ok_func
    };
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &[bad_func_2],
            irq_cert_idx: None,
            m3_funcs: None,
        },
        code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 5. Negative 3: reachable `ud2` directly at function entry (`0f 0b`) -> MUST fail!
    let trap_code: &[u8] = &[0x0f, 0x0b];
    let trap_b0 = BlockCert {
        num_entry_assumptions: 1,
        assumptions: &weak_preconds,
        entry_core,
        steps: &weak_precond_steps,
        inst_hints: &[],
        term: BlockTermCert::Ud2Unreachable(Ud2Cert {
            false_step: 0,
            alt_step: None,
        }),
        ..b2_cert
    };
    let trap_blocks = [trap_b0];
    let trap_func = FuncCert {
        preconditions: &weak_preconds,
        precond_steps: &weak_precond_steps,
        blocks: &trap_blocks,
        ..ok_func
    };
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &[trap_func],
            irq_cert_idx: None,
            m3_funcs: None,
        },
        trap_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

/// Commit M3-A.1 unit & negative tests for `RegionDefault::StridedSecretRanges`:
/// `stride = 64`, `num_ranges = 2`, `ranges = [8..24), [40..56)` on a 128-byte `BufferRw`.
/// 1. Positive: load public `[0..8)` -> store to `is_sink: true` (`PubUnknown`) passes, and
///    load secret `[8..16)` -> store to secret `[40..48)` passes.
/// 2. Negative: load secret `[8..16)` -> store to `is_sink: true` (`PubUnknown`) is rejected.
/// 3. Negative: load secret `[8..16)` -> store to public `[24..32)` is rejected.
/// 4. Interprocedural `CalleeRegionBind`: positive baselines `[24..32) -> PubUnknown` and
///    `[40..48) -> Secret` pass, while `[4..12) -> PubUnknown` (overlaps `[8..24)`) and
///    `[0..8) -> writable Secret` are both rejected.
#[test]
fn test_m1_strided_secret_ranges_enforces_field_secrecy_and_sinks() {
    let strided_default = RegionDefault::StridedSecretRanges {
        stride: 64,
        num_ranges: 2,
        ranges: SecRangeTable {
            r0: SecRange { start: 8, end: 24 },
            r1: SecRange { start: 40, end: 56 },
            ..SecRangeTable::EMPTY
        },
    };
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // --- Part A (Cases 1–3): Intra-procedural load/store and sink checks ---
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Const(8),            // 2
        SymNode::Var(1),              // 3: rcx (StridedSecretRanges [128])
        SymNode::Const(128),          // 4
        SymNode::Var(2),              // 5: rdx (PubUnknown sink [64])
        SymNode::Const(64),           // 6
    ];
    let block_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 7: rsp + 8
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 8: rcx + 8 (secret [8..16))
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 40,
            mask: u64::MAX,
        }, // 9: rcx + 40 (secret [40..48))
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 24,
            mask: u64::MAX,
        }, // 10: rcx + 24 (public [24..32))
        SymNode::Var(3), // 11: fresh public var from `[rcx + 0]`
    ];
    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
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
            default_class: strided_default,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 6,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 6 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 5,
            l2: 6,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 6,
        },
    ];
    let precond_steps = premise_steps(&preconds);

    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1); // rsp
    set_reg_w64(&mut entry_regs, 1, 3); // rcx
    set_reg_w64(&mut entry_regs, 2, 5); // rdx
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: 0,
    };

    let run_case =
        |code: &[u8], num_vars: u16, fresh_vars: &[FreshVarDecl], hints: &[InstCertHint]| {
            let blk = BlockCert {
                num_vars,
                num_entry_vars: 3,
                num_entry_assumptions: preconds.len() as u16,
                fresh_vars,
                entry_node_len: func_nodes.len() as u16,
                nodes: if fresh_vars.is_empty() {
                    &block_nodes[..11]
                } else {
                    &block_nodes
                },
                assumptions: &preconds,
                entry_core,
                entry_overrides: &[],
                steps: &precond_steps,
                inst_hints: hints,
                term: BlockTermCert::Ret {
                    use_alt_exit: false,
                    rsp_hint: PubOpHint {
                        node: 1,
                        eq_step: None,
                    },
                    ret_mem: ret_mem_cert(1),
                    ret_val_eq_step: None,
                    new_rsp_raw_node: 7,
                    new_rsp_node: 7,
                    new_rsp_eq_step: None,
                    exit_extra_var_subst: &[],
                    exit_extra_node_map: &[],
                    exit_postcond_proofs: &[],
                    exit_reg_eq_steps: &reg_eq,
                    exit_flag_eq_steps: [None; 8],
                    exit_ov_eq_steps: &[],
                },
            };
            let blocks = [blk];
            let func = FuncCert {
                entry_rip: CODE_BASE,
                expected_irq_rip: None,
                isr_frame_region: None,
                num_func_vars: 3,
                num_exit_vars: 3,
                entry_func_node_len: func_nodes.len() as u16,
                ret_addr_node: 0,
                func_nodes: &func_nodes,
                preconditions: &preconds,
                precond_steps: &precond_steps,
                postconditions: &[],
                regions: &regions,
                region_invs: &[],
                entry_core,
                entry_overrides: &[],
                exit_core,
                exit_overrides: &[],
                alt_exit: None,
                uses_simd: false,
                block_entry_ymms: &[],
                exit_ymm: None,
                blocks: &blocks,
            };
            let funcs = [func];
            check_m1_cert_bundle(
                &CertBundle {
                    funcs: &funcs,
                    irq_cert_idx: None,
                    m3_funcs: None,
                },
                code,
                CODE_BASE,
                &rdata,
                RDATA_BASE,
                SENTINEL_RIP,
            )
        };

    let mk_mem = |addr_node: u16, region_idx: u8, const_off: u32, load_pub_node: Option<u16>| {
        MemAccessCert {
            base_node: Some(if region_idx == 1 { 3 } else { 5 }),
            index_node: None,
            raw_addr_node: addr_node,
            addr_node,
            addr_eq_step: None,
            region_idx,
            const_off: Some(const_off),
            off_node: 0,
            off_add_node: addr_node,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        }
    };

    // 1a. Positive: mov rax, [rcx + 0]; mov [rdx + 0], rax; ret (public [0..8) -> sink)
    let code_pub_to_sink: &[u8] = &[0x48, 0x8b, 0x01, 0x48, 0x89, 0x02, 0xc3];
    let mut h_ld_pub = empty_hint();
    h_ld_pub.mem_src = Some(mk_mem(3, 1, 0, Some(11)));
    let mut h_st_sink = empty_hint();
    h_st_sink.mem_dst = Some(mk_mem(5, 2, 0, None));
    assert!(run_case(
        code_pub_to_sink,
        4,
        &[FreshVarDecl::Unconstrained],
        &[h_ld_pub, h_st_sink],
    ));

    // 1b. Positive: mov rax, [rcx + 8]; mov [rcx + 40], rax; ret (secret [8..16) -> secret [40..48))
    let code_sec_to_sec: &[u8] = &[0x48, 0x8b, 0x41, 0x08, 0x48, 0x89, 0x41, 0x28, 0xc3];
    let mut h_ld_sec = empty_hint();
    h_ld_sec.mem_src = Some(mk_mem(8, 1, 8, None));
    let mut h_st_sec = empty_hint();
    h_st_sec.mem_dst = Some(mk_mem(9, 1, 40, None));
    assert!(run_case(code_sec_to_sec, 3, &[], &[h_ld_sec, h_st_sec]));

    // 2. Negative: mov rax, [rcx + 8]; mov [rdx + 0], rax; ret (secret [8..16) -> is_sink: true)
    let code_sec_to_sink: &[u8] = &[0x48, 0x8b, 0x41, 0x08, 0x48, 0x89, 0x02, 0xc3];
    assert!(!run_case(code_sec_to_sink, 3, &[], &[h_ld_sec, h_st_sink]));
    let mut h_ld_sec_bad_pub = empty_hint();
    h_ld_sec_bad_pub.mem_src = Some(mk_mem(8, 1, 8, Some(11)));
    assert!(!run_case(
        code_sec_to_sink,
        4,
        &[FreshVarDecl::Unconstrained],
        &[h_ld_sec_bad_pub, h_st_sink],
    ));

    // 3. Negative: mov rax, [rcx + 8]; mov [rcx + 24], rax; ret (secret [8..16) -> public [24..32))
    let code_sec_to_pub: &[u8] = &[0x48, 0x8b, 0x41, 0x08, 0x48, 0x89, 0x41, 0x18, 0xc3];
    let mut h_st_pub = empty_hint();
    h_st_pub.mem_dst = Some(mk_mem(10, 1, 24, None));
    assert!(!run_case(code_sec_to_pub, 3, &[], &[h_ld_sec, h_st_pub]));

    // --- Part B (Case 4): Interprocedural CallCert + CalleeRegionBind ---
    // Caller @ CODE_BASE: `call +2; jmp -2` (`e8 02 00 00 00 eb fe`)
    // Callee @ CODE_BASE + 7: `ret` (`c3`)
    let call_code: &[u8] = &[0xe8, 0x02, 0x00, 0x00, 0x00, 0xeb, 0xfe, 0xc3];
    let call_fallthrough = CODE_BASE + 5;
    let callee_rip = CODE_BASE + 7;

    let run_call_bind_case = |sub_off: u32, callee_buf_default: RegionDefault| {
        let caller_fn_nodes = [
            SymNode::Const(SENTINEL_RIP), // 0
            SymNode::Var(0),              // 1: stk_base (`StackFrame [8]`)
            SymNode::Const(8),            // 2: len 8
            SymNode::Var(1),              // 3: rcx (`StridedSecretRanges [128]`)
            SymNode::Const(128),          // 4: len 128
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 1,
                b: 2,
                cf_in: AbsFlagPub::Const(false),
            }, // 5: caller entry RSP = stk_base + 8
            SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: 5,
                b: 2,
                cf_in: AbsFlagPub::Const(false),
            }, // 6: new_rsp_raw = (stk_base + 8) - 8
            SymNode::Const(call_fallthrough), // 7: ret addr const
            SymNode::Const(sub_off as u64), // 8: sub_off
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 3,
                b: 8,
                cf_in: AbsFlagPub::Const(false),
            }, // 9: callee_buf_base = rcx + sub_off
            SymNode::Const(0),            // 10: zero
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 8,
                b: 2,
                cf_in: AbsFlagPub::Const(false),
            }, // 11: sub_off + 8
            SymNode::Const((sub_off as u64) + 8), // 12: constant sub_off + 8
        ];
        let caller_preconds = [
            Constraint::RegionValid { base: 1, len: 2 },
            Constraint::RegionValid { base: 3, len: 4 },
            Constraint::Disjoint {
                b1: 1,
                l1: 2,
                b2: 3,
                l2: 4,
            },
        ];
        let mut caller_steps_arr = [
            VerifiedStep {
                out: caller_preconds[0],
                rule: ProofRule::Premise { idx: 0 },
            },
            VerifiedStep {
                out: caller_preconds[1],
                rule: ProofRule::Premise { idx: 1 },
            },
            VerifiedStep {
                out: caller_preconds[2],
                rule: ProofRule::Premise { idx: 2 },
            },
            // 3: new_rsp_raw == stk_base (`(x + y) - y == x`)
            VerifiedStep {
                out: Constraint::Eq { a: 6, b: 1 },
                rule: ProofRule::RingAddrId { aux_node: None },
            },
            // 4: EqRefl on callee_buf_base (node 9)
            VerifiedStep {
                out: Constraint::Eq { a: 9, b: 9 },
                rule: ProofRule::EqRefl,
            },
            // 5: sub_off + 8 == Const(sub_off + 8)
            VerifiedStep {
                out: Constraint::Eq { a: 11, b: 12 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
            // 6: NoOverflowAdd(Const(sub_off), Const(8))
            VerifiedStep {
                out: Constraint::NoOverflowAdd { a: 8, b: 2 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
            // 7: Ule(Const(sub_off) + Const(8), Const(128))
            VerifiedStep {
                out: Constraint::Ule { a: 11, b: 4 },
                rule: ProofRule::EvalConst {
                    eq1: Some(5),
                    eq2: None,
                    eq3: None,
                },
            },
            // 8: Ult(Const(0), Const(8))
            VerifiedStep {
                out: Constraint::Ult { a: 10, b: 2 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
            // 9: RegionValid(callee_buf_base, 8)
            VerifiedStep {
                out: Constraint::RegionValid { base: 9, len: 2 },
                rule: ProofRule::OverflowAndRegion {
                    p1: 1,
                    p2: Some(6),
                    p3: Some(7),
                    p4: Some(8),
                },
            },
            // 10: Disjoint(rcx, 128, stk_base, 8)
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 3,
                    l1: 4,
                    b2: 1,
                    l2: 2,
                },
                rule: ProofRule::DisjointRule {
                    p1: 2,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            },
            // 11: Disjoint(callee_buf_base, 8, stk_base, 8)
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 9,
                    l1: 2,
                    b2: 1,
                    l2: 2,
                },
                rule: ProofRule::DisjointRule {
                    p1: 10,
                    p2: Some(1),
                    p3: Some(4),
                    p4: Some(6),
                    p5: Some(7),
                },
            },
            // 12: Disjoint(stk_base, 8, callee_buf_base, 8)
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 1,
                    l1: 2,
                    b2: 9,
                    l2: 2,
                },
                rule: ProofRule::DisjointRule {
                    p1: 11,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            },
            // 13: Optional `callee_buf_base == rcx` when `sub_off == 0`
            VerifiedStep {
                out: Constraint::Eq { a: 9, b: 9 },
                rule: ProofRule::EqRefl,
            },
        ];
        let sub_zero_eq_step = if sub_off == 0 {
            caller_steps_arr[13] = VerifiedStep {
                out: Constraint::Eq { a: 9, b: 3 },
                rule: ProofRule::RingAddrId { aux_node: None },
            };
            Some(13)
        } else {
            None
        };
        let caller_steps: &[VerifiedStep] = if sub_off == 0 {
            &caller_steps_arr
        } else {
            &caller_steps_arr[..13]
        };
        let caller_regions = [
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
                default_class: strided_default,
                is_sink: false,
                is_dma: false,
            },
        ];
        let mut caller_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut caller_regs, 4, 5); // rsp = stk_base + 8
        set_reg_w64(&mut caller_regs, 1, 3); // rcx
        let caller_entry_core = SymCoreState {
            regs: caller_regs,
            flags: default_sym_flags(),
            rip: CODE_BASE,
        };
        let b1_core = SymCoreState {
            regs: [AbsByte::Secret; 128],
            flags: default_sym_flags(),
            rip: call_fallthrough,
        };
        let caller_nm: [u16; 13] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
        let ret_edge = EdgeCert {
            target_block: 1,
            var_subst: &[1, 3],
            node_map: &caller_nm,
            edge_hyps: &caller_preconds,
            edge_hyp_sources: &[Some(0), Some(1), Some(2)],
            edge_steps: &caller_steps[..3],
            assumption_proofs: &[0, 1, 2],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let push_mem = MemAccessCert {
            base_node: Some(1),
            index_node: None,
            raw_addr_node: 1,
            addr_node: 1,
            addr_eq_step: None,
            region_idx: 0,
            const_off: Some(0),
            off_node: 0,
            off_add_node: 1,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: None,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        };
        // Embed callee nodes into caller nodes:
        // callee: 0: Const(fallthrough) -> 7, 1: Var(0) -> 1, 2: Const(8) -> 2, 3: Var(1) -> 9
        let callee_var_subst = [1u16, 9u16];
        let callee_node_map = [7u16, 1u16, 2u16, 9u16];
        let callee_precond_proofs = [0u16, 9u16, 12u16];
        let callee_binds = [
            CalleeRegionBind {
                caller_region_idx: 0,
                const_sub_off: Some(0),
                sub_off_node: None,
                sub_base_add_node: 1,
                base_eq_step: None,
                sub_end_add_node: 0,
                end_no_ovf_step: None,
                end_bound_step: None,
                sub_stride_slot: None,
            },
            CalleeRegionBind {
                caller_region_idx: 1,
                const_sub_off: Some(sub_off),
                sub_off_node: None,
                sub_base_add_node: 9,
                base_eq_step: sub_zero_eq_step,
                sub_end_add_node: 0,
                end_no_ovf_step: None,
                end_bound_step: None,
                sub_stride_slot: None,
            },
        ];
        let caller_b0 = BlockCert {
            num_vars: 2,
            num_entry_vars: 2,
            num_entry_assumptions: caller_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: caller_fn_nodes.len() as u16,
            nodes: &caller_fn_nodes,
            assumptions: &caller_preconds,
            entry_core: caller_entry_core,
            entry_overrides: &[],
            steps: caller_steps,
            inst_hints: &[],
            term: BlockTermCert::Call(CallCert {
                callee_idx: 1,
                rsp_hint: PubOpHint {
                    node: 5,
                    eq_step: None,
                },
                new_rsp_raw_node: 6,
                new_rsp_node: 1,
                new_rsp_eq_step: Some(3),
                push_mem,
                ret_addr_const_node: 7,
                ret_addr_eq_step: None,
                callee_var_subst: &callee_var_subst,
                callee_node_map: &callee_node_map,
                callee_precond_proofs: &callee_precond_proofs,
                entry_reg_eq_steps: &reg_eq,
                entry_flag_eq_steps: [None; 8],
                entry_ov_eq_steps: &[],
                region_binds: &callee_binds,
                exit_mem_transfers: &[],
                callee_exit_var_nodes: &[],
                callee_exit_node_map: &[],
                ret_edge,
                alt_ret: None,
            }),
        };
        let caller_b1 = BlockCert {
            num_vars: 2,
            num_entry_vars: 2,
            num_entry_assumptions: caller_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: caller_fn_nodes.len() as u16,
            nodes: &caller_fn_nodes,
            assumptions: &caller_preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &caller_steps[..3],
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: ret_edge },
        };
        let caller_blocks = [caller_b0, caller_b1];
        let caller_func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 2,
            num_exit_vars: 2,
            entry_func_node_len: caller_fn_nodes.len() as u16,
            ret_addr_node: 0,
            func_nodes: &caller_fn_nodes,
            preconditions: &caller_preconds,
            precond_steps: caller_steps,
            postconditions: &[],
            regions: &caller_regions,
            region_invs: &[],
            entry_core: caller_entry_core,
            entry_overrides: &[],
            exit_core: b1_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &caller_blocks,
        };

        let cal_fn_nodes = [
            SymNode::Const(call_fallthrough), // 0: ret_addr_node
            SymNode::Var(0),                  // 1: stk_ret_base
            SymNode::Const(8),                // 2: len 8
            SymNode::Var(1),                  // 3: callee_buf_base
        ];
        let cal_blk_nodes = [
            cal_fn_nodes[0],
            cal_fn_nodes[1],
            cal_fn_nodes[2],
            cal_fn_nodes[3],
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 4: rsp + 8 after ret
        ];
        let cal_regions = [
            MemRegionSpec {
                kind: RegionKind::StackRetAddr { ret_node: 0 },
                base_node: 1,
                len_node: 2,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: 3,
                len_node: 2,
                default_class: callee_buf_default,
                is_sink: false,
                is_dma: false,
            },
        ];
        let cal_preconds = [
            Constraint::RegionValid { base: 1, len: 2 },
            Constraint::RegionValid { base: 3, len: 2 },
            Constraint::Disjoint {
                b1: 1,
                l1: 2,
                b2: 3,
                l2: 2,
            },
        ];
        let cal_precond_steps = premise_steps(&cal_preconds);
        let mut cal_entry_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut cal_entry_regs, 4, 1); // rsp = stk_ret_base
        let cal_entry_core = SymCoreState {
            regs: cal_entry_regs,
            flags: default_sym_flags(),
            rip: callee_rip,
        };
        let cal_exit_core = SymCoreState {
            regs: [AbsByte::Secret; 128],
            flags: default_sym_flags(),
            rip: 0,
        };
        let cal_b0 = BlockCert {
            num_vars: 2,
            num_entry_vars: 2,
            num_entry_assumptions: cal_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: cal_fn_nodes.len() as u16,
            nodes: &cal_blk_nodes,
            assumptions: &cal_preconds,
            entry_core: cal_entry_core,
            entry_overrides: &[],
            steps: &cal_precond_steps,
            inst_hints: &[],
            term: BlockTermCert::Ret {
                use_alt_exit: false,
                rsp_hint: PubOpHint {
                    node: 1,
                    eq_step: None,
                },
                ret_mem: ret_mem_cert(1),
                ret_val_eq_step: None,
                new_rsp_raw_node: 4,
                new_rsp_node: 4,
                new_rsp_eq_step: None,
                exit_extra_var_subst: &[],
                exit_extra_node_map: &[],
                exit_postcond_proofs: &[],
                exit_reg_eq_steps: &reg_eq,
                exit_flag_eq_steps: [None; 8],
                exit_ov_eq_steps: &[],
            },
        };
        let cal_blocks = [cal_b0];
        let cal_func = FuncCert {
            entry_rip: callee_rip,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 2,
            num_exit_vars: 2,
            entry_func_node_len: cal_fn_nodes.len() as u16,
            ret_addr_node: 0,
            func_nodes: &cal_fn_nodes,
            preconditions: &cal_preconds,
            precond_steps: &cal_precond_steps,
            postconditions: &[],
            regions: &cal_regions,
            region_invs: &[],
            entry_core: cal_entry_core,
            entry_overrides: &[],
            exit_core: cal_exit_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &cal_blocks,
        };
        let funcs = [caller_func, cal_func];
        check_m1_cert_bundle(
            &CertBundle {
                funcs: &funcs,
                irq_cert_idx: None,
                m3_funcs: None,
            },
            call_code,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
            SENTINEL_RIP,
        )
    };

    // Positive baselines confirming CallCert wiring is valid before testing negatives:
    assert!(run_call_bind_case(24, RegionDefault::PubUnknown));
    assert!(run_call_bind_case(40, RegionDefault::Secret));
    assert!(run_call_bind_case(0, RegionDefault::PubUnknown));

    // 4a. Negative: caller subslice `[4..12)` overlaps secret range `[8..24)` -> callee `PubUnknown` rejected!
    assert!(!run_call_bind_case(4, RegionDefault::PubUnknown));

    // 4b. Negative: caller public field `[0..8)` -> writable callee `BufferRw` `Secret` rejected!
    assert!(!run_call_bind_case(0, RegionDefault::Secret));
}

#[test]
fn cmpxchg_w32_reg_mismatch_preserves_dst_upper_and_loads_eax() {
    // `0f b1 d1` (`cmpxchg ecx, edx`) followed by `c3` (`ret`).
    let code: &[u8] = &[0x0f, 0xb1, 0xd1, 0xc3];
    assert_eq!(
        decode_x86_64(code, 0, CODE_BASE),
        Some((
            X86Inst::Cmpxchg {
                width: Width::W32,
                has_rex: true,
                dst: crate::isa::model::RegOrMem::Reg(1),
                src_reg: 2,
            },
            3
        ))
    );

    let rdata = [0u8; 16];
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0), // rsp
        SymNode::Const(8),
        SymNode::Const(0x1111_1111), // eax
        SymNode::Const(0x2222_2222), // ecx
    ];
    let regions = [MemRegionSpec {
        kind: RegionKind::StackRetAddr { ret_node: 0 },
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let preconds = [Constraint::RegionValid { base: 1, len: 2 }];
    let precond_steps = premise_steps(&preconds);
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1); // RSP
    set_reg_const_u64(&mut entry_regs, 0, 0xaaaa_aaaa_1111_1111); // RAX (EAX != ECX)
    set_reg_const_u64(&mut entry_regs, 1, 0xdead_beef_2222_2222); // RCX
    // Pick EDX == ECX (low 32 bits) with distinct upper 32 bits: on real Intel/AMD silicon
    // and QEMU TCG, `eq` zero-extends RCX[63:32] to 0 while `ne` leaves RCX untouched
    // (`0xdead_beef_2222_2222`), so the path-merged post-state must pin RCX[31:0] == 0x2222_2222
    // and keep RCX[63:32] Secret (rejecting both 0x0000_0000 and 0xdead_beef upper halves).
    set_reg_const_u64(&mut entry_regs, 2, 0x3333_3333_2222_2222); // RDX

    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let b0_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];
    let mut h0 = empty_hint();
    h0.op1_pub = Some(PubOpHint {
        node: 3,
        eq_step: None,
    });
    h0.op2_pub = Some(PubOpHint {
        node: 4,
        eq_step: None,
    });
    let b0_hints = [h0];
    let reg_eq = [None; 128];

    let check_exit_rcx = |expected_rcx: Option<u64>| {
        let mut exit_regs = [AbsByte::Secret; 128];
        // RAX is joined over `eq` (unchanged) and `ne` (zero-extended ECX), so keep it Secret
        // in the path-merged post-state; concrete `EAX <- ECX` and `RCX[63:32]` preservation
        // are proved by `lemma_cmpxchg_w32_reg_mismatch_preserves_dst_upper`.
        match expected_rcx {
            Some(v) => set_reg_const_u64(&mut exit_regs, 1, v),
            None => {
                // Pin only low 32 bits of RCX (`0x2222_2222`), leaving upper 32 bits Secret.
                for b in 0..4usize {
                    exit_regs[8 + b] = AbsByte::Const(0x22);
                }
            }
        }
        let exit_core = SymCoreState {
            regs: exit_regs,
            flags: default_sym_flags(),
            rip: 0,
        };
        let b0 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &b0_nodes,
            assumptions: &preconds,
            entry_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: &b0_hints,
            term: BlockTermCert::Ret {
                use_alt_exit: false,
                rsp_hint: PubOpHint {
                    node: 1,
                    eq_step: None,
                },
                ret_mem: ret_mem_cert(1),
                ret_val_eq_step: None,
                new_rsp_raw_node: 5,
                new_rsp_node: 5,
                new_rsp_eq_step: None,
                exit_extra_var_subst: &[],
                exit_extra_node_map: &[],
                exit_postcond_proofs: &[],
                exit_reg_eq_steps: &reg_eq,
                exit_flag_eq_steps: [None; 8],
                exit_ov_eq_steps: &[],
            },
        };
        let blocks = [b0];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 1,
            num_exit_vars: 1,
            entry_func_node_len: func_nodes.len() as u16,
            ret_addr_node: 0,
            func_nodes: &func_nodes,
            preconditions: &preconds,
            precond_steps: &precond_steps,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            entry_core,
            entry_overrides: &[],
            exit_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let funcs = [func];
        check_m1_cert_bundle(
            &CertBundle {
                funcs: &funcs,
                irq_cert_idx: None,
                m3_funcs: None,
            },
            code,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
            SENTINEL_RIP,
        )
    };

    // Claiming RCX was zero-extended to `0x0000_0000_2222_2222` on mismatch MUST be rejected!
    assert!(!check_exit_rcx(Some(0x0000_0000_2222_2222)));
    // Claiming RCX retained `0xdead_beef` on match MUST also be rejected!
    assert!(!check_exit_rcx(Some(0xdead_beef_2222_2222)));
    // Leaving RCX[63:32] Secret while pinning RCX[31:0] == 0x2222_2222 MUST be accepted.
    assert!(check_exit_rcx(None));
}

#[test]
fn simd_negative_gates_scalar_reject_zero_residue_xmm6_and_misaligned_vmovdqa() {
    use crate::isa::model::MemAddr;
    use crate::isa::simd::SimdInst;
    use crate::symbolic::simd::{
        check_node_aligned_exec, check_simd_ret_zero_residue, make_simd_entry_ymm,
        make_simd_exit_ymm, step_sym_simd_inst,
    };
    use crate::symbolic::step::StepBlockCtx;

    // (a) SIMD instruction inside a `uses_simd == false` scalar function is rejected fail-closed!
    {
        let rdata = [0u8; 16];
        let code: &[u8] = &[0xc5, 0xf8, 0x77, 0xc3]; // vzeroupper; ret
        let func_nodes = [
            SymNode::Const(SENTINEL_RIP), // 0
            SymNode::Var(0),              // 1: rsp
            SymNode::Const(8),            // 2
        ];
        let regions = [MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
            base_node: 1,
            len_node: 2,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        }];
        let preconds = [Constraint::RegionValid { base: 1, len: 2 }];
        let precond_steps = [VerifiedStep {
            rule: ProofRule::Premise { idx: 0 },
            out: preconds[0],
        }];
        let mut entry_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut entry_regs, 4, 1);
        let entry_core = SymCoreState {
            regs: entry_regs,
            flags: default_sym_flags(),
            rip: CODE_BASE,
        };
        let exit_core = SymCoreState {
            regs: entry_regs,
            flags: default_sym_flags(),
            rip: 0,
        };
        let hints = [empty_hint()];
        let reg_eq = [None; 128];
        let blk = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: 1,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &func_nodes,
            assumptions: &preconds,
            entry_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: &hints,
            term: BlockTermCert::Ret {
                use_alt_exit: false,
                rsp_hint: PubOpHint {
                    node: 1,
                    eq_step: None,
                },
                ret_mem: ret_mem_cert(1),
                ret_val_eq_step: None,
                new_rsp_raw_node: 0,
                new_rsp_node: 0,
                new_rsp_eq_step: None,
                exit_extra_var_subst: &[],
                exit_extra_node_map: &[],
                exit_postcond_proofs: &[],
                exit_reg_eq_steps: &reg_eq,
                exit_flag_eq_steps: [None; 8],
                exit_ov_eq_steps: &[],
            },
        };
        let blocks = [blk];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 1,
            num_exit_vars: 1,
            entry_func_node_len: func_nodes.len() as u16,
            ret_addr_node: 0,
            func_nodes: &func_nodes,
            preconditions: &preconds,
            precond_steps: &precond_steps,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            entry_core,
            entry_overrides: &[],
            exit_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let funcs = [func];
        assert!(!check_m1_cert_bundle(
            &CertBundle {
                funcs: &funcs,
                irq_cert_idx: None,
                m3_funcs: None,
            },
            code,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
            SENTINEL_RIP,
        ));
    }

    // (b) `uses_simd == true` leaf returning without zeroing YMM0 or without VZEROUPPER rejected!
    let clean = make_simd_exit_ymm();
    assert!(check_simd_ret_zero_residue(&clean));

    let mut dirty_ymm0 = clean;
    dirty_ymm0.bytes[0] = AbsByte::Secret;
    assert!(!check_simd_ret_zero_residue(&dirty_ymm0));

    let mut dirty_upper_ymm6 = clean;
    dirty_upper_ymm6.bytes[6 * 32 + 16] = AbsByte::Secret; // missing VZEROUPPER!
    assert!(!check_simd_ret_zero_residue(&dirty_upper_ymm6));

    // (c) `uses_simd == true` leaf clobbering XMM6[127:0] rejected!
    let mut clobbered_xmm6 = clean;
    clobbered_xmm6.bytes[6 * 32] = AbsByte::Const(0u8);
    assert!(!check_simd_ret_zero_residue(&clobbered_xmm6));

    // (d) Misaligned VMOVDQA (16 B & 32 B) rejected fail-closed while aligned accepted!
    let nodes = [
        SymNode::Const(0x1000_0000), // 0: 32-byte aligned
        SymNode::Const(0x1000_0008), // 1: misaligned for 16 B & 32 B
        SymNode::Const(0x1000_0010), // 2: 16-byte aligned, misaligned for 32 B
        SymNode::Const(64),          // 3: region length
    ];
    assert!(check_node_aligned_exec(&nodes, 0, &[], 0, 16, 4));
    assert!(check_node_aligned_exec(&nodes, 0, &[], 0, 32, 4));
    assert!(!check_node_aligned_exec(&nodes, 0, &[], 1, 16, 4));
    assert!(!check_node_aligned_exec(&nodes, 0, &[], 1, 32, 4));
    assert!(check_node_aligned_exec(&nodes, 0, &[], 2, 16, 4));
    assert!(!check_node_aligned_exec(&nodes, 0, &[], 2, 32, 4));

    let regions = [MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: 0,
        len_node: 3,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let bctx = StepBlockCtx {
        num_entry_vars: 0,
        fresh_vars: &[],
        region_invs: &[],
    };
    let rdata = [0u8; 16];
    let run_vmovdqa = |is_256: bool, disp: i64, off_node: u16, const_off: u32| -> bool {
        let mut regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut regs, 0, 0); // rax = base
        let mut core = SymCoreState {
            regs,
            flags: default_sym_flags(),
            rip: CODE_BASE,
        };
        let mut ymm = make_simd_entry_ymm();
        let mut ovs = [TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Secret,
        }; 8];
        let mut ov_len = 0usize;
        let mut h = empty_hint();
        h.mem_src = Some(MemAccessCert {
            base_node: Some(0),
            index_node: None,
            raw_addr_node: off_node,
            addr_node: off_node,
            addr_eq_step: None,
            region_idx: 0,
            const_off: Some(const_off),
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
        });
        let si = SimdInst::VmovdqaLoad {
            is_256,
            dst: 0,
            src: MemAddr {
                base: Some(0),
                index: None,
                disp,
                rip_rel: false,
            },
        };
        let mut cur_var: u16 = 0;
        step_sym_simd_inst(
            &nodes,
            0,
            &regions,
            &[],
            RDATA_BASE,
            &rdata,
            &mut core,
            &mut ymm,
            &mut ovs,
            &mut ov_len,
            bctx,
            &mut cur_var,
            si,
            4,
            &h,
        )
    };
    // Misaligned 16 B (disp=8) and misaligned 32 B (disp=16) MUST be rejected!
    assert!(!run_vmovdqa(false, 8, 1, 8));
    assert!(!run_vmovdqa(true, 16, 2, 16));
}

#[test]
fn test_simd_leaf_end_to_end_m1_bundle_and_negatives() {
    use crate::symbolic::simd::{make_simd_entry_ymm, make_simd_exit_ymm};

    // Valid AVX2 zero-residue leaf: `vpxor ymm0, ymm0, ymm0; vzeroupper; ret`
    let code: [u8; 8] = [0xC5, 0xFD, 0xEF, 0xC0, 0xC5, 0xF8, 0x77, 0xC3];
    let rdata = [0u8; 8];
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0), // stack base (RSP)
        SymNode::Const(8),
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // post-ret RSP = base + 8
    ];
    let regions = [MemRegionSpec {
        kind: RegionKind::StackRetAddr { ret_node: 0 },
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let preconds = [Constraint::RegionValid { base: 1, len: 2 }];
    let precond_steps = [VerifiedStep {
        rule: ProofRule::Premise { idx: 0 },
        out: preconds[0],
    }];
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1);
    let mut exit_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut exit_regs, 4, 3);
    let mut flags = default_sym_flags();
    flags.if_flag = AbsFlag::Const(false);
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags,
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: exit_regs,
        flags,
        rip: 0,
    };
    let entry_ymm = make_simd_entry_ymm();
    let exit_ymm = make_simd_exit_ymm();
    let entry_ymms = [entry_ymm];
    let hints = [empty_hint(), empty_hint()];
    let reg_eq = [None; 128];
    let blk = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: 1,
        fresh_vars: &[],
        entry_node_len: func_nodes.len() as u16,
        nodes: &func_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 3,
            new_rsp_node: 3,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let blocks = [blk];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: true,
        block_entry_ymms: &entry_ymms,
        exit_ymm: Some(exit_ymm),
        blocks: &blocks,
    };
    let funcs = [func];
    let ok_bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };

    // Positive: wait — `vpxor ymm0, ymm0, ymm0` leaves `YMM1..5` dirty (`Secret`) unless zeroed!
    // Verify that `check_m1_cert_bundle` REJECTS leaving `YMM1..5` unzeroed!
    assert!(!check_m1_cert_bundle(
        &ok_bundle,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Full zero-residue AVX2 leaf: `vzeroall; ret` (`C5 FC 77 C3`) would clobber XMM6..15,
    // so use `vpxor ymm0..5; vzeroupper; ret` — 6 x 4 B + 3 B + 1 B = 28 B!
    let full_code: [u8; 28] = [
        0xC5, 0xFD, 0xEF, 0xC0, // vpxor ymm0, ymm0, ymm0
        0xC5, 0xF5, 0xEF, 0xC9, // vpxor ymm1, ymm1, ymm1
        0xC5, 0xED, 0xEF, 0xD2, // vpxor ymm2, ymm2, ymm2
        0xC5, 0xE5, 0xEF, 0xDB, // vpxor ymm3, ymm3, ymm3
        0xC5, 0xDD, 0xEF, 0xE4, // vpxor ymm4, ymm4, ymm4
        0xC5, 0xD5, 0xEF, 0xED, // vpxor ymm5, ymm5, ymm5
        0xC5, 0xF8, 0x77, // vzeroupper
        0xC3, // ret
    ];
    let full_hints = [empty_hint(); 7];
    let full_blk = BlockCert {
        inst_hints: &full_hints,
        ..blk
    };
    let full_blocks = [full_blk];
    let full_func = FuncCert {
        blocks: &full_blocks,
        ..func
    };
    let full_funcs = [full_func];
    let full_bundle = CertBundle {
        funcs: &full_funcs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    assert!(check_m1_cert_bundle(
        &full_bundle,
        &full_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 1: drop `vzeroupper` (replace with 3x `nop` 0x90) -> upper halves of YMM6..15 remain Secret -> REJECTED!
    let mut no_vzu_code = full_code;
    no_vzu_code[24] = 0x90;
    no_vzu_code[25] = 0x90;
    no_vzu_code[26] = 0x90;
    assert!(!check_m1_cert_bundle(
        &full_bundle,
        &no_vzu_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 2: clobber XMM6[127:0] (replace `vpxor ymm5` with `vpxor ymm6, ymm6, ymm6`: `C5 CD EF F6`) -> REJECTED!
    let mut clob_code = full_code;
    clob_code[20] = 0xC5;
    clob_code[21] = 0xCD;
    clob_code[22] = 0xEF;
    clob_code[23] = 0xF6;
    assert!(!check_m1_cert_bundle(
        &full_bundle,
        &clob_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 3: mark SIMD leaf as `uses_simd: false` -> REJECTED!
    let scalar_marked = FuncCert {
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        ..full_func
    };
    let scalar_funcs = [scalar_marked];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &scalar_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        &full_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // Negative 4: dynamic OOB vector load `vmovdqu ymm0, [rcx]` with buffer len 16 < 32 -> REJECTED!
    let oob_code: [u8; 32] = [
        0xC5, 0xFE, 0x6F, 0x01, // vmovdqu ymm0, [rcx]
        0xC5, 0xFD, 0xEF, 0xC0, 0xC5, 0xF5, 0xEF, 0xC9, 0xC5, 0xED, 0xEF, 0xD2, 0xC5, 0xE5, 0xEF,
        0xDB, 0xC5, 0xDD, 0xEF, 0xE4, 0xC5, 0xD5, 0xEF, 0xED, 0xC5, 0xF8, 0x77, 0xC3,
    ];
    let oob_fn_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Var(0),
        SymNode::Const(8),
        SymNode::Var(1),
        SymNode::Const(16), // only 16 B, smaller than 32 B vector load!
    ];
    let oob_regions = [
        regions[0],
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 3,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
    ];
    let oob_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
    ];
    let oob_steps = [
        VerifiedStep {
            rule: ProofRule::Premise { idx: 0 },
            out: oob_preconds[0],
        },
        VerifiedStep {
            rule: ProofRule::Premise { idx: 1 },
            out: oob_preconds[1],
        },
        VerifiedStep {
            rule: ProofRule::Premise { idx: 2 },
            out: oob_preconds[2],
        },
    ];
    let mut oob_entry_regs = entry_regs;
    set_reg_w64(&mut oob_entry_regs, 1, 3); // RCX = buf base
    let mut h_load = empty_hint();
    h_load.mem_src = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(0),
        off_node: 0,
        off_add_node: 3,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let oob_hints = [
        h_load,
        empty_hint(),
        empty_hint(),
        empty_hint(),
        empty_hint(),
        empty_hint(),
        empty_hint(),
        empty_hint(),
    ];
    let oob_blk = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        num_entry_assumptions: 3,
        entry_node_len: oob_fn_nodes.len() as u16,
        nodes: &oob_fn_nodes,
        assumptions: &oob_preconds,
        entry_core: SymCoreState {
            regs: oob_entry_regs,
            ..entry_core
        },
        steps: &oob_steps,
        inst_hints: &oob_hints,
        ..blk
    };
    let oob_blocks = [oob_blk];
    let oob_func = FuncCert {
        num_func_vars: 2,
        num_exit_vars: 2,
        entry_func_node_len: oob_fn_nodes.len() as u16,
        func_nodes: &oob_fn_nodes,
        preconditions: &oob_preconds,
        precond_steps: &oob_steps,
        regions: &oob_regions,
        entry_core: SymCoreState {
            regs: oob_entry_regs,
            ..entry_core
        },
        exit_core: SymCoreState {
            regs: oob_entry_regs,
            ..exit_core
        },
        blocks: &oob_blocks,
        ..func
    };
    let oob_funcs = [oob_func];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &oob_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        &oob_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}

#[test]
fn test_stack_arg_ro_dma_load_succeeds_store_and_sink_rejected() {
    use crate::symbolic::domain::check_region_wf;

    // 1. Direct `check_region_wf` checks for `StackArgRo + is_dma`.
    let ro_dma_ok = MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: 3,
        len_node: 4,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: true,
    };
    assert!(check_region_wf(ro_dma_ok, 5));
    // `is_sink: true` on `StackArgRo` MUST remain rejected (with or without `is_dma`).
    assert!(!check_region_wf(
        MemRegionSpec {
            is_sink: true,
            ..ro_dma_ok
        },
        5
    ));
    assert!(!check_region_wf(
        MemRegionSpec {
            is_sink: true,
            is_dma: false,
            ..ro_dma_ok
        },
        5
    ));
    // `is_dma: true` with `Secret` default class MUST remain rejected.
    assert!(!check_region_wf(
        MemRegionSpec {
            default_class: RegionDefault::Secret,
            ..ro_dma_ok
        },
        5
    ));
    // `PublicRo` with `is_dma: true` MUST remain rejected.
    assert!(!check_region_wf(
        MemRegionSpec {
            kind: RegionKind::PublicRo,
            ..ro_dma_ok
        },
        5
    ));

    // 2. Positive end-to-end M1 cert: load from `StackArgRo + is_dma + PubUnknown`
    //    (`mov rax, [rcx]; ret`) succeeds and yields a fresh unconstrained public value.
    let load_code: [u8; 4] = [0x48, 0x8b, 0x01, 0xc3];
    let rdata = [0u8; 16];
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Const(8),            // 2: ret slot len
        SymNode::Var(1),              // 3: rcx (StackArgRo + is_dma)
        SymNode::Const(64),           // 4: len
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 5: rsp + 8
    ];
    let block_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        SymNode::Var(2), // 6: fresh unconstrained public load result
    ];
    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 0 },
            base_node: 1,
            len_node: 2,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        ro_dma_ok,
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 1); // rsp
    set_reg_w64(&mut entry_regs, 1, 3); // rcx
    let mut exit_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut exit_regs, 4, 5); // rsp + 8
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: exit_regs,
        flags: default_sym_flags(),
        rip: 0,
    };
    let mut h_load = empty_hint();
    h_load.mem_src = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(0),
        off_node: 0,
        off_add_node: 3,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: Some(6),
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let load_hints = [h_load];
    let fresh = [FreshVarDecl::Unconstrained];
    let reg_eq = [None; 128];
    let load_blk = BlockCert {
        num_vars: 3,
        num_entry_vars: 2,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &fresh,
        entry_node_len: func_nodes.len() as u16,
        nodes: &block_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &load_hints,
        term: BlockTermCert::Ret {
            use_alt_exit: false,
            rsp_hint: PubOpHint {
                node: 1,
                eq_step: None,
            },
            ret_mem: ret_mem_cert(1),
            ret_val_eq_step: None,
            new_rsp_raw_node: 5,
            new_rsp_node: 5,
            new_rsp_eq_step: None,
            exit_extra_var_subst: &[],
            exit_extra_node_map: &[],
            exit_postcond_proofs: &[],
            exit_reg_eq_steps: &reg_eq,
            exit_flag_eq_steps: [None; 8],
            exit_ov_eq_steps: &[],
        },
    };
    let load_blocks = [load_blk];
    let load_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 2,
        num_exit_vars: 2,
        entry_func_node_len: func_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &func_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &load_blocks,
    };
    let load_funcs = [load_func];
    assert!(check_m1_cert_bundle(
        &CertBundle {
            funcs: &load_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        &load_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 3. Negative: store to `StackArgRo + is_dma` (`mov [rcx], rax; ret`) MUST be rejected!
    let store_code: [u8; 4] = [0x48, 0x89, 0x01, 0xc3];
    let mut store_entry_regs = entry_regs;
    set_reg_const_u64(&mut store_entry_regs, 0, 0x1234);
    let store_entry_core = SymCoreState {
        regs: store_entry_regs,
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    let mut h_store = empty_hint();
    h_store.mem_dst = Some(MemAccessCert {
        base_node: Some(3),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 1,
        const_off: Some(0),
        off_node: 0,
        off_add_node: 3,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let store_hints = [h_store];
    let store_blk = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        fresh_vars: &[],
        nodes: &func_nodes,
        entry_core: store_entry_core,
        inst_hints: &store_hints,
        ..load_blk
    };
    let store_blocks = [store_blk];
    let store_func = FuncCert {
        entry_core: store_entry_core,
        blocks: &store_blocks,
        ..load_func
    };
    let store_funcs = [store_func];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &store_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        &store_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));

    // 4. Negative: `StackArgRo` with `is_sink: true` MUST be rejected in `check_m1_cert_bundle`.
    let sink_regions = [
        regions[0],
        MemRegionSpec {
            is_sink: true,
            ..ro_dma_ok
        },
    ];
    let sink_func = FuncCert {
        regions: &sink_regions,
        ..load_func
    };
    let sink_funcs = [sink_func];
    assert!(!check_m1_cert_bundle(
        &CertBundle {
            funcs: &sink_funcs,
            irq_cert_idx: None,
            m3_funcs: None,
        },
        &load_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
        SENTINEL_RIP,
    ));
}
