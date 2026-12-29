use super::{ARENA_BASE, STACK_BASE};
use super::{CODE_BASE, RDATA_BASE, SENTINEL_RIP};
use crate::concrete::verifier::{
    CachedCallSite, MemLayout, NamedReleaseSpec, RelCpu, init_ms_x64_nonvolatile_params,
    verify_function_ct_with_release, word_from_public_exec, write_mem_rel_exec, write_reg_rel_exec,
};
use crate::isa::decoder::decode_x86_64;
use crate::isa::model::{AluOp, Width, X86Inst};
use crate::isa::model::{CtViolationKind, RelFlags, SecBit, SecByte};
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

#[test]
fn test_m3_step_releases_and_pub_mem_ranges() {
    use crate::isa::model::{
        MemAddr, Operand, RegOrMem, ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat,
    };
    use crate::symbolic::cert::{
        M3EdgeRangeMap, M3InstCert, MAX_PUB_RANGES, PubMemRange, PubRangeAccessCert,
        PubRangeSurviveCert, ReleaseWitness,
    };
    use crate::symbolic::domain::{MAX_BLOCK_NODES, compute_node_var_bounds_exec};
    use crate::symbolic::edge::check_m3_edge_ranges_exec;
    use crate::symbolic::release::{
        check_releases_at_rip_exec, filter_pub_ranges_after_secret_store_exec, step_m3_inst_exec,
    };
    use crate::symbolic::step::{MAX_OVERRIDES, SingleTracePromote, StepBlockCtx};

    let rdata = [0u8; 16];
    let dummy_pr = PubMemRange {
        region_idx: 0,
        off_node: 0,
        len_node: 0,
    };
    let dummy_ov = TrackedMemByte {
        region_idx: 0,
        off: 0,
        val: AbsByte::Const(0),
    };

    // --------------------------------------------------------------------
    // (a) `check_releases_at_rip_exec`: Reg + MemSlice positive & negative
    // --------------------------------------------------------------------
    let rip1 = CODE_BASE;
    let rip2 = CODE_BASE + 0x10;
    let a_nodes = [
        SymNode::Const(0),  // 0
        SymNode::Var(0),    // 1: buf base
        SymNode::Const(64), // 2: buf len
        SymNode::Const(8),  // 3: off 8
        SymNode::Const(16), // 4: len 16
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 1,
            b: 3,
            cf_in: AbsFlagPub::Const(false),
        }, // 5: base + 8
        SymNode::Const(64), // 6: oob len 64 (8 + 64 > 64)
        SymNode::Var(1),    // 7: fresh released reg var
    ];
    let mut a_vb = [0u16; MAX_BLOCK_NODES];
    assert!(compute_node_var_bounds_exec(&a_nodes, 2, &mut a_vb));
    let a_regions = [MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let a_fresh = [FreshVarDecl::Unconstrained];
    let a_bctx = StepBlockCtx {
        num_entry_vars: 1,
        fresh_vars: &a_fresh,
        region_invs: &[],
    };
    let a_rps = [
        ReleasePointSpec {
            id: ReleaseId::Rp1,
            rip: rip1,
            what: ReleaseWhat::Reg {
                reg: 0,
                width: Width::W64,
            },
        },
        ReleasePointSpec {
            id: ReleaseId::Rp2,
            rip: rip2,
            what: ReleaseWhat::MemSlice {
                ptr_src: ReleaseValSource::Reg {
                    reg: 7,
                    width: Width::W64,
                },
                len_src: ReleaseValSource::Const(16),
                max_len: 16,
            },
        },
    ];
    let w_reg = ReleaseWitness::Reg {
        rp_idx: 0,
        var_node: 7,
    };
    let w_mem = ReleaseWitness::MemSlice {
        rp_idx: 1,
        region_idx: 0,
        rsp_hint: None,
        ptr_node: 5,
        ptr_eq_step: None,
        ptr_slot_mem: None,
        off_node: 3,
        off_add_node: 5,
        off_eq_step: None,
        len_node: 4,
        len_eq_step: None,
        len_slot_mem: None,
        len_bound_step: None,
        end_add_node: 0,
        end_no_ovf_step: None,
        end_bound_step: None,
    };

    let mut a_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: rip1,
    };
    let mut a_prs = [dummy_pr; MAX_PUB_RANGES];
    let mut a_pr_len = 0usize;
    let mut a_cur_var = 1u16;
    assert!(check_releases_at_rip_exec(
        &a_nodes,
        2,
        &a_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut a_core,
        &[],
        0,
        &mut a_prs,
        &mut a_pr_len,
        a_bctx,
        &mut a_cur_var,
        &a_vb,
        &a_rps,
        &[w_reg],
    ));
    assert_eq!(a_cur_var, 2);
    assert_eq!(a_pr_len, 0);
    for b in 0..8 {
        assert_eq!(
            a_core.regs[b],
            AbsByte::PubExpr {
                node: 7,
                byte_idx: b as u8
            }
        );
    }

    // Advance to `rip2` with `rdi` (reg 7) holding `base + 8` (`node 5`).
    a_core.rip = rip2;
    set_reg_w64(&mut a_core.regs, 7, 5);
    assert!(check_releases_at_rip_exec(
        &a_nodes,
        2,
        &a_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut a_core,
        &[],
        0,
        &mut a_prs,
        &mut a_pr_len,
        a_bctx,
        &mut a_cur_var,
        &a_vb,
        &a_rps,
        &[w_mem],
    ));
    assert_eq!(a_pr_len, 1);
    assert_eq!(
        a_prs[0],
        PubMemRange {
            region_idx: 0,
            off_node: 3,
            len_node: 4,
        }
    );

    // Negative (a1): missing witness at matching `rip1`.
    let mut a_bad_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: rip1,
    };
    let mut a_bad_prs = [dummy_pr; MAX_PUB_RANGES];
    let mut a_bad_pr_len = 0usize;
    let mut a_bad_cv = 1u16;
    assert!(!check_releases_at_rip_exec(
        &a_nodes,
        2,
        &a_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut a_bad_core,
        &[],
        0,
        &mut a_bad_prs,
        &mut a_bad_pr_len,
        a_bctx,
        &mut a_bad_cv,
        &a_vb,
        &a_rps,
        &[],
    ));

    // Negative (a2): mismatched `rp_idx` at `rip1` & extra witness at non-matching RIP.
    a_bad_core.rip = rip1;
    a_bad_cv = 1;
    assert!(!check_releases_at_rip_exec(
        &a_nodes,
        2,
        &a_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut a_bad_core,
        &[],
        0,
        &mut a_bad_prs,
        &mut a_bad_pr_len,
        a_bctx,
        &mut a_bad_cv,
        &a_vb,
        &a_rps,
        &[ReleaseWitness::Reg {
            rp_idx: 1,
            var_node: 7
        }],
    ));
    a_bad_core.rip = CODE_BASE + 0x30;
    a_bad_cv = 1;
    assert!(!check_releases_at_rip_exec(
        &a_nodes,
        2,
        &a_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut a_bad_core,
        &[],
        0,
        &mut a_bad_prs,
        &mut a_bad_pr_len,
        a_bctx,
        &mut a_bad_cv,
        &a_vb,
        &a_rps,
        &[w_reg],
    ));

    // Negative (a3): OOB `MemSlice` (`off 8 + len 64 > region.len 64`).
    let a_rps_oob = [ReleasePointSpec {
        id: ReleaseId::Rp2,
        rip: rip2,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: 7,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Const(64),
            max_len: 64,
        },
    }];
    let w_mem_oob = ReleaseWitness::MemSlice {
        rp_idx: 0,
        region_idx: 0,
        rsp_hint: None,
        ptr_node: 5,
        ptr_eq_step: None,
        ptr_slot_mem: None,
        off_node: 3,
        off_add_node: 5,
        off_eq_step: None,
        len_node: 6,
        len_eq_step: None,
        len_slot_mem: None,
        len_bound_step: None,
        end_add_node: 0,
        end_no_ovf_step: None,
        end_bound_step: None,
    };
    a_bad_core.rip = rip2;
    set_reg_w64(&mut a_bad_core.regs, 7, 5);
    a_bad_cv = 1;
    a_bad_pr_len = 0;
    assert!(!check_releases_at_rip_exec(
        &a_nodes,
        2,
        &a_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut a_bad_core,
        &[],
        0,
        &mut a_bad_prs,
        &mut a_bad_pr_len,
        a_bctx,
        &mut a_bad_cv,
        &a_vb,
        &a_rps_oob,
        &[w_mem_oob],
    ));

    // Negative (a4): in-bounds `MemSlice` whose `len` (16) exceeds `max_len` (8).
    let a_rps_over_max = [ReleasePointSpec {
        id: ReleaseId::Rp2,
        rip: rip2,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: 7,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Const(16),
            max_len: 8,
        },
    }];
    let mut w_mem_over_max = w_mem;
    if let ReleaseWitness::MemSlice { rp_idx, .. } = &mut w_mem_over_max {
        *rp_idx = 0;
    }
    a_bad_core.rip = rip2;
    set_reg_w64(&mut a_bad_core.regs, 7, 5);
    a_bad_cv = 1;
    a_bad_pr_len = 0;
    assert!(!check_releases_at_rip_exec(
        &a_nodes,
        2,
        &a_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut a_bad_core,
        &[],
        0,
        &mut a_bad_prs,
        &mut a_bad_pr_len,
        a_bctx,
        &mut a_bad_cv,
        &a_vb,
        &a_rps_over_max,
        &[w_mem_over_max],
    ));

    // --------------------------------------------------------------------
    // (b) `step_m3_inst_exec`: Branch B load + Branch A sink store + 3 negatives
    // --------------------------------------------------------------------
    let b_nodes = [
        SymNode::Const(0),  // 0
        SymNode::Var(0),    // 1: rdi (`Secret`-default region 0 base)
        SymNode::Const(64), // 2: region 0 len
        SymNode::Var(1),    // 3: rsi (`is_sink: true` region 1 base)
        SymNode::Const(64), // 4: region 1 len
        SymNode::Const(8),  // 5: released off = 8
        SymNode::Const(16), // 6: released len = 16 -> `[8..24)`
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 7: [rdi + 8]
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 32,
            mask: u64::MAX,
        }, // 8: [rdi + 32] (inside region 0, outside `[8..24)`)
        SymNode::Var(2),    // 9: fresh loaded public word
    ];
    let mut b_vb = [0u16; MAX_BLOCK_NODES];
    assert!(compute_node_var_bounds_exec(&b_nodes, 3, &mut b_vb));
    let b_regions = [
        MemRegionSpec {
            kind: RegionKind::BufferRw,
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
            is_sink: true,
            is_dma: false,
        },
    ];
    let b_fresh = [FreshVarDecl::Unconstrained];
    let b_bctx = StepBlockCtx {
        num_entry_vars: 2,
        fresh_vars: &b_fresh,
        region_invs: &[],
    };
    let mut b_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    set_reg_w64(&mut b_core.regs, 7, 1); // rdi
    set_reg_w64(&mut b_core.regs, 6, 3); // rsi
    let mut b_ovs = [dummy_ov; MAX_OVERRIDES];
    let mut b_ov_len = 0usize;
    let mut b_prs = [dummy_pr; MAX_PUB_RANGES];
    b_prs[0] = PubMemRange {
        region_idx: 0,
        off_node: 5,
        len_node: 6,
    };
    let mut b_pr_len = 1usize;
    let mut b_cur_var = 2u16;
    let mut b_bound_load = None;
    let mut b_used_pub_r_idx = None;

    // Positive Branch B: `mov rax, [rdi + 8]` from released `[8..24)` in `Secret`-default region 0.
    let inst_ld = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(0),
        src_op: Operand::Mem(MemAddr {
            base: Some(7),
            index: None,
            disp: 8,
            rip_rel: false,
        }),
    };
    let mc_ld = MemAccessCert {
        base_node: Some(1),
        index_node: None,
        raw_addr_node: 7,
        addr_node: 7,
        addr_eq_step: None,
        region_idx: 0,
        const_off: Some(8),
        off_node: 0,
        off_add_node: 7,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: Some(9),
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let mut h_ld = empty_hint();
    h_ld.mem_src = Some(mc_ld);
    let prac_ok = PubRangeAccessCert {
        pub_range_idx: 0,
        lo_ule_step: None,
        access_end_node: 0,
        access_end_no_ovf_step: None,
        range_end_node: 0,
        range_end_no_ovf_step: None,
        hi_ule_step: None,
    };
    let m3_ld = M3InstCert {
        releases: &[],
        pub_range_load: Some(prac_ok),
        pub_range_write: None,
        secret_store_survive: &[],
    };
    assert!(step_m3_inst_exec(
        &b_nodes,
        3,
        &b_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut b_core,
        &mut b_ovs,
        &mut b_ov_len,
        &mut b_prs,
        &mut b_pr_len,
        b_bctx,
        &mut b_cur_var,
        &b_vb,
        &mut b_bound_load,
        &mut b_used_pub_r_idx,
        inst_ld,
        4,
        &h_ld,
        &m3_ld,
    ));
    assert_eq!(b_used_pub_r_idx, Some(0));
    assert_eq!(b_cur_var, 3);
    assert_eq!(b_core.rip, CODE_BASE + 4);
    for b in 0..8 {
        assert_eq!(
            b_core.regs[b],
            AbsByte::PubExpr {
                node: 9,
                byte_idx: b as u8
            }
        );
    }

    // Positive Branch A: `mov [rsi], rax` (`all_pub_mov` sink store) preserves `pub_ranges`.
    b_bound_load = None;
    let inst_st = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Mem(MemAddr {
            base: Some(6),
            index: None,
            disp: 0,
            rip_rel: false,
        }),
        src_op: Operand::Reg(0),
    };
    let mc_st_sink = MemAccessCert {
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
    };
    let mut h_st_sink = empty_hint();
    h_st_sink.mem_dst = Some(mc_st_sink);
    let m3_empty = M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: None,
        secret_store_survive: &[],
    };
    assert!(step_m3_inst_exec(
        &b_nodes,
        3,
        &b_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut b_core,
        &mut b_ovs,
        &mut b_ov_len,
        &mut b_prs,
        &mut b_pr_len,
        b_bctx,
        &mut b_cur_var,
        &b_vb,
        &mut b_bound_load,
        &mut b_used_pub_r_idx,
        inst_st,
        3,
        &h_st_sink,
        &m3_empty,
    ));
    assert_eq!(b_used_pub_r_idx, None);
    assert_eq!(b_pr_len, 1);
    assert_eq!(
        b_prs[0],
        PubMemRange {
            region_idx: 0,
            off_node: 5,
            len_node: 6,
        }
    );

    // Negative (b1): OOB `pub_range_load` (`[rdi + 32]` outside `[8..24)`).
    let mut nb_core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip: CODE_BASE,
    };
    set_reg_w64(&mut nb_core.regs, 7, 1);
    set_reg_w64(&mut nb_core.regs, 6, 3);
    let mut nb_ovs = [dummy_ov; MAX_OVERRIDES];
    let mut nb_ov_len = 0usize;
    let mut nb_prs = [dummy_pr; MAX_PUB_RANGES];
    nb_prs[0] = PubMemRange {
        region_idx: 0,
        off_node: 5,
        len_node: 6,
    };
    let mut nb_pr_len = 1usize;
    let mut nb_cv = 2u16;
    let mut nb_bl = None;
    let mut nb_used = None;
    let inst_oob = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(0),
        src_op: Operand::Mem(MemAddr {
            base: Some(7),
            index: None,
            disp: 32,
            rip_rel: false,
        }),
    };
    let mut h_oob = empty_hint();
    h_oob.mem_src = Some(MemAccessCert {
        raw_addr_node: 8,
        addr_node: 8,
        const_off: Some(32),
        off_add_node: 8,
        ..mc_ld
    });
    assert!(!step_m3_inst_exec(
        &b_nodes,
        3,
        &b_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut nb_core,
        &mut nb_ovs,
        &mut nb_ov_len,
        &mut nb_prs,
        &mut nb_pr_len,
        b_bctx,
        &mut nb_cv,
        &b_vb,
        &mut nb_bl,
        &mut nb_used,
        inst_oob,
        4,
        &h_oob,
        &m3_ld,
    ));

    // Negative (b2): `hint.st_promote.is_some()` must be rejected.
    let mut h_promote = h_ld;
    h_promote.st_promote = Some(SingleTracePromote::Flag {
        which: FlagId::Zf,
        var_node: 9,
    });
    nb_bl = None;
    assert!(!step_m3_inst_exec(
        &b_nodes,
        3,
        &b_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut nb_core,
        &mut nb_ovs,
        &mut nb_ov_len,
        &mut nb_prs,
        &mut nb_pr_len,
        b_bctx,
        &mut nb_cv,
        &b_vb,
        &mut nb_bl,
        &mut nb_used,
        inst_ld,
        4,
        &h_promote,
        &m3_ld,
    ));

    // Negative (b3): `X86Inst::Rdrand` with `hint.res_hi_node.is_some()` must be rejected.
    let mut h_rdrand = empty_hint();
    h_rdrand.res_node = Some(9);
    h_rdrand.res_hi_node = Some(9);
    nb_bl = None;
    assert!(!step_m3_inst_exec(
        &b_nodes,
        3,
        &b_regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut nb_core,
        &mut nb_ovs,
        &mut nb_ov_len,
        &mut nb_prs,
        &mut nb_pr_len,
        b_bctx,
        &mut nb_cv,
        &b_vb,
        &mut nb_bl,
        &mut nb_used,
        X86Inst::Rdrand {
            width: Width::W64,
            dst_reg: 0,
        },
        3,
        &h_rdrand,
        &m3_empty,
    ));

    // --------------------------------------------------------------------
    // (c) `filter_pub_ranges_after_secret_store_exec`
    // --------------------------------------------------------------------
    let c_nodes = [
        SymNode::Const(0),  // 0: off 0
        SymNode::Var(0),    // 1: region 0 base
        SymNode::Const(64), // 2: region 0 len
        SymNode::Const(8),  // 3: len 8
        SymNode::Const(16), // 4: off 16
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 0,
            b: 3,
            cf_in: AbsFlagPub::Const(false),
        }, // 5: w_end = 0 + 8
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 4,
            b: 0,
            cf_in: AbsFlagPub::Const(false),
        }, // 6: symbolic 16 + 0 (exercises `PubRangeSurviveCert`)
    ];
    let c_regions = [MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: 1,
        len_node: 2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let c_write_mc = MemAccessCert {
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
    let pr_0_8 = PubMemRange {
        region_idx: 0,
        off_node: 0,
        len_node: 3,
    };
    let pr_16_24 = PubMemRange {
        region_idx: 0,
        off_node: 4,
        len_node: 3,
    };
    let mut c_prs = [dummy_pr; MAX_PUB_RANGES];
    c_prs[0] = pr_0_8;
    c_prs[1] = pr_16_24;
    let mut c_pr_len = 2usize;
    assert!(filter_pub_ranges_after_secret_store_exec(
        &c_nodes,
        1,
        &c_regions,
        RDATA_BASE,
        &rdata,
        &[],
        &mut c_prs,
        &mut c_pr_len,
        Width::W64,
        &c_write_mc,
        &[],
    ));
    assert_eq!(c_pr_len, 1);
    assert_eq!(c_prs[0], pr_16_24);

    // Also test explicit `PubRangeSurviveCert` with non-`Const` offset `node 6` (`16 + 0`).
    let c_preconds = [
        Constraint::NoOverflowAdd { a: 0, b: 3 },
        Constraint::Ule { a: 5, b: 6 },
    ];
    let c_steps = premise_steps(&c_preconds);
    let pr_sym_16_24 = PubMemRange {
        region_idx: 0,
        off_node: 6,
        len_node: 3,
    };
    let mut c2_prs = [dummy_pr; MAX_PUB_RANGES];
    c2_prs[0] = pr_0_8;
    c2_prs[1] = pr_sym_16_24;
    let mut c2_pr_len = 2usize;
    let c_survive = [PubRangeSurviveCert {
        pub_range_idx: 1,
        write_before_range: true,
        w_end_node: 5,
        w_end_no_ovf_step: Some(0),
        pr_end_node: 0,
        pr_end_no_ovf_step: None,
        disj_ule_step: Some(1),
    }];
    assert!(filter_pub_ranges_after_secret_store_exec(
        &c_nodes,
        1,
        &c_regions,
        RDATA_BASE,
        &rdata,
        &c_steps,
        &mut c2_prs,
        &mut c2_pr_len,
        Width::W64,
        &c_write_mc,
        &c_survive,
    ));
    assert_eq!(c2_pr_len, 1);
    assert_eq!(c2_prs[0], pr_sym_16_24);

    // --------------------------------------------------------------------
    // (d) `check_m3_edge_ranges_exec`
    // --------------------------------------------------------------------
    let d_nodes = [
        SymNode::Var(0),    // 0: region base
        SymNode::Const(64), // 1: region len
        SymNode::Const(0),  // 2: src off 0
        SymNode::Const(16), // 3: src len 16 -> `[0..16)`
        SymNode::Const(4),  // 4: dst off 4
        SymNode::Const(8),  // 5: dst len 8  -> `[4..12)`
        SymNode::Const(8),  // 6: bad off 8
        SymNode::Const(12), // 7: bad len 12 -> `[8..20)`
    ];
    let d_regions = [
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 0,
            len_node: 1,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 0,
            len_node: 1,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let d_var_subst = [0u16];
    let d_node_map = [0u16, 1, 2, 3, 4, 5, 6, 7];
    let mut d_src_prs = [dummy_pr; MAX_PUB_RANGES];
    d_src_prs[0] = PubMemRange {
        region_idx: 0,
        off_node: 2,
        len_node: 3,
    };
    let d_map_ok = M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 0,
        dst_end_no_ovf_step: None,
        src_end_node: 0,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    };
    // Positive: `[4..12) <= [0..16)` in region 0.
    assert!(check_m3_edge_ranges_exec(
        &d_nodes,
        1,
        &d_regions,
        &[],
        &d_src_prs,
        1,
        &d_nodes,
        d_nodes.len(),
        1,
        &d_var_subst,
        &d_node_map,
        &[PubMemRange {
            region_idx: 0,
            off_node: 4,
            len_node: 5,
        }],
        &[d_map_ok],
    ));
    // Negative 1: `[8..20)` is not contained in `[0..16)`.
    assert!(!check_m3_edge_ranges_exec(
        &d_nodes,
        1,
        &d_regions,
        &[],
        &d_src_prs,
        1,
        &d_nodes,
        d_nodes.len(),
        1,
        &d_var_subst,
        &d_node_map,
        &[PubMemRange {
            region_idx: 0,
            off_node: 6,
            len_node: 7,
        }],
        &[d_map_ok],
    ));
    // Negative 2: mismatched `region_idx` and invalid `src_idx`.
    assert!(!check_m3_edge_ranges_exec(
        &d_nodes,
        1,
        &d_regions,
        &[],
        &d_src_prs,
        1,
        &d_nodes,
        d_nodes.len(),
        1,
        &d_var_subst,
        &d_node_map,
        &[PubMemRange {
            region_idx: 1,
            off_node: 4,
            len_node: 5,
        }],
        &[d_map_ok],
    ));
    assert!(!check_m3_edge_ranges_exec(
        &d_nodes,
        1,
        &d_regions,
        &[],
        &d_src_prs,
        1,
        &d_nodes,
        d_nodes.len(),
        1,
        &d_var_subst,
        &d_node_map,
        &[PubMemRange {
            region_idx: 0,
            off_node: 4,
            len_node: 5,
        }],
        &[M3EdgeRangeMap {
            src_idx: 1,
            ..d_map_ok
        }],
    ));
}

/// End-to-end M3 bundle test (Positive 1 + Negatives):
/// Root `run_network` loads a secret word from `BUF_BASE`, releases `rax` at `RP-1`,
/// branches on `al & 1`, conditionally stores the released word to an `is_sink = true`
/// region, and loops via `jmp`. Verifies:
/// - Positive: `check_m3_bundle` accepts the full bundle.
/// - Negative 1: branching on an unreleased secret byte (`rps = &[]`) fails.
/// - Negative 2: storing an unreleased secret byte directly to sink fails.
/// - Negative 3: missing `ReleaseWitness` at an active `rps` RIP fails.
/// - Negative 4: non-empty `m3_funcs[0].entry_pub_ranges` fails.
#[test]
fn test_m3_bundle_release_branch_and_sink_write() {
    use crate::isa::model::{AluOp, ReleaseId, ReleasePointSpec, ReleaseWhat, Width};
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{BlockCert, BlockTermCert, CertBundle, EdgeCert, FuncCert};
    use crate::symbolic::cert::{M3BlockCert, M3FuncCert, M3InstCert, PubMemRange, ReleaseWitness};
    use crate::symbolic::domain::{
        AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, FreshVarDecl, MemRegionSpec,
        RegionDefault, RegionKind, SymFlags, SymNode,
    };
    use crate::symbolic::step::{InstCertHint, MemAccessCert, PubOpHint, SymCoreState};
    use crate::symbolic::theorems::secrecy::check_m3_bundle;

    const STACK_TOP: u64 = 0x10_0000;
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
    const STACK_LEN: u64 = 512 * 1024 - 128;
    const BUF_BASE: u64 = 0x20_0000;
    const SINK_BASE: u64 = 0x30_0000;
    const BUF_LEN: u64 = 16;

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Code (12 bytes):
    //   0..3:   48 8b 06      mov rax, [rsi]      (secret load from region 1)
    //   3..5:   a8 01         test al, 0x1        (RP-1 releases rax here)
    //   5..7:   74 03         jz +3 -> offset 10  (b2) / fallthrough -> 7 (b1)
    //   7..10:  48 89 07      mov [rdi], rax      (sink store to region 2)
    //   10..12: eb f4         jmp -12 -> offset 0
    let code: [u8; 12] = [
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0xa8, 0x01, // test al, 0x1
        0x74, 0x03, // jz +3 -> +10
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xf4, // jmp -12 -> 0
    ];

    // Entry nodes (`len = 7`):
    //   0: sentinel
    //   1: STACK_BASE
    //   2: STACK_LEN
    //   3: BUF_BASE
    //   4: BUF_LEN (16)
    //   5: SINK_BASE
    //   6: RSP = STACK_BASE + 128
    let fn_nodes = [
        SymNode::Const(SENTINEL_RIP),
        SymNode::Const(STACK_BASE),
        SymNode::Const(STACK_LEN),
        SymNode::Const(BUF_BASE),
        SymNode::Const(BUF_LEN),
        SymNode::Const(SINK_BASE),
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        },
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);
    let regions = [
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
    ];
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 4, 6); // RSP
    set_reg_w64(&mut entry_regs, 6, 3); // RSI = BUF_BASE
    set_reg_w64(&mut entry_regs, 7, 5); // RDI = SINK_BASE
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: entry_regs,
        flags: entry_core.flags,
        rip: 0,
    };

    // Block 0 (`CODE_BASE + 0..7`): `mov rax, [rsi]; test al, 1; jz b2`
    //   7: Var(0) (released rax)
    //   8: Const(1) (mask)
    //   9: AluFlag(Test, W8, 7, 8, Zf)
    //  10: CondCode(0x4, Zf = Sym(9))
    let b0_nodes = [
        fn_nodes[0],
        fn_nodes[1],
        fn_nodes[2],
        fn_nodes[3],
        fn_nodes[4],
        fn_nodes[5],
        fn_nodes[6],
        SymNode::Var(0),
        SymNode::Const(1),
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 7,
            b: 8,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        },
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(9),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        },
    ];
    let b0_fresh = [FreshVarDecl::Unconstrained];

    let mut h_ld_sec = empty_hint();
    h_ld_sec.mem_src = Some(MemAccessCert {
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
    let mut h_test = empty_hint();
    h_test.op1_pub = Some(PubOpHint {
        node: 7,
        eq_step: None,
    });
    h_test.op2_pub = Some(PubOpHint {
        node: 8,
        eq_step: None,
    });
    h_test.flag_nodes[3] = Some(9);
    let b0_hints = [h_ld_sec, h_test];

    let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let nm_b1: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    let edge_b0_to_b1 = EdgeCert {
        target_block: 1,
        var_subst: &[7], // b1's var 0 <- b0's var 0 (node 7)
        node_map: &nm_b1,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &precond_steps,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let nm_ent: [u16; 7] = [0, 1, 2, 3, 4, 5, 6];
    let edge_b0_to_b2 = EdgeCert {
        target_block: 2,
        var_subst: &[],
        node_map: &nm_ent,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &precond_steps,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let edge_loop_b0 = EdgeCert {
        target_block: 0,
        ..edge_b0_to_b2
    };

    let rps = [ReleasePointSpec {
        id: ReleaseId::Rp1,
        rip: CODE_BASE + 3,
        what: ReleaseWhat::Reg {
            reg: 0,
            width: Width::W64,
        },
    }];
    let w_rp1 = [ReleaseWitness::Reg {
        rp_idx: 0,
        var_node: 7,
    }];

    let b0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 0,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b0_fresh,
        entry_node_len: fn_nodes.len() as u16,
        nodes: &b0_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Jcc {
            cond_node: Some(10),
            flag_eq_step: None,
            taken_edge: Some(edge_b0_to_b2),
            not_taken_edge: Some(edge_b0_to_b1),
        },
    };
    let m3_b0_insts = [
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &w_rp1,
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    let m3_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &m3_b0_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };

    // Block 1 (`CODE_BASE + 7..12`): `mov [rdi], rax; jmp b0`
    let b1_nodes = [
        fn_nodes[0],
        fn_nodes[1],
        fn_nodes[2],
        fn_nodes[3],
        fn_nodes[4],
        fn_nodes[5],
        fn_nodes[6],
        SymNode::Var(0),
    ];
    let mut b1_regs = entry_regs;
    set_reg_w64(&mut b1_regs, 0, 7); // rax = public var 0
    let b1_core = SymCoreState {
        regs: b1_regs,
        flags: SymFlags {
            zf: AbsFlag::Secret,
            cf: AbsFlag::Const(false),
            of: AbsFlag::Const(false),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            af: AbsFlag::Secret,
        },
        rip: CODE_BASE + 7,
    };
    let mut h_st_sink = empty_hint();
    h_st_sink.mem_dst = Some(MemAccessCert {
        base_node: Some(5),
        index_node: None,
        raw_addr_node: 5,
        addr_node: 5,
        addr_eq_step: None,
        region_idx: 2,
        const_off: Some(0),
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
    let b1_hints = [h_st_sink];
    let b1 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: b1_nodes.len() as u16,
        nodes: &b1_nodes,
        assumptions: &preconds,
        entry_core: b1_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &b1_hints,
        term: BlockTermCert::Jmp { edge: edge_loop_b0 },
    };
    let m3_b1_insts = [M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: None,
        secret_store_survive: &[],
    }];
    let m3_b1 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &m3_b1_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };

    // Block 2 (`CODE_BASE + 10..12`): `jmp b0`
    let b2_core = SymCoreState {
        regs: entry_regs,
        flags: b1_core.flags,
        rip: CODE_BASE + 10,
    };
    let b2 = BlockCert {
        num_vars: 0,
        num_entry_vars: 0,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &fn_nodes,
        assumptions: &preconds,
        entry_core: b2_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &[],
        term: BlockTermCert::Jmp { edge: edge_loop_b0 },
    };
    let m3_b2 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };

    let blocks = [b0, b1, b2];
    let m3_blocks = [m3_b0, m3_b1, m3_b2];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 0,
        num_exit_vars: 0,
        entry_func_node_len: fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &fn_nodes,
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
    let m3_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &m3_blocks,
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 0,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
    };

    let funcs = [func];
    let m3_funcs = [m3_func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: Some(&m3_funcs),
    };
    assert!(check_m3_bundle(
        &bundle, &layout, &rps, &code, CODE_BASE, &rdata, RDATA_BASE
    ));

    // Negative 1: missing `ReleaseWitness` when `rps` is active at `CODE_BASE + 3`.
    let m3_b0_no_rel = M3InstCert {
        releases: &[],
        ..m3_b0_insts[1]
    };
    let m3_b0_insts_bad = [m3_b0_insts[0], m3_b0_no_rel];
    let m3_blocks_bad1 = [
        M3BlockCert {
            entry_untouched_regions: 0,
            inst_certs: &m3_b0_insts_bad,
            ..m3_b0
        },
        m3_b1,
        m3_b2,
    ];
    let m3_funcs_bad1 = [M3FuncCert {
        blocks: &m3_blocks_bad1,
        ..m3_func
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            m3_funcs: Some(&m3_funcs_bad1),
            ..bundle
        },
        &layout,
        &rps,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 2: branching on an unreleased secret byte (`rps = &[]` and empty `releases`).
    assert!(!check_m3_bundle(
        &CertBundle {
            m3_funcs: Some(&m3_funcs_bad1),
            ..bundle
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 3: writing an unreleased secret byte (`rax` loaded from `Secret` region 1) to sink region 2.
    let sink_code: [u8; 8] = [
        0x48, 0x8b, 0x06, // mov rax, [rsi] (secret)
        0x48, 0x89, 0x07, // mov [rdi], rax (sink store of secret!)
        0xeb, 0xf8, // jmp -8 -> 0
    ];
    let sink_hints = [h_ld_sec, h_st_sink];
    let sink_m3_insts = [m3_b0_insts[0], m3_b0_insts[0]];
    let sink_b0 = BlockCert {
        num_vars: 0,
        fresh_vars: &[],
        nodes: &fn_nodes,
        inst_hints: &sink_hints,
        term: BlockTermCert::Jmp { edge: edge_loop_b0 },
        ..b0
    };
    let sink_m3_b0 = M3BlockCert {
        entry_untouched_regions: 0,
        inst_certs: &sink_m3_insts,
        ..m3_b0
    };
    let sink_blocks = [sink_b0];
    let sink_m3_blocks = [sink_m3_b0];
    let sink_funcs = [FuncCert {
        blocks: &sink_blocks,
        ..func
    }];
    let sink_m3_funcs = [M3FuncCert {
        blocks: &sink_m3_blocks,
        ..m3_func
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &sink_funcs,
            irq_cert_idx: None,
            m3_funcs: Some(&sink_m3_funcs),
        },
        &layout,
        &[],
        &sink_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 4: non-empty `m3_funcs[0].entry_pub_ranges`.
    let bad_entry_pr = [PubMemRange {
        region_idx: 1,
        off_node: 0,
        len_node: 4,
    }];
    let mut fn_nodes_pr = [SymNode::Const(0); 8];
    fn_nodes_pr[..7].copy_from_slice(&fn_nodes);
    fn_nodes_pr[7] = SymNode::Const(0);
    let b0_pr = BlockCert {
        entry_node_len: 8,
        ..b0
    };
    let m3_b0_pr = M3BlockCert {
        entry_pub_ranges: &bad_entry_pr,
        ..m3_b0
    };
    let funcs_pr = [FuncCert {
        entry_func_node_len: 8,
        func_nodes: &fn_nodes_pr,
        blocks: &[b0_pr, b1, b2],
        ..func
    }];
    let m3_funcs_pr = [M3FuncCert {
        entry_pub_ranges: &bad_entry_pr,
        blocks: &[m3_b0_pr, m3_b1, m3_b2],
        ..m3_func
    }];
    let layout_pr = SteadyStateLayoutExec {
        func_nodes: &fn_nodes_pr,
        ..layout
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &funcs_pr,
            irq_cert_idx: None,
            m3_funcs: Some(&m3_funcs_pr),
        },
        &layout_pr,
        &rps,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

/// End-to-end M3 bundle test (Positive 2 + Exit-Transfer/Branch-B Negatives):
/// `Call`/`Ret` + `StridedSecretRanges` + `ReleaseWhat::MemSlice` + `M3ExitRangeTransfer`
/// + `M3CallCert` + Branch B `pub_range_load` + sink write:
/// - Positive: passes `check_m3_bundle`.
/// - Negative 1: omitting `M3ExitRangeTransfer` rejects the downstream Branch B load.
/// - Negative 2: reading past the released slice (tampered `PubRangeAccessCert`) fails.
#[test]
fn test_m3_bundle_call_strided_release_and_branch_b_load() {
    use crate::isa::model::{ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat, Width};
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{
        BlockCert, BlockTermCert, CallCert, CalleeRegionBind, CertBundle, EdgeCert, FuncCert,
    };
    use crate::symbolic::cert::{
        M3BlockCert, M3CallCert, M3CallRangeBind, M3EdgeRangeMap, M3ExitRangeTransfer, M3FuncCert,
        M3InstCert, PubMemRange, PubRangeAccessCert, ReleaseWitness,
    };
    use crate::symbolic::domain::{
        AbsByte, AbsFlag, Constraint, FreshVarDecl, MemRegionSpec, RegionDefault, RegionKind,
        SecRange, SecRangeTable, SymFlags, SymNode,
    };
    use crate::symbolic::step::{MemAccessCert, PubOpHint, SymCoreState};
    use crate::symbolic::theorems::secrecy::check_m3_bundle;

    const STACK_TOP: u64 = 0x10_0000;
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
    const STACK_LEN: u64 = 512 * 1024 - 128;
    const BUF_BASE: u64 = 0x20_0000;
    const BUF_LEN: u64 = 128;
    const SINK_BASE: u64 = 0x30_0000;
    const SINK_LEN: u64 = 64;
    const FALLTHROUGH: u64 = CODE_BASE + 5;
    const CALLEE_RIP: u64 = CODE_BASE + 13;

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];
    let strided_default = RegionDefault::StridedSecretRanges {
        stride: 64,
        num_ranges: 1,
        ranges: SecRangeTable {
            r0: SecRange { start: 0, end: 16 },
            ..SecRangeTable::EMPTY
        },
    };

    // Code (14 bytes):
    //   0..5:   e8 08 00 00 00   call +8 -> CODE_BASE + 13
    //   5..8:   48 8b 06         mov rax, [rsi]  (Branch B load from `[BUF_BASE..+16)`)
    //   8..11:  48 89 07         mov [rdi], rax  (sink store to SINK_BASE)
    //   11..13: eb f3            jmp -13 -> CODE_BASE + 0
    //   13..14: c3               ret (releases `[rsi..+16)` via RP-2 before ret)
    let code: [u8; 14] = [
        0xe8, 0x08, 0x00, 0x00, 0x00, // call +8 -> 13
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x89, 0x07, // mov [rdi], rax
        0xeb, 0xf3, // jmp -13 -> 0
        0xc3, // ret
    ];

    // --- Callee (`funcs[1]`) ---
    // Regions:
    //   0: StackRetAddr [var(0), +8)
    //   1: BufferRw [var(1), +128) StridedSecretRanges([0..16), stride 64)
    let cal_fn_nodes = [
        SymNode::Const(FALLTHROUGH), // 0: ret_addr_node
        SymNode::Var(0),             // 1: stk_ret_base
        SymNode::Const(8),           // 2: len 8
        SymNode::Var(1),             // 3: callee_buf_base
        SymNode::Const(BUF_LEN),     // 4: 128
        SymNode::Const(0),           // 5: off 0
        SymNode::Const(16),          // 6: len 16
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 7: rsp + 8 after ret
    ];
    let cal_blk_nodes = cal_fn_nodes;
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
    ];
    let cal_flags = SymFlags {
        if_flag: AbsFlag::Const(false),
        ..default_sym_flags()
    };
    let mut cal_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_entry_regs, 4, 1); // rsp
    set_reg_w64(&mut cal_entry_regs, 6, 3); // rsi = callee_buf_base
    for (i, b) in cal_entry_regs[56..64].iter_mut().enumerate() {
        *b = AbsByte::Param((56 + i) as u8); // preserve caller rdi across call
    }
    let cal_entry_core = SymCoreState {
        regs: cal_entry_regs,
        flags: cal_flags,
        rip: CALLEE_RIP,
    };
    let mut cal_exit_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_exit_regs, 4, 7); // rsp = stk + 8
    set_reg_w64(&mut cal_exit_regs, 6, 3); // preserve rsi = callee_buf_base
    for (i, b) in cal_exit_regs[56..64].iter_mut().enumerate() {
        *b = AbsByte::Param((56 + i) as u8); // preserve caller rdi across call
    }
    let cal_exit_core = SymCoreState {
        regs: cal_exit_regs,
        flags: cal_flags,
        rip: 0,
    };

    let rps = [ReleasePointSpec {
        id: ReleaseId::Rp2,
        rip: CALLEE_RIP,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: 6,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Const(16),
            max_len: 16,
        },
    }];
    let w_cal_mem = [ReleaseWitness::MemSlice {
        rp_idx: 0,
        region_idx: 1,
        rsp_hint: None,
        ptr_node: 3,
        ptr_eq_step: None,
        ptr_slot_mem: None,
        off_node: 5,
        off_add_node: 3,
        off_eq_step: None,
        len_node: 6,
        len_eq_step: None,
        len_slot_mem: None,
        len_bound_step: None,
        end_add_node: 0,
        end_no_ovf_step: None,
        end_bound_step: None,
    }];
    let cal_exit_pr = [PubMemRange {
        region_idx: 1,
        off_node: 5,
        len_node: 6,
    }];
    let edge_map_0 = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 0,
        dst_end_no_ovf_step: None,
        src_end_node: 0,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let cal_ret_mem = MemAccessCert {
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
            ret_mem: cal_ret_mem,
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
    let m3_cal_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &w_cal_mem,
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &edge_map_0,
    };
    let cal_blocks = [cal_b0];
    let m3_cal_blocks = [m3_cal_b0];
    let cal_func = FuncCert {
        entry_rip: CALLEE_RIP,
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
    let m3_cal_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &cal_exit_pr,
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &m3_cal_blocks,
    };

    // --- Root Caller (`funcs[0]`) ---
    // Regions:
    //   0: StackFrame [STACK_BASE, STACK_BASE + STACK_LEN)
    //   1: BufferRw [BUF_BASE, BUF_BASE + 128) StridedSecretRanges([0..16), stride 64)
    //   2: BufferRw [SINK_BASE, SINK_BASE + 64) PubUnknown is_sink=true
    let root_fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(BUF_BASE),     // 3
        SymNode::Const(BUF_LEN),      // 4: 128
        SymNode::Const(SINK_BASE),    // 5
        SymNode::Const(SINK_LEN),     // 6: 64
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 7: entry RSP = STACK_BASE + 128
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 120,
            mask: u64::MAX,
        }, // 8: push RSP = STACK_BASE + 120
        SymNode::Const(FALLTHROUGH),  // 9
        SymNode::Const(8),            // 10
        SymNode::Const(0),            // 11
        SymNode::Const(16),           // 12
        SymNode::Const(32),           // 13: over-wide const for negative test
    ];
    let root_preconds = [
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
    let mut root_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut root_entry_regs, 4, 7); // RSP = STACK_BASE + 128
    set_reg_w64(&mut root_entry_regs, 6, 3); // RSI = BUF_BASE
    set_reg_w64(&mut root_entry_regs, 7, 5); // RDI = SINK_BASE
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

    let root_hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let root_assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let root_nm: [u16; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];
    let edge_to_b1 = EdgeCert {
        target_block: 1,
        var_subst: &[],
        node_map: &root_nm,
        edge_hyps: &root_preconds,
        edge_hyp_sources: &root_hyp_srcs,
        edge_steps: &root_precond_steps,
        assumption_proofs: &root_assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let edge_to_b0 = EdgeCert {
        target_block: 0,
        ..edge_to_b1
    };
    let mut b0_nodes = root_fn_nodes.to_vec();
    b0_nodes.push(SymNode::AddrVal {
        base: Some(7),
        index: None,
        scale: 1,
        disp: (-8i64) as u64,
        mask: u64::MAX,
    }); // 14: new_rsp_raw = rsp - 8
    b0_nodes.push(SymNode::Const(120)); // 15: off 120
    b0_nodes.push(SymNode::AluVal {
        bin_op: AluOp::Add,
        w: Width::W64,
        a: 15,
        b: 10,
        cf_in: AbsFlagPub::Const(false),
    }); // 16: 120 + 8
    b0_nodes.push(SymNode::AddrVal {
        base: Some(1),
        index: None,
        scale: 1,
        disp: 120,
        mask: u64::MAX,
    }); // 17: new_rsp_node = STACK_BASE + 120
    b0_nodes.push(SymNode::AddrVal {
        base: Some(17),
        index: None,
        scale: 1,
        disp: 8,
        mask: u64::MAX,
    }); // 18: (STACK_BASE + 120) + 8
    b0_nodes.push(SymNode::Const(128)); // 19: 120 + 8 constant
    let mut b0_steps = root_precond_steps.to_vec();
    // 6: Eq(new_rsp_raw 14, STACK_BASE+120 17)
    b0_steps.push(VerifiedStep {
        out: Constraint::Eq { a: 14, b: 17 },
        rule: ProofRule::RingAddrId { aux_node: None },
    });
    // 7: Eq((STACK_BASE+120)+8 18, STACK_BASE+128 7)
    b0_steps.push(VerifiedStep {
        out: Constraint::Eq { a: 18, b: 7 },
        rule: ProofRule::RingAddrId { aux_node: None },
    });
    // 8: Eq(120+8 16, 128 19)
    b0_steps.push(VerifiedStep {
        out: Constraint::Eq { a: 16, b: 19 },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    });
    // 9: NoOverflowAdd(120 15, 8 10)
    b0_steps.push(VerifiedStep {
        out: Constraint::NoOverflowAdd { a: 15, b: 10 },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    });
    // 10: Ule(120+8 16, 128 2)
    b0_steps.push(VerifiedStep {
        out: Constraint::Ule { a: 16, b: 2 },
        rule: ProofRule::EvalConst {
            eq1: Some(8),
            eq2: None,
            eq3: None,
        },
    });
    // 11: Ult(0 11, 8 10)
    b0_steps.push(VerifiedStep {
        out: Constraint::Ult { a: 11, b: 10 },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    });
    // 12: RegionValid(STACK_BASE+120 17, 8 10)
    b0_steps.push(VerifiedStep {
        out: Constraint::RegionValid { base: 17, len: 10 },
        rule: ProofRule::OverflowAndRegion {
            p1: 0,
            p2: Some(9),
            p3: Some(10),
            p4: Some(11),
        },
    });
    // 13: EqRefl(17)
    b0_steps.push(VerifiedStep {
        out: Constraint::Eq { a: 17, b: 17 },
        rule: ProofRule::EqRefl,
    });
    // 14: Disjoint(STACK_BASE+120 17, 8 10, BUF_BASE 3, 128 4)
    b0_steps.push(VerifiedStep {
        out: Constraint::Disjoint {
            b1: 17,
            l1: 10,
            b2: 3,
            l2: 4,
        },
        rule: ProofRule::DisjointRule {
            p1: 3,
            p2: Some(0),
            p3: Some(13),
            p4: Some(9),
            p5: Some(10),
        },
    });
    let mut ret_reg_eq: [Option<u16>; 128] = [None; 128];
    for r in ret_reg_eq[32..40].iter_mut() {
        *r = Some(7);
    }
    let ret_edge = EdgeCert {
        edge_steps: &b0_steps,
        reg_eq_steps: &ret_reg_eq,
        ..edge_to_b1
    };
    let push_mem = MemAccessCert {
        base_node: Some(1),
        index_node: None,
        raw_addr_node: 17,
        addr_node: 17,
        addr_eq_step: None,
        region_idx: 0,
        const_off: Some(120),
        off_node: 0,
        off_add_node: 17,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let callee_binds = [
        CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(120),
            sub_off_node: None,
            sub_base_add_node: 17,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
        CalleeRegionBind {
            caller_region_idx: 1,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: 3,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
    ];
    // Embed callee nodes: [FALLTHROUGH(9), STACK_BASE+120(17), 8(10), BUF_BASE(3), 128(4), 0(11), 16(12), (STACK_BASE+120)+8(18)]
    let callee_var_subst = [17u16, 3u16];
    let callee_node_map = [9u16, 17u16, 10u16, 3u16, 4u16, 11u16, 12u16, 18u16];
    let callee_precond_proofs = [12u16, 1u16, 14u16];
    let region_pub_binds: [Option<M3CallRangeBind>; 2] = [None, None];
    let exit_range_transfers = [M3ExitRangeTransfer {
        callee_pr_idx: 0,
        caller_region_idx: 1,
        caller_off_node: 11, // 0
        caller_off_eq_step: None,
        caller_len_node: 12, // 16
        caller_len_eq_step: None,
        callee_end_node: None,
        callee_end_no_ovf_step: None,
        callee_end_bound_step: None,
    }];
    let call_cert_ok = CallCert {
        callee_idx: 1,
        rsp_hint: PubOpHint {
            node: 7,
            eq_step: None,
        },
        new_rsp_raw_node: 14,
        new_rsp_node: 17,
        new_rsp_eq_step: Some(6),
        push_mem,
        ret_addr_const_node: 9,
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
    };
    let m3_call_cert_ok = M3CallCert {
        pre_releases: &[],
        region_pub_binds: &region_pub_binds,
        entry_range_binds: &[],
        exit_range_transfers: &exit_range_transfers,
        ret_edge_ranges: &edge_map_0,
        post_call_pub_range_ops: &[],
        alt_exit_range_transfers: &[],
        alt_ret_edge_ranges: &[],
        alt_post_call_pub_range_ops: &[],
    };
    let root_b0 = BlockCert {
        num_vars: 0,
        num_entry_vars: 0,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: root_fn_nodes.len() as u16,
        nodes: &b0_nodes,
        assumptions: &root_preconds,
        entry_core: root_entry_core,
        entry_overrides: &[],
        steps: &b0_steps,
        inst_hints: &[],
        term: BlockTermCert::Call(call_cert_ok),
    };
    let m3_root_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: Some(m3_call_cert_ok),
        exit_ranges: &[],
    };

    // Root Block 1 (`CODE_BASE + 5..13`): `mov rax, [rsi]; mov [rdi], rax; jmp b0`
    let b1_nodes = [
        root_fn_nodes[0],
        root_fn_nodes[1],
        root_fn_nodes[2],
        root_fn_nodes[3],
        root_fn_nodes[4],
        root_fn_nodes[5],
        root_fn_nodes[6],
        root_fn_nodes[7],
        root_fn_nodes[8],
        root_fn_nodes[9],
        root_fn_nodes[10],
        root_fn_nodes[11],
        root_fn_nodes[12],
        root_fn_nodes[13],
        SymNode::Var(0), // 14: fresh loaded word from released `[0..16)`
    ];
    let b1_fresh = [FreshVarDecl::Unconstrained];
    let b1_entry_pr = [PubMemRange {
        region_idx: 1,
        off_node: 11, // 0
        len_node: 12, // 16
    }];
    let mut h_ld_rel = empty_hint();
    h_ld_rel.mem_src = Some(MemAccessCert {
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
        load_pub_node: Some(14),
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    });
    let mut h_st_rel = empty_hint();
    h_st_rel.mem_dst = Some(MemAccessCert {
        base_node: Some(5),
        index_node: None,
        raw_addr_node: 5,
        addr_node: 5,
        addr_eq_step: None,
        region_idx: 2,
        const_off: Some(0),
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
    let b1_hints = [h_ld_rel, h_st_rel];
    let prac_ok = PubRangeAccessCert {
        pub_range_idx: 0,
        lo_ule_step: None,
        access_end_node: 0,
        access_end_no_ovf_step: None,
        range_end_node: 0,
        range_end_no_ovf_step: None,
        hi_ule_step: None,
    };
    let m3_b1_insts = [
        M3InstCert {
            releases: &[],
            pub_range_load: Some(prac_ok),
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    // Note: at `Call` return, caller non-RSP/RBP/callee-saved regs are wiped to `Secret` except RSP/RSI/RDI?
    // Here RSI (`reg 6`) and RDI (`reg 7`) are non-volatile in Windows x64 ABI -> preserved!
    let mut b1_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b1_entry_regs, 4, 7); // RSP restored to STACK_BASE + 128
    set_reg_w64(&mut b1_entry_regs, 6, 3); // RSI preserved (non-volatile)
    set_reg_w64(&mut b1_entry_regs, 7, 5); // RDI preserved (non-volatile)
    let b1_entry_core = SymCoreState {
        regs: b1_entry_regs,
        flags: cal_flags,
        rip: FALLTHROUGH,
    };
    let root_b1 = BlockCert {
        num_vars: 1,
        num_entry_vars: 0,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &b1_fresh,
        entry_node_len: root_fn_nodes.len() as u16,
        nodes: &b1_nodes,
        assumptions: &root_preconds,
        entry_core: b1_entry_core,
        entry_overrides: &[],
        steps: &root_precond_steps,
        inst_hints: &b1_hints,
        term: BlockTermCert::Jmp { edge: edge_to_b0 },
    };
    let m3_root_b1 = M3BlockCert {
        entry_pub_ranges: &b1_entry_pr,
        entry_untouched_regions: 0,
        inst_certs: &m3_b1_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };

    let root_blocks = [root_b0, root_b1];
    let m3_root_blocks = [m3_root_b0, m3_root_b1];
    let root_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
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
    let m3_root_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &m3_root_blocks,
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 0,
        func_nodes: &root_fn_nodes,
        preconditions: &root_preconds,
        regions: &root_regions,
        region_invs: &[],
        entry_core: root_entry_core,
        entry_overrides: &[],
    };
    let funcs = [root_func, cal_func];
    let m3_funcs = [m3_root_func, m3_cal_func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: Some(&m3_funcs),
    };
    assert!(check_m3_bundle(
        &bundle, &layout, &rps, &code, CODE_BASE, &rdata, RDATA_BASE
    ));

    // Negative 1: omitting `M3ExitRangeTransfer` fails (`b1` expects the released `[0..16)` range).
    let m3_call_no_xfer = M3CallCert {
        exit_range_transfers: &[],
        ..m3_call_cert_ok
    };
    let m3_root_no_xfer = [
        M3BlockCert {
            call_cert: Some(m3_call_no_xfer),
            ..m3_root_b0
        },
        m3_root_b1,
    ];
    let m3_funcs_bad1 = [
        M3FuncCert {
            blocks: &m3_root_no_xfer,
            ..m3_root_func
        },
        m3_cal_func,
    ];
    assert!(!check_m3_bundle(
        &CertBundle {
            m3_funcs: Some(&m3_funcs_bad1),
            ..bundle
        },
        &layout,
        &rps,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 2: tampering `M3ExitRangeTransfer` to claim over-wide length `32` (> `16` released).
    let xfer_wide = [M3ExitRangeTransfer {
        caller_len_node: 13, // 32 > 16
        ..exit_range_transfers[0]
    }];
    let m3_call_wide = M3CallCert {
        exit_range_transfers: &xfer_wide,
        ..m3_call_cert_ok
    };
    let b1_pr_wide = [PubMemRange {
        region_idx: 1,
        off_node: 11,
        len_node: 13,
    }];
    let m3_root_wide = [
        M3BlockCert {
            call_cert: Some(m3_call_wide),
            ..m3_root_b0
        },
        M3BlockCert {
            entry_pub_ranges: &b1_pr_wide,
            ..m3_root_b1
        },
    ];
    let m3_funcs_bad2 = [
        M3FuncCert {
            blocks: &m3_root_wide,
            ..m3_root_func
        },
        m3_cal_func,
    ];
    assert!(!check_m3_bundle(
        &CertBundle {
            m3_funcs: Some(&m3_funcs_bad2),
            ..bundle
        },
        &layout,
        &rps,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 3: tampered `PubRangeAccessCert` (`pub_range_idx: 1` out of bounds for 1-element `b1_entry_pr`).
    let bad_prac_insts = [
        M3InstCert {
            pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 1, // out of bounds for 1-element `b1_entry_pr`
                ..prac_ok
            }),
            ..m3_b1_insts[0]
        },
        m3_b1_insts[1],
    ];
    let m3_root_bad_prac = [
        m3_root_b0,
        M3BlockCert {
            entry_untouched_regions: 0,
            inst_certs: &bad_prac_insts,
            ..m3_root_b1
        },
    ];
    let m3_funcs_bad3 = [
        M3FuncCert {
            blocks: &m3_root_bad_prac,
            ..m3_root_func
        },
        m3_cal_func,
    ];
    assert!(!check_m3_bundle(
        &CertBundle {
            m3_funcs: Some(&m3_funcs_bad3),
            ..bundle
        },
        &layout,
        &rps,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn test_m3_release_val_source_stack_addr() {
    use crate::isa::model::{ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat};
    use crate::symbolic::cert::{MAX_PUB_RANGES, PubMemRange, ReleaseWitness};
    use crate::symbolic::domain::{MAX_BLOCK_NODES, compute_node_var_bounds_exec};
    use crate::symbolic::release::check_releases_at_rip_exec;
    use crate::symbolic::step::{MAX_OVERRIDES, PubOpHint, StepBlockCtx};

    let rdata = [0u8; 16];
    let dummy_pr = PubMemRange {
        region_idx: 0,
        off_node: 0,
        len_node: 0,
    };
    let rip = CODE_BASE;
    let nodes = [
        SymNode::Var(0),      // 0: stack region base == entry RSP
        SymNode::Const(256),  // 1: stack region len
        SymNode::Const(0x20), // 2: off = 0x20 == len = 0x20
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 0,
            b: 2,
            cf_in: AbsFlagPub::Const(false),
        }, // 3: rsp + 0x20
    ];
    let mut vb = [0u16; MAX_BLOCK_NODES];
    assert!(compute_node_var_bounds_exec(&nodes, 1, &mut vb));
    let regions = [MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: 0,
        len_node: 1,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let bctx = StepBlockCtx {
        num_entry_vars: 1,
        fresh_vars: &[],
        region_invs: &[],
    };
    let mut core = SymCoreState {
        regs: [AbsByte::Secret; 128],
        flags: default_sym_flags(),
        rip,
    };
    set_reg_w64(&mut core.regs, 4, 0); // RSP = node 0

    let rps_ok = [ReleasePointSpec {
        id: ReleaseId::Rp8,
        rip,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::StackAddr { disp: 0x20 },
            len_src: ReleaseValSource::Const(32),
            max_len: 32,
        },
    }];
    let mc_stack_addr = MemAccessCert {
        base_node: Some(0),
        index_node: None,
        raw_addr_node: 3,
        addr_node: 3,
        addr_eq_step: None,
        region_idx: 0,
        const_off: Some(0x20),
        off_node: 2,
        off_add_node: 3,
        off_eq_step: None,
        wb_add_node: 0,
        no_ovf_step: None,
        bound_step: None,
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let w_ok = ReleaseWitness::MemSlice {
        rp_idx: 0,
        region_idx: 0,
        rsp_hint: Some(PubOpHint {
            node: 0,
            eq_step: None,
        }),
        ptr_node: 3,
        ptr_eq_step: None,
        ptr_slot_mem: Some(mc_stack_addr),
        off_node: 2,
        off_add_node: 3,
        off_eq_step: None,
        len_node: 2,
        len_eq_step: None,
        len_slot_mem: None,
        len_bound_step: None,
        end_add_node: 0,
        end_no_ovf_step: None,
        end_bound_step: None,
    };

    let mut prs = [dummy_pr; MAX_PUB_RANGES];
    let mut pr_len = 0usize;
    let mut cv = 1u16;
    assert!(check_releases_at_rip_exec(
        &nodes,
        1,
        &regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut core,
        &[],
        0,
        &mut prs,
        &mut pr_len,
        bctx,
        &mut cv,
        &vb,
        &rps_ok,
        &[w_ok],
    ));
    assert_eq!(pr_len, 1);

    // Negative: mismatched displacement (`0x28` vs proven `rsp + 0x20`) must be rejected.
    let rps_bad_disp = [ReleasePointSpec {
        id: ReleaseId::Rp8,
        rip,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::StackAddr { disp: 0x28 },
            len_src: ReleaseValSource::Const(32),
            max_len: 32,
        },
    }];
    let mut bad_prs = [dummy_pr; MAX_PUB_RANGES];
    let mut bad_pr_len = 0usize;
    let mut bad_cv = 1u16;
    assert!(!check_releases_at_rip_exec(
        &nodes,
        1,
        &regions,
        &[],
        RDATA_BASE,
        &rdata,
        &mut core,
        &[],
        0,
        &mut bad_prs,
        &mut bad_pr_len,
        bctx,
        &mut bad_cv,
        &vb,
        &rps_bad_disp,
        &[w_ok],
    ));
    let _ = MAX_OVERRIDES;
}

#[test]
fn test_b1_pub_range_write_create_extend_empty_and_negatives() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::RepCert;
    use crate::symbolic::cert::{
        M3BlockCert, M3EdgeRangeMap, M3FuncCert, M3InstCert, MAX_PUB_RANGES, PubMemRange,
        PubRangeAccessCert, PubRangeSurviveCert, PubRangeWriteCert, PubRangeWriteMode,
    };
    use crate::symbolic::edge::check_m3_edge_ranges_exec;
    use crate::symbolic::theorems::secrecy::check_m3_bundle;

    const CODE_BASE: u64 = 0x40_0000;
    const RDATA_BASE: u64 = 0x50_0000;
    const STACK_TOP: u64 = 0x10_0000;
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
    const STACK_LEN: u64 = 512 * 1024 - 128;
    const BUF_BASE: u64 = 0x20_0000;
    const SINK_BASE: u64 = 0x30_0000;
    const BUF_LEN: u64 = 64;
    const SENTINEL_RIP: u64 = 0xdead_beef_0000_0000;

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Code (16 bytes):
    //   0..3:   48 89 06      mov [rsi], rax         (Create PubMemRange [0, 8))
    //   3..7:   48 89 46 08   mov [rsi + 8], rax     (Extend -> [0, 16))
    //   7..11:  48 8b 5e 08   mov rbx, [rsi + 8]     (pub_range_load from [0, 16))
    //   11..14: 48 89 1f      mov [rdi], rbx         (sink store into BUFFERS.tx)
    //   14..16: eb f0         jmp -16 -> 0
    let code: [u8; 16] = [
        0x48, 0x89, 0x06, // mov [rsi], rax
        0x48, 0x89, 0x46, 0x08, // mov [rsi + 8], rax
        0x48, 0x8b, 0x5e, 0x08, // mov rbx, [rsi + 8]
        0x48, 0x89, 0x1f, // mov [rdi], rbx
        0xeb, 0xf0, // jmp -16 -> 0
    ];

    let b_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(BUF_BASE),     // 3
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Const(SINK_BASE),    // 5
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 6: RSP
        SymNode::Var(0),              // 7: public rax
        SymNode::Const(0),            // 8
        SymNode::Const(8),            // 9
        SymNode::Const(16),           // 10
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 11: BUF_BASE + 8
        SymNode::Var(1),              // 12: fresh load var for mov rbx, [rsi + 8]
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);
    let b_steps = [
        precond_steps[0], // 0
        precond_steps[1], // 1
        precond_steps[2], // 2
        precond_steps[3], // 3
        precond_steps[4], // 4
        precond_steps[5], // 5
        VerifiedStep {
            out: Constraint::Ule { a: 8, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 6: 0 <= 8
        VerifiedStep {
            out: Constraint::Ule { a: 9, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 7: 8 <= 8
        VerifiedStep {
            out: Constraint::Ule { a: 10, b: 10 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 8: 16 <= 16
    ];

    let regions = [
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
    ];

    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 0, 7); // RAX = Var(0)
    set_reg_w64(&mut entry_regs, 4, 6); // RSP
    set_reg_w64(&mut entry_regs, 6, 3); // RSI = BUF_BASE
    set_reg_w64(&mut entry_regs, 7, 5); // RDI = SINK_BASE
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: CODE_BASE,
    };
    let exit_core = SymCoreState {
        regs: entry_regs,
        flags: entry_core.flags,
        rip: 0,
    };

    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };

    let mut h_st0 = empty_hint();
    h_st0.mem_dst = Some(mk_mc(1, 3, 0, 3));
    let mut h_st8 = empty_hint();
    h_st8.mem_dst = Some(mk_mc(1, 3, 8, 11));
    let mut h_ld8 = empty_hint();
    let mut ld8_mc = mk_mc(1, 3, 8, 11);
    ld8_mc.load_pub_node = Some(12);
    h_ld8.mem_src = Some(ld8_mc);
    let mut h_st_sink = empty_hint();
    h_st_sink.mem_dst = Some(mk_mc(2, 5, 0, 5));

    let b0_hints = [h_st0, h_st8, h_ld8, h_st_sink];
    let assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let nm_b0: [u16; 12] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let b0_fresh = [FreshVarDecl::Unconstrained];
    let edge_loop = EdgeCert {
        target_block: 0,
        var_subst: &[7],
        node_map: &nm_b0,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &b_steps,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let b0 = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b0_fresh,
        entry_node_len: 12,
        nodes: &b_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &b_steps,
        inst_hints: &b0_hints,
        term: BlockTermCert::Jmp { edge: edge_loop },
    };

    let m3_b0_insts = [
        // Create [0, 8)
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(PubRangeWriteCert {
                mode: PubRangeWriteMode::Create,
                target_range_idx: 0,
                new_off_node: 8,
                new_len_node: 9,
                write_off_node: 8,
                write_len_node: 9,
                write_end_node: 9,
                write_end_no_ovf_step: None,
                old_end_node: 0,
                old_end_no_ovf_step: None,
                new_end_node: 9,
                new_end_no_ovf_step: None,
                lo_ule_step: None,
                mid_ule_step: None,
                hi_ule_step: None,
            }),
            secret_store_survive: &[],
        },
        // Extend [0, 8) + [8, 16) -> [0, 16)
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(PubRangeWriteCert {
                mode: PubRangeWriteMode::Extend,
                target_range_idx: 0,
                new_off_node: 8,
                new_len_node: 10,
                write_off_node: 9,
                write_len_node: 9,
                write_end_node: 10,
                write_end_no_ovf_step: None,
                old_end_node: 9,
                old_end_no_ovf_step: None,
                new_end_node: 10,
                new_end_no_ovf_step: None,
                lo_ule_step: Some(6),
                mid_ule_step: Some(7),
                hi_ule_step: Some(8),
            }),
            secret_store_survive: &[],
        },
        // pub_range_load [rsi + 8] from [0, 16)
        M3InstCert {
            releases: &[],
            pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: Some(6),
                access_end_node: 10,
                access_end_no_ovf_step: None,
                range_end_node: 10,
                range_end_no_ovf_step: None,
                hi_ule_step: Some(8),
            }),
            pub_range_write: None,
            secret_store_survive: &[],
        },
        // Sink write [rdi] <- rbx
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];

    let m3_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &m3_b0_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let blocks = [b0];
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: 12,
        ret_addr_node: 0,
        func_nodes: &b_nodes[..12],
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
    let m3_blocks = [m3_b0];
    let m3_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &m3_blocks,
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 1,
        func_nodes: &b_nodes[..12],
        preconditions: &preconds,
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
    };
    let funcs = [func];
    let m3_funcs = [m3_func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: Some(&m3_funcs),
    };
    assert!(check_m3_bundle(
        &bundle,
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE
    ));

    // Positive 2: empty-range edge (`src_idx: u8::MAX`) with `len == 0` succeeds; `len != 0` fails.
    let dummy_pr = PubMemRange {
        region_idx: 0,
        off_node: 8,
        len_node: 8,
    };
    let src_prs = [dummy_pr; MAX_PUB_RANGES];
    let dst_pr_empty = [PubMemRange {
        region_idx: 1,
        off_node: 9,
        len_node: 8, // Const(0)
    }];
    let map_empty = [M3EdgeRangeMap {
        src_idx: u8::MAX,
        lo_ule_step: None,
        dst_end_node: 0,
        dst_end_no_ovf_step: None,
        src_end_node: 0,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    assert!(check_m3_edge_ranges_exec(
        &b_nodes,
        2,
        &regions,
        &b_steps,
        &src_prs,
        0,
        &b_nodes,
        12,
        1,
        &[7],
        &nm_b0,
        &dst_pr_empty,
        &map_empty,
    ));
    let dst_pr_nonempty = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 9, // Const(8) != 0
    }];
    assert!(!check_m3_edge_ranges_exec(
        &b_nodes,
        2,
        &regions,
        &b_steps,
        &src_prs,
        0,
        &b_nodes,
        12,
        1,
        &[7],
        &nm_b0,
        &dst_pr_nonempty,
        &map_empty,
    ));

    // Negative 1 (B1): secret value stored cannot Create a `PubMemRange`.
    let mut sec_rax_regs = entry_regs;
    for i in 0..8 {
        sec_rax_regs[i] = AbsByte::Secret;
    }
    let sec_entry = SymCoreState {
        regs: sec_rax_regs,
        ..entry_core
    };
    let sec_funcs = [FuncCert {
        entry_core: sec_entry,
        blocks: &[BlockCert {
            entry_core: sec_entry,
            ..b0
        }],
        ..func
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &sec_funcs,
            ..bundle
        },
        &SteadyStateLayoutExec {
            entry_core: sec_entry,
            ..layout
        },
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 2 (B1): secret write after a public fill drops the `PubMemRange`
    // (and claiming survival across the overlapping store also fails).
    let sec_after_code: [u8; 16] = [
        0x48, 0x89, 0x06, // 0..3:  mov [rsi], rax     (Create [0, 8))
        0x48, 0x89,
        0x0e, // 3..6:  mov [rsi], rcx     (rcx is Secret -> overlaps & drops [0, 8)!)
        0x48, 0x8b, 0x1e, // 6..9:  mov rbx, [rsi]     (pub_range_load -> must fail!)
        0x48, 0x89, 0x1f, // 9..12: mov [rdi], rbx
        0xeb, 0xf2, 0x90, 0x90, // 12..14: jmp -14 -> 0
    ];
    let mut sec_hints = b0_hints;
    sec_hints[1] = h_st0;
    let mut h_ld0 = empty_hint();
    let mut ld0_mc = mk_mc(1, 3, 0, 3);
    ld0_mc.load_pub_node = Some(12);
    h_ld0.mem_src = Some(ld0_mc);
    sec_hints[2] = h_ld0;
    let sec_after_b0 = [BlockCert {
        inst_hints: &sec_hints,
        ..b0
    }];
    let mut sec_after_insts_drop = m3_b0_insts;
    sec_after_insts_drop[1] = M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: None,
        secret_store_survive: &[],
    };
    sec_after_insts_drop[2] = M3InstCert {
        releases: &[],
        pub_range_load: Some(PubRangeAccessCert {
            pub_range_idx: 0,
            lo_ule_step: None,
            access_end_node: 9,
            access_end_no_ovf_step: None,
            range_end_node: 9,
            range_end_no_ovf_step: None,
            hi_ule_step: None,
        }),
        pub_range_write: None,
        secret_store_survive: &[],
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                blocks: &sec_after_b0,
                ..func
            }],
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[M3BlockCert {
                    entry_untouched_regions: 0,
                    inst_certs: &sec_after_insts_drop,
                    ..m3_b0
                }],
                ..m3_func
            }]),
            ..bundle
        },
        &layout,
        &[],
        &sec_after_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Even claiming survival across the overlapping store [0, 8) is rejected:
    let bad_surv = [PubRangeSurviveCert {
        pub_range_idx: 0,
        write_before_range: true,
        w_end_node: 9,
        w_end_no_ovf_step: None,
        pr_end_node: 9,
        pr_end_no_ovf_step: None,
        disj_ule_step: Some(7),
    }];
    sec_after_insts_drop[1].secret_store_survive = &bad_surv;
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                blocks: &sec_after_b0,
                ..func
            }],
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[M3BlockCert {
                    entry_untouched_regions: 0,
                    inst_certs: &sec_after_insts_drop,
                    ..m3_b0
                }],
                ..m3_func
            }]),
            ..bundle
        },
        &layout,
        &[],
        &sec_after_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn test_b1_rep_stosb_movsb_pub_range_and_negatives() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::RepCert;
    use crate::symbolic::cert::{
        M3BlockCert, M3EdgeRangeMap, M3FuncCert, M3InstCert, PubMemRange, PubRangeAccessCert,
        PubRangeWriteCert, PubRangeWriteMode,
    };
    use crate::symbolic::theorems::secrecy::check_m3_bundle;

    const CODE_BASE: u64 = 0x40_0000;
    const RDATA_BASE: u64 = 0x50_0000;
    const STACK_TOP: u64 = 0x10_0000;
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
    const STACK_LEN: u64 = 512 * 1024 - 128;
    const BUF_BASE: u64 = 0x20_0000;
    const SINK_BASE: u64 = 0x30_0000;
    const BUF_LEN: u64 = 64;
    const SENTINEL_RIP: u64 = 0xdead_beef_0000_0000;

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Part A: `rep stosb` (`0xf3 0xaa`) creates `PubMemRange [0, 1)` on `BufferRw` (Secret default),
    // then `b2` loads byte 0 via `pub_range_load` (`mov al, [rsi]`) and writes to `BUFFERS.tx`.
    // Code:
    //   0..2: f3 aa     rep stosb
    //   2..4: 8a 06     mov al, [rsi]
    //   4..6: 88 02     mov [rdx], al
    //   6..8: eb fa     jmp -6 -> +2
    let stos_code: [u8; 8] = [
        0xf3, 0xaa, // rep stosb
        0x8a, 0x06, // mov al, [rsi]
        0x88, 0x02, // mov [rdx], al
        0xeb, 0xfa, // jmp -6 -> +2
    ];

    // Nodes (`0..15` entry nodes, node 15 = `Var(1)` only in `b2`):
    //  0: SENTINEL_RIP
    //  1: STACK_BASE
    //  2: STACK_LEN
    //  3: BUF_BASE
    //  4: BUF_LEN (64)
    //  5: SINK_BASE
    //  6: RSP = STACK_BASE + 128
    //  7: Var(0) (public byte in AL)
    //  8: Const(0)
    //  9: Const(1)
    // 10: Const(BUF_BASE + 1)
    // 11: AluVal(Sub, W64, 9, 9) = 1 - 1 = 0
    // 12: AluVal(Add, W64, 3, 9) = BUF_BASE + 1
    // 13: Var(1) (fresh loaded byte in b2)
    let nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(BUF_BASE),     // 3
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Const(SINK_BASE),    // 5
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 6
        SymNode::Var(0),              // 7
        SymNode::Const(0),            // 8
        SymNode::Const(1),            // 9
        SymNode::Const(BUF_BASE + 1), // 10
        SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: 9,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 11: 1 - 1
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 3,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 12: BUF_BASE + 1
        SymNode::Var(1),              // 13
    ];
    let fn_nodes = &nodes[..13];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);
    let steps_rep = [
        precond_steps[0], // 0
        precond_steps[1], // 1
        precond_steps[2], // 2
        precond_steps[3], // 3
        precond_steps[4], // 4
        precond_steps[5], // 5
        VerifiedStep {
            out: Constraint::Eq { a: 11, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 6: 1 - 1 == 0
        VerifiedStep {
            out: Constraint::Eq { a: 12, b: 10 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 7: BUF_BASE + 1 == Const(BUF_BASE + 1)
        VerifiedStep {
            out: Constraint::Ule { a: 8, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 8: 0 <= 0
        VerifiedStep {
            out: Constraint::Ule { a: 9, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 9: 1 <= 1
    ];
    let regions = [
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
    ];

    let mut b0_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b0_regs, 0, 7); // AL public byte (Var(0))
    set_reg_w64(&mut b0_regs, 1, 9); // RCX = Const(1)
    set_reg_w64(&mut b0_regs, 2, 5); // RDX = SINK_BASE
    set_reg_w64(&mut b0_regs, 4, 6); // RSP
    set_reg_w64(&mut b0_regs, 6, 3); // RSI = BUF_BASE
    set_reg_w64(&mut b0_regs, 7, 3); // RDI = BUF_BASE
    let b0_core = SymCoreState {
        regs: b0_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: CODE_BASE,
    };

    let mut b1_regs = b0_regs;
    set_reg_w64(&mut b1_regs, 1, 8); // RCX = Const(0)
    set_reg_w64(&mut b1_regs, 7, 10); // RDI = BUF_BASE + 1
    let b1_core = SymCoreState {
        regs: b1_regs,
        flags: b0_core.flags,
        rip: CODE_BASE,
    };

    let mut b2_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b2_regs, 1, 8);
    set_reg_w64(&mut b2_regs, 2, 5); // RDX = SINK_BASE
    set_reg_w64(&mut b2_regs, 4, 6);
    set_reg_w64(&mut b2_regs, 6, 3); // RSI = BUF_BASE
    let b2_core = SymCoreState {
        regs: b2_regs,
        flags: b0_core.flags,
        rip: CODE_BASE + 2,
    };

    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };

    let assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let nm_13: [u16; 13] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];

    let edge_b0_to_b1 = EdgeCert {
        target_block: 1,
        var_subst: &[7],
        node_map: &nm_13,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &steps_rep,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let edge_b1_to_b2 = EdgeCert {
        target_block: 2,
        var_subst: &[7],
        node_map: &nm_13,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &steps_rep,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let edge_b2_loop = EdgeCert {
        target_block: 2,
        var_subst: &[7],
        node_map: &nm_13,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &steps_rep,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };

    let rc_b0 = RepCert {
        rcx_hint: PubOpHint {
            node: 9,
            eq_step: None,
        },
        zero_node: 8,
        done_edge: None,
        body_hyps: &preconds,
        body_hyp_sources: &hyp_srcs,
        body_steps: &steps_rep,
        rsi_hint: None,
        rdi_hint: Some(PubOpHint {
            node: 3,
            eq_step: None,
        }),
        src_mem: None,
        dst_mem: Some(mk_mc(1, 3, 0, 3)),
        new_rsi_raw_node: 0,
        new_rsi_node: 0,
        new_rsi_eq_step: None,
        new_rdi_raw_node: 12,
        new_rdi_node: 10,
        new_rdi_eq_step: Some(7),
        new_rcx_raw_node: 11,
        new_rcx_node: 8,
        new_rcx_eq_step: Some(6),
        loop_edge: Some(edge_b0_to_b1),
    };
    let rc_b1 = RepCert {
        rcx_hint: PubOpHint {
            node: 8,
            eq_step: None,
        },
        zero_node: 8,
        done_edge: Some(edge_b1_to_b2),
        body_hyps: &preconds,
        body_hyp_sources: &hyp_srcs,
        body_steps: &precond_steps,
        rsi_hint: None,
        rdi_hint: None,
        src_mem: None,
        dst_mem: None,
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

    let pr_0_1 = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 9,
    }];
    let map_0_to_0 = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: Some(8),
        dst_end_node: 9,
        dst_end_no_ovf_step: None,
        src_end_node: 9,
        src_end_no_ovf_step: None,
        hi_ule_step: Some(9),
    }];
    let prw_stos_create = PubRangeWriteCert {
        mode: PubRangeWriteMode::Create,
        target_range_idx: 0,
        new_off_node: 8,
        new_len_node: 9,
        write_off_node: 8,
        write_len_node: 9,
        write_end_node: 9,
        write_end_no_ovf_step: None,
        old_end_node: 0,
        old_end_no_ovf_step: None,
        new_end_node: 9,
        new_end_no_ovf_step: None,
        lo_ule_step: None,
        mid_ule_step: None,
        hi_ule_step: None,
    };

    let b0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 13,
        nodes: fn_nodes,
        assumptions: &preconds,
        entry_core: b0_core,
        entry_overrides: &[],
        steps: &steps_rep,
        inst_hints: &[],
        term: BlockTermCert::Rep(rc_b0),
    };
    let b1 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 13,
        nodes: fn_nodes,
        assumptions: &preconds,
        entry_core: b1_core,
        entry_overrides: &[],
        steps: &steps_rep,
        inst_hints: &[],
        term: BlockTermCert::Rep(rc_b1),
    };

    let mut h_b2_ld = empty_hint();
    let mut b2_ld_mc = mk_mc(1, 3, 0, 3);
    b2_ld_mc.load_pub_node = Some(13);
    h_b2_ld.mem_src = Some(b2_ld_mc);
    let mut h_b2_st = empty_hint();
    h_b2_st.mem_dst = Some(mk_mc(2, 5, 0, 5));
    let b2_hints = [h_b2_ld, h_b2_st];
    let b2_fresh = [FreshVarDecl::Unconstrained];
    let b2 = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &b2_fresh,
        entry_node_len: 13,
        nodes: &nodes,
        assumptions: &preconds,
        entry_core: b2_core,
        entry_overrides: &[],
        steps: &steps_rep,
        inst_hints: &b2_hints,
        term: BlockTermCert::Jmp { edge: edge_b2_loop },
    };

    let m3_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: Some(prw_stos_create),
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &map_0_to_0,
        call_cert: None,
        exit_ranges: &[],
    };
    let m3_b1 = M3BlockCert {
        entry_pub_ranges: &pr_0_1,
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &map_0_to_0,
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let m3_b2_insts = [
        M3InstCert {
            releases: &[],
            pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: None,
                access_end_node: 9,
                access_end_no_ovf_step: None,
                range_end_node: 9,
                range_end_no_ovf_step: None,
                hi_ule_step: None,
            }),
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    let m3_b2 = M3BlockCert {
        entry_pub_ranges: &pr_0_1,
        entry_untouched_regions: 0,
        inst_certs: &m3_b2_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &map_0_to_0,
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };

    let blocks = [b0, b1, b2];
    let m3_blocks = [m3_b0, m3_b1, m3_b2];
    let exit_core = SymCoreState { rip: 0, ..b0_core };
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: 13,
        ret_addr_node: 0,
        func_nodes: fn_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core: b0_core,
        entry_overrides: &[],
        exit_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &blocks,
    };
    let m3_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &m3_blocks,
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 1,
        func_nodes: fn_nodes,
        preconditions: &preconds,
        regions: &regions,
        region_invs: &[],
        entry_core: b0_core,
        entry_overrides: &[],
    };
    let funcs = [func];
    let m3_funcs = [m3_func];
    let bundle = CertBundle {
        funcs: &funcs,
        irq_cert_idx: None,
        m3_funcs: Some(&m3_funcs),
    };
    assert!(check_m3_bundle(
        &bundle,
        &layout,
        &[],
        &stos_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE
    ));

    // Negative B1-rep-1: secret `AL` cannot create a `PubMemRange` via `rep stosb`.
    let mut sec_al_regs = b0_regs;
    sec_al_regs[0] = AbsByte::Secret;
    let sec_al_core = SymCoreState {
        regs: sec_al_regs,
        ..b0_core
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_core: sec_al_core,
                blocks: &[
                    BlockCert {
                        entry_core: sec_al_core,
                        ..b0
                    },
                    b1,
                    b2,
                ],
                ..func
            }],
            ..bundle
        },
        &SteadyStateLayoutExec {
            entry_core: sec_al_core,
            ..layout
        },
        &[],
        &stos_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative B1-rep-2: secret `RCX` count rejected.
    let mut sec_rcx_regs = b0_regs;
    for k in 0..8 {
        sec_rcx_regs[8 + k] = AbsByte::Secret;
    }
    let sec_rcx_core = SymCoreState {
        regs: sec_rcx_regs,
        ..b0_core
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_core: sec_rcx_core,
                blocks: &[
                    BlockCert {
                        entry_core: sec_rcx_core,
                        ..b0
                    },
                    b1,
                    b2,
                ],
                ..func
            }],
            ..bundle
        },
        &SteadyStateLayoutExec {
            entry_core: sec_rcx_core,
            ..layout
        },
        &[],
        &stos_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative B1-rep-3: `DF = 1` rejected when creating a `PubMemRange` via `rep stosb`.
    let df1_core = SymCoreState {
        flags: SymFlags {
            df: AbsFlag::Const(true),
            ..b0_core.flags
        },
        ..b0_core
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_core: df1_core,
                blocks: &[
                    BlockCert {
                        entry_core: df1_core,
                        ..b0
                    },
                    b1,
                    b2,
                ],
                ..func
            }],
            ..bundle
        },
        &SteadyStateLayoutExec {
            entry_core: df1_core,
            ..layout
        },
        &[],
        &stos_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Part B: `rep movsb` (`0xf3 0xa4`) with `DF = 0` copies from `StackFrame` `PubMemRange`
    // into `BUFFERS.tx` (`is_sink: true`), and partial coverage (`rep movsq` over `[0, 4)`) fails.
    // Code:
    //   0..2: 88 06   mov [rsi], al      (Create [0, 1) on StackFrame region 0)
    //   2..4: eb 00   jmp +0 -> +4
    //   4..6: f3 a4   rep movsb          (copy StackFrame[0..1) -> BUFFERS.tx[0..1))
    //   6..8: eb fe   jmp -2 -> +6
    let movs_code: [u8; 8] = [
        0x88, 0x06, // mov [rsi], al
        0xeb, 0x00, // jmp -> +4
        0xf3, 0xa4, // rep movsb
        0xeb, 0xfe, // jmp -2 -> +6
    ];
    // Nodes:
    //  0..10 same except:
    //  10: Const(STACK_BASE + 1)
    //  11: Const(SINK_BASE + 1)
    //  12: AluVal(Sub, W64, 9, 9) = 1 - 1
    //  13: AluVal(Add, W64, 1, 9) = STACK_BASE + 1
    //  14: AluVal(Add, W64, 5, 9) = SINK_BASE + 1
    //  15: Var(1) (fresh var for rep movsb pub src load)
    let m_nodes = [
        SymNode::Const(SENTINEL_RIP),   // 0
        SymNode::Const(STACK_BASE),     // 1
        SymNode::Const(STACK_LEN),      // 2
        SymNode::Const(BUF_BASE),       // 3
        SymNode::Const(BUF_LEN),        // 4
        SymNode::Const(SINK_BASE),      // 5
        nodes[6],                       // 6: RSP
        SymNode::Var(0),                // 7: public byte in AL
        SymNode::Const(0),              // 8
        SymNode::Const(1),              // 9
        SymNode::Const(STACK_BASE + 1), // 10
        SymNode::Const(SINK_BASE + 1),  // 11
        SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: 9,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 12
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 1,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 13
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 5,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 14
        SymNode::Var(1),                // 15
        SymNode::Const(4),              // 16
        SymNode::Const(8),              // 17
    ];
    let m_fn_nodes = &m_nodes[..15];
    let m_steps = [
        precond_steps[0], // 0
        precond_steps[1], // 1
        precond_steps[2], // 2
        precond_steps[3], // 3
        precond_steps[4], // 4
        precond_steps[5], // 5
        VerifiedStep {
            out: Constraint::Eq { a: 12, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 6: 1 - 1 == 0
        VerifiedStep {
            out: Constraint::Eq { a: 13, b: 10 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 7: STACK_BASE + 1 == Const
        VerifiedStep {
            out: Constraint::Eq { a: 14, b: 11 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 8: SINK_BASE + 1 == Const
        VerifiedStep {
            out: Constraint::Ule { a: 8, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 9: 0 <= 0
        VerifiedStep {
            out: Constraint::Ule { a: 9, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 10: 1 <= 1
        VerifiedStep {
            out: Constraint::Ule { a: 17, b: 16 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 11 (actually wait 8 <= 4 is false, unused unless testing)
    ];
    let m_valid_steps = &m_steps[..11];

    let mut mb0_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut mb0_regs, 0, 7); // AL = Var(0)
    set_reg_w64(&mut mb0_regs, 1, 9); // RCX = 1
    set_reg_w64(&mut mb0_regs, 4, 6); // RSP
    set_reg_w64(&mut mb0_regs, 6, 1); // RSI = STACK_BASE
    set_reg_w64(&mut mb0_regs, 7, 5); // RDI = SINK_BASE
    let mb0_core = SymCoreState {
        regs: mb0_regs,
        flags: b0_core.flags,
        rip: CODE_BASE,
    };
    let mb1_core = SymCoreState {
        rip: CODE_BASE + 4,
        ..mb0_core
    };
    let mut mb2_regs = mb0_regs;
    set_reg_w64(&mut mb2_regs, 1, 8); // RCX = 0
    set_reg_w64(&mut mb2_regs, 6, 10); // RSI = STACK_BASE + 1
    set_reg_w64(&mut mb2_regs, 7, 11); // RDI = SINK_BASE + 1
    let mb2_core = SymCoreState {
        regs: mb2_regs,
        flags: b0_core.flags,
        rip: CODE_BASE + 4,
    };
    let mb3_core = SymCoreState {
        rip: CODE_BASE + 6,
        ..mb2_core
    };

    let nm_15: [u16; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
    let mut hm_st = empty_hint();
    hm_st.mem_dst = Some(mk_mc(0, 1, 0, 1));
    let edge_m0_1 = EdgeCert {
        target_block: 1,
        var_subst: &[7],
        node_map: &nm_15,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: m_valid_steps,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let edge_m1_2 = EdgeCert {
        target_block: 2,
        ..edge_m0_1
    };
    let edge_m2_3 = EdgeCert {
        target_block: 3,
        ..edge_m0_1
    };
    let edge_m3_loop = EdgeCert {
        target_block: 3,
        ..edge_m0_1
    };

    let stack_pr_0_1 = [PubMemRange {
        region_idx: 0,
        off_node: 8,
        len_node: 9,
    }];
    let map_stack = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: Some(9),
        dst_end_node: 9,
        dst_end_no_ovf_step: None,
        src_end_node: 9,
        src_end_no_ovf_step: None,
        hi_ule_step: Some(10),
    }];
    let mb0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 15,
        nodes: m_fn_nodes,
        assumptions: &preconds,
        entry_core: mb0_core,
        entry_overrides: &[],
        steps: m_valid_steps,
        inst_hints: &[hm_st],
        term: BlockTermCert::Jmp { edge: edge_m0_1 },
    };
    let mut mb1_src_mc = mk_mc(0, 1, 0, 1);
    mb1_src_mc.load_pub_node = Some(15);
    let rc_mb1 = RepCert {
        rcx_hint: PubOpHint {
            node: 9,
            eq_step: None,
        },
        zero_node: 8,
        done_edge: None,
        body_hyps: &preconds,
        body_hyp_sources: &hyp_srcs,
        body_steps: m_valid_steps,
        rsi_hint: Some(PubOpHint {
            node: 1,
            eq_step: None,
        }),
        rdi_hint: Some(PubOpHint {
            node: 5,
            eq_step: None,
        }),
        src_mem: Some(mb1_src_mc),
        dst_mem: Some(mk_mc(2, 5, 0, 5)),
        new_rsi_raw_node: 13,
        new_rsi_node: 10,
        new_rsi_eq_step: Some(7),
        new_rdi_raw_node: 14,
        new_rdi_node: 11,
        new_rdi_eq_step: Some(8),
        new_rcx_raw_node: 12,
        new_rcx_node: 8,
        new_rcx_eq_step: Some(6),
        loop_edge: Some(edge_m1_2),
    };
    let mb1_fresh = [FreshVarDecl::Unconstrained];
    let mb1 = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &mb1_fresh,
        entry_node_len: 15,
        nodes: &m_nodes[..16],
        assumptions: &preconds,
        entry_core: mb1_core,
        entry_overrides: &[],
        steps: m_valid_steps,
        inst_hints: &[],
        term: BlockTermCert::Rep(rc_mb1),
    };
    let rc_mb2 = RepCert {
        rcx_hint: PubOpHint {
            node: 8,
            eq_step: None,
        },
        zero_node: 8,
        done_edge: Some(edge_m2_3),
        body_hyps: &preconds,
        body_hyp_sources: &hyp_srcs,
        body_steps: m_valid_steps,
        rsi_hint: None,
        rdi_hint: None,
        src_mem: None,
        dst_mem: None,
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
    let mb2 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 15,
        nodes: m_fn_nodes,
        assumptions: &preconds,
        entry_core: mb2_core,
        entry_overrides: &[],
        steps: m_valid_steps,
        inst_hints: &[],
        term: BlockTermCert::Rep(rc_mb2),
    };
    let mb3 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 15,
        nodes: m_fn_nodes,
        assumptions: &preconds,
        entry_core: mb3_core,
        entry_overrides: &[],
        steps: m_valid_steps,
        inst_hints: &[],
        term: BlockTermCert::Jmp { edge: edge_m3_loop },
    };

    let m_m3_b0_insts = [M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: Some(PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 0,
            new_off_node: 8,
            new_len_node: 9,
            write_off_node: 8,
            write_len_node: 9,
            write_end_node: 9,
            write_end_no_ovf_step: None,
            old_end_node: 0,
            old_end_no_ovf_step: None,
            new_end_node: 9,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        }),
        secret_store_survive: &[],
    }];
    let m_m3_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &m_m3_b0_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &map_stack,
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let m_m3_b1 = M3BlockCert {
        entry_pub_ranges: &stack_pr_0_1,
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: Some(PubRangeAccessCert {
            pub_range_idx: 0,
            lo_ule_step: None,
            access_end_node: 9,
            access_end_no_ovf_step: None,
            range_end_node: 9,
            range_end_no_ovf_step: None,
            hi_ule_step: None,
        }),
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let m_m3_b2 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let m_blocks = [mb0, mb1, mb2, mb3];
    let m_m3_blocks = [m_m3_b0, m_m3_b1, m_m3_b2, m_m3_b2];
    let m_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: 15,
        ret_addr_node: 0,
        func_nodes: m_fn_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core: mb0_core,
        entry_overrides: &[],
        exit_core: SymCoreState { rip: 0, ..mb0_core },
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &m_blocks,
    };
    let m_m3_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &m_m3_blocks,
    };
    let m_layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 1,
        func_nodes: m_fn_nodes,
        preconditions: &preconds,
        regions: &regions,
        region_invs: &[],
        entry_core: mb0_core,
        entry_overrides: &[],
    };
    let m_funcs = [m_func];
    let m_m3_funcs = [m_m3_func];
    let m_bundle = CertBundle {
        funcs: &m_funcs,
        irq_cert_idx: None,
        m3_funcs: Some(&m_m3_funcs),
    };
    assert!(check_m3_bundle(
        &m_bundle,
        &m_layout,
        &[],
        &movs_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE
    ));

    // Negative B1-rep-4: partially covered source (`StackFrame[0..1)` when `rep movsq` reads 8 bytes
    // into `BUFFERS.tx`) must be rejected.
    let movsq_code: [u8; 9] = [
        0x88, 0x06, // mov [rsi], al (Create [0, 1))
        0xeb, 0x00, // jmp -> +4
        0xf3, 0x48, 0xa5, // rep movsq (8 bytes into BUFFERS.tx!)
        0xeb, 0xfe, // jmp -> +7
    ];
    // Even with term_pub_range_load trying to use [0, 1), W64 access [0, 8) is not covered;
    // and with term_pub_range_load: None, Secret StackFrame source is rejected.
    assert!(!check_m3_bundle(
        &m_bundle,
        &m_layout,
        &[],
        &movsq_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
    let m_m3_b1_no_load = M3BlockCert {
        term_pub_range_load: None,
        ..m_m3_b1
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[m_m3_b0, m_m3_b1_no_load, m_m3_b2, m_m3_b2],
                ..m_m3_func
            }]),
            ..m_bundle
        },
        &m_layout,
        &[],
        &movsq_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn test_b2_strided_secret_ranges_subrange_and_negatives() {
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

    // Code (8 bytes):
    //   0..3: 8a 04 11   mov al, [rcx + rdx]   (dynamic W8 load in StridedSecretRanges)
    //   3..5: 88 07      mov [rdi], al         (store into PubUnknown sink)
    //   5..8: 88 04 11   mov [rcx + rdx], al   (dynamic W8 store back)
    // Plus ret (`c3`) at +8 -> total 9 bytes.
    let code: [u8; 9] = [
        0x8a, 0x04, 0x11, // mov al, [rcx + rdx]
        0x88, 0x07, // mov [rdi], al
        0x88, 0x04, 0x11, // mov [rcx + rdx], al
        0xc3, // ret
    ];

    // Nodes:
    //  0: SENTINEL_RIP
    //  1: rsp (Var 0)
    //  2: Const(8) (ret slot len)
    //  3: rcx (Var 1) (StridedSecretRanges base, len 128)
    //  4: Const(128)
    //  5: rdi (Var 2) (PubUnknown sink base, len 64)
    //  6: Const(64) (also `lo` of [64, 72))
    //  7: rdx (Var 3) (dynamic index in [lo, hi))
    //  8: Const(72) (`hi` of disjoint range [64, 72))
    //  9: Const(76) (`hi` of overlapping range [64, 76))
    // 10: Const(60) (`lo` of cross-slot range [60, 68))
    // 11: Const(68) (`hi` of cross-slot range [60, 68))
    // 12: AddrVal(rsp + 8) (exit RSP)
    // Block-only:
    // 13: AddrVal(rcx + rdx)
    // 14: Var(4) (fresh public byte loaded from [rcx + rdx])
    let func_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Var(0),              // 1: rsp
        SymNode::Const(8),            // 2
        SymNode::Var(1),              // 3: rcx
        SymNode::Const(128),          // 4
        SymNode::Var(2),              // 5: rdi (sink)
        SymNode::Const(64),           // 6
        SymNode::Var(3),              // 7: idx
        SymNode::Const(72),           // 8
        SymNode::Const(76),           // 9
        SymNode::Const(60),           // 10
        SymNode::Const(68),           // 11
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 12: rsp + 8
    ];
    let block_nodes = [
        func_nodes[0],
        func_nodes[1],
        func_nodes[2],
        func_nodes[3],
        func_nodes[4],
        func_nodes[5],
        func_nodes[6],
        func_nodes[7],
        func_nodes[8],
        func_nodes[9],
        func_nodes[10],
        func_nodes[11],
        func_nodes[12],
        SymNode::AddrVal {
            base: Some(3),
            index: Some(7),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 13: rcx + rdx
        SymNode::Var(4), // 14: fresh loaded byte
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

    let run_case = |lo: u32,
                    hi: u32,
                    lo_cnode: u16,
                    hi_cnode: u16,
                    al_secret_store: bool,
                    with_read: bool|
     -> bool {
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
            Constraint::Ule { a: lo_cnode, b: 7 }, // 6: lo <= idx
            Constraint::Ult { a: 7, b: hi_cnode }, // 7: idx < hi
            Constraint::Ult { a: 7, b: 4 },        // 8: idx < 128
        ];
        let precond_steps = premise_steps(&preconds);

        let mut entry_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut entry_regs, 4, 1); // rsp
        set_reg_w64(&mut entry_regs, 1, 3); // rcx
        set_reg_w64(&mut entry_regs, 7, 5); // rdi
        set_reg_w64(&mut entry_regs, 2, 7); // rdx = idx
        if !al_secret_store && !with_read {
            entry_regs[0] = AbsByte::Const(0x42);
        }

        let entry_core = SymCoreState {
            regs: entry_regs,
            flags: default_sym_flags(),
            rip: if with_read { CODE_BASE } else { CODE_BASE + 5 },
        };
        let mut exit_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut exit_regs, 4, 12); // rsp + 8
        let exit_core = SymCoreState {
            regs: exit_regs,
            flags: default_sym_flags(),
            rip: 0,
        };

        let sr = MemSubRangeCert {
            lo,
            hi,
            lo_const_node: lo_cnode,
            hi_const_node: hi_cnode,
            lo_step: Some(6),
            hi_step: 7,
        };
        let mut h_ld = empty_hint();
        h_ld.mem_src = Some(MemAccessCert {
            base_node: Some(3),
            index_node: Some(7),
            raw_addr_node: 13,
            addr_node: 13,
            addr_eq_step: None,
            region_idx: 1,
            const_off: None,
            off_node: 7,
            off_add_node: 13,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: Some(8),
            load_pub_node: Some(14),
            sub_range: Some(sr),
            stride_slot: None,
            inv_val_cert: None,
        });
        let mut h_sink = empty_hint();
        h_sink.mem_dst = Some(MemAccessCert {
            base_node: Some(5),
            index_node: None,
            raw_addr_node: 5,
            addr_node: 5,
            addr_eq_step: None,
            region_idx: 2,
            const_off: Some(0),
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
        let mut h_st = empty_hint();
        h_st.mem_dst = Some(MemAccessCert {
            base_node: Some(3),
            index_node: Some(7),
            raw_addr_node: 13,
            addr_node: 13,
            addr_eq_step: None,
            region_idx: 1,
            const_off: None,
            off_node: 7,
            off_add_node: 13,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: Some(8),
            load_pub_node: None,
            sub_range: Some(sr),
            stride_slot: None,
            inv_val_cert: None,
        });

        let fresh = [FreshVarDecl::Unconstrained];
        let hints_all = [h_ld, h_sink, h_st];
        let hints_st = [h_st];
        let block = BlockCert {
            num_vars: if with_read { 5 } else { 4 },
            num_entry_vars: 4,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: if with_read { &fresh } else { &[] },
            entry_node_len: func_nodes.len() as u16,
            nodes: if with_read {
                &block_nodes
            } else {
                &block_nodes[..14]
            },
            assumptions: &preconds,
            entry_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: if with_read { &hints_all } else { &hints_st },
            term: BlockTermCert::Ret {
                use_alt_exit: false,
                rsp_hint: PubOpHint {
                    node: 1,
                    eq_step: None,
                },
                ret_mem: ret_mem_cert(1),
                ret_val_eq_step: None,
                new_rsp_raw_node: 12,
                new_rsp_node: 12,
                new_rsp_eq_step: None,
                exit_extra_var_subst: &[],
                exit_extra_node_map: &[],
                exit_postcond_proofs: &[],
                exit_reg_eq_steps: &reg_eq,
                exit_flag_eq_steps: [None; 8],
                exit_ov_eq_steps: &[],
            },
        };
        let blocks = [block];
        let func = FuncCert {
            entry_rip: if with_read { CODE_BASE } else { CODE_BASE + 5 },
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 4,
            num_exit_vars: 4,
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
        check_m1_cert_bundle(&bundle, &code, CODE_BASE, &rdata, RDATA_BASE, SENTINEL_RIP)
    };

    // Positive 1: dynamic read in single stride slot `[64, 72)` disjoint from `[8..24), [40..56)`
    // returns public byte, writes to sink, and public write back to `[64, 72)` succeeds.
    assert!(run_case(64, 72, 6, 8, false, true));

    // Positive 2: public `Const(0x42)` store into public `[64, 72)` succeeds.
    assert!(run_case(64, 72, 6, 8, false, false));

    // Negative 1a: `sub_range` `[64, 76)` overlaps secret range `[8..24)` within slot 1 -> rejected.
    assert!(!run_case(64, 76, 6, 9, false, true));

    // Negative 1b: `sub_range` `[60, 68)` spans two stride slots (`60/64 != 67/64`) -> rejected.
    assert!(!run_case(60, 68, 10, 11, false, true));

    // Negative 2: secret `AL` written into public `sub_range` `[64, 72)` -> rejected.
    assert!(!run_case(64, 72, 6, 8, true, false));
}

#[test]
fn test_b3_byte_aligned_imm_shift_and_negatives() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{M3BlockCert, M3FuncCert, M3InstCert};
    use crate::symbolic::theorems::secrecy::check_m3_bundle;

    const CODE_BASE: u64 = 0x1000;
    const RDATA_BASE: u64 = 0x2000;
    const STACK_TOP: u64 = 0x20_0000;
    const ISR_RIP: u64 = 0x9000;
    const SENTINEL_RIP: u64 = 0xdead_beef;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    let run_b3 = |inst_seq: &[&[u8]], store_inst: &[u8]| -> bool {
        let mut code_buf = [0u8; 32];
        let mut code_len = 0usize;
        for inst in inst_seq {
            code_buf[code_len..code_len + inst.len()].copy_from_slice(inst);
            code_len += inst.len();
        }
        code_buf[code_len..code_len + store_inst.len()].copy_from_slice(store_inst);
        code_len += store_inst.len();
        let b1_off = code_len + 2;
        code_buf[code_len..code_len + 2].copy_from_slice(&[0xeb, 0x00]); // jmp +0 (to b1)
        code_len += 2;
        code_buf[code_len..code_len + 2].copy_from_slice(&[0xeb, 0xfe]); // b1: jmp -2
        code_len += 2;
        let code = &code_buf[..code_len];

        let func_nodes = [
            SymNode::Const(STACK_TOP - 64), // 0: stack base
            SymNode::Const(64),             // 1: len (64 B)
            SymNode::Const(STACK_TOP - 8),  // 2: rsp
            SymNode::Const(0x30_0000),      // 3: BUFFERS.tx base (rdi)
            SymNode::Const(0),              // 4: 0
        ];
        let regions = [
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: 0,
                len_node: 1,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: 3,
                len_node: 1,
                default_class: RegionDefault::PubUnknown,
                is_sink: true,
                is_dma: false,
            },
        ];
        let preconds = [
            Constraint::RegionValid { base: 0, len: 1 },
            Constraint::RegionValid { base: 3, len: 1 },
            Constraint::Disjoint {
                b1: 0,
                l1: 1,
                b2: 3,
                l2: 1,
            },
        ];
        let precond_steps = premise_steps(&preconds);

        let mut entry_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut entry_regs, 4, 2); // RSP
        set_reg_w64(&mut entry_regs, 7, 3); // RDI = BUFFERS.tx
        let flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let entry_core = SymCoreState {
            regs: entry_regs,
            flags,
            rip: CODE_BASE,
        };
        let exit_core = SymCoreState {
            regs: [AbsByte::Secret; 128],
            flags,
            rip: 0,
        };
        let mut b1_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut b1_regs, 4, 2);
        set_reg_w64(&mut b1_regs, 7, 3);
        let b1_core = SymCoreState {
            regs: b1_regs,
            flags,
            rip: CODE_BASE + b1_off as u64,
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
            off_node: 4,
            off_add_node: 3,
            off_eq_step: None,
            wb_add_node: 4,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: None,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        });
        let empty_m3_cert = M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        };
        let n_insts = inst_seq.len() + 1;
        let mut hints_buf = [empty_hint(); 4];
        hints_buf[inst_seq.len()] = h_store;
        let hints = &hints_buf[..n_insts];

        let inst_certs_buf = [empty_m3_cert; 4];
        let inst_certs = &inst_certs_buf[..n_insts];

        let hyp_srcs: [Option<u16>; 3] = [Some(0), Some(1), Some(2)];
        let b0_edge = EdgeCert {
            target_block: 1,
            var_subst: &[],
            node_map: &[0, 1, 2, 3, 4],
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &precond_steps,
            assumption_proofs: &[0, 1, 2],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let b1_edge = EdgeCert {
            target_block: 1,
            var_subst: &[],
            node_map: &[0, 1, 2, 3, 4],
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &precond_steps,
            assumption_proofs: &[0, 1, 2],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };

        let b0 = BlockCert {
            num_vars: 0,
            num_entry_vars: 0,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &func_nodes,
            assumptions: &preconds,
            entry_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: hints,
            term: BlockTermCert::Jmp { edge: b0_edge },
        };
        let b1 = BlockCert {
            num_vars: 0,
            num_entry_vars: 0,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &func_nodes,
            assumptions: &preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: b1_edge },
        };
        let blocks = [b0, b1];

        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_blocks = [m3_b0, m3_b1];

        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(ISR_RIP),
            isr_frame_region: None,
            num_func_vars: 0,
            num_exit_vars: 0,
            entry_func_node_len: func_nodes.len() as u16,
            ret_addr_node: 4,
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
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let funcs = [func];
        let m3_funcs = [m3_func];
        let bundle = CertBundle {
            funcs: &funcs,
            irq_cert_idx: None,
            m3_funcs: Some(&m3_funcs),
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_TOP,
            run_network_rip: CODE_BASE,
            isr_entry_rip: ISR_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 0,
            func_nodes: &func_nodes,
            preconditions: &preconds,
            regions: &regions,
            region_invs: &[],
            entry_core,
            entry_overrides: &[],
        };
        check_m3_bundle(&bundle, &layout, &[], code, CODE_BASE, &rdata, RDATA_BASE)
    };

    // W64 shl 8 zeroes AL (byte 0) and leaves AH (byte 1) Secret.
    let shl_rax_8: &[u8] = &[0x48, 0xc1, 0xe0, 0x08];
    let mov_rdi_al: &[u8] = &[0x88, 0x07];
    let mov_rdi_ah: &[u8] = &[0x88, 0x27];
    assert!(run_b3(&[shl_rax_8], mov_rdi_al));
    assert!(!run_b3(&[shl_rax_8], mov_rdi_ah));

    // W16 shr 8 zeroes AH (byte 1) and leaves AL (byte 0) Secret.
    let shr_ax_8: &[u8] = &[0x66, 0xc1, 0xe8, 0x08];
    assert!(run_b3(&[shr_ax_8], mov_rdi_ah));
    assert!(!run_b3(&[shr_ax_8], mov_rdi_al));

    // W32 shr 8 zeroes byte 3 (verified by shifting byte 3 down into AL),
    // while byte 2 stays Secret.
    let shr_eax_8: &[u8] = &[0xc1, 0xe8, 0x08];
    let shr_eax_24: &[u8] = &[0xc1, 0xe8, 0x18];
    let shr_eax_16: &[u8] = &[0xc1, 0xe8, 0x10];
    assert!(run_b3(&[shr_eax_8, shr_eax_24], mov_rdi_al));
    assert!(!run_b3(&[shr_eax_8, shr_eax_16], mov_rdi_al));

    // W64 shr 8 zeroes byte 7 while bytes 0..7 remain Secret (shifted down to AL).
    let shr_rax_8: &[u8] = &[0x48, 0xc1, 0xe8, 0x08];
    let shr_rax_56: &[u8] = &[0x48, 0xc1, 0xe8, 0x38];
    let shr_rax_48: &[u8] = &[0x48, 0xc1, 0xe8, 0x30];
    assert!(run_b3(&[shr_rax_8, shr_rax_56], mov_rdi_al));
    assert!(!run_b3(&[shr_rax_8, shr_rax_48], mov_rdi_al));

    // Negative: non-byte-aligned immediate shift (`shl rax, 7`) leaves AL Secret -> rejected.
    let shl_rax_7: &[u8] = &[0x48, 0xc1, 0xe0, 0x07];
    assert!(!run_b3(&[shl_rax_7], mov_rdi_al));
}

#[test]
fn m3_b4a_merge_positive_and_negative_tests() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{
        M3BlockCert, M3EdgeRangeMap, M3FuncCert, M3InstCert, PubMemRange, PubRangeAccessCert,
        PubRangeOp, PubRangeWriteCert, PubRangeWriteMode,
    };
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    const BUF_BASE: u64 = 0x3000;
    const BUF_LEN: u64 = 128;
    const SINK_BASE: u64 = 0x4000;
    const CODE_BASE: u64 = 0x10000;
    const STACK_TOP: u64 = 0x10_1000;
    const STACK_BASE: u64 = 0x10_0000;
    const STACK_LEN: u64 = 0x1000;
    const SENTINEL_RIP: u64 = 0x9_0000;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Code (2 blocks):
    //   b0 (0..9):
    //     0..3:  48 89 06      mov [rsi], rax         (Create [0, 8))
    //     3..7:  48 89 46 08   mov [rsi + 8], rax     (Create [8, 16))
    //     7..9:  eb 00         jmp +0 -> 9            (term_pub_range_ops: Merge [0,8)+[8,16)->[0,16))
    //   b1 (9..18):
    //     9..13:  48 8b 5e 08  mov rbx, [rsi + 8]     (load from merged [0, 16))
    //     13..16: 48 89 1f     mov [rdi], rbx         (sink store)
    //     16..18: eb ed        jmp -19 -> 0
    let code: [u8; 18] = [
        0x48, 0x89, 0x06, 0x48, 0x89, 0x46, 0x08, 0xeb, 0x00, 0x48, 0x8b, 0x5e, 0x08, 0x48, 0x89,
        0x1f, 0xeb, 0xee,
    ];

    // Shared nodes[0..14]:
    //   0: Const(SENTINEL_RIP), 1: Const(STACK_BASE), 2: Const(STACK_LEN),
    //   3: Const(BUF_BASE), 4: Const(BUF_LEN), 5: Const(SINK_BASE),
    //   6: RSP (STACK_BASE + 128), 7: Var(0) (public rax),
    //   8: Const(0), 9: Const(8), 10: Const(16), 11: Const(12), 12: Const(24),
    //   13: BUF_BASE + 8
    let fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(BUF_BASE),     // 3
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Const(SINK_BASE),    // 5
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 6: RSP
        SymNode::Var(0),              // 7: public rax
        SymNode::Const(0),            // 8
        SymNode::Const(8),            // 9
        SymNode::Const(16),           // 10
        SymNode::Const(12),           // 11
        SymNode::Const(24),           // 12
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 13: BUF_BASE + 8
    ];
    let b1_nodes = [
        fn_nodes[0],
        fn_nodes[1],
        fn_nodes[2],
        fn_nodes[3],
        fn_nodes[4],
        fn_nodes[5],
        fn_nodes[6],
        fn_nodes[7],
        fn_nodes[8],
        fn_nodes[9],
        fn_nodes[10],
        fn_nodes[11],
        fn_nodes[12],
        fn_nodes[13],
        SymNode::Var(1), // 14: fresh load var for [rsi + 8]
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);
    let regions = [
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
    ];
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 0, 7); // RAX = Var(0)
    set_reg_w64(&mut entry_regs, 4, 6); // RSP
    set_reg_w64(&mut entry_regs, 6, 3); // RSI
    set_reg_w64(&mut entry_regs, 7, 5); // RDI
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: CODE_BASE,
    };
    let b1_entry_core = SymCoreState {
        rip: CODE_BASE + 9,
        ..entry_core
    };

    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let mut h_st0 = empty_hint();
    h_st0.mem_dst = Some(mk_mc(1, 3, 0, 3));
    let mut h_st8 = empty_hint();
    h_st8.mem_dst = Some(mk_mc(1, 3, 8, 13));
    let mut h_ld8 = empty_hint();
    let mut ld8_mc = mk_mc(1, 3, 8, 13);
    ld8_mc.load_pub_node = Some(14);
    h_ld8.mem_src = Some(ld8_mc);
    let mut h_st_sink = empty_hint();
    h_st_sink.mem_dst = Some(mk_mc(2, 5, 0, 5));

    let assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let nm_14: [u16; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];
    let b0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &fn_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &[h_st0, h_st8],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 1,
                var_subst: &[7],
                node_map: &nm_14,
                edge_hyps: &preconds,
                edge_hyp_sources: &hyp_srcs,
                edge_steps: &precond_steps,
                assumption_proofs: &assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            },
        },
    };
    let b1 = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[FreshVarDecl::Unconstrained],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &b1_nodes,
        assumptions: &preconds,
        entry_core: b1_entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &[h_ld8, h_st_sink],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 0,
                var_subst: &[7],
                node_map: &nm_14,
                edge_hyps: &preconds,
                edge_hyp_sources: &hyp_srcs,
                edge_steps: &precond_steps,
                assumption_proofs: &assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            },
        },
    };

    let create_0_8 = PubRangeWriteCert {
        mode: PubRangeWriteMode::Create,
        target_range_idx: 0,
        new_off_node: 8,
        new_len_node: 9,
        write_off_node: 8,
        write_len_node: 9,
        write_end_node: 9,
        write_end_no_ovf_step: None,
        old_end_node: 0,
        old_end_no_ovf_step: None,
        new_end_node: 9,
        new_end_no_ovf_step: None,
        lo_ule_step: None,
        mid_ule_step: None,
        hi_ule_step: None,
    };
    let create_8_8 = PubRangeWriteCert {
        new_off_node: 9,
        write_off_node: 9,
        write_end_node: 10,
        new_end_node: 10,
        ..create_0_8
    };
    let m3_b0_insts = [
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(create_0_8),
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(create_8_8),
            secret_store_survive: &[],
        },
    ];
    let merge_0_16 = [PubRangeOp::Merge {
        idx_a: 0,
        idx_b: 1,
        new_off_node: 8,  // 0
        new_len_node: 10, // 16
        end_a_node: 9,    // 8
        end_a_no_ovf_step: None,
        end_b_node: 10, // 16
        end_b_no_ovf_step: None,
        new_end_node: 10, // 16
        new_end_no_ovf_step: None,
        ba_lo_ule_step: None,
        ab_overlap_ule_step: None,
        new_hi_ule_step: None,
    }];
    let map_0_to_0 = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 10,
        dst_end_no_ovf_step: None,
        src_end_node: 10,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let b1_entry_pr = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 10,
    }];
    let m3_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &m3_b0_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &merge_0_16,
        edge_ranges: &map_0_to_0,
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let m3_b1_insts = [
        M3InstCert {
            releases: &[],
            pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: None,
                access_end_node: 10,
                access_end_no_ovf_step: None,
                range_end_node: 10,
                range_end_no_ovf_step: None,
                hi_ule_step: None,
            }),
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    let m3_b1 = M3BlockCert {
        entry_pub_ranges: &b1_entry_pr,
        entry_untouched_regions: 0,
        inst_certs: &m3_b1_insts,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core: entry_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[b0, b1],
    };
    let m3_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &[m3_b0, m3_b1],
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 1,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
    };

    // 1. Positive B4a contiguous merge: [0, 8) + [8, 16) -> [0, 16).
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[func],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_func])
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 2. Positive B4a overlapping merge: [0, 8) + [4, 12) -> [0, 12).
    let mut overlap_code = code;
    overlap_code[6] = 0x04; // mov [rsi + 4], rax
    overlap_code[12] = 0x04; // mov rbx, [rsi + 4]
    let mut h_st4 = empty_hint();
    let ovl_mc = MemAccessCert {
        const_off: Some(4),
        addr_node: 14,
        off_add_node: 14,
        ..mk_mc(1, 3, 4, 14)
    };
    h_st4.mem_dst = Some(ovl_mc);
    let mut h_ld4 = empty_hint();
    let mut ld4_mc = ovl_mc;
    ld4_mc.load_pub_node = Some(15);
    h_ld4.mem_src = Some(ld4_mc);
    let mut fn_nodes_ovl = [SymNode::Const(0); 15];
    fn_nodes_ovl[..14].copy_from_slice(&fn_nodes);
    fn_nodes_ovl[14] = SymNode::AddrVal {
        base: Some(3),
        index: None,
        scale: 1,
        disp: 4,
        mask: u64::MAX,
    };
    let mut b1_nodes_ovl = [SymNode::Const(0); 16];
    b1_nodes_ovl[..15].copy_from_slice(&fn_nodes_ovl);
    b1_nodes_ovl[15] = SymNode::Var(1);
    let nm_15: [u16; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
    let b0_ovl = BlockCert {
        entry_node_len: 15,
        nodes: &fn_nodes_ovl,
        inst_hints: &[h_st0, h_st4],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_15,
                ..match b0.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b0
    };
    let b1_ovl = BlockCert {
        entry_node_len: 15,
        nodes: &b1_nodes_ovl,
        inst_hints: &[h_ld4, h_st_sink],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_15,
                ..match b1.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b1
    };
    let mut fn_nodes_ovl_ext = [SymNode::Const(0); 16];
    fn_nodes_ovl_ext[..15].copy_from_slice(&fn_nodes_ovl);
    fn_nodes_ovl_ext[15] = SymNode::Const(4);
    let mut b0_ovl_nodes = [SymNode::Const(0); 16];
    b0_ovl_nodes.copy_from_slice(&fn_nodes_ovl_ext);
    let mut b1_ovl_nodes = [SymNode::Const(0); 17];
    b1_ovl_nodes[..16].copy_from_slice(&fn_nodes_ovl_ext);
    b1_ovl_nodes[16] = SymNode::Var(1);
    let mut ld4_mc2 = ld4_mc;
    ld4_mc2.load_pub_node = Some(16);
    h_ld4.mem_src = Some(ld4_mc2);
    let nm_16: [u16; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    let ovl_b0 = BlockCert {
        entry_node_len: 16,
        nodes: &b0_ovl_nodes,
        inst_hints: &[h_st0, h_st4],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_16,
                ..match b0.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b0_ovl
    };
    let ovl_b1 = BlockCert {
        entry_node_len: 16,
        nodes: &b1_ovl_nodes,
        inst_hints: &[h_ld4, h_st_sink],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_16,
                ..match b1.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b1_ovl
    };
    let create_4_8 = PubRangeWriteCert {
        new_off_node: 15,
        write_off_node: 15,
        write_end_node: 11, // 4 + 8 = 12
        new_end_node: 11,
        ..create_0_8
    };
    let merge_0_12 = [PubRangeOp::Merge {
        idx_a: 0,
        idx_b: 1,
        new_off_node: 8,  // 0
        new_len_node: 11, // 12
        end_a_node: 9,    // 8
        end_a_no_ovf_step: None,
        end_b_node: 11, // 12
        end_b_no_ovf_step: None,
        new_end_node: 11, // 12
        new_end_no_ovf_step: None,
        ba_lo_ule_step: None,
        ab_overlap_ule_step: None,
        new_hi_ule_step: None,
    }];
    let map_0_to_0_12 = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 11,
        dst_end_no_ovf_step: None,
        src_end_node: 11,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let ovl_b1_pr = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 11,
    }];
    let ovl_m3_b0_insts = [
        m3_b0_insts[0],
        M3InstCert {
            pub_range_write: Some(create_4_8),
            ..m3_b0_insts[1]
        },
    ];
    let ovl_m3_b0 = M3BlockCert {
        entry_untouched_regions: 0,
        inst_certs: &ovl_m3_b0_insts,
        term_pub_range_ops: &merge_0_12,
        edge_ranges: &map_0_to_0_12,
        ..m3_b0
    };
    let ovl_m3_b1_insts = [
        M3InstCert {
            pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: None,
                access_end_node: 11,
                access_end_no_ovf_step: None,
                range_end_node: 11,
                range_end_no_ovf_step: None,
                hi_ule_step: None,
            }),
            ..m3_b1_insts[0]
        },
        m3_b1_insts[1],
    ];
    let ovl_m3_b1 = M3BlockCert {
        entry_pub_ranges: &ovl_b1_pr,
        entry_untouched_regions: 0,
        inst_certs: &ovl_m3_b1_insts,
        ..m3_b1
    };
    let ovl_func = FuncCert {
        entry_func_node_len: 16,
        func_nodes: &fn_nodes_ovl_ext,
        blocks: &[ovl_b0, ovl_b1],
        ..func
    };
    let ovl_layout = SteadyStateLayoutExec {
        func_nodes: &fn_nodes_ovl_ext,
        ..layout
    };
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[ovl_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[ovl_m3_b0, ovl_m3_b1],
                ..m3_func
            }]),
        },
        &ovl_layout,
        &[],
        &overlap_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 3. Negative B4a: gap between ranges ([0, 8) + [9, 17) cannot merge).
    let mut gap_code = code;
    gap_code[6] = 0x09; // mov [rsi + 9], rax
    let mut gap_fn_nodes = [SymNode::Const(0); 16];
    gap_fn_nodes[..14].copy_from_slice(&fn_nodes);
    gap_fn_nodes[14] = SymNode::AddrVal {
        base: Some(3),
        index: None,
        scale: 1,
        disp: 9,
        mask: u64::MAX,
    };
    gap_fn_nodes[15] = SymNode::Const(9);
    let mut gap_b1_nodes = [SymNode::Const(0); 17];
    gap_b1_nodes[..16].copy_from_slice(&gap_fn_nodes);
    gap_b1_nodes[16] = SymNode::Var(1);
    let mut h_st9 = empty_hint();
    h_st9.mem_dst = Some(mk_mc(1, 3, 9, 14));
    let gap_b0 = BlockCert {
        entry_node_len: 16,
        nodes: &gap_fn_nodes,
        inst_hints: &[h_st0, h_st9],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_16,
                ..match b0.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b0
    };
    let gap_b1 = BlockCert {
        entry_node_len: 16,
        nodes: &gap_b1_nodes,
        inst_hints: &[
            InstCertHint {
                mem_src: Some(MemAccessCert {
                    load_pub_node: Some(16),
                    ..mk_mc(1, 3, 8, 13)
                }),
                ..empty_hint()
            },
            h_st_sink,
        ],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_16,
                ..match b1.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b1
    };
    let create_9_8 = PubRangeWriteCert {
        new_off_node: 15,
        write_off_node: 15,
        write_end_node: 12, // 24 >= 9 + 8 = 17
        new_end_node: 12,
        ..create_0_8
    };
    // Actually use exact Const(17) for 9+8 so Create succeeds and ONLY Merge rejects the 1-byte gap!
    let mut gap_fn_nodes2 = [SymNode::Const(0); 17];
    gap_fn_nodes2[..16].copy_from_slice(&gap_fn_nodes);
    gap_fn_nodes2[16] = SymNode::Const(17);
    let mut gap_b1_nodes2 = [SymNode::Const(0); 18];
    gap_b1_nodes2[..17].copy_from_slice(&gap_fn_nodes2);
    gap_b1_nodes2[17] = SymNode::Var(1);
    let nm_17: [u16; 17] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let create_9_8_exact = PubRangeWriteCert {
        new_off_node: 15,
        write_off_node: 15,
        write_end_node: 16, // 17
        new_end_node: 16,   // 17
        ..create_0_8
    };
    let gap_merge = [PubRangeOp::Merge {
        idx_a: 0,
        idx_b: 1,
        new_off_node: 8,  // 0
        new_len_node: 10, // 16
        end_a_node: 9,    // 8
        end_a_no_ovf_step: None,
        end_b_node: 16, // 17
        end_b_no_ovf_step: None,
        new_end_node: 10, // 16 <= 17
        new_end_no_ovf_step: None,
        ba_lo_ule_step: None,
        ab_overlap_ule_step: None, // must check 9 <= 8 -> false!
        new_hi_ule_step: None,
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_func_node_len: 17,
                func_nodes: &gap_fn_nodes2,
                blocks: &[
                    BlockCert {
                        entry_node_len: 17,
                        nodes: &gap_fn_nodes2,
                        term: BlockTermCert::Jmp {
                            edge: EdgeCert {
                                node_map: &nm_17,
                                ..match gap_b0.term {
                                    BlockTermCert::Jmp { ref edge } => *edge,
                                    _ => unreachable!(),
                                }
                            },
                        },
                        ..gap_b0
                    },
                    BlockCert {
                        entry_node_len: 17,
                        nodes: &gap_b1_nodes2,
                        inst_hints: &[
                            InstCertHint {
                                mem_src: Some(MemAccessCert {
                                    load_pub_node: Some(17),
                                    ..mk_mc(1, 3, 8, 13)
                                }),
                                ..empty_hint()
                            },
                            h_st_sink
                        ],
                        term: BlockTermCert::Jmp {
                            edge: EdgeCert {
                                node_map: &nm_17,
                                ..match gap_b1.term {
                                    BlockTermCert::Jmp { ref edge } => *edge,
                                    _ => unreachable!(),
                                }
                            },
                        },
                        ..gap_b1
                    },
                ],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &[
                            m3_b0_insts[0],
                            M3InstCert {
                                pub_range_write: Some(create_9_8_exact),
                                ..m3_b0_insts[1]
                            },
                        ],
                        term_pub_range_ops: &gap_merge,
                        ..m3_b0
                    },
                    m3_b1,
                ],
                ..m3_func
            }]),
        },
        &SteadyStateLayoutExec {
            func_nodes: &gap_fn_nodes2,
            ..layout
        },
        &[],
        &gap_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
    let _ = create_9_8;

    // 4. Negative B4a: mismatched regions (`pr_a` on region 1, `pr_b` on region 0).
    let mis_code = code;
    // Replace inst 1 (`mov [rsi + 8], rax`) with `mov [rsp + 8], rax` (`48 89 44 24 08` -> adjust offsets)
    // Use separate 19-byte buffer so instruction 1 writes into region 0 (`rsp`).
    let mis_bytes: [u8; 19] = [
        0x48, 0x89, 0x06, // 0..3:  mov [rsi], rax
        0x48, 0x89, 0x44, 0x24, 0x08, // 3..8:  mov [rsp + 8], rax (region 0!)
        0xeb, 0x00, // 8..10: jmp +0 -> 10
        0x48, 0x8b, 0x5e, 0x08, // 10..14: mov rbx, [rsi + 8]
        0x48, 0x89, 0x1f, // 14..17: mov [rdi], rbx
        0xeb, 0xed, // 17..19: jmp -19 -> 0
    ];
    let mut mis_nodes = [SymNode::Const(0); 17];
    mis_nodes[..14].copy_from_slice(&fn_nodes);
    mis_nodes[14] = SymNode::Const(128);
    mis_nodes[15] = SymNode::Const(136);
    mis_nodes[16] = SymNode::AddrVal {
        base: Some(6),
        index: None,
        scale: 1,
        disp: 8,
        mask: u64::MAX,
    };
    let mut mis_b1_nodes = [SymNode::Const(0); 18];
    mis_b1_nodes[..17].copy_from_slice(&mis_nodes);
    mis_b1_nodes[17] = SymNode::Var(1);
    let mut h_st_stk = empty_hint();
    h_st_stk.mem_dst = Some(MemAccessCert {
        base_node: Some(1),
        addr_node: 16,
        off_add_node: 16,
        region_idx: 0,
        const_off: Some(136),
        ..mk_mc(0, 1, 136, 16)
    });
    let create_stk = PubRangeWriteCert {
        new_off_node: 15,
        write_off_node: 15,
        write_end_node: 15, // intentionally testing region mismatch check before/during Merge; use exact 144:
        ..create_0_8
    };
    let mut mis_nodes2 = [SymNode::Const(0); 18];
    mis_nodes2[..17].copy_from_slice(&mis_nodes);
    mis_nodes2[17] = SymNode::Const(144);
    let mut mis_b1_nodes2 = [SymNode::Const(0); 19];
    mis_b1_nodes2[..18].copy_from_slice(&mis_nodes2);
    mis_b1_nodes2[18] = SymNode::Var(1);
    let nm_18: [u16; 18] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
    let create_stk_exact = PubRangeWriteCert {
        new_off_node: 15,
        write_off_node: 15,
        write_end_node: 17,
        new_end_node: 17,
        ..create_stk
    };
    let mis_b0 = BlockCert {
        entry_node_len: 18,
        nodes: &mis_nodes2,
        inst_hints: &[h_st0, h_st_stk],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 1,
                node_map: &nm_18,
                ..match b0.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b0
    };
    let mis_b1 = BlockCert {
        entry_node_len: 18,
        nodes: &mis_b1_nodes2,
        entry_core: SymCoreState {
            rip: CODE_BASE + 10,
            ..b1_entry_core
        },
        inst_hints: &[
            InstCertHint {
                mem_src: Some(MemAccessCert {
                    load_pub_node: Some(18),
                    ..mk_mc(1, 3, 8, 13)
                }),
                ..empty_hint()
            },
            h_st_sink,
        ],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 0,
                node_map: &nm_18,
                ..match b1.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b1
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_func_node_len: 18,
                func_nodes: &mis_nodes2,
                blocks: &[mis_b0, mis_b1],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &[
                            m3_b0_insts[0],
                            M3InstCert {
                                pub_range_write: Some(create_stk_exact),
                                ..m3_b0_insts[1]
                            }
                        ],
                        ..m3_b0
                    },
                    m3_b1,
                ],
                ..m3_func
            }]),
        },
        &SteadyStateLayoutExec {
            func_nodes: &mis_nodes2,
            ..layout
        },
        &[],
        &mis_bytes,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
    let _ = mis_b1_nodes;
    let _ = mis_code;

    // 5. Negative B4a: addition overflow / missing `NoOverflowAdd` step.
    // Replace `end_a_node` with symbolic `SymNode::Var(0) + Const(0)` (AluVal Add without `NoOverflowAdd` step -> rejected).
    let mut novf_nodes = [SymNode::Const(0); 15];
    novf_nodes[..14].copy_from_slice(&fn_nodes);
    novf_nodes[14] = SymNode::AluVal {
        bin_op: AluOp::Add,
        w: Width::W64,
        a: 8,
        b: 9,
        cf_in: AbsFlagPub::Const(false),
    }; // non-Const 0 + 8 with no `NoOverflowAdd` step
    let mut novf_b1_nodes = [SymNode::Const(0); 16];
    novf_b1_nodes[..15].copy_from_slice(&novf_nodes);
    novf_b1_nodes[15] = SymNode::Var(1);
    let merge_no_ovf = [PubRangeOp::Merge {
        idx_a: 0,
        idx_b: 1,
        new_off_node: 8,
        new_len_node: 10,
        end_a_node: 14, // missing `end_a_no_ovf_step`!
        end_a_no_ovf_step: None,
        end_b_node: 10,
        end_b_no_ovf_step: None,
        new_end_node: 10,
        new_end_no_ovf_step: None,
        ba_lo_ule_step: None,
        ab_overlap_ule_step: None,
        new_hi_ule_step: None,
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_func_node_len: 15,
                func_nodes: &novf_nodes,
                blocks: &[
                    BlockCert {
                        entry_node_len: 15,
                        nodes: &novf_nodes,
                        term: BlockTermCert::Jmp {
                            edge: EdgeCert {
                                node_map: &nm_15,
                                ..match b0.term {
                                    BlockTermCert::Jmp { ref edge } => *edge,
                                    _ => unreachable!(),
                                }
                            },
                        },
                        ..b0
                    },
                    BlockCert {
                        entry_node_len: 15,
                        nodes: &novf_b1_nodes,
                        inst_hints: &[
                            InstCertHint {
                                mem_src: Some(MemAccessCert {
                                    load_pub_node: Some(15),
                                    ..mk_mc(1, 3, 8, 13)
                                }),
                                ..empty_hint()
                            },
                            h_st_sink
                        ],
                        term: BlockTermCert::Jmp {
                            edge: EdgeCert {
                                node_map: &nm_15,
                                ..match b1.term {
                                    BlockTermCert::Jmp { ref edge } => *edge,
                                    _ => unreachable!(),
                                }
                            },
                        },
                        ..b1
                    },
                ],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        term_pub_range_ops: &merge_no_ovf,
                        ..m3_b0
                    },
                    m3_b1,
                ],
                ..m3_func
            }]),
        },
        &SteadyStateLayoutExec {
            func_nodes: &novf_nodes,
            ..layout
        },
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 6. Negative B4a: over-wide `new_len` (`new_len = 24`, `new_end = 24 > end_b = 16`).
    let merge_over_wide = [PubRangeOp::Merge {
        idx_a: 0,
        idx_b: 1,
        new_off_node: 8,
        new_len_node: 12, // 24
        end_a_node: 9,
        end_a_no_ovf_step: None,
        end_b_node: 10,
        end_b_no_ovf_step: None,
        new_end_node: 12, // 24 > 16
        new_end_no_ovf_step: None,
        ba_lo_ule_step: None,
        ab_overlap_ule_step: None,
        new_hi_ule_step: None,
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[func],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        term_pub_range_ops: &merge_over_wide,
                        ..m3_b0
                    },
                    m3_b1,
                ],
                ..m3_func
            }]),
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 7. Negative B4a: intervening secret store invalidates one range before Merge.
    //    b0 stores [0, 8) public, [8, 16) public, then `mov [rsi], rcx` (`Secret`) drops [0, 8).
    let sec_drop_code: [u8; 21] = [
        0x48, 0x89, 0x06, // 0..3:  mov [rsi], rax     (Create [0, 8))
        0x48, 0x89, 0x46, 0x08, // 3..7:  mov [rsi + 8], rax (Create [8, 16))
        0x48, 0x89, 0x0e, // 7..10: mov [rsi], rcx     (Secret store drops [0, 8))
        0xeb, 0x00, // 10..12: jmp +0 -> 12
        0x48, 0x8b, 0x5e, 0x08, // 12..16: mov rbx, [rsi + 8]
        0x48, 0x89, 0x1f, // 16..19: mov [rdi], rbx
        0xeb, 0xea, // 19..21: jmp -22 -> 0
    ];
    let mut h_st_sec0 = empty_hint();
    h_st_sec0.mem_dst = Some(mk_mc(1, 3, 0, 3));
    let sec_b0 = BlockCert {
        inst_hints: &[h_st0, h_st8, h_st_sec0],
        ..b0
    };
    let sec_b1 = BlockCert {
        entry_core: SymCoreState {
            rip: CODE_BASE + 12,
            ..b1_entry_core
        },
        ..b1
    };
    let sec_m3_b0_insts = [
        m3_b0_insts[0],
        m3_b0_insts[1],
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[], // drops [0, 8) -> only 1 range survives!
        },
    ];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                blocks: &[sec_b0, sec_b1],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &sec_m3_b0_insts,
                        ..m3_b0
                    },
                    m3_b1
                ],
                ..m3_func
            }]),
        },
        &layout,
        &[],
        &sec_drop_code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn m3_b4a_post_call_merge_positive_and_negative_test() {
    use crate::isa::model::{ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat};
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{
        M3BlockCert, M3CallCert, M3CallRangeBind, M3EdgeRangeMap, M3ExitRangeTransfer, M3FuncCert,
        M3InstCert, PubMemRange, PubRangeAccessCert, PubRangeOp, PubRangeWriteCert,
        PubRangeWriteMode, ReleaseWitness,
    };
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    const BUF_BASE: u64 = 0x3000;
    const BUF_LEN: u64 = 128;
    const SINK_BASE: u64 = 0x4000;
    const CODE_BASE: u64 = 0x10000;
    const FALLTHROUGH: u64 = 0x10008;
    const CALLEE_RIP: u64 = 0x11000;
    const STACK_TOP: u64 = 0x10_1000;
    const STACK_BASE: u64 = 0x10_0000;
    const STACK_LEN: u64 = 0x1000;
    const SENTINEL_RIP: u64 = 0x9_0000;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Code at CODE_BASE (0x10000):
    //   0..3:   48 89 06       mov [rsi], rax         (caller Create [0, 8) on region 1)
    //   3..8:   e8 f8 0f 00 00 call +0x0ff8 -> 0x11000 (callee releases [8, 16) on region 1)
    //   8..12:  48 8b 5e 08    mov rbx, [rsi + 8]     (b1 load from post-call merged [0, 16))
    //   12..15: 48 89 1f       mov [rdi], rbx         (sink store)
    //   15..17: eb f7          jmp -9 -> 0x10008 (FALLTHROUGH)
    // Callee at CALLEE_RIP (0x11000, offset 0x1000):
    //   c3                     ret
    let mut code = [0x90u8; 0x1004];
    let root_bytes: [u8; 17] = [
        0x48, 0x89, 0x06, 0xe8, 0xf8, 0x0f, 0x00, 0x00, 0x48, 0x8b, 0x5e, 0x08, 0x48, 0x89, 0x1f,
        0xeb, 0xf7,
    ];
    code[0..17].copy_from_slice(&root_bytes);
    code[0x1000] = 0xc3;

    // Release RP-2(c) slice [8, 16) of region 1 (RSI = BUF_BASE + 8 in callee) right at callee `ret` (0x11000).
    let rps = [ReleasePointSpec {
        id: ReleaseId::Rp2,
        rip: CALLEE_RIP,
        what: ReleaseWhat::MemSlice {
            ptr_src: ReleaseValSource::Reg {
                reg: 2,
                width: Width::W64,
            },
            len_src: ReleaseValSource::Const(8),
            max_len: 8,
        },
    }];

    // Callee nodes:
    //   0: Var(0) (ret_addr = FALLTHROUGH), 1: Var(1) (stack_base), 2: Const(8),
    //   3: Var(2) (buf_base), 4: Const(128), 5: Const(0), 6: Const(8),
    //   7: stack_base + 8, 8: buf_base + 8, 9: Const(16)
    let cal_fn_nodes = [
        SymNode::Var(0),     // 0
        SymNode::Var(1),     // 1
        SymNode::Const(8),   // 2
        SymNode::Var(2),     // 3 (callee buf base = caller BUF_BASE)
        SymNode::Const(128), // 4
        SymNode::Const(0),   // 5
        SymNode::Const(8),   // 6
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 7
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 3,
            b: 6,
            cf_in: AbsFlagPub::Const(false),
        }, // 8: buf_base + 8
        SymNode::Const(16),  // 9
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
    let mut cal_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_entry_regs, 2, 8); // RDX = buf_base + 8
    set_reg_w64(&mut cal_entry_regs, 4, 1); // RSP
    set_reg_w64(&mut cal_entry_regs, 6, 3); // RSI
    for i in 48..64 {
        cal_entry_regs[i] = AbsByte::Param(i as u8); // callee-saved RSI, RDI
    }
    let cal_flags = SymFlags {
        if_flag: AbsFlag::Const(false),
        ..default_sym_flags()
    };
    let cal_entry_core = SymCoreState {
        regs: cal_entry_regs,
        flags: cal_flags,
        rip: CALLEE_RIP,
    };
    let mut cal_exit_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_exit_regs, 4, 7); // RSP + 8
    for i in 48..64 {
        cal_exit_regs[i] = AbsByte::Param(i as u8);
    }
    let cal_exit_core = SymCoreState {
        regs: cal_exit_regs,
        flags: cal_flags,
        rip: 0,
    };
    let cal_ret_mem = MemAccessCert {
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
        load_pub_node: Some(0),
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let cal_pr = [
        PubMemRange {
            region_idx: 1,
            off_node: 5,
            len_node: 6,
        },
        PubMemRange {
            region_idx: 1,
            off_node: 6,
            len_node: 6,
        },
    ];
    let cal_entry_pr = [PubMemRange {
        region_idx: 1,
        off_node: 5,
        len_node: 6,
    }];
    let cal_w = [ReleaseWitness::MemSlice {
        rp_idx: 0,
        region_idx: 1,
        rsp_hint: None,
        ptr_node: 8,
        ptr_eq_step: None,
        ptr_slot_mem: None,
        off_node: 6,
        off_add_node: 8,
        off_eq_step: None,
        len_node: 6,
        len_eq_step: None,
        len_slot_mem: None,
        len_bound_step: None,
        end_add_node: 9,
        end_no_ovf_step: None,
        end_bound_step: None,
    }];
    let cal_b0 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: cal_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 10,
        nodes: &cal_fn_nodes,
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
            ret_mem: cal_ret_mem,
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
    let cal_func = FuncCert {
        entry_rip: CALLEE_RIP,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: 10,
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
        blocks: &[cal_b0],
    };
    let m3_cal_func = M3FuncCert {
        entry_pub_ranges: &cal_entry_pr,
        exit_pub_ranges: &cal_pr,
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &[M3BlockCert {
            entry_pub_ranges: &cal_entry_pr,
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &cal_w,
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[
                M3EdgeRangeMap {
                    src_idx: 0,
                    lo_ule_step: None,
                    dst_end_node: 6,
                    dst_end_no_ovf_step: None,
                    src_end_node: 6,
                    src_end_no_ovf_step: None,
                    hi_ule_step: None,
                },
                M3EdgeRangeMap {
                    src_idx: 1,
                    lo_ule_step: None,
                    dst_end_node: 9,
                    dst_end_no_ovf_step: None,
                    src_end_node: 9,
                    src_end_no_ovf_step: None,
                    hi_ule_step: None,
                },
            ],
        }],
    };

    // Root nodes [0..22]:
    //   0: SENTINEL_RIP, 1: STACK_BASE, 2: STACK_LEN, 3: BUF_BASE, 4: BUF_LEN, 5: SINK_BASE,
    //   6: RSP0 (STACK_BASE + 128), 7: FALLTHROUGH, 8: Const(8), 9: Const(120),
    //   10: Const(0), 11: Const(16), 12: Var(0) (public rax),
    //   13: BUF_BASE + 8, 14: STACK_BASE + 128 - 8 (raw push rsp),
    //   15: Const(120) + STACK_BASE (sub_base 0), 16: 15 + 8 (callee ret_addr pop rsp),
    //   17: Const(32)
    let root_fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(BUF_BASE),     // 3
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Const(SINK_BASE),    // 5
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 6
        SymNode::Const(FALLTHROUGH),  // 7
        SymNode::Const(8),            // 8
        SymNode::Const(120),          // 9
        SymNode::Const(0),            // 10
        SymNode::Const(16),           // 11
        SymNode::Var(0),              // 12: public rax
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 13: BUF+8
        SymNode::AddrVal {
            base: Some(6),
            index: None,
            scale: 1,
            disp: (-8i64) as u64,
            mask: u64::MAX,
        }, // 14
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 120,
            mask: u64::MAX,
        }, // 15
        SymNode::AddrVal {
            base: Some(15),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 16
        SymNode::Const(32),           // 17
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 9,
            b: 8,
            cf_in: AbsFlagPub::Const(false),
        }, // 18: 120 + 8
        SymNode::Const(128),          // 19: 128
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 3,
            b: 8,
            cf_in: AbsFlagPub::Const(false),
        }, // 20: BUF_BASE + 8
    ];
    let b1_nodes = [
        root_fn_nodes[0],
        root_fn_nodes[1],
        root_fn_nodes[2],
        root_fn_nodes[3],
        root_fn_nodes[4],
        root_fn_nodes[5],
        root_fn_nodes[6],
        root_fn_nodes[7],
        root_fn_nodes[8],
        root_fn_nodes[9],
        root_fn_nodes[10],
        root_fn_nodes[11],
        root_fn_nodes[12],
        root_fn_nodes[13],
        root_fn_nodes[14],
        root_fn_nodes[15],
        root_fn_nodes[16],
        root_fn_nodes[17],
        root_fn_nodes[18],
        root_fn_nodes[19],
        root_fn_nodes[20],
        SymNode::Var(1), // 21: fresh load var for [rsi + 8]
    ];
    let root_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let root_psteps = premise_steps(&root_preconds);
    let b0_steps = [
        root_psteps[0],
        root_psteps[1],
        root_psteps[2],
        root_psteps[3],
        root_psteps[4],
        root_psteps[5],
        VerifiedStep {
            out: Constraint::Eq { a: 14, b: 15 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 6
        VerifiedStep {
            out: Constraint::Eq { a: 16, b: 6 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 7
        VerifiedStep {
            out: Constraint::Eq { a: 18, b: 19 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 8
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 9, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 9
        VerifiedStep {
            out: Constraint::Ule { a: 18, b: 2 },
            rule: ProofRule::EvalConst {
                eq1: Some(8),
                eq2: None,
                eq3: None,
            },
        }, // 10
        VerifiedStep {
            out: Constraint::Ult { a: 10, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 11
        VerifiedStep {
            out: Constraint::RegionValid { base: 15, len: 8 },
            rule: ProofRule::OverflowAndRegion {
                p1: 0,
                p2: Some(9),
                p3: Some(10),
                p4: Some(11),
            },
        }, // 12
        VerifiedStep {
            out: Constraint::Eq { a: 15, b: 15 },
            rule: ProofRule::EqRefl,
        }, // 13
        VerifiedStep {
            out: Constraint::Disjoint {
                b1: 15,
                l1: 8,
                b2: 3,
                l2: 4,
            },
            rule: ProofRule::DisjointRule {
                p1: 3,
                p2: Some(0),
                p3: Some(13),
                p4: Some(9),
                p5: Some(10),
            },
        }, // 14
    ];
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
    ];
    let mut root_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut root_regs, 0, 12); // RAX = Var(0)
    set_reg_w64(&mut root_regs, 2, 20); // RDX = BUF_BASE + 8 (AluVal)
    set_reg_w64(&mut root_regs, 4, 6); // RSP
    set_reg_w64(&mut root_regs, 6, 3); // RSI
    set_reg_w64(&mut root_regs, 7, 5); // RDI
    let root_entry_core = SymCoreState {
        regs: root_regs,
        flags: cal_flags,
        rip: CODE_BASE,
    };

    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let mut h_st0 = empty_hint();
    h_st0.mem_dst = Some(mk_mc(1, 3, 0, 3));
    let mut h_ld8 = empty_hint();
    h_ld8.mem_src = Some(MemAccessCert {
        load_pub_node: Some(21),
        ..mk_mc(1, 3, 8, 13)
    });
    let mut h_st_sink = empty_hint();
    h_st_sink.mem_dst = Some(mk_mc(2, 5, 0, 5));

    let push_mem = MemAccessCert {
        base_node: Some(1),
        raw_addr_node: 15,
        addr_node: 15,
        addr_eq_step: None,
        const_off: Some(120),
        off_add_node: 15,
        ..mk_mc(0, 1, 120, 15)
    };
    let nm_21: [u16; 21] = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    ];
    let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let mut ret_reg_eq: [Option<u16>; 128] = [None; 128];
    for r in ret_reg_eq[32..40].iter_mut() {
        *r = Some(7);
    }
    let ret_edge = EdgeCert {
        target_block: 1,
        var_subst: &[12],
        node_map: &nm_21,
        edge_hyps: &root_preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &b0_steps,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &ret_reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let edge_to_b1 = EdgeCert {
        target_block: 1,
        edge_steps: &root_psteps,
        reg_eq_steps: &reg_eq,
        ..ret_edge
    };
    let callee_binds = [
        CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(120),
            sub_off_node: None,
            sub_base_add_node: 15,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
        CalleeRegionBind {
            caller_region_idx: 1,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: 3,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
    ];
    let post_merge = [PubRangeOp::Merge {
        idx_a: 0,
        idx_b: 1,
        new_off_node: 10, // 0
        new_len_node: 11, // 16
        end_a_node: 8,    // 8
        end_a_no_ovf_step: None,
        end_b_node: 11, // 16
        end_b_no_ovf_step: None,
        new_end_node: 11, // 16
        new_end_no_ovf_step: None,
        ba_lo_ule_step: None,
        ab_overlap_ule_step: None,
        new_hi_ule_step: None,
    }];
    let call_cert_ok = CallCert {
        callee_idx: 1,
        rsp_hint: PubOpHint {
            node: 6,
            eq_step: None,
        },
        new_rsp_raw_node: 14,
        new_rsp_node: 15,
        new_rsp_eq_step: Some(6),
        push_mem,
        ret_addr_const_node: 7,
        ret_addr_eq_step: None,
        callee_var_subst: &[7, 15, 3],
        callee_node_map: &[7, 15, 8, 3, 4, 10, 8, 16, 20, 11],
        callee_precond_proofs: &[12, 1, 14],
        entry_reg_eq_steps: &reg_eq,
        entry_flag_eq_steps: [None; 8],
        entry_ov_eq_steps: &[],
        region_binds: &callee_binds,
        exit_mem_transfers: &[],
        callee_exit_var_nodes: &[],
        callee_exit_node_map: &[],
        ret_edge,
        alt_ret: None,
    };
    let region_pub_binds: [Option<M3CallRangeBind>; 2] = [None, None];
    let entry_range_binds = [Some(M3CallRangeBind {
        caller_pr_idx: 0,
        shifted_off_node: None,
        shifted_off_no_ovf_step: None,
        lo_ule_step: None,
        callee_end_node: 6, // callee 0 + 8
        callee_end_no_ovf_step: None,
        caller_end_node: 8, // caller 0 + 8
        caller_end_no_ovf_step: None,
        hi_ule_step: None,
    })];
    let exit_xfers = [
        M3ExitRangeTransfer {
            callee_pr_idx: 0,
            caller_region_idx: 1,
            caller_off_node: 10, // 0
            caller_off_eq_step: None,
            caller_len_node: 8, // 8
            caller_len_eq_step: None,
            callee_end_node: None,
            callee_end_no_ovf_step: None,
            callee_end_bound_step: None,
        },
        M3ExitRangeTransfer {
            callee_pr_idx: 1,
            caller_region_idx: 1,
            caller_off_node: 8, // 8
            caller_off_eq_step: None,
            caller_len_node: 8, // 8
            caller_len_eq_step: None,
            callee_end_node: None,
            callee_end_no_ovf_step: None,
            callee_end_bound_step: None,
        },
    ];
    let ret_map = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 11,
        dst_end_no_ovf_step: None,
        src_end_node: 11,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let m3_call_ok = M3CallCert {
        pre_releases: &[],
        region_pub_binds: &region_pub_binds,
        entry_range_binds: &entry_range_binds,
        exit_range_transfers: &exit_xfers,
        ret_edge_ranges: &ret_map,
        post_call_pub_range_ops: &post_merge,
        alt_exit_range_transfers: &[],
        alt_ret_edge_ranges: &[],
        alt_post_call_pub_range_ops: &[],
    };
    let root_b0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 21,
        nodes: &root_fn_nodes,
        assumptions: &root_preconds,
        entry_core: root_entry_core,
        entry_overrides: &[],
        steps: &b0_steps,
        inst_hints: &[h_st0],
        term: BlockTermCert::Call(call_cert_ok),
    };
    let m3_b0_inst = [M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: Some(PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 0,
            new_off_node: 10,
            new_len_node: 8,
            write_off_node: 10,
            write_len_node: 8,
            write_end_node: 8,
            write_end_no_ovf_step: None,
            old_end_node: 0,
            old_end_no_ovf_step: None,
            new_end_node: 8,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        }),
        secret_store_survive: &[],
    }];
    let m3_root_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &m3_b0_inst,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: Some(m3_call_ok),
        exit_ranges: &[],
    };
    let mut b1_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b1_regs, 4, 6);
    set_reg_w64(&mut b1_regs, 6, 3);
    set_reg_w64(&mut b1_regs, 7, 5);
    let root_b1 = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[FreshVarDecl::Unconstrained],
        entry_node_len: 21,
        nodes: &b1_nodes,
        assumptions: &root_preconds,
        entry_core: SymCoreState {
            regs: b1_regs,
            flags: cal_flags,
            rip: FALLTHROUGH,
        },
        entry_overrides: &[],
        steps: &root_psteps,
        inst_hints: &[h_ld8, h_st_sink],
        term: BlockTermCert::Jmp { edge: edge_to_b1 },
    };
    let b1_pr = [PubMemRange {
        region_idx: 1,
        off_node: 10,
        len_node: 11,
    }];
    let m3_b1_inst = [
        M3InstCert {
            releases: &[],
            pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: None,
                access_end_node: 11,
                access_end_no_ovf_step: None,
                range_end_node: 11,
                range_end_no_ovf_step: None,
                hi_ule_step: None,
            }),
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    let m3_root_b1 = M3BlockCert {
        entry_pub_ranges: &b1_pr,
        entry_untouched_regions: 0,
        inst_certs: &m3_b1_inst,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[M3EdgeRangeMap {
            src_idx: 0,
            lo_ule_step: None,
            dst_end_node: 11,
            dst_end_no_ovf_step: None,
            src_end_node: 11,
            src_end_no_ovf_step: None,
            hi_ule_step: None,
        }],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let root_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: 21,
        ret_addr_node: 0,
        func_nodes: &root_fn_nodes,
        preconditions: &root_preconds,
        precond_steps: &root_psteps,
        postconditions: &[],
        regions: &root_regions,
        region_invs: &[],
        entry_core: root_entry_core,
        entry_overrides: &[],
        exit_core: root_entry_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[root_b0, root_b1],
    };
    let m3_root_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &[m3_root_b0, m3_root_b1],
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 1,
        func_nodes: &root_fn_nodes,
        preconditions: &root_preconds,
        regions: &root_regions,
        region_invs: &[],
        entry_core: root_entry_core,
        entry_overrides: &[],
    };

    // Positive: post_call_pub_range_ops merges surviving [0, 8) + callee exit [8, 16) -> [0, 16).
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[root_func, cal_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root_func, m3_cal_func]),
        },
        &layout,
        &rps,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative: over-wide post_call_pub_range_ops (`new_len = 32 > 16`) rejected.
    let post_merge_wide = [PubRangeOp::Merge {
        idx_a: 0,
        idx_b: 1,
        new_off_node: 10,
        new_len_node: 17, // 32
        end_a_node: 8,
        end_a_no_ovf_step: None,
        end_b_node: 11,
        end_b_no_ovf_step: None,
        new_end_node: 17,
        new_end_no_ovf_step: None,
        ba_lo_ule_step: None,
        ab_overlap_ule_step: None,
        new_hi_ule_step: None,
    }];
    let bad_b0 = M3BlockCert {
        call_cert: Some(M3CallCert {
            post_call_pub_range_ops: &post_merge_wide,
            ..m3_call_ok
        }),
        ..m3_root_b0
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[root_func, cal_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[
                M3FuncCert {
                    blocks: &[bad_b0, m3_root_b1],
                    ..m3_root_func
                },
                m3_cal_func
            ]),
        },
        &layout,
        &rps,
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn m3_b5b_caller_range_survives_callee_write_positive_and_negative_tests() {
    use crate::isa::model::ReleasePointSpec;
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{
        M3BlockCert, M3CallCert, M3EdgeRangeMap, M3FuncCert, M3InstCert, PubMemRange,
        PubRangeAccessCert, PubRangeOp, PubRangeWriteCert, PubRangeWriteMode,
    };
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    extern crate alloc;
    use alloc::{vec, vec::Vec};

    #[derive(Clone, Copy)]
    enum Case {
        PosConstSubWindow,
        PosConst16InsidePr,
        PosDynamicFullRegion,
        NegSecretNoExitPr,
        NegSecretClaimedExitPr,
        NegWindowExtendsPastPr,
        NegHalfExitPr,
    }

    let run_case = |case: Case| -> bool {
        const BUF_BASE: u64 = 0x3000;
        const SINK_BASE: u64 = 0x4000;
        const CODE_BASE: u64 = 0x10000;
        const FALLTHROUGH: u64 = CODE_BASE + 12;
        const CALLEE_RIP: u64 = 0x11000;
        const STACK_TOP: u64 = 0x10_1000;
        const STACK_BASE: u64 = 0x10_0000;
        const STACK_LEN: u64 = 0x1000;
        const SENTINEL_RIP: u64 = 0x9_0000;
        const RDATA_BASE: u64 = 0x20_0000;

        let (
            buf_len,
            dynamic,
            const_off,
            cal_len,
            cal_writes_secret,
            cal_writes_16,
            cal_writes_4,
            claim_exit_len,
        ): (u64, bool, u32, u64, bool, bool, bool, Option<u64>) = match case {
            Case::PosConstSubWindow => (32, false, 4, 8, false, false, false, Some(8)),
            Case::PosConst16InsidePr => (32, false, 0, 16, false, true, false, Some(16)),
            Case::PosDynamicFullRegion => (16, true, 0, 8, false, false, false, Some(8)),
            Case::NegSecretNoExitPr => (32, false, 4, 8, true, false, false, None),
            Case::NegSecretClaimedExitPr => (32, false, 4, 8, true, false, false, Some(8)),
            Case::NegWindowExtendsPastPr => (32, false, 8, 16, false, true, false, Some(16)),
            Case::NegHalfExitPr => (32, false, 4, 8, false, false, true, Some(4)),
        };

        let rdata = [0u8; 16];
        let reg_eq = [None; 128];

        // Root at CODE_BASE (0x10000):
        //   0..3:   48 89 06       mov [rsi], rax       (Create [0..8))
        //   3..7:   48 89 46 08    mov [rsi + 8], rax   (Create [8..16) + Merge -> [0..16))
        //   7..12:  e8 f4 0f 00 00 call 0x11000
        //   12..15: 48 8b 1e       mov rbx, [rsi]       (Branch-B load [0..8))
        //   15..18: 48 89 1f       mov [rdi], rbx       (sink store)
        //   18..20: eb f8          jmp -8 -> 0x1000c
        // Callee at CALLEE_RIP (0x11000, offset 0x1000):
        //   1B/2B writes into [rdx], then `ret`
        let mut code = [0x90u8; 0x1010];
        let root_bytes: [u8; 20] = [
            0x48, 0x89, 0x06, 0x48, 0x89, 0x46, 0x08, 0xe8, 0xf4, 0x0f, 0x00, 0x00, 0x48, 0x8b,
            0x1e, 0x48, 0x89, 0x1f, 0xeb, 0xf8,
        ];
        code[0..20].copy_from_slice(&root_bytes);
        let cal_inst_count: usize = if cal_writes_16 {
            code[0x1000..0x1008].copy_from_slice(&[
                0x48, 0x89, 0x02, // mov [rdx], rax
                0x48, 0x89, 0x42, 0x08, // mov [rdx + 8], rax
                0xc3, // ret
            ]);
            2
        } else if cal_writes_secret {
            code[0x1000..0x1004].copy_from_slice(&[
                0x48, 0x89, 0x0a, // mov [rdx], rcx (secret)
                0xc3, // ret
            ]);
            1
        } else if cal_writes_4 {
            code[0x1000..0x1003].copy_from_slice(&[
                0x89, 0x02, // mov dword ptr [rdx], eax
                0xc3, // ret
            ]);
            1
        } else {
            code[0x1000..0x1004].copy_from_slice(&[
                0x48, 0x89, 0x02, // mov [rdx], rax
                0xc3, // ret
            ]);
            1
        };

        let rps: [ReleasePointSpec; 0] = [];

        // Callee nodes:
        //   0: Var(0) ret_addr, 1: Var(1) stk_base, 2: Const(8), 3: Var(2) cal_buf_base,
        //   4: Const(cal_len), 5: Const(0), 6: Const(16), 7: stk_base + 8, 8: Var(3) pub rax,
        //   9: cal_buf_base + 8, 10: Const(4)
        let cal_fn_nodes = [
            SymNode::Var(0),         // 0: ret_addr
            SymNode::Var(1),         // 1: stk_base
            SymNode::Const(8),       // 2
            SymNode::Var(2),         // 3: cal_buf_base
            SymNode::Const(cal_len), // 4
            SymNode::Const(0),       // 5
            SymNode::Const(16),      // 6
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 7
            SymNode::Var(3),         // 8: public rax
            SymNode::AddrVal {
                base: Some(3),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 9: cal_buf+8
            SymNode::Const(4),       // 10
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
        let mut cal_entry_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut cal_entry_regs, 0, 8); // RAX = Var(3)
        set_reg_w64(&mut cal_entry_regs, 2, 3); // RDX = cal_buf_base
        set_reg_w64(&mut cal_entry_regs, 4, 1); // RSP
        for i in 48..64 {
            cal_entry_regs[i] = AbsByte::Param(i as u8); // callee-saved RSI, RDI
        }
        let cal_flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let cal_entry_core = SymCoreState {
            regs: cal_entry_regs,
            flags: cal_flags,
            rip: CALLEE_RIP,
        };
        let mut cal_exit_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut cal_exit_regs, 4, 7); // RSP + 8
        for i in 48..64 {
            cal_exit_regs[i] = AbsByte::Param(i as u8);
        }
        let cal_exit_core = SymCoreState {
            regs: cal_exit_regs,
            flags: cal_flags,
            rip: 0,
        };

        let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
            base_node: Some(base),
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
            load_pub_node: None,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        };

        let cal_ret_mem = MemAccessCert {
            load_pub_node: Some(0),
            ..mk_mc(0, 1, 0, 1)
        };
        let mut h_cal_st0 = empty_hint();
        h_cal_st0.mem_dst = Some(mk_mc(1, 3, 0, 3));
        let mut h_cal_st8 = empty_hint();
        h_cal_st8.mem_dst = Some(mk_mc(1, 3, 8, 9));

        let cal_hints_1 = [h_cal_st0];
        let cal_hints_2 = [h_cal_st0, h_cal_st8];
        let cal_inst_hints = if cal_inst_count == 2 {
            &cal_hints_2[..]
        } else {
            &cal_hints_1[..]
        };

        let cal_write_0_8 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 0,
            new_off_node: 5, // 0
            new_len_node: 2, // 8
            write_off_node: 5,
            write_len_node: 2,
            write_end_node: 2,
            write_end_no_ovf_step: None,
            old_end_node: 5,
            old_end_no_ovf_step: None,
            new_end_node: 2,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let cal_write_8_16 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 1,
            new_off_node: 2, // 8
            new_len_node: 2, // 8
            write_off_node: 2,
            write_len_node: 2,
            write_end_node: 6, // 16
            write_end_no_ovf_step: None,
            old_end_node: 2,
            old_end_no_ovf_step: None,
            new_end_node: 6,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let cal_write_0_4 = PubRangeWriteCert {
            new_len_node: 10, // 4
            write_len_node: 10,
            write_end_node: 10,
            new_end_node: 10,
            ..cal_write_0_8
        };
        let cal_merge_0_16 = [PubRangeOp::Merge {
            idx_a: 0,
            idx_b: 1,
            new_off_node: 5, // 0
            new_len_node: 4, // 16 (c_reg.len_node)
            end_a_node: 2,   // 8
            end_a_no_ovf_step: None,
            end_b_node: 6, // 16
            end_b_no_ovf_step: None,
            new_end_node: 4, // 16
            new_end_no_ovf_step: None,
            ba_lo_ule_step: None,
            ab_overlap_ule_step: None,
            new_hi_ule_step: None,
        }];

        let m3_cal_inst_pub8 = [M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(cal_write_0_8),
            secret_store_survive: &[],
        }];
        let m3_cal_inst_pub4 = [M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(cal_write_0_4),
            secret_store_survive: &[],
        }];
        let m3_cal_inst_sec = [M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        }];
        let m3_cal_inst_pub16 = [
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(cal_write_0_8),
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(cal_write_8_16),
                secret_store_survive: &[],
            },
        ];
        let m3_cal_insts: &[M3InstCert] = if cal_writes_16 {
            &m3_cal_inst_pub16
        } else if cal_writes_secret {
            &m3_cal_inst_sec
        } else if cal_writes_4 {
            &m3_cal_inst_pub4
        } else {
            &m3_cal_inst_pub8
        };

        let (cal_exit_pr, cal_exit_maps): (Vec<PubMemRange>, Vec<M3EdgeRangeMap>) =
            match claim_exit_len {
                None => (vec![], vec![]),
                Some(4) => (
                    vec![PubMemRange {
                        region_idx: 1,
                        off_node: 5,
                        len_node: 10,
                    }],
                    vec![M3EdgeRangeMap {
                        src_idx: 0,
                        lo_ule_step: None,
                        dst_end_node: 10,
                        dst_end_no_ovf_step: None,
                        src_end_node: 10,
                        src_end_no_ovf_step: None,
                        hi_ule_step: None,
                    }],
                ),
                Some(16) => (
                    vec![PubMemRange {
                        region_idx: 1,
                        off_node: 5,
                        len_node: 4,
                    }],
                    vec![M3EdgeRangeMap {
                        src_idx: 0,
                        lo_ule_step: None,
                        dst_end_node: 4,
                        dst_end_no_ovf_step: None,
                        src_end_node: 4,
                        src_end_no_ovf_step: None,
                        hi_ule_step: None,
                    }],
                ),
                Some(_) => (
                    vec![PubMemRange {
                        region_idx: 1,
                        off_node: 5,
                        len_node: 4,
                    }],
                    vec![M3EdgeRangeMap {
                        src_idx: 0,
                        lo_ule_step: None,
                        dst_end_node: 4,
                        dst_end_no_ovf_step: None,
                        src_end_node: 4,
                        src_end_no_ovf_step: None,
                        hi_ule_step: None,
                    }],
                ),
            };

        let cal_b0 = BlockCert {
            num_vars: 4,
            num_entry_vars: 4,
            num_entry_assumptions: cal_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: cal_fn_nodes.len() as u16,
            nodes: &cal_fn_nodes,
            assumptions: &cal_preconds,
            entry_core: cal_entry_core,
            entry_overrides: &[],
            steps: &cal_precond_steps,
            inst_hints: cal_inst_hints,
            term: BlockTermCert::Ret {
                use_alt_exit: false,
                rsp_hint: PubOpHint {
                    node: 1,
                    eq_step: None,
                },
                ret_mem: cal_ret_mem,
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
        let cal_func = FuncCert {
            entry_rip: CALLEE_RIP,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 4,
            num_exit_vars: 4,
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
            blocks: &[cal_b0],
        };
        let m3_cal_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &cal_exit_pr,
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &[M3BlockCert {
                entry_pub_ranges: &[],
                entry_untouched_regions: 0,
                inst_certs: m3_cal_insts,
                term_releases: &[],
                term_pub_range_load: None,
                term_pub_range_write: None,
                term_rep_strided_copy: None,
                term_pub_range_ops: if cal_writes_16 { &cal_merge_0_16 } else { &[] },
                edge_ranges: &[],
                edge2_ranges: &[],
                call_cert: None,
                exit_ranges: &cal_exit_maps,
            }],
        };

        // Root nodes [0..26]:
        //   0: SENTINEL_RIP, 1: STACK_BASE, 2: STACK_LEN, 3: BUF_BASE, 4: BUF_LEN, 5: SINK_BASE,
        //   6: RSP0 (STACK_BASE+128), 7: FALLTHROUGH, 8: Const(8), 9: Const(120), 10: Const(0),
        //   11: Const(16), 12: Var(0) (rax), 13: Var(1) (dynamic off), 14: RSP0-8,
        //   15: STACK_BASE+120, 16: 15+8, 17: Add(120,8), 18: Const(128), 19: BUF_BASE+8,
        //   20: sub_off (Var(1) or Const(const_off)), 21: Const(cal_len), 22: Add(BUF_BASE, sub_off),
        //   23: Add(sub_off, cal_len), 24: Const(const_off + cal_len), 25: Add(sub_base, 8)
        let sub_off_n: u16 = if dynamic { 13 } else { 20 };
        let root_fn_nodes = [
            SymNode::Const(SENTINEL_RIP), // 0
            SymNode::Const(STACK_BASE),   // 1
            SymNode::Const(STACK_LEN),    // 2
            SymNode::Const(BUF_BASE),     // 3
            SymNode::Const(buf_len),      // 4
            SymNode::Const(SINK_BASE),    // 5
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 128,
                mask: u64::MAX,
            }, // 6
            SymNode::Const(FALLTHROUGH),  // 7
            SymNode::Const(8),            // 8
            SymNode::Const(120),          // 9
            SymNode::Const(0),            // 10
            SymNode::Const(16),           // 11
            SymNode::Var(0),              // 12
            SymNode::Var(1),              // 13
            SymNode::AddrVal {
                base: Some(6),
                index: None,
                scale: 1,
                disp: (-8i64) as u64,
                mask: u64::MAX,
            }, // 14
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 120,
                mask: u64::MAX,
            }, // 15
            SymNode::AddrVal {
                base: Some(15),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 16
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 9,
                b: 8,
                cf_in: AbsFlagPub::Const(false),
            }, // 17
            SymNode::Const(128),          // 18
            SymNode::AddrVal {
                base: Some(3),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 19
            SymNode::Const(const_off as u64), // 20
            SymNode::Const(cal_len),      // 21
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 3,
                b: sub_off_n,
                cf_in: AbsFlagPub::Const(false),
            }, // 22
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: sub_off_n,
                b: 21,
                cf_in: AbsFlagPub::Const(false),
            }, // 23
            SymNode::Const((const_off as u64) + cal_len), // 24
            SymNode::AddrVal {
                base: Some(22),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 25
        ];

        let mut root_preconds = vec![
            Constraint::RegionValid { base: 1, len: 2 },
            Constraint::RegionValid { base: 3, len: 4 },
            Constraint::RegionValid { base: 5, len: 4 },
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
                l2: 4,
            },
            Constraint::Disjoint {
                b1: 3,
                l1: 4,
                b2: 5,
                l2: 4,
            },
        ];
        if dynamic {
            root_preconds.push(Constraint::NoOverflowAdd {
                a: sub_off_n,
                b: 21,
            }); // 6: off + 8 no ovf
            root_preconds.push(Constraint::Ule { a: 23, b: 4 }); // 7: off + 8 <= buf_len
        }
        let num_pre = root_preconds.len();
        let mut b0_steps: Vec<VerifiedStep> = (0..num_pre)
            .map(|i| VerifiedStep {
                out: root_preconds[i],
                rule: ProofRule::Premise { idx: i as u16 },
            })
            .collect();
        let add_step = |steps: &mut Vec<VerifiedStep>, s: VerifiedStep| -> u16 {
            let idx = steps.len() as u16;
            steps.push(s);
            idx
        };
        let eq_push_step = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 14, b: 15 },
                rule: ProofRule::RingAddrId { aux_node: None },
            },
        );
        let eq_pop_step = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 16, b: 6 },
                rule: ProofRule::RingAddrId { aux_node: None },
            },
        );
        let eq_17_18 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 17, b: 18 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let stk_no_ovf = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::NoOverflowAdd { a: 9, b: 8 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let stk_ule = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Ule { a: 17, b: 2 },
                rule: ProofRule::EvalConst {
                    eq1: Some(eq_17_18),
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let zero_lt_8 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Ult { a: 10, b: 8 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let cal_stk_valid = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::RegionValid { base: 15, len: 8 },
                rule: ProofRule::OverflowAndRegion {
                    p1: 0,
                    p2: Some(stk_no_ovf),
                    p3: Some(stk_ule),
                    p4: Some(zero_lt_8),
                },
            },
        );
        let eq_15_15 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 15, b: 15 },
                rule: ProofRule::EqRefl,
            },
        );
        let disj_stk_buf = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 15,
                    l1: 8,
                    b2: 3,
                    l2: 4,
                },
                rule: ProofRule::DisjointRule {
                    p1: 3,
                    p2: Some(0),
                    p3: Some(eq_15_15),
                    p4: Some(stk_no_ovf),
                    p5: Some(stk_ule),
                },
            },
        );
        let disj_buf_stk = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 3,
                    l1: 4,
                    b2: 15,
                    l2: 8,
                },
                rule: ProofRule::DisjointRule {
                    p1: disj_stk_buf,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            },
        );

        let (sub_no_ovf, sub_ule) = if dynamic {
            (6u16, 7u16)
        } else {
            let eq_23_24 = add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::Eq { a: 23, b: 24 },
                    rule: ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                },
            );
            let no_ovf = add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::NoOverflowAdd { a: 20, b: 21 },
                    rule: ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                },
            );
            let ule = add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::Ule { a: 23, b: 4 },
                    rule: ProofRule::EvalConst {
                        eq1: Some(eq_23_24),
                        eq2: None,
                        eq3: None,
                    },
                },
            );
            (no_ovf, ule)
        };
        let zero_lt_cal = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Ult { a: 10, b: 21 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let cal_buf_valid = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::RegionValid { base: 22, len: 21 },
                rule: ProofRule::OverflowAndRegion {
                    p1: 1,
                    p2: Some(sub_no_ovf),
                    p3: Some(sub_ule),
                    p4: Some(zero_lt_cal),
                },
            },
        );
        let eq_22_22 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 22, b: 22 },
                rule: ProofRule::EqRefl,
            },
        );
        let disj_sub_stk = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 22,
                    l1: 21,
                    b2: 15,
                    l2: 8,
                },
                rule: ProofRule::DisjointRule {
                    p1: disj_buf_stk,
                    p2: Some(1),
                    p3: Some(eq_22_22),
                    p4: Some(sub_no_ovf),
                    p5: Some(sub_ule),
                },
            },
        );
        let disj_stk_sub = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 15,
                    l1: 8,
                    b2: 22,
                    l2: 21,
                },
                rule: ProofRule::DisjointRule {
                    p1: disj_sub_stk,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            },
        );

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
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: 5,
                len_node: 4,
                default_class: RegionDefault::PubUnknown,
                is_sink: true,
                is_dma: false,
            },
        ];
        let mut root_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut root_regs, 0, 12); // RAX = Var(0)
        set_reg_w64(&mut root_regs, 2, 22); // RDX = BUF_BASE + sub_off
        set_reg_w64(&mut root_regs, 4, 6); // RSP
        set_reg_w64(&mut root_regs, 6, 3); // RSI
        set_reg_w64(&mut root_regs, 7, 5); // RDI
        let root_entry_core = SymCoreState {
            regs: root_regs,
            flags: cal_flags,
            rip: CODE_BASE,
        };

        let mut h_st0 = empty_hint();
        h_st0.mem_dst = Some(mk_mc(1, 3, 0, 3));
        let mut h_st8 = empty_hint();
        h_st8.mem_dst = Some(mk_mc(1, 3, 8, 19));
        let mut h_ld0 = empty_hint();
        let mut h_st_sink = empty_hint();
        h_st_sink.mem_dst = Some(mk_mc(2, 5, 0, 5));

        let push_mem = mk_mc(0, 1, 120, 15);
        let hyp_srcs: Vec<Option<u16>> = (0..num_pre).map(|i| Some(i as u16)).collect();
        let assum_proofs: Vec<u16> = (0..num_pre as u16).collect();
        let mut ret_reg_eq: [Option<u16>; 128] = [None; 128];
        for r in ret_reg_eq[32..40].iter_mut() {
            *r = Some(eq_pop_step);
        }
        let eq_22_3_opt = if !dynamic && const_off == 0 {
            Some(add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::Eq { a: 22, b: 3 },
                    rule: ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                },
            ))
        } else {
            None
        };
        let callee_binds = [
            CalleeRegionBind {
                caller_region_idx: 0,
                const_sub_off: Some(120),
                sub_off_node: None,
                sub_base_add_node: 15,
                base_eq_step: None,
                sub_end_add_node: 0,
                end_no_ovf_step: None,
                end_bound_step: None,
                sub_stride_slot: None,
            },
            CalleeRegionBind {
                caller_region_idx: 1,
                const_sub_off: if dynamic { None } else { Some(const_off) },
                sub_off_node: if dynamic { Some(sub_off_n) } else { None },
                sub_base_add_node: 22,
                base_eq_step: eq_22_3_opt,
                sub_end_add_node: 23,
                end_no_ovf_step: Some(sub_no_ovf),
                end_bound_step: Some(sub_ule),
                sub_stride_slot: None,
            },
        ];
        let mut root_extra_const4 = root_fn_nodes.to_vec();
        root_extra_const4.push(SymNode::Const(4)); // 26
        let b0_nm_27: Vec<u16> = (0..27).collect();
        let callee_var_subst = [7u16, 15, 22, 12];
        let callee_node_map = [7u16, 15, 8, 22, 21, 10, 11, 16, 12, 25, 26];
        let callee_precond_proofs = [cal_stk_valid, cal_buf_valid, disj_stk_sub];
        let b1_ret_edge = EdgeCert {
            target_block: 1,
            var_subst: &[12, 13],
            node_map: &b0_nm_27,
            edge_hyps: &root_preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &b0_steps,
            assumption_proofs: &assum_proofs,
            reg_eq_steps: &ret_reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let b1_self_edge = EdgeCert {
            edge_steps: &b0_steps[..num_pre],
            reg_eq_steps: &reg_eq,
            ..b1_ret_edge
        };
        let b0_fixed = BlockCert {
            num_vars: 2,
            num_entry_vars: 2,
            num_entry_assumptions: num_pre as u16,
            fresh_vars: &[],
            entry_node_len: root_extra_const4.len() as u16,
            nodes: &root_extra_const4,
            assumptions: &root_preconds,
            entry_core: root_entry_core,
            entry_overrides: &[],
            steps: &b0_steps,
            inst_hints: &[h_st0, h_st8],
            term: BlockTermCert::Call(CallCert {
                callee_idx: 1,
                rsp_hint: PubOpHint {
                    node: 6,
                    eq_step: None,
                },
                new_rsp_raw_node: 14,
                new_rsp_node: 15,
                new_rsp_eq_step: Some(eq_push_step),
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
                ret_edge: b1_ret_edge,
                alt_ret: None,
            }),
        };

        let mut b1_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut b1_regs, 4, 6); // RSP = STACK_BASE+128
        set_reg_w64(&mut b1_regs, 6, 3); // RSI = BUF_BASE
        set_reg_w64(&mut b1_regs, 7, 5); // RDI = SINK_BASE
        let mut b1_nodes_full = root_extra_const4.clone();
        let b1_load_idx = b1_nodes_full.len() as u16; // 27
        b1_nodes_full.push(SymNode::Var(2));
        h_ld0.mem_src = Some(MemAccessCert {
            load_pub_node: Some(b1_load_idx),
            ..mk_mc(1, 3, 0, 3)
        });
        let b1_fresh = [FreshVarDecl::Unconstrained];
        let b1 = BlockCert {
            num_vars: 3,
            num_entry_vars: 2,
            num_entry_assumptions: num_pre as u16,
            fresh_vars: &b1_fresh,
            entry_node_len: root_extra_const4.len() as u16,
            nodes: &b1_nodes_full,
            assumptions: &root_preconds,
            entry_core: SymCoreState {
                regs: b1_regs,
                rip: FALLTHROUGH,
                ..root_entry_core
            },
            entry_overrides: &[],
            steps: &b0_steps[..num_pre],
            inst_hints: &[h_ld0, h_st_sink],
            term: BlockTermCert::Jmp { edge: b1_self_edge },
        };
        let root_func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(SENTINEL_RIP),
            isr_frame_region: None,
            num_func_vars: 2,
            num_exit_vars: 2,
            entry_func_node_len: root_extra_const4.len() as u16,
            ret_addr_node: 0,
            func_nodes: &root_extra_const4,
            preconditions: &root_preconds,
            precond_steps: &b0_steps[..num_pre],
            postconditions: &[],
            regions: &root_regions,
            region_invs: &[],
            entry_core: root_entry_core,
            entry_overrides: &[],
            exit_core: root_entry_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &[b0_fixed, b1],
        };

        let w0 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 0,
            new_off_node: 10, // 0
            new_len_node: 8,  // 8
            write_off_node: 10,
            write_len_node: 8,
            write_end_node: 8,
            write_end_no_ovf_step: None,
            old_end_node: 10,
            old_end_no_ovf_step: None,
            new_end_node: 8,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let pr16_len_n: u16 = if dynamic { 4 } else { 11 };
        let w8 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 1,
            new_off_node: 8, // 8
            new_len_node: 8, // 8
            write_off_node: 8,
            write_len_node: 8,
            write_end_node: 11, // 16
            write_end_no_ovf_step: None,
            old_end_node: 8,
            old_end_no_ovf_step: None,
            new_end_node: 11,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let m3_b0_inst = [
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(w0),
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(w8),
                secret_store_survive: &[],
            },
        ];
        let post_merge_0_16 = [PubRangeOp::Merge {
            idx_a: 0,
            idx_b: 1,
            new_off_node: 10,         // 0
            new_len_node: pr16_len_n, // 16
            end_a_node: 8,            // 8
            end_a_no_ovf_step: None,
            end_b_node: 11, // 16
            end_b_no_ovf_step: None,
            new_end_node: pr16_len_n, // 16
            new_end_no_ovf_step: None,
            ba_lo_ule_step: None,
            ab_overlap_ule_step: None,
            new_hi_ule_step: None,
        }];
        let pr_0_16 = [PubMemRange {
            region_idx: 1,
            off_node: 10,
            len_node: pr16_len_n,
        }];
        let edge_keep_0_16 = [M3EdgeRangeMap {
            src_idx: 0,
            lo_ule_step: None,
            dst_end_node: pr16_len_n,
            dst_end_no_ovf_step: None,
            src_end_node: pr16_len_n,
            src_end_no_ovf_step: None,
            hi_ule_step: None,
        }];
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &m3_b0_inst,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &post_merge_0_16,
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: Some(M3CallCert {
                pre_releases: &[],
                region_pub_binds: &[None, None],
                entry_range_binds: &[],
                exit_range_transfers: &[],
                ret_edge_ranges: &edge_keep_0_16,
                post_call_pub_range_ops: &[],
                alt_exit_range_transfers: &[],
                alt_ret_edge_ranges: &[],
                alt_post_call_pub_range_ops: &[],
            }),
            exit_ranges: &[],
        };
        let m3_b1_inst = [
            M3InstCert {
                releases: &[],
                pub_range_load: Some(PubRangeAccessCert {
                    pub_range_idx: 0,
                    lo_ule_step: None,
                    access_end_node: 8,
                    access_end_no_ovf_step: None,
                    range_end_node: pr16_len_n,
                    range_end_no_ovf_step: None,
                    hi_ule_step: None,
                }),
                pub_range_write: None,
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: None,
                secret_store_survive: &[],
            },
        ];
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &pr_0_16,
            entry_untouched_regions: 0,
            inst_certs: &m3_b1_inst,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &edge_keep_0_16,
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };

        let layout = SteadyStateLayoutExec {
            stack_top: STACK_TOP,
            run_network_rip: CODE_BASE,
            isr_entry_rip: SENTINEL_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 2,
            func_nodes: &root_extra_const4,
            preconditions: &root_preconds,
            regions: &root_regions,
            region_invs: &[],
            entry_core: root_entry_core,
            entry_overrides: &[],
        };

        let bundle = CertBundle {
            funcs: &[root_func, cal_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[
                M3FuncCert {
                    entry_pub_ranges: &[],
                    exit_pub_ranges: &[],
                    alt_exit_pub_ranges: &[],
                    alt_exit_untouched_regions: 0,
                    blocks: &[m3_b0, m3_b1],
                },
                m3_cal_func,
            ]),
        };
        check_m3_bundle(&bundle, &layout, &rps, &code, CODE_BASE, &rdata, RDATA_BASE)
    };

    assert!(
        run_case(Case::PosConstSubWindow),
        "B5b const sub-window inside caller PubMemRange should pass"
    );
    assert!(
        run_case(Case::PosConst16InsidePr),
        "B5b const 16B write [0..16) inside caller PubMemRange should pass"
    );
    assert!(
        run_case(Case::PosDynamicFullRegion),
        "B5b dynamic sub_off_node on full-region PubMemRange should pass"
    );
    assert!(
        !run_case(Case::NegSecretNoExitPr),
        "B5b callee secret write without exit_pub_ranges must fail"
    );
    assert!(
        !run_case(Case::NegSecretClaimedExitPr),
        "B5b callee secret write claiming exit_pub_ranges must fail"
    );
    assert!(
        !run_case(Case::NegWindowExtendsPastPr),
        "B5b callee writable window extending past caller PubMemRange must fail"
    );
    assert!(
        !run_case(Case::NegHalfExitPr),
        "B5b callee partial exit_pub_ranges must fail"
    );
}

#[test]
fn m3_b4b_promote_ovs_positive_and_negative_tests() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{
        M3BlockCert, M3EdgeRangeMap, M3FuncCert, M3InstCert, PubMemRange, PubRangeAccessCert,
        PubRangeOp, PubRangeWriteCert, PubRangeWriteMode,
    };
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    const BUF_BASE: u64 = 0x3000;
    const BUF_LEN: u64 = 128;
    const SINK_BASE: u64 = 0x4000;
    const CODE_BASE: u64 = 0x10000;
    const STACK_TOP: u64 = 0x10_1000;
    const STACK_BASE: u64 = 0x10_0000;
    const STACK_LEN: u64 = 0x1000;
    const SENTINEL_RIP: u64 = 0x9_0000;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Code A (`Const` overrides):
    //   0..7:   48 c7 06 00 00 00 00  mov qword ptr [rsi], 0  (overrides[0..8] = Const(0))
    //   7..9:   eb 00                 jmp +0 -> 9             (PromoteOvs [0, 8))
    //   9..12:  48 8b 1e              mov rbx, [rsi]          (load via PubRangeAccessCert)
    //   12..15: 48 89 1f              mov [rdi], rbx
    //   15..17: eb ef                 jmp -17 -> 0
    let code_const: [u8; 17] = [
        0x48, 0xc7, 0x06, 0x00, 0x00, 0x00, 0x00, 0xeb, 0x00, 0x48, 0x8b, 0x1e, 0x48, 0x89, 0x1f,
        0xeb, 0xef,
    ];

    // Nodes [0..14]:
    //   0..7 as usual, 8: Const(0), 9: Const(8), 10: Const(16), 11: Const(4),
    //   12: BUF+8, 13: Const(u32::MAX - 3), 14: Const((u32::MAX as u64) + 5)
    let fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(BUF_BASE),     // 3
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Const(SINK_BASE),    // 5
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 6
        SymNode::Var(0),              // 7: public rax
        SymNode::Const(0),            // 8
        SymNode::Const(8),            // 9
        SymNode::Const(16),           // 10
        SymNode::Const(4),            // 11
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 12: BUF+8
        SymNode::Const((u32::MAX as u64) - 3), // 13
        SymNode::Const((u32::MAX as u64) + 5), // 14
    ];
    let b1_nodes = [
        fn_nodes[0],
        fn_nodes[1],
        fn_nodes[2],
        fn_nodes[3],
        fn_nodes[4],
        fn_nodes[5],
        fn_nodes[6],
        fn_nodes[7],
        fn_nodes[8],
        fn_nodes[9],
        fn_nodes[10],
        fn_nodes[11],
        fn_nodes[12],
        fn_nodes[13],
        fn_nodes[14],
        SymNode::Var(1), // 15: fresh load var
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let precond_steps = premise_steps(&preconds);
    let regions = [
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::PubUnknown,
            is_sink: true,
            is_dma: false,
        },
    ];
    let mut entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut entry_regs, 0, 7);
    set_reg_w64(&mut entry_regs, 4, 6);
    set_reg_w64(&mut entry_regs, 6, 3);
    set_reg_w64(&mut entry_regs, 7, 5);
    let entry_core = SymCoreState {
        regs: entry_regs,
        flags: SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        },
        rip: CODE_BASE,
    };
    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let mut h_st0 = empty_hint();
    h_st0.mem_dst = Some(mk_mc(1, 3, 0, 3));
    let mut h_ld0 = empty_hint();
    h_ld0.mem_src = Some(MemAccessCert {
        load_pub_node: Some(15),
        ..mk_mc(1, 3, 0, 3)
    });
    let mut h_st_sink = empty_hint();
    h_st_sink.mem_dst = Some(mk_mc(2, 5, 0, 5));

    let nm_15: [u16; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
    let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let b0 = BlockCert {
        num_vars: 1,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: 15,
        nodes: &fn_nodes,
        assumptions: &preconds,
        entry_core,
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &[h_st0],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 1,
                var_subst: &[7],
                node_map: &nm_15,
                edge_hyps: &preconds,
                edge_hyp_sources: &hyp_srcs,
                edge_steps: &precond_steps,
                assumption_proofs: &assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            },
        },
    };
    let b1 = BlockCert {
        num_vars: 2,
        num_entry_vars: 1,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[FreshVarDecl::Unconstrained],
        entry_node_len: 15,
        nodes: &b1_nodes,
        assumptions: &preconds,
        entry_core: SymCoreState {
            rip: CODE_BASE + 9,
            ..entry_core
        },
        entry_overrides: &[],
        steps: &precond_steps,
        inst_hints: &[h_ld0, h_st_sink],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 0,
                var_subst: &[7],
                node_map: &nm_15,
                edge_hyps: &preconds,
                edge_hyp_sources: &hyp_srcs,
                edge_steps: &precond_steps,
                assumption_proofs: &assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            },
        },
    };
    let prom_0_8 = [PubRangeOp::PromoteOvs {
        region_idx: 1,
        const_off: 0,
        const_len: 8,
        new_off_node: 8,
        new_len_node: 9,
        const_end_node: 9,
        region_end_bound_step: None,
    }];
    let map_0_to_0 = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 9,
        dst_end_no_ovf_step: None,
        src_end_node: 9,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let b1_pr = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 9,
    }];
    let m3_b0_inst = [M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: None, // No PubRangeWriteCert — relies strictly on B4b PromoteOvs!
        secret_store_survive: &[],
    }];
    let m3_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &m3_b0_inst,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &prom_0_8,
        edge_ranges: &map_0_to_0,
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let m3_b1_inst = [
        M3InstCert {
            releases: &[],
            pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: None,
                access_end_node: 9,
                access_end_no_ovf_step: None,
                range_end_node: 9,
                range_end_no_ovf_step: None,
                hi_ule_step: None,
            }),
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    let m3_b1 = M3BlockCert {
        entry_pub_ranges: &b1_pr,
        entry_untouched_regions: 0,
        inst_certs: &m3_b1_inst,
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 1,
        num_exit_vars: 1,
        entry_func_node_len: 15,
        ret_addr_node: 0,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        precond_steps: &precond_steps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core: entry_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[b0, b1],
    };
    let m3_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &[m3_b0, m3_b1],
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 1,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        regions: &regions,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
    };

    // 1. Positive B4b on `AbsByte::Const`:
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[func],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_func])
        },
        &layout,
        &[],
        &code_const,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 2. Positive B4b on `AbsByte::PubExpr` (`mov [rsi], rax`, no PubRangeWriteCert):
    let code_pubexpr: [u8; 17] = [
        0x48, 0x89, 0x06, 0x90, 0x90, 0x90, 0x90, // 0..7: mov [rsi], rax; nops
        0xeb, 0x00, 0x48, 0x8b, 0x1e, 0x48, 0x89, 0x1f, 0xeb, 0xef,
    ];
    let noop = empty_hint();
    let pubexpr_b0 = BlockCert {
        inst_hints: &[h_st0, noop, noop, noop, noop],
        ..b0
    };
    let pubexpr_m3_b0_insts = [
        m3_b0_inst[0],
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                blocks: &[pubexpr_b0, b1],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &pubexpr_m3_b0_insts,
                        ..m3_b0
                    },
                    m3_b1
                ],
                ..m3_func
            }]),
        },
        &layout,
        &[],
        &code_pubexpr,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 3. Negative B4b: `Secret` byte in span (`mov [rsi], rcx` leaves Secret overrides).
    let mut code_sec = code_pubexpr;
    code_sec[2] = 0x0e; // mov [rsi], rcx (rcx is Secret)
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                blocks: &[pubexpr_b0, b1],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &pubexpr_m3_b0_insts,
                        ..m3_b0
                    },
                    m3_b1
                ],
                ..m3_func
            }]),
        },
        &layout,
        &[],
        &code_sec,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 4. Negative B4b: missing byte (`None`) in span (only 4 bytes written `[0..4]`, promoting `[0..8]`).
    let mut code_missing = code_pubexpr;
    code_missing[0] = 0x90;
    code_missing[1] = 0x89;
    code_missing[2] = 0x06; // nop; mov dword ptr [rsi], eax -> overrides only on [0..4]!
    let mut h_st0_4 = empty_hint();
    h_st0_4.mem_dst = Some(mk_mc(1, 3, 0, 3));
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                blocks: &[
                    BlockCert {
                        inst_hints: &[noop, h_st0_4, noop, noop, noop],
                        ..b0
                    },
                    b1
                ],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &pubexpr_m3_b0_insts,
                        ..m3_b0
                    },
                    m3_b1
                ],
                ..m3_func
            }]),
        },
        &layout,
        &[],
        &code_missing,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 5. Negative B4b: `AbsByte::Param(_)` on same region (`entry_overrides` has Param(0) at off 32).
    let param_ovs = [TrackedMemByte {
        region_idx: 1,
        off: 32,
        val: AbsByte::Param(0),
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_overrides: &param_ovs,
                blocks: &[
                    BlockCert {
                        entry_overrides: &param_ovs,
                        ..b0
                    },
                    b1
                ],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_func]),
        },
        &SteadyStateLayoutExec {
            entry_overrides: &param_ovs,
            ..layout
        },
        &[],
        &code_const,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 6. Negative B4b: target region has `is_dma == true`.
    let dma_regions = [
        regions[0],
        MemRegionSpec {
            is_dma: true,
            default_class: RegionDefault::PubUnknown,
            ..regions[1]
        },
        regions[2],
    ];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                regions: &dma_regions,
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_func]),
        },
        &SteadyStateLayoutExec {
            regions: &dma_regions,
            ..layout
        },
        &[],
        &code_const,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 7. Negative B4b: `Const` byte later overwritten by a secret store before PromoteOvs.
    //    0..7: mov qword ptr [rsi], 0 (`Const` on [0..8])
    //    7..10: mov byte ptr [rsi+3], cl (`Secret` on byte 3!)
    let code_clobbered: [u8; 19] = [
        0x48, 0xc7, 0x06, 0x00, 0x00, 0x00, 0x00, // 0..7:  Const [0..8]
        0x88, 0x4e, 0x03, // 7..10: Secret byte [rsi + 3]
        0xeb, 0x00, // 10..12: jmp +0 -> 12
        0x48, 0x8b, 0x1e, // 12..15: mov rbx, [rsi]
        0x48, 0x89, 0x1f, // 15..18: mov [rdi], rbx
        0xeb, // padding below
    ];
    let mut code_clob = [0u8; 20];
    code_clob[..18].copy_from_slice(&code_clobbered[..18]);
    code_clob[18] = 0xeb;
    code_clob[19] = 0xec; // jmp -20 -> 0
    let mut clob_nodes = [SymNode::Const(0); 16];
    clob_nodes[..15].copy_from_slice(&fn_nodes);
    clob_nodes[15] = SymNode::AddrVal {
        base: Some(3),
        index: None,
        scale: 1,
        disp: 3,
        mask: u64::MAX,
    };
    let mut clob_b1_nodes = [SymNode::Const(0); 17];
    clob_b1_nodes[..16].copy_from_slice(&clob_nodes);
    clob_b1_nodes[16] = SymNode::Var(1);
    let nm_16: [u16; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    let mut h_st3_sec = empty_hint();
    h_st3_sec.mem_dst = Some(mk_mc(1, 3, 3, 15));
    let clob_b0 = BlockCert {
        entry_node_len: 16,
        nodes: &clob_nodes,
        inst_hints: &[h_st0, h_st3_sec],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_16,
                ..match b0.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b0
    };
    let clob_b1 = BlockCert {
        entry_node_len: 16,
        nodes: &clob_b1_nodes,
        entry_core: SymCoreState {
            rip: CODE_BASE + 12,
            ..entry_core
        },
        inst_hints: &[
            InstCertHint {
                mem_src: Some(MemAccessCert {
                    load_pub_node: Some(16),
                    ..mk_mc(1, 3, 0, 3)
                }),
                ..empty_hint()
            },
            h_st_sink,
        ],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                node_map: &nm_16,
                ..match b1.term {
                    BlockTermCert::Jmp { ref edge } => *edge,
                    _ => unreachable!(),
                }
            },
        },
        ..b1
    };
    let clob_m3_b0_insts = [
        m3_b0_inst[0],
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                entry_func_node_len: 16,
                func_nodes: &clob_nodes,
                blocks: &[clob_b0, clob_b1],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &clob_m3_b0_insts,
                        ..m3_b0
                    },
                    m3_b1
                ],
                ..m3_func
            }]),
        },
        &SteadyStateLayoutExec {
            func_nodes: &clob_nodes,
            ..layout
        },
        &[],
        &code_clob,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 8. Negative B4b: span runs past region end (`const_off = 0, const_len = 8` on 4-byte region `len = 4`).
    let small_regions = [
        regions[0],
        MemRegionSpec {
            len_node: 11,
            ..regions[1]
        }, // BUF_LEN = 4 < 8
        regions[2],
    ];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                regions: &small_regions,
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_func]),
        },
        &SteadyStateLayoutExec {
            regions: &small_regions,
            ..layout
        },
        &[],
        &code_const,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 9. Negative B4b: `const_off + const_len` overflows (`u32::MAX - 3 + 8`).
    let prom_ovf = [PubRangeOp::PromoteOvs {
        region_idx: 1,
        const_off: (u32::MAX as u64) - 3,
        const_len: 8,
        new_off_node: 13,
        new_len_node: 9,
        const_end_node: 14,
        region_end_bound_step: None,
    }];
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[func],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        term_pub_range_ops: &prom_ovf,
                        ..m3_b0
                    },
                    m3_b1
                ],
                ..m3_func
            }]),
        },
        &layout,
        &[],
        &code_const,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // 10. Positive chained B4b + B4a: `mov [rsi+8], rax` (Create [8, 16)) + `mov qword [rsi], 0` (Const [0..8]),
    //     then `PromoteOvs([0..8])` -> `pub_ranges[1]` + `Merge(idx 1 [0..8], idx 0 [8..16]) -> [0..16]`.
    let chain_code: [u8; 20] = [
        0x48, 0x89, 0x46, 0x08, // 0..4:  mov [rsi + 8], rax  (Create [8, 16))
        0x48, 0xc7, 0x06, 0x00, 0x00, 0x00,
        0x00, // 4..11: mov qword [rsi], 0 (Const ovs [0..8])
        0xeb, 0x00, // 11..13: jmp +0 -> 13
        0x48, 0x8b, 0x1e, // 13..16: mov rbx, [rsi]
        0x48, 0x89, 0x1f, // 16..19: mov [rdi], rbx
        0xeb, // 19..21 below
    ];
    let mut chain_c = [0u8; 21];
    chain_c[..19].copy_from_slice(&chain_code[..19]);
    chain_c[19] = 0xeb;
    chain_c[20] = 0xeb; // jmp -21 -> 0
    let mut h_st8 = empty_hint();
    h_st8.mem_dst = Some(mk_mc(1, 3, 8, 12));
    let chain_b0 = BlockCert {
        inst_hints: &[h_st8, h_st0],
        ..b0
    };
    let chain_b1 = BlockCert {
        entry_core: SymCoreState {
            rip: CODE_BASE + 13,
            ..entry_core
        },
        ..b1
    };
    let create_8_8 = PubRangeWriteCert {
        mode: PubRangeWriteMode::Create,
        target_range_idx: 0,
        new_off_node: 9,
        new_len_node: 9,
        write_off_node: 9,
        write_len_node: 9,
        write_end_node: 10,
        write_end_no_ovf_step: None,
        old_end_node: 0,
        old_end_no_ovf_step: None,
        new_end_node: 10,
        new_end_no_ovf_step: None,
        lo_ule_step: None,
        mid_ule_step: None,
        hi_ule_step: None,
    };
    let chain_m3_b0_insts = [
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(create_8_8),
            secret_store_survive: &[],
        },
        M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        },
    ];
    let chain_ops = [
        prom_0_8[0],
        PubRangeOp::Merge {
            idx_a: 1,         // newly promoted [0, 8)
            idx_b: 0,         // existing [8, 16)
            new_off_node: 8,  // 0
            new_len_node: 10, // 16
            end_a_node: 9,    // 8
            end_a_no_ovf_step: None,
            end_b_node: 10, // 16
            end_b_no_ovf_step: None,
            new_end_node: 10, // 16
            new_end_no_ovf_step: None,
            ba_lo_ule_step: None,
            ab_overlap_ule_step: None,
            new_hi_ule_step: None,
        },
    ];
    let map_16 = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 10,
        dst_end_no_ovf_step: None,
        src_end_node: 10,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let chain_b1_pr = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 10,
    }];
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[FuncCert {
                blocks: &[chain_b0, chain_b1],
                ..func
            }],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 0,
                        inst_certs: &chain_m3_b0_insts,
                        term_pub_range_ops: &chain_ops,
                        edge_ranges: &map_16,
                        ..m3_b0
                    },
                    M3BlockCert {
                        entry_pub_ranges: &chain_b1_pr,
                        entry_untouched_regions: 0,
                        inst_certs: &[
                            M3InstCert {
                                pub_range_load: Some(PubRangeAccessCert {
                                    range_end_node: 10,
                                    ..m3_b1_inst[0].pub_range_load.unwrap()
                                }),
                                ..m3_b1_inst[0]
                            },
                            m3_b1_inst[1],
                        ],
                        ..m3_b1
                    },
                ],
                ..m3_func
            }]),
        },
        &layout,
        &[],
        &chain_c,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn test_b5_rep_movs_buffer_and_sinks_and_negatives() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::RepCert;
    use crate::symbolic::cert::{
        M3BlockCert, M3EdgeRangeMap, M3FuncCert, M3InstCert, PubMemRange, PubRangeAccessCert,
        PubRangeWriteCert, PubRangeWriteMode,
    };
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    const STACK_TOP: u64 = 0x10_0000;
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
    const STACK_LEN: u64 = 512 * 1024 - 128;
    const BUF_BASE: u64 = 0x200_0000;
    const BUF_LEN: u64 = 0x200;
    const SINK_BASE: u64 = 0x300_0000;
    const DMA_BASE: u64 = 0x400_0000;

    // Bytecode (10 bytes):
    //   0..2: 88 06       mov [rsi], al      (Create PubMemRange on StackFrame[0..1))
    //   2..4: eb 00       jmp +0 -> +4
    //   4..6: f3 a4       rep movsb          (copy StackFrame -> dst)
    //   6..8: 8a 03       mov al, [rbx]      (b2: read dst[0] or sink dummy if pub)
    //   8..10: eb fe      jmp -2 -> +8       (b3 loop)
    // For tests without b2 read (sinks):
    //   0..2: 88 06       mov [rsi], al
    //   2..4: eb 00       jmp +0 -> +4
    //   4..6: f3 a4       rep movsb
    //   6..8: eb fe       jmp -2 -> +6
    let buf_code: [u8; 8] = [
        0x88, 0x06, // mov [rsi], al
        0xeb, 0x00, // jmp -> +4
        0xf3, 0xa4, // rep movsb
        0xeb, 0xfe, // jmp -2 -> +6
    ];
    let movsq_code: [u8; 8] = [
        0x88, 0x06, // mov [rsi], al (Create [0, 1))
        0xeb, 0x00, // jmp -> +4
        0xf3, 0x48, 0xa5, // rep movsq (needs 8 bytes covered!)
        0xeb, // (unused dummy)
    ];
    let movsq_code9: [u8; 9] = [
        0x88, 0x06, // mov [rsi], al
        0xeb, 0x00, // jmp -> +4
        0xf3, 0x48, 0xa5, // rep movsq
        0xeb, 0xfe, // jmp -2 -> +7
    ];
    // Invalidated-by-secret-store code:
    //   0..2:  88 06       mov [rsi], al   (Create [0, 1))
    //   2..5:  44 88 06    mov [rsi], r8b  (Secret store drops [0, 1))
    //   5..7:  eb 00       jmp -> +7
    //   7..9:  f3 a4       rep movsb
    //   9..11: eb fe       jmp -> +9
    let inv_code: [u8; 11] = [
        0x88, 0x06, 0x44, 0x88, 0x06, 0xeb, 0x00, 0xf3, 0xa4, 0xeb, 0xfe,
    ];
    let _ = movsq_code;

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Nodes:
    //  0: SENTINEL_RIP
    //  1: Const(STACK_BASE)
    //  2: Const(STACK_LEN)
    //  3: Const(BUF_BASE)
    //  4: Const(BUF_LEN)
    //  5: Const(SINK_BASE)
    //  6: Const(DMA_BASE)
    //  7: Var(0) (RSP)
    //  8: Var(1) (public byte AL)
    //  9: Const(0)
    // 10: Const(1)
    // 11: Const(STACK_BASE + 1)
    // 12: Const(BUF_BASE + 1)
    // 13: Const(SINK_BASE + 1)
    // 14: Const(DMA_BASE + 1)
    // 15: AluVal(Sub, W64, 10, 10) = 0
    // 16: AluVal(Add, W64, 1, 10)  = STACK_BASE + 1
    // 17: AluVal(Add, W64, 3, 10)  = BUF_BASE + 1
    // 18: AluVal(Add, W64, 5, 10)  = SINK_BASE + 1
    // 19: AluVal(Add, W64, 6, 10)  = DMA_BASE + 1
    // 20: Var(2) (fresh var for rep movsb load / b0 pub var)
    let nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(BUF_BASE),     // 3
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Const(SINK_BASE),    // 5
        SymNode::Const(DMA_BASE),     // 6
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 7: RSP
        SymNode::Var(0),              // 8: AL (pub byte)
        SymNode::Const(0),            // 9
        SymNode::Const(1),            // 10
        SymNode::Const(STACK_BASE + 1), // 11
        SymNode::Const(BUF_BASE + 1), // 12
        SymNode::Const(SINK_BASE + 1), // 13
        SymNode::Const(DMA_BASE + 1), // 14
        SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: 10,
            b: 10,
            cf_in: AbsFlagPub::Const(false),
        }, // 15
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 1,
            b: 10,
            cf_in: AbsFlagPub::Const(false),
        }, // 16
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 3,
            b: 10,
            cf_in: AbsFlagPub::Const(false),
        }, // 17
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 5,
            b: 10,
            cf_in: AbsFlagPub::Const(false),
        }, // 18
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 6,
            b: 10,
            cf_in: AbsFlagPub::Const(false),
        }, // 19
        SymNode::Var(1),              // 20
    ];
    let fn_nodes = &nodes[..20];

    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
        Constraint::RegionValid { base: 6, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 6,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 6,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 5,
            l1: 4,
            b2: 6,
            l2: 4,
        },
    ];
    let psteps = premise_steps(&preconds);
    let hyp_srcs: [Option<u16>; 10] = [
        Some(0),
        Some(1),
        Some(2),
        Some(3),
        Some(4),
        Some(5),
        Some(6),
        Some(7),
        Some(8),
        Some(9),
    ];
    let assum_proofs: [u16; 10] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
    let eval_eq = |a: u16, b: u16| VerifiedStep {
        out: Constraint::Eq { a, b },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    };
    let eval_ule = |a: u16, b: u16| VerifiedStep {
        out: Constraint::Ule { a, b },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    };
    let steps = [
        psteps[0],
        psteps[1],
        psteps[2],
        psteps[3],
        psteps[4],
        psteps[5],
        psteps[6],
        psteps[7],
        psteps[8],
        psteps[9],
        eval_eq(15, 9),   // 10: 1 - 1 == 0
        eval_eq(16, 11),  // 11: STACK_BASE + 1 == Const
        eval_eq(17, 12),  // 12: BUF_BASE + 1 == Const
        eval_eq(18, 13),  // 13: SINK_BASE + 1 == Const
        eval_eq(19, 14),  // 14: DMA_BASE + 1 == Const
        eval_ule(9, 9),   // 15: 0 <= 0
        eval_ule(10, 10), // 16: 1 <= 1
    ];

    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 1,
            len_node: 2,
            is_sink: false,
            is_dma: false,
            default_class: RegionDefault::Secret,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 3,
            len_node: 4,
            is_sink: false,
            is_dma: false,
            default_class: RegionDefault::Secret,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            is_sink: true,
            is_dma: false,
            default_class: RegionDefault::PubUnknown,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 6,
            len_node: 4,
            is_sink: true,
            is_dma: true,
            default_class: RegionDefault::PubUnknown,
        },
    ];

    let mk_case = |dst_ridx: u8,
                   dst_base_node: u16,
                   dst_plus1_node: u16,
                   dst_alu_node: u16,
                   dst_eq_step: u16,
                   with_dst_prw: bool,
                   with_prac: bool,
                   rcx_secret: bool,
                   df_one: bool|
     -> bool {
        let mut b0_regs = [AbsByte::Secret; 128];
        b0_regs[0] = AbsByte::PubExpr {
            node: 8,
            byte_idx: 0,
        }; // AL = Var(1)
        if rcx_secret {
            for k in 0..8 {
                b0_regs[8 + k] = AbsByte::Secret;
            }
        } else {
            set_reg_w64(&mut b0_regs, 1, 10); // RCX = 1
        }
        set_reg_w64(&mut b0_regs, 4, 7); // RSP
        set_reg_w64(&mut b0_regs, 6, 1); // RSI = STACK_BASE
        set_reg_w64(&mut b0_regs, 7, dst_base_node); // RDI

        let mut flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        if df_one {
            flags.df = AbsFlag::Const(true);
        }
        let b0_core = SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        };
        let b1_core = SymCoreState {
            rip: CODE_BASE + 4,
            ..b0_core
        };
        let mut b2_regs = b0_regs;
        set_reg_w64(&mut b2_regs, 1, 9); // RCX = 0
        set_reg_w64(&mut b2_regs, 6, 11); // RSI = STACK_BASE + 1
        set_reg_w64(&mut b2_regs, 7, dst_plus1_node); // RDI = DST_BASE + 1
        let b2_core = SymCoreState {
            regs: b2_regs,
            flags,
            rip: CODE_BASE + 4,
        };
        let b3_core = SymCoreState {
            rip: CODE_BASE + 6,
            ..b2_core
        };

        let nm_20: [u16; 20] = [
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        ];
        let mk_e = |tb: u16| EdgeCert {
            target_block: tb,
            var_subst: &[8],
            node_map: &nm_20,
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &steps,
            assumption_proofs: &assum_proofs,
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };

        let mut hm_st = empty_hint();
        hm_st.mem_dst = Some(mk_mc(0, 1, 0, 1));
        let b0 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b0_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[hm_st],
            term: BlockTermCert::Jmp { edge: mk_e(1) },
        };

        let mut src_mc = mk_mc(0, 1, 0, 1);
        src_mc.load_pub_node = Some(20);
        let rc_b1 = RepCert {
            rcx_hint: PubOpHint {
                node: 10,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: None,
            body_hyps: &preconds,
            body_hyp_sources: &hyp_srcs,
            body_steps: &steps,
            rsi_hint: Some(PubOpHint {
                node: 1,
                eq_step: None,
            }),
            rdi_hint: Some(PubOpHint {
                node: dst_base_node,
                eq_step: None,
            }),
            src_mem: Some(src_mc),
            dst_mem: Some(mk_mc(dst_ridx, dst_base_node, 0, dst_base_node)),
            new_rsi_raw_node: 16,
            new_rsi_node: 11,
            new_rsi_eq_step: Some(11),
            new_rdi_raw_node: dst_alu_node,
            new_rdi_node: dst_plus1_node,
            new_rdi_eq_step: Some(dst_eq_step),
            new_rcx_raw_node: 15,
            new_rcx_node: 9,
            new_rcx_eq_step: Some(10),
            loop_edge: Some(mk_e(2)),
        };
        let b1_fresh = [FreshVarDecl::Unconstrained];
        let b1 = BlockCert {
            num_vars: 2,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &b1_fresh,
            entry_node_len: 20,
            nodes: &nodes,
            assumptions: &preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b1),
        };
        let rc_b2 = RepCert {
            rcx_hint: PubOpHint {
                node: 9,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: Some(mk_e(3)),
            body_hyps: &preconds,
            body_hyp_sources: &hyp_srcs,
            body_steps: &steps,
            rsi_hint: None,
            rdi_hint: None,
            src_mem: None,
            dst_mem: None,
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
        let b2 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b2_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b2),
        };
        let b3 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b3_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: mk_e(3) },
        };

        let pr_stack = [PubMemRange {
            region_idx: 0,
            off_node: 9,
            len_node: 10,
        }];
        let pr_dst = [PubMemRange {
            region_idx: dst_ridx,
            off_node: 9,
            len_node: 10,
        }];
        let map_0_to_0 = [M3EdgeRangeMap {
            src_idx: 0,
            lo_ule_step: Some(15),
            dst_end_node: 10,
            dst_end_no_ovf_step: None,
            src_end_node: 10,
            src_end_no_ovf_step: None,
            hi_ule_step: Some(16),
        }];
        let map_1_to_0 = [M3EdgeRangeMap {
            src_idx: 1,
            ..map_0_to_0[0]
        }];
        let m3_b0_insts = [M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(PubRangeWriteCert {
                mode: PubRangeWriteMode::Create,
                target_range_idx: 0,
                new_off_node: 9,
                new_len_node: 10,
                write_off_node: 9,
                write_len_node: 10,
                write_end_node: 10,
                write_end_no_ovf_step: None,
                old_end_node: 9,
                old_end_no_ovf_step: None,
                new_end_node: 10,
                new_end_no_ovf_step: None,
                lo_ule_step: None,
                mid_ule_step: None,
                hi_ule_step: None,
            }),
            secret_store_survive: &[],
        }];
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &m3_b0_insts,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &map_0_to_0,
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let prac_b1 = if with_prac {
            Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: Some(15),
                access_end_node: 10,
                access_end_no_ovf_step: None,
                range_end_node: 10,
                range_end_no_ovf_step: None,
                hi_ule_step: Some(16),
            })
        } else {
            None
        };
        let prw_b1 = if with_dst_prw {
            Some(PubRangeWriteCert {
                mode: PubRangeWriteMode::Create,
                target_range_idx: 0,
                new_off_node: 9,
                new_len_node: 10,
                write_off_node: 9,
                write_len_node: 10,
                write_end_node: 10,
                write_end_no_ovf_step: None,
                old_end_node: 9,
                old_end_no_ovf_step: None,
                new_end_node: 10,
                new_end_no_ovf_step: None,
                lo_ule_step: None,
                mid_ule_step: None,
                hi_ule_step: None,
            })
        } else {
            None
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &pr_stack,
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: prac_b1,
            term_pub_range_write: prw_b1,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: if with_dst_prw { &map_1_to_0 } else { &[] },
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b2 = M3BlockCert {
            entry_pub_ranges: if with_dst_prw { &pr_dst } else { &[] },
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: if with_dst_prw { &map_0_to_0 } else { &[] },
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b3 = M3BlockCert {
            entry_pub_ranges: if with_dst_prw { &pr_dst } else { &[] },
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: if with_dst_prw { &map_0_to_0 } else { &[] },
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };

        let blocks = [b0, b1, b2, b3];
        let m3_blocks = [m3_b0, m3_b1, m3_b2, m3_b3];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(SENTINEL_RIP),
            isr_frame_region: None,
            num_func_vars: 1,
            num_exit_vars: 1,
            entry_func_node_len: 20,
            func_nodes: fn_nodes,
            preconditions: &preconds,
            precond_steps: &psteps,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            ret_addr_node: 0,
            entry_core: b0_core,
            entry_overrides: &[],
            exit_core: SymCoreState { rip: 0, ..b0_core },
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_BASE + STACK_LEN,
            run_network_rip: CODE_BASE,
            isr_entry_rip: SENTINEL_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 1,
            func_nodes: fn_nodes,
            preconditions: &preconds,
            regions: &regions,
            region_invs: &[],
            entry_core: b0_core,
            entry_overrides: &[],
        };
        check_m3_bundle(
            &CertBundle {
                funcs: &[func],
                irq_cert_idx: None,
                m3_funcs: Some(&[m3_func]),
            },
            &layout,
            &[],
            &buf_code,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
        )
    };

    // Pos 1: RepMovs from live PubMemRange into non-sink BufferRw creating PubMemRange on dst.
    assert!(mk_case(1, 3, 12, 17, 12, true, true, false, false));
    // Pos 2: RepMovs from live PubMemRange into non-DMA sink (BUFFERS.tx).
    assert!(mk_case(2, 5, 13, 18, 13, false, true, false, false));
    // Pos 3: RepMovs from live PubMemRange into DMA sink (TX_QUEUE_MEM), no PubMemRange on DMA.
    assert!(mk_case(3, 6, 14, 19, 14, false, true, false, false));

    // Neg 4: Secret RCX count.
    assert!(!mk_case(1, 3, 12, 17, 12, true, true, true, false));
    // Neg 5: DF = 1.
    assert!(!mk_case(1, 3, 12, 17, 12, true, true, false, true));
    // Pos 4: Same-region RepMovs from live PubMemRange into StackFrame (public write preserves PubMemRange).
    assert!(mk_case(0, 1, 11, 16, 11, true, true, false, false));
    // Neg 6: Same-region RepMovs from secret source (term_pub_range_load: None) claiming PubMemRange.
    assert!(!mk_case(0, 1, 11, 16, 11, true, false, false, false));
    // Neg 7a: Secret source copied into BUFFERS.tx (non-DMA sink, term_pub_range_load: None).
    assert!(!mk_case(2, 5, 13, 18, 13, false, false, false, false));
    // Neg 7b: Secret source copied into TX_QUEUE_MEM (DMA sink, term_pub_range_load: None).
    assert!(!mk_case(3, 6, 14, 19, 14, false, false, false, false));
    // Neg 7c: Attempting to create PubMemRange on DMA sink (TX_QUEUE_MEM).
    assert!(!mk_case(3, 6, 14, 19, 14, true, true, false, false));

    // Neg 1 & 2a: Partially covered / 1 secret source byte (`rep movsq` reading 8 bytes
    // from StackFrame with only [0, 1) public -> byte 1..8 secret/uncovered) into BufferRw.
    {
        let mut b0_regs = [AbsByte::Secret; 128];
        b0_regs[0] = AbsByte::PubExpr {
            node: 8,
            byte_idx: 0,
        };
        set_reg_w64(&mut b0_regs, 1, 10); // RCX = 1
        set_reg_w64(&mut b0_regs, 4, 7); // RSP
        set_reg_w64(&mut b0_regs, 6, 1); // RSI = STACK_BASE
        set_reg_w64(&mut b0_regs, 7, 3); // RDI = BUF_BASE
        let flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let b0_core = SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        };
        let b1_core = SymCoreState {
            rip: CODE_BASE + 4,
            ..b0_core
        };
        let mut b2_regs = b0_regs;
        set_reg_w64(&mut b2_regs, 1, 9);
        set_reg_w64(&mut b2_regs, 6, 11);
        set_reg_w64(&mut b2_regs, 7, 12);
        let b2_core = SymCoreState {
            regs: b2_regs,
            flags,
            rip: CODE_BASE + 4,
        };
        let b3_core = SymCoreState {
            rip: CODE_BASE + 7,
            ..b2_core
        };

        let nm_20: [u16; 20] = [
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        ];
        let mk_e = |tb: u16| EdgeCert {
            target_block: tb,
            var_subst: &[8],
            node_map: &nm_20,
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &steps,
            assumption_proofs: &assum_proofs,
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let mut hm_st = empty_hint();
        hm_st.mem_dst = Some(mk_mc(0, 1, 0, 1));
        let b0 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b0_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[hm_st],
            term: BlockTermCert::Jmp { edge: mk_e(1) },
        };
        let mut src_mc = mk_mc(0, 1, 0, 1);
        src_mc.load_pub_node = Some(20);
        let rc_b1 = RepCert {
            rcx_hint: PubOpHint {
                node: 10,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: None,
            body_hyps: &preconds,
            body_hyp_sources: &hyp_srcs,
            body_steps: &steps,
            rsi_hint: Some(PubOpHint {
                node: 1,
                eq_step: None,
            }),
            rdi_hint: Some(PubOpHint {
                node: 3,
                eq_step: None,
            }),
            src_mem: Some(src_mc),
            dst_mem: Some(mk_mc(1, 3, 0, 3)),
            new_rsi_raw_node: 16,
            new_rsi_node: 11,
            new_rsi_eq_step: Some(11),
            new_rdi_raw_node: 17,
            new_rdi_node: 12,
            new_rdi_eq_step: Some(12),
            new_rcx_raw_node: 15,
            new_rcx_node: 9,
            new_rcx_eq_step: Some(10),
            loop_edge: Some(mk_e(2)),
        };
        let b1_fresh = [FreshVarDecl::Unconstrained];
        let b1 = BlockCert {
            num_vars: 2,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &b1_fresh,
            entry_node_len: 20,
            nodes: &nodes,
            assumptions: &preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b1),
        };
        let rc_b2 = RepCert {
            rcx_hint: PubOpHint {
                node: 9,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: Some(mk_e(3)),
            body_hyps: &preconds,
            body_hyp_sources: &hyp_srcs,
            body_steps: &steps,
            rsi_hint: None,
            rdi_hint: None,
            src_mem: None,
            dst_mem: None,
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
        let b2 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b2_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b2),
        };
        let b3 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b3_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: mk_e(3) },
        };
        let pr_stack = [PubMemRange {
            region_idx: 0,
            off_node: 9,
            len_node: 10,
        }];
        let map_0 = [M3EdgeRangeMap {
            src_idx: 0,
            lo_ule_step: Some(15),
            dst_end_node: 10,
            dst_end_no_ovf_step: None,
            src_end_node: 10,
            src_end_no_ovf_step: None,
            hi_ule_step: Some(16),
        }];
        let m3_b0_insts = [M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: Some(PubRangeWriteCert {
                mode: PubRangeWriteMode::Create,
                target_range_idx: 0,
                new_off_node: 9,
                new_len_node: 10,
                write_off_node: 9,
                write_len_node: 10,
                write_end_node: 10,
                write_end_no_ovf_step: None,
                old_end_node: 9,
                old_end_no_ovf_step: None,
                new_end_node: 10,
                new_end_no_ovf_step: None,
                lo_ule_step: None,
                mid_ule_step: None,
                hi_ule_step: None,
            }),
            secret_store_survive: &[],
        }];
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &m3_b0_insts,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &map_0,
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &pr_stack,
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: Some(15),
                access_end_node: 10,
                access_end_no_ovf_step: None,
                range_end_node: 10,
                range_end_no_ovf_step: None,
                hi_ule_step: Some(16),
            }),
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b2 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let blocks = [b0, b1, b2, b3];
        let m3_blocks = [m3_b0, m3_b1, m3_b2, m3_b2];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(SENTINEL_RIP),
            isr_frame_region: None,
            num_func_vars: 1,
            num_exit_vars: 1,
            entry_func_node_len: 20,
            func_nodes: fn_nodes,
            preconditions: &preconds,
            precond_steps: &psteps,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            ret_addr_node: 0,
            entry_core: b0_core,
            entry_overrides: &[],
            exit_core: SymCoreState { rip: 0, ..b0_core },
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_BASE + STACK_LEN,
            run_network_rip: CODE_BASE,
            isr_entry_rip: SENTINEL_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 1,
            func_nodes: fn_nodes,
            preconditions: &preconds,
            regions: &regions,
            region_invs: &[],
            entry_core: b0_core,
            entry_overrides: &[],
        };
        assert!(!check_m3_bundle(
            &CertBundle {
                funcs: &[func],
                irq_cert_idx: None,
                m3_funcs: Some(&[m3_func])
            },
            &layout,
            &[],
            &movsq_code9,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
        ));
    }

    // Neg 3: Source PubMemRange invalidated by an intervening secret store (`mov [rsi], r8b`)
    // before `rep movsb`.
    {
        let mut b0_regs = [AbsByte::Secret; 128];
        b0_regs[0] = AbsByte::PubExpr {
            node: 8,
            byte_idx: 0,
        };
        set_reg_w64(&mut b0_regs, 1, 10); // RCX = 1
        set_reg_w64(&mut b0_regs, 4, 7); // RSP
        set_reg_w64(&mut b0_regs, 6, 1); // RSI = STACK_BASE
        set_reg_w64(&mut b0_regs, 7, 3); // RDI = BUF_BASE
        let flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let b0_core = SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        };
        let b1_core = SymCoreState {
            rip: CODE_BASE + 7,
            ..b0_core
        };
        let mut b2_regs = b0_regs;
        set_reg_w64(&mut b2_regs, 1, 9);
        set_reg_w64(&mut b2_regs, 6, 11);
        set_reg_w64(&mut b2_regs, 7, 12);
        let b2_core = SymCoreState {
            regs: b2_regs,
            flags,
            rip: CODE_BASE + 7,
        };
        let b3_core = SymCoreState {
            rip: CODE_BASE + 9,
            ..b2_core
        };

        let nm_20: [u16; 20] = [
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        ];
        let mk_e = |tb: u16| EdgeCert {
            target_block: tb,
            var_subst: &[8],
            node_map: &nm_20,
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &steps,
            assumption_proofs: &assum_proofs,
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let mut h_pub_st = empty_hint();
        h_pub_st.mem_dst = Some(mk_mc(0, 1, 0, 1));
        let mut h_sec_st = empty_hint();
        h_sec_st.mem_dst = Some(mk_mc(0, 1, 0, 1));
        let b0_hints = [h_pub_st, h_sec_st];
        let b0 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b0_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &b0_hints,
            term: BlockTermCert::Jmp { edge: mk_e(1) },
        };
        let mut src_mc = mk_mc(0, 1, 0, 1);
        src_mc.load_pub_node = Some(20);
        let rc_b1 = RepCert {
            rcx_hint: PubOpHint {
                node: 10,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: None,
            body_hyps: &preconds,
            body_hyp_sources: &hyp_srcs,
            body_steps: &steps,
            rsi_hint: Some(PubOpHint {
                node: 1,
                eq_step: None,
            }),
            rdi_hint: Some(PubOpHint {
                node: 3,
                eq_step: None,
            }),
            src_mem: Some(src_mc),
            dst_mem: Some(mk_mc(1, 3, 0, 3)),
            new_rsi_raw_node: 16,
            new_rsi_node: 11,
            new_rsi_eq_step: Some(11),
            new_rdi_raw_node: 17,
            new_rdi_node: 12,
            new_rdi_eq_step: Some(12),
            new_rcx_raw_node: 15,
            new_rcx_node: 9,
            new_rcx_eq_step: Some(10),
            loop_edge: Some(mk_e(2)),
        };
        let b1_fresh = [FreshVarDecl::Unconstrained];
        let b1 = BlockCert {
            num_vars: 2,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &b1_fresh,
            entry_node_len: 20,
            nodes: &nodes,
            assumptions: &preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b1),
        };
        let rc_b2 = RepCert {
            rcx_hint: PubOpHint {
                node: 9,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: Some(mk_e(3)),
            body_hyps: &preconds,
            body_hyp_sources: &hyp_srcs,
            body_steps: &steps,
            rsi_hint: None,
            rdi_hint: None,
            src_mem: None,
            dst_mem: None,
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
        let b2 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b2_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b2),
        };
        let b3 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 20,
            nodes: fn_nodes,
            assumptions: &preconds,
            entry_core: b3_core,
            entry_overrides: &[],
            steps: &steps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: mk_e(3) },
        };
        let m3_b0_insts = [
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(PubRangeWriteCert {
                    mode: PubRangeWriteMode::Create,
                    target_range_idx: 0,
                    new_off_node: 9,
                    new_len_node: 10,
                    write_off_node: 9,
                    write_len_node: 10,
                    write_end_node: 10,
                    write_end_no_ovf_step: None,
                    old_end_node: 9,
                    old_end_no_ovf_step: None,
                    new_end_node: 10,
                    new_end_no_ovf_step: None,
                    lo_ule_step: None,
                    mid_ule_step: None,
                    hi_ule_step: None,
                }),
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: None,
                secret_store_survive: &[],
            },
        ];
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &m3_b0_insts,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: Some(15),
                access_end_node: 10,
                access_end_no_ovf_step: None,
                range_end_node: 10,
                range_end_no_ovf_step: None,
                hi_ule_step: Some(16),
            }),
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b2 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let blocks = [b0, b1, b2, b3];
        let m3_blocks = [m3_b0, m3_b1, m3_b2, m3_b2];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(SENTINEL_RIP),
            isr_frame_region: None,
            num_func_vars: 1,
            num_exit_vars: 1,
            entry_func_node_len: 20,
            func_nodes: fn_nodes,
            preconditions: &preconds,
            precond_steps: &psteps,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            ret_addr_node: 0,
            entry_core: b0_core,
            entry_overrides: &[],
            exit_core: SymCoreState { rip: 0, ..b0_core },
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_BASE + STACK_LEN,
            run_network_rip: CODE_BASE,
            isr_entry_rip: SENTINEL_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 1,
            func_nodes: fn_nodes,
            preconditions: &preconds,
            regions: &regions,
            region_invs: &[],
            entry_core: b0_core,
            entry_overrides: &[],
        };
        assert!(!check_m3_bundle(
            &CertBundle {
                funcs: &[func],
                irq_cert_idx: None,
                m3_funcs: Some(&[m3_func])
            },
            &layout,
            &[],
            &inv_code,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
        ));
    }
}

#[test]
fn test_b5_strided_secret_ranges_copy_and_negatives() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::RepCert;
    use crate::symbolic::cert::{
        M3BlockCert, M3EdgeRangeMap, M3FuncCert, M3InstCert, M3RepStridedCopyCert, PubMemRange,
        PubRangeAccessCert, PubRangeWriteCert, PubRangeWriteMode,
    };
    use crate::symbolic::step::MemStrideSlotCert;
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    const STACK_TOP: u64 = 0x10_0000;
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
    const STACK_LEN: u64 = 512 * 1024 - 128;
    const SRC_BASE: u64 = 0x200_0000;
    const SRC_LEN: u64 = 0x200;
    const DST_BASE: u64 = 0x300_0000;
    const DST_LEN: u64 = 192; // 3 slots * stride 64

    // Bytecode (22 bytes):
    //   0..3:   48 89 03      mov [rbx], rax       (Create src[0..8))
    //   3..7:   48 89 43 18   mov [rbx + 24], rax  (Create src[24..32))
    //   7..11:  48 89 43 20   mov [rbx + 32], rax  (Extend src[24..40))
    //  11..15:  48 89 43 38   mov [rbx + 56], rax  (Create src[56..64))
    //  15..17:  eb 00         jmp +0 -> +17
    //  17..20:  f3 48 a5      rep movsq            (copy aligned QWORD at [rel_off..rel_off+8))
    //  20..22:  eb fe         jmp -2 -> +20
    let code: [u8; 22] = [
        0x48, 0x89, 0x03, 0x48, 0x89, 0x43, 0x18, 0x48, 0x89, 0x43, 0x20, 0x48, 0x89, 0x43, 0x38,
        0xeb, 0x00, 0xf3, 0x48, 0xa5, 0xeb, 0xfe,
    ];

    let rdata = [0u8; 16];
    let reg_eq = [None; 128];
    let strided_default = RegionDefault::StridedSecretRanges {
        stride: 64,
        num_ranges: 2,
        ranges: SecRangeTable {
            r0: SecRange { start: 8, end: 24 },
            r1: SecRange { start: 40, end: 56 },
            ..SecRangeTable::EMPTY
        },
    };

    // Nodes:
    //  0: SENTINEL_RIP
    //  1: Const(STACK_BASE)
    //  2: Const(STACK_LEN)
    //  3: Const(SRC_BASE)
    //  4: Const(SRC_LEN)
    //  5: Const(DST_BASE)
    //  6: Const(DST_LEN)
    //  7: Var(0) (RSP)
    //  8: Var(1) (public RAX stored into src)
    //  9: Var(2) (rel_off in [0..56])
    // 10: Var(3) (slot index q < 3)
    // 11: Const(0)
    // 12: Const(1)
    // 13: Const(8)
    // 14: Const(24)
    // 15: Const(32)
    // 16: Const(40)
    // 17: Const(56)
    // 18: Const(64)
    // 19: Const(3) (max_count for q < 3)
    // 20: Const(72) (cross-slot win_hi)
    // 21: Const(SRC_BASE + 24)
    // 22: Const(SRC_BASE + 32)
    // 23: Const(SRC_BASE + 56)
    // 24: AluVal(Add, W64, 9, 13) = rel_off + 8 = rel_end
    // 25: AddrVal(SRC_BASE + rel_off) = rsi
    // 26: AluVal(Add, W64, 18, 9) = 64 + rel_off (single-slot dst_off)
    // 27: AddrVal(DST_BASE + dst_off_single) = rdi (single-slot)
    // 28: MulLo(W64, 10, 18) = q * 64 (dynamic slot_base)
    // 29: AluVal(Add, W64, 28, 9) = q * 64 + rel_off (dynamic dst_off)
    // 30: AddrVal(DST_BASE + dst_off_dyn) = rdi (dynamic slot)
    // 31: AluVal(Sub, W64, 12, 12) = 0 (new_rcx_raw)
    // 32: AluVal(Add, W64, 25, 13) = rsi + 8 (new_rsi)
    // 33: AluVal(Add, W64, 27, 13) = rdi_single + 8
    // 34: AluVal(Add, W64, 30, 13) = rdi_dyn + 8
    // 35: Const(88) (64 + 24, slot-1 pub write)
    // 36: Const(96) (64 + 32)
    // 37: Const(DST_BASE + 88)
    // 38: Const(DST_BASE + 96)
    // 39: Const(60) (cross-slot write_off)
    // 40: Const(68) (cross-slot write_end)
    // 41: Const(DST_BASE + 60)
    // 42: Const(DST_BASE + 68)
    // 43: AluVal(Add, W64, 37, 13) = DST_BASE + 88 + 8 = DST_BASE + 96
    // 44: AluVal(Add, W64, 41, 13) = DST_BASE + 60 + 8 = DST_BASE + 68
    // 45: Var(4) (fresh load var)
    let nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Const(SRC_BASE),     // 3
        SymNode::Const(SRC_LEN),      // 4
        SymNode::Const(DST_BASE),     // 5
        SymNode::Const(DST_LEN),      // 6
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 7: RSP
        SymNode::Var(0),              // 8: RAX (pub)
        SymNode::Var(1),              // 9: rel_off
        SymNode::Var(2),              // 10: q
        SymNode::Const(0),            // 11
        SymNode::Const(1),            // 12
        SymNode::Const(8),            // 13
        SymNode::Const(24),           // 14
        SymNode::Const(32),           // 15
        SymNode::Const(40),           // 16
        SymNode::Const(56),           // 17
        SymNode::Const(64),           // 18
        SymNode::Const(3),            // 19
        SymNode::Const(72),           // 20
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 24,
            mask: u64::MAX,
        }, // 21
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 32,
            mask: u64::MAX,
        }, // 22
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 56,
            mask: u64::MAX,
        }, // 23
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 9,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 24
        SymNode::AddrVal {
            base: Some(3),
            index: Some(9),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 25
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 18,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 26
        SymNode::AddrVal {
            base: Some(5),
            index: Some(26),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 27
        SymNode::MulLo {
            signed: false,
            w: Width::W64,
            a: 10,
            b: 18,
        }, // 28
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 28,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 29
        SymNode::AddrVal {
            base: Some(5),
            index: Some(29),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }, // 30
        SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: 12,
            b: 12,
            cf_in: AbsFlagPub::Const(false),
        }, // 31
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 25,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 32
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 27,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 33
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 30,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 34
        SymNode::Const(88),           // 35
        SymNode::Const(96),           // 36
        SymNode::Const(DST_BASE + 88), // 37
        SymNode::Const(DST_BASE + 96), // 38
        SymNode::Const(60),           // 39
        SymNode::Const(68),           // 40
        SymNode::Const(DST_BASE + 60), // 41
        SymNode::Const(DST_BASE + 68), // 42
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 37,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 43
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 41,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 44
        SymNode::Var(4),              // 45
    ];
    let nodes_ext = [
        nodes[0],
        nodes[1],
        nodes[2],
        nodes[3],
        nodes[4],
        nodes[5],
        nodes[6],
        nodes[7],
        nodes[8],
        nodes[9],
        nodes[10],
        nodes[11],
        nodes[12],
        nodes[13],
        nodes[14],
        nodes[15],
        nodes[16],
        nodes[17],
        nodes[18],
        nodes[19],
        nodes[20],
        nodes[21],
        nodes[22],
        nodes[23],
        nodes[24],
        nodes[25],
        nodes[26],
        nodes[27],
        nodes[28],
        nodes[29],
        nodes[30],
        nodes[31],
        nodes[32],
        nodes[33],
        nodes[34],
        nodes[35],
        nodes[36],
        nodes[37],
        nodes[38],
        nodes[39],
        nodes[40],
        nodes[41],
        nodes[42],
        nodes[43],
        nodes[44],
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 26,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 45: (64 + rel_off) + 8
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 29,
            b: 13,
            cf_in: AbsFlagPub::Const(false),
        }, // 46: (q * 64 + rel_off) + 8
        SymNode::Const(16), // 47: len of [24, 40)
    ];
    let fn_nodes_e = &nodes_ext;
    let preconds_e = [
        Constraint::RegionValid { base: 1, len: 2 }, // 0
        Constraint::RegionValid { base: 3, len: 4 }, // 1
        Constraint::RegionValid { base: 5, len: 6 }, // 2
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        }, // 3
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 5,
            l2: 6,
        }, // 4
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 6,
        }, // 5
        Constraint::Ule { a: 11, b: 9 },             // 6: 0 <= rel_off
        Constraint::NoOverflowAdd { a: 9, b: 13 },   // 7: rel_off + 8 no ovf
        Constraint::Ule { a: 24, b: 18 },            // 8: rel_off + 8 <= 64
        Constraint::Ule { a: 24, b: 4 },             // 9: rel_off + 8 <= SRC_LEN
        Constraint::NoOverflowAdd { a: 18, b: 9 },   // 10: 64 + rel_off no ovf
        Constraint::NoOverflowAdd { a: 26, b: 13 },  // 11: (64 + rel_off) + 8 no ovf
        Constraint::Ule { a: 45, b: 6 },             // 12: (64 + rel_off) + 8 <= DST_LEN
        Constraint::Ult { a: 10, b: 19 },            // 13: q < 3
        Constraint::NoOverflowAdd { a: 28, b: 9 },   // 14: q * 64 + rel_off no ovf
        Constraint::NoOverflowAdd { a: 29, b: 13 },  // 15: (q * 64 + rel_off) + 8 no ovf
        Constraint::Ule { a: 46, b: 6 },             // 16: (q * 64 + rel_off) + 8 <= DST_LEN
        Constraint::NoOverflowAdd { a: 3, b: 9 },    // 17: SRC_BASE + rel_off no ovf
        Constraint::NoOverflowAdd { a: 5, b: 26 },   // 18: DST_BASE + dst_off_single no ovf
        Constraint::NoOverflowAdd { a: 5, b: 29 },   // 19: DST_BASE + dst_off_dyn no ovf
    ];
    let psteps_e = premise_steps(&preconds_e);
    let hyp_srcs_e: [Option<u16>; 20] = core::array::from_fn(|i| Some(i as u16));
    let assum_proofs_e: [u16; 20] = core::array::from_fn(|i| i as u16);
    let eval_eq = |a: u16, b: u16| VerifiedStep {
        out: Constraint::Eq { a, b },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    };
    let eval_ule = |a: u16, b: u16| VerifiedStep {
        out: Constraint::Ule { a, b },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    };
    let steps_e = [
        psteps_e[0],
        psteps_e[1],
        psteps_e[2],
        psteps_e[3],
        psteps_e[4],
        psteps_e[5],
        psteps_e[6],
        psteps_e[7],
        psteps_e[8],
        psteps_e[9],
        psteps_e[10],
        psteps_e[11],
        psteps_e[12],
        psteps_e[13],
        psteps_e[14],
        psteps_e[15],
        psteps_e[16],
        psteps_e[17],
        psteps_e[18],
        psteps_e[19],
        eval_eq(31, 11),  // 20: 1 - 1 == 0
        eval_eq(43, 38),  // 21: DST_BASE + 88 + 8 == DST_BASE + 96
        eval_eq(44, 42),  // 22: DST_BASE + 60 + 8 == DST_BASE + 68
        eval_ule(11, 11), // 23: 0 <= 0
        eval_ule(13, 13), // 24: 8 <= 8
        eval_ule(14, 14), // 25: 24 <= 24
        eval_ule(16, 16), // 26: 40 <= 40
        eval_ule(17, 17), // 27: 56 <= 56
        eval_ule(18, 18), // 28: 64 <= 64
        eval_ule(15, 15), // 29: 32 <= 32
    ];

    let regions = [
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 1,
            len_node: 2,
            is_sink: false,
            is_dma: false,
            default_class: RegionDefault::Secret,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 3,
            len_node: 4,
            is_sink: false,
            is_dma: false,
            default_class: RegionDefault::Secret,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 6,
            is_sink: false,
            is_dma: false,
            default_class: strided_default,
        },
    ];

    let mk_dyn_mc =
        |ridx: u8, addr_n: u16, off_n: u16, wb_add_n: u16, novf_s: u16, bound_s: u16| {
            MemAccessCert {
                base_node: Some(if ridx == 1 { 3 } else { 5 }),
                index_node: Some(off_n),
                raw_addr_node: addr_n,
                addr_node: addr_n,
                addr_eq_step: None,
                region_idx: ridx,
                const_off: None,
                off_node: off_n,
                off_add_node: addr_n,
                off_eq_step: None,
                wb_add_node: wb_add_n,
                no_ovf_step: Some(novf_s),
                bound_step: Some(bound_s),
                load_pub_node: None,
                sub_range: None,
                stride_slot: None,
                inv_val_cert: None,
            }
        };

    let nm_48: [u16; 48] = core::array::from_fn(|i| i as u16);

    // Pos 4a / 4b / Neg 2b / Neg 6b / Neg 8a helper:
    let run_strided = |use_dyn_slot: bool,
                       src_ridx_ovl: bool,
                       partial_mid_range: bool,
                       bad_win_hi: bool|
     -> bool {
        let mut b0_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut b0_regs, 0, 8); // RAX = pub Var(0)
        set_reg_w64(&mut b0_regs, 1, 12); // RCX = 1
        set_reg_w64(&mut b0_regs, 3, 3); // RBX = SRC_BASE
        set_reg_w64(&mut b0_regs, 4, 7); // RSP
        set_reg_w64(&mut b0_regs, 6, 25); // RSI = SRC_BASE + rel_off
        let rdi_n = if src_ridx_ovl {
            25
        } else if use_dyn_slot {
            30
        } else {
            27
        };
        let new_rdi_n = if src_ridx_ovl {
            32
        } else if use_dyn_slot {
            34
        } else {
            33
        };
        set_reg_w64(&mut b0_regs, 7, rdi_n);

        let flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let b0_core = SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        };
        let b1_core = SymCoreState {
            rip: CODE_BASE + 17,
            ..b0_core
        };
        let mut b2_regs = b0_regs;
        set_reg_w64(&mut b2_regs, 1, 11); // RCX = 0
        set_reg_w64(&mut b2_regs, 6, 32); // RSI + 8
        set_reg_w64(&mut b2_regs, 7, new_rdi_n);
        let b2_core = SymCoreState {
            regs: b2_regs,
            flags,
            rip: CODE_BASE + 17,
        };
        let b3_core = SymCoreState {
            rip: CODE_BASE + 20,
            ..b2_core
        };

        let mk_e = |tb: u16| EdgeCert {
            target_block: tb,
            var_subst: &[8, 9, 10],
            node_map: &nm_48,
            edge_hyps: &preconds_e,
            edge_hyp_sources: &hyp_srcs_e,
            edge_steps: &steps_e,
            assumption_proofs: &assum_proofs_e,
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };

        let mut h0 = empty_hint();
        h0.mem_dst = Some(mk_mc(1, 3, 0, 3));
        let mut h1 = empty_hint();
        h1.mem_dst = Some(mk_mc(1, 3, 24, 21));
        let mut h2 = empty_hint();
        h2.mem_dst = Some(mk_mc(1, 3, 32, 22));
        let mut h3 = empty_hint();
        h3.mem_dst = Some(mk_mc(1, 3, 56, 23));
        let b0_hints = [h0, h1, h2, h3];
        let b0 = BlockCert {
            num_vars: 3,
            num_entry_vars: 3,
            num_entry_assumptions: preconds_e.len() as u16,
            fresh_vars: &[],
            entry_node_len: 48,
            nodes: fn_nodes_e,
            assumptions: &preconds_e,
            entry_core: b0_core,
            entry_overrides: &[],
            steps: &steps_e,
            inst_hints: &b0_hints,
            term: BlockTermCert::Jmp { edge: mk_e(1) },
        };

        let src_mc = mk_dyn_mc(1, 25, 9, 24, 7, 9);
        let dst_mc = if src_ridx_ovl {
            src_mc
        } else if use_dyn_slot {
            mk_dyn_mc(2, 30, 29, 46, 15, 16)
        } else {
            mk_dyn_mc(2, 27, 26, 45, 11, 12)
        };
        let rc_b1 = RepCert {
            rcx_hint: PubOpHint {
                node: 12,
                eq_step: None,
            },
            zero_node: 11,
            done_edge: None,
            body_hyps: &preconds_e,
            body_hyp_sources: &hyp_srcs_e,
            body_steps: &steps_e,
            rsi_hint: Some(PubOpHint {
                node: 25,
                eq_step: None,
            }),
            rdi_hint: Some(PubOpHint {
                node: rdi_n,
                eq_step: None,
            }),
            src_mem: Some(src_mc),
            dst_mem: Some(dst_mc),
            new_rsi_raw_node: 32,
            new_rsi_node: 32,
            new_rsi_eq_step: None,
            new_rdi_raw_node: new_rdi_n,
            new_rdi_node: new_rdi_n,
            new_rdi_eq_step: None,
            new_rcx_raw_node: 31,
            new_rcx_node: 11,
            new_rcx_eq_step: Some(20),
            loop_edge: Some(mk_e(2)),
        };
        let b1 = BlockCert {
            num_vars: 3,
            num_entry_vars: 3,
            num_entry_assumptions: preconds_e.len() as u16,
            fresh_vars: &[],
            entry_node_len: 48,
            nodes: &nodes_ext,
            assumptions: &preconds_e,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &steps_e,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b1),
        };
        let rc_b2 = RepCert {
            rcx_hint: PubOpHint {
                node: 11,
                eq_step: None,
            },
            zero_node: 11,
            done_edge: Some(mk_e(3)),
            body_hyps: &preconds_e,
            body_hyp_sources: &hyp_srcs_e,
            body_steps: &steps_e,
            rsi_hint: None,
            rdi_hint: None,
            src_mem: None,
            dst_mem: None,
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
        let b2 = BlockCert {
            num_vars: 3,
            num_entry_vars: 3,
            num_entry_assumptions: preconds_e.len() as u16,
            fresh_vars: &[],
            entry_node_len: 48,
            nodes: fn_nodes_e,
            assumptions: &preconds_e,
            entry_core: b2_core,
            entry_overrides: &[],
            steps: &steps_e,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b2),
        };
        let b3 = BlockCert {
            num_vars: 3,
            num_entry_vars: 3,
            num_entry_assumptions: preconds_e.len() as u16,
            fresh_vars: &[],
            entry_node_len: 48,
            nodes: fn_nodes_e,
            assumptions: &preconds_e,
            entry_core: b3_core,
            entry_overrides: &[],
            steps: &steps_e,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: mk_e(3) },
        };

        let prw0 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 0,
            new_off_node: 11,
            new_len_node: 13,
            write_off_node: 11,
            write_len_node: 13,
            write_end_node: 13,
            write_end_no_ovf_step: None,
            old_end_node: 11,
            old_end_no_ovf_step: None,
            new_end_node: 13,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let prw1 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 1,
            new_off_node: 14,
            new_len_node: 13,
            write_off_node: 14,
            write_len_node: 13,
            write_end_node: 15,
            write_end_no_ovf_step: None,
            old_end_node: 14,
            old_end_no_ovf_step: None,
            new_end_node: 15,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let prw2 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Extend,
            target_range_idx: 1,
            new_off_node: 14,
            new_len_node: 47,
            write_off_node: 15,
            write_len_node: 13,
            write_end_node: 16,
            write_end_no_ovf_step: None,
            old_end_node: 15,
            old_end_no_ovf_step: None,
            new_end_node: 16,
            new_end_no_ovf_step: None,
            lo_ule_step: Some(25),
            mid_ule_step: Some(29),
            hi_ule_step: Some(26),
        };
        let prw3 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 2,
            new_off_node: 17,
            new_len_node: 13,
            write_off_node: 17,
            write_len_node: 13,
            write_end_node: 18,
            write_end_no_ovf_step: None,
            old_end_node: 17,
            old_end_no_ovf_step: None,
            new_end_node: 18,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let m3_b0_insts = [
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(prw0),
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(prw1),
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: if partial_mid_range { None } else { Some(prw2) },
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(prw3),
                secret_store_survive: &[],
            },
        ];
        let pr_b1 = [
            PubMemRange {
                region_idx: 1,
                off_node: 11,
                len_node: 13,
            }, // [0, 8)
            PubMemRange {
                region_idx: 1,
                off_node: 14,
                len_node: if partial_mid_range { 13 } else { 47 },
            }, // [24, 32) or [24, 40)
            PubMemRange {
                region_idx: 1,
                off_node: 17,
                len_node: 13,
            }, // [56, 64)
        ];
        let map_b0_b1 = [
            M3EdgeRangeMap {
                src_idx: 0,
                lo_ule_step: Some(23),
                dst_end_node: 13,
                dst_end_no_ovf_step: None,
                src_end_node: 13,
                src_end_no_ovf_step: None,
                hi_ule_step: Some(24),
            },
            M3EdgeRangeMap {
                src_idx: 1,
                lo_ule_step: Some(25),
                dst_end_node: if partial_mid_range { 15 } else { 16 },
                dst_end_no_ovf_step: None,
                src_end_node: if partial_mid_range { 15 } else { 16 },
                src_end_no_ovf_step: None,
                hi_ule_step: Some(if partial_mid_range { 29 } else { 26 }),
            },
            M3EdgeRangeMap {
                src_idx: 2,
                lo_ule_step: Some(27),
                dst_end_node: 18,
                dst_end_no_ovf_step: None,
                src_end_node: 18,
                src_end_no_ovf_step: None,
                hi_ule_step: Some(28),
            },
        ];
        let sc = M3RepStridedCopyCert {
            start_off: if use_dyn_slot { 0 } else { 64 },
            slot_cert: if use_dyn_slot {
                Some(MemStrideSlotCert {
                    stride: 64,
                    start_off: 0,
                    field_off: 0,
                    max_count: 3,
                    idx_node: 10,
                    idx_bound_step: 13,
                    mul_node: 28,
                    mul_eq_step: None,
                })
            } else {
                None
            },
            slot_base_node: if use_dyn_slot { 28 } else { 18 },
            win_lo: 0,
            win_hi: if bad_win_hi { 72 } else { 64 },
            rel_off_node: 9,
            win_lo_const_node: 11,
            rel_lo_ule_step: Some(6),
            rel_end_node: 24,
            rel_end_no_ovf_step: Some(7),
            win_hi_const_node: if bad_win_hi { 20 } else { 18 },
            rel_hi_ule_step: Some(8),
            dst_off_add_node: if use_dyn_slot { 29 } else { 26 },
            dst_off_no_ovf_step: Some(if use_dyn_slot { 14 } else { 10 }),
            dst_off_eq_step: None,
            src_win_lo: 0,
            src_delta_const_node: 11,
            src_align_add_node: 9,
            src_align_no_ovf_step: None,
            src_align_eq_step: None,
        };
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &m3_b0_insts,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &map_b0_b1,
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &pr_b1,
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: Some(sc),
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b2 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };

        let blocks = [b0, b1, b2, b3];
        let m3_blocks = [m3_b0, m3_b1, m3_b2, m3_b2];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(SENTINEL_RIP),
            isr_frame_region: None,
            num_func_vars: 3,
            num_exit_vars: 3,
            entry_func_node_len: 48,
            func_nodes: fn_nodes_e,
            preconditions: &preconds_e,
            precond_steps: &psteps_e,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            ret_addr_node: 0,
            entry_core: b0_core,
            entry_overrides: &[],
            exit_core: SymCoreState { rip: 0, ..b0_core },
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_BASE + STACK_LEN,
            run_network_rip: CODE_BASE,
            isr_entry_rip: SENTINEL_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 3,
            func_nodes: fn_nodes_e,
            preconditions: &preconds_e,
            regions: &regions,
            region_invs: &[],
            entry_core: b0_core,
            entry_overrides: &[],
        };
        check_m3_bundle(
            &CertBundle {
                funcs: &[func],
                irq_cert_idx: None,
                m3_funcs: Some(&[m3_func]),
            },
            &layout,
            &[],
            &code,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
        )
    };

    // Pos 4a: single-slot M3RepStridedCopyCert (slot 1, 2 secret ranges + covered public windows).
    assert!(run_strided(false, false, false, false));
    // Pos 4b: dynamic-slot M3RepStridedCopyCert (q < 3, stride 64).
    assert!(run_strided(true, false, false, false));
    // Neg 2b: one uncovered/secret source byte in non-secret strided window -> rejected.
    assert!(!run_strided(false, false, true, false));
    // Neg 6b: overlapping src and dst in strided copy (src_ridx == dst_ridx) -> rejected.
    assert!(!run_strided(false, true, false, false));
    // Neg 8a: M3RepStridedCopyCert win_hi > stride (crosses slot boundary) -> rejected.
    assert!(!run_strided(false, false, false, true));

    // Pos 5 & Neg 8b: public-only `RepMovs` + `PubRangeWriteCert` strictly inside one slot [88, 96)
    // passes; crossing a slot boundary (`Create [60, 68)` and `Extend [56, 64)+[64, 72)->[56, 72)`) fails.
    // Code:
    //   0..3:  48 89 03      mov [rbx], rax       (Create src[0..8))
    //   3..7:  48 89 47 38   mov [rdi + 56], rax  (in extend case: Create dst[56..64), else nop x4)
    //   7..9:  eb 00         jmp -> +9
    //   9..12: f3 48 a5      rep movsq            (copy src[0..8) -> dst[off..off+8))
    //  12..14: eb fe         jmp -> +12
    let pub_create_code: [u8; 14] = [
        0x48, 0x89, 0x03, 0x90, 0x90, 0x90, 0x90, 0xeb, 0x00, 0xf3, 0x48, 0xa5, 0xeb, 0xfe,
    ];
    let pub_extend_code: [u8; 14] = [
        0x48, 0x89, 0x03, 0x48, 0x89, 0x47, 0x38, 0xeb, 0x00, 0xf3, 0x48, 0xa5, 0xeb, 0xfe,
    ];
    let run_pub_write_slot = |dst_off: u32, is_extend_cross: bool| -> bool {
        let p_nodes = [
            SymNode::Const(SENTINEL_RIP), // 0
            SymNode::Const(STACK_BASE),   // 1
            SymNode::Const(STACK_LEN),    // 2
            SymNode::Const(SRC_BASE),     // 3
            SymNode::Const(SRC_LEN),      // 4
            SymNode::Const(DST_BASE),     // 5
            SymNode::Const(DST_LEN),      // 6
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 128,
                mask: u64::MAX,
            }, // 7: RSP
            SymNode::Var(0),              // 8: RAX (pub)
            SymNode::Const(0),            // 9
            SymNode::Const(1),            // 10
            SymNode::Const(8),            // 11
            SymNode::Const(SRC_BASE + 8), // 12
            SymNode::Const(dst_off as u64), // 13
            SymNode::Const((dst_off + 8) as u64), // 14
            SymNode::Const(DST_BASE + (dst_off as u64)), // 15
            SymNode::Const(DST_BASE + ((dst_off + 8) as u64)), // 16
            SymNode::Const(56),           // 17
            SymNode::Const(64),           // 18
            SymNode::AddrVal {
                base: Some(5),
                index: None,
                scale: 1,
                disp: 56,
                mask: u64::MAX,
            }, // 19
            SymNode::Const(72),           // 20
            SymNode::Const(16),           // 21: merged len 56..72
            SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: 10,
                b: 10,
                cf_in: AbsFlagPub::Const(false),
            }, // 22: 0
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 3,
                b: 11,
                cf_in: AbsFlagPub::Const(false),
            }, // 23: SRC_BASE + 8
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 15,
                b: 11,
                cf_in: AbsFlagPub::Const(false),
            }, // 24: DST_BASE + off + 8
            SymNode::Var(1),              // 25: fresh var
        ];
        let p_fn_nodes = &p_nodes[..25];
        let p_preconds = [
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
        let p_psteps = premise_steps(&p_preconds);
        let p_hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
        let p_assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
        let p_steps = [
            p_psteps[0],
            p_psteps[1],
            p_psteps[2],
            p_psteps[3],
            p_psteps[4],
            p_psteps[5],
            eval_eq(22, 9),   // 6: 1 - 1 == 0
            eval_eq(23, 12),  // 7: SRC_BASE + 8 == Const
            eval_eq(24, 16),  // 8: DST_BASE + off + 8 == Const
            eval_ule(9, 9),   // 9: 0 <= 0
            eval_ule(11, 11), // 10: 8 <= 8
            eval_ule(13, 13), // 11: off <= off
            eval_ule(14, 14), // 12: off + 8 <= off + 8
            eval_ule(17, 17), // 13: 56 <= 56
            eval_ule(18, 18), // 14: 64 <= 64
            eval_ule(20, 20), // 15: 72 <= 72
        ];
        let mut b0_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut b0_regs, 0, 8);
        set_reg_w64(&mut b0_regs, 1, 10); // RCX = 1
        set_reg_w64(&mut b0_regs, 3, 3); // RBX = SRC_BASE
        set_reg_w64(&mut b0_regs, 4, 7); // RSP
        set_reg_w64(&mut b0_regs, 6, 3); // RSI = SRC_BASE
        // Notice: in extend case, RDI enters b0 as DST_BASE (`5`) for `mov [rdi+56], rax`? No! `b0` uses `5` (`DST_BASE`) or `mov [rdi+56]` while RDI = DST_BASE + 64 fails! Instead use RDX or keep RDI = DST_BASE? Wait: if RDI = DST_BASE in `b0`, then `mov [rdi+56], rax` writes `dst[56..64)`, and `rep movsq` would write `dst[0..8)`, NOT `[64..72)`! For `Extend`, `b0` should execute `48 89 45 38` (or `48 89 42 38` `mov [rdx+56], rax`!) with RDX = DST_BASE and RDI = DST_BASE + 64! Let's encode `48 89 42 38` if `is_extend_cross`!
        set_reg_w64(&mut b0_regs, 2, 5); // RDX = DST_BASE
        set_reg_w64(&mut b0_regs, 7, 15); // RDI = DST_BASE + dst_off

        let flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let b0_core = SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        };
        let b1_core = SymCoreState {
            rip: CODE_BASE + 9,
            ..b0_core
        };
        let mut b2_regs = b0_regs;
        set_reg_w64(&mut b2_regs, 1, 9);
        set_reg_w64(&mut b2_regs, 6, 12);
        set_reg_w64(&mut b2_regs, 7, 16);
        let b2_core = SymCoreState {
            regs: b2_regs,
            flags,
            rip: CODE_BASE + 9,
        };
        let b3_core = SymCoreState {
            rip: CODE_BASE + 12,
            ..b2_core
        };

        let nm_25: [u16; 25] = core::array::from_fn(|i| i as u16);
        let mk_e = |tb: u16| EdgeCert {
            target_block: tb,
            var_subst: &[8],
            node_map: &nm_25,
            edge_hyps: &p_preconds,
            edge_hyp_sources: &p_hyp_srcs,
            edge_steps: &p_steps,
            assumption_proofs: &p_assum_proofs,
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let mut h_src_st = empty_hint();
        h_src_st.mem_dst = Some(mk_mc(1, 3, 0, 3));
        let mut h_dst_st = empty_hint();
        h_dst_st.mem_dst = Some(mk_mc(2, 5, 56, 19));
        let hints_create = [
            h_src_st,
            empty_hint(),
            empty_hint(),
            empty_hint(),
            empty_hint(),
        ];
        let hints_extend = [h_src_st, h_dst_st];
        let b0 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: p_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 25,
            nodes: p_fn_nodes,
            assumptions: &p_preconds,
            entry_core: b0_core,
            entry_overrides: &[],
            steps: &p_steps,
            inst_hints: if is_extend_cross {
                &hints_extend
            } else {
                &hints_create
            },
            term: BlockTermCert::Jmp { edge: mk_e(1) },
        };

        let mut src_mc = mk_mc(1, 3, 0, 3);
        src_mc.load_pub_node = Some(25);
        let dst_mc = mk_mc(2, 5, dst_off, 15);
        let rc_b1 = RepCert {
            rcx_hint: PubOpHint {
                node: 10,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: None,
            body_hyps: &p_preconds,
            body_hyp_sources: &p_hyp_srcs,
            body_steps: &p_steps,
            rsi_hint: Some(PubOpHint {
                node: 3,
                eq_step: None,
            }),
            rdi_hint: Some(PubOpHint {
                node: 15,
                eq_step: None,
            }),
            src_mem: Some(src_mc),
            dst_mem: Some(dst_mc),
            new_rsi_raw_node: 23,
            new_rsi_node: 12,
            new_rsi_eq_step: Some(7),
            new_rdi_raw_node: 24,
            new_rdi_node: 16,
            new_rdi_eq_step: Some(8),
            new_rcx_raw_node: 22,
            new_rcx_node: 9,
            new_rcx_eq_step: Some(6),
            loop_edge: Some(mk_e(2)),
        };
        let b1_fresh = [FreshVarDecl::Unconstrained];
        let b1 = BlockCert {
            num_vars: 2,
            num_entry_vars: 1,
            num_entry_assumptions: p_preconds.len() as u16,
            fresh_vars: &b1_fresh,
            entry_node_len: 25,
            nodes: &p_nodes,
            assumptions: &p_preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &p_steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b1),
        };
        let rc_b2 = RepCert {
            rcx_hint: PubOpHint {
                node: 9,
                eq_step: None,
            },
            zero_node: 9,
            done_edge: Some(mk_e(3)),
            body_hyps: &p_preconds,
            body_hyp_sources: &p_hyp_srcs,
            body_steps: &p_steps,
            rsi_hint: None,
            rdi_hint: None,
            src_mem: None,
            dst_mem: None,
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
        let b2 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: p_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 25,
            nodes: p_fn_nodes,
            assumptions: &p_preconds,
            entry_core: b2_core,
            entry_overrides: &[],
            steps: &p_steps,
            inst_hints: &[],
            term: BlockTermCert::Rep(rc_b2),
        };
        let b3 = BlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: p_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: 25,
            nodes: p_fn_nodes,
            assumptions: &p_preconds,
            entry_core: b3_core,
            entry_overrides: &[],
            steps: &p_steps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: mk_e(3) },
        };

        let nop_inst = M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        };
        let prw_src = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 0,
            new_off_node: 9,
            new_len_node: 11,
            write_off_node: 9,
            write_len_node: 11,
            write_end_node: 11,
            write_end_no_ovf_step: None,
            old_end_node: 9,
            old_end_no_ovf_step: None,
            new_end_node: 11,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let prw_dst56 = PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 1,
            new_off_node: 17,
            new_len_node: 11,
            write_off_node: 17,
            write_len_node: 11,
            write_end_node: 18,
            write_end_no_ovf_step: None,
            old_end_node: 17,
            old_end_no_ovf_step: None,
            new_end_node: 18,
            new_end_no_ovf_step: None,
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: None,
        };
        let insts_create = [
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(prw_src),
                secret_store_survive: &[],
            },
            nop_inst,
            nop_inst,
            nop_inst,
            nop_inst,
        ];
        let insts_extend = [
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(prw_src),
                secret_store_survive: &[],
            },
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(prw_dst56),
                secret_store_survive: &[],
            },
        ];
        let pr_create = [PubMemRange {
            region_idx: 1,
            off_node: 9,
            len_node: 11,
        }];
        let pr_extend = [
            PubMemRange {
                region_idx: 1,
                off_node: 9,
                len_node: 11,
            },
            PubMemRange {
                region_idx: 2,
                off_node: 17,
                len_node: 11,
            },
        ];
        let map_create = [M3EdgeRangeMap {
            src_idx: 0,
            lo_ule_step: Some(9),
            dst_end_node: 11,
            dst_end_no_ovf_step: None,
            src_end_node: 11,
            src_end_no_ovf_step: None,
            hi_ule_step: Some(10),
        }];
        let map_extend = [
            map_create[0],
            M3EdgeRangeMap {
                src_idx: 1,
                lo_ule_step: Some(13),
                dst_end_node: 18,
                dst_end_no_ovf_step: None,
                src_end_node: 18,
                src_end_no_ovf_step: None,
                hi_ule_step: Some(14),
            },
        ];
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: if is_extend_cross {
                &insts_extend
            } else {
                &insts_create
            },
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: if is_extend_cross {
                &map_extend
            } else {
                &map_create
            },
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let prw_b1 = if is_extend_cross {
            PubRangeWriteCert {
                mode: PubRangeWriteMode::Extend,
                target_range_idx: 1,
                new_off_node: 17,
                new_len_node: 21,
                write_off_node: 18,
                write_len_node: 11,
                write_end_node: 20,
                write_end_no_ovf_step: None,
                old_end_node: 18,
                old_end_no_ovf_step: None,
                new_end_node: 20,
                new_end_no_ovf_step: None,
                lo_ule_step: Some(13),
                mid_ule_step: Some(14),
                hi_ule_step: Some(15),
            }
        } else {
            PubRangeWriteCert {
                mode: PubRangeWriteMode::Create,
                target_range_idx: 1,
                new_off_node: 13,
                new_len_node: 11,
                write_off_node: 13,
                write_len_node: 11,
                write_end_node: 14,
                write_end_no_ovf_step: None,
                old_end_node: 13,
                old_end_no_ovf_step: None,
                new_end_node: 14,
                new_end_no_ovf_step: None,
                lo_ule_step: None,
                mid_ule_step: None,
                hi_ule_step: None,
            }
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: if is_extend_cross {
                &pr_extend
            } else {
                &pr_create
            },
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: Some(PubRangeAccessCert {
                pub_range_idx: 0,
                lo_ule_step: Some(9),
                access_end_node: 11,
                access_end_no_ovf_step: None,
                range_end_node: 11,
                range_end_no_ovf_step: None,
                hi_ule_step: Some(10),
            }),
            term_pub_range_write: Some(prw_b1),
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b2 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };

        let mut ext_code = pub_extend_code;
        ext_code[5] = 0x42; // mov [rdx + 56], rax
        let code_ref: &[u8] = if is_extend_cross {
            &ext_code
        } else {
            &pub_create_code
        };

        let blocks = [b0, b1, b2, b3];
        let m3_blocks = [m3_b0, m3_b1, m3_b2, m3_b2];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(SENTINEL_RIP),
            isr_frame_region: None,
            num_func_vars: 1,
            num_exit_vars: 1,
            entry_func_node_len: 25,
            func_nodes: p_fn_nodes,
            preconditions: &p_preconds,
            precond_steps: &p_psteps,
            postconditions: &[],
            regions: &regions,
            region_invs: &[],
            ret_addr_node: 0,
            entry_core: b0_core,
            entry_overrides: &[],
            exit_core: SymCoreState { rip: 0, ..b0_core },
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &blocks,
        };
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_BASE + STACK_LEN,
            run_network_rip: CODE_BASE,
            isr_entry_rip: SENTINEL_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 1,
            func_nodes: p_fn_nodes,
            preconditions: &p_preconds,
            regions: &regions,
            region_invs: &[],
            entry_core: b0_core,
            entry_overrides: &[],
        };
        check_m3_bundle(
            &CertBundle {
                funcs: &[func],
                irq_cert_idx: None,
                m3_funcs: Some(&[m3_func]),
            },
            &layout,
            &[],
            code_ref,
            CODE_BASE,
            &rdata,
            RDATA_BASE,
        )
    };

    // Pos 5: public-only RepMovs Create [88, 96) strictly inside StridedSecretRanges slot 1 [64, 128).
    assert!(run_pub_write_slot(88, false));
    // Neg 8b (Create): RepMovs Create [60, 68) crossing slot boundary 64 -> rejected.
    assert!(!run_pub_write_slot(60, false));
    // Neg 8b (Extend): RepMovs Extend [56, 64) + [64, 72) -> [56, 72) crossing slot boundary 64 -> rejected.
    assert!(!run_pub_write_slot(64, true));
}

#[test]
fn m3_b6_symbolic_len_pub_range_disjoint_tests() {
    use crate::isa::model::ReleasePointSpec;
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{M3BlockCert, M3CallCert, M3EdgeRangeMap, M3FuncCert, PubMemRange};
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    extern crate alloc;
    use alloc::{vec, vec::Vec};

    const SENTINEL_RIP: u64 = 0xdead_beef_0000;
    const STACK_TOP: u64 = 0x10_0000;
    const STACK_BASE: u64 = STACK_TOP - 512 * 1024 + 128;
    const STACK_LEN: u64 = 512 * 1024 - 128;
    const BUF_LEN: u64 = 256;
    // 0..2:   eb fe          jmp CODE_BASE (root loop)
    // 2..7:   e8 02 00 00 00 call CODE_BASE+9 (caller b0 -> callee)
    // 7..9:   eb fe          jmp CODE_BASE+7 (caller b1 loop)
    // 9..10:  c3             ret (callee)
    let code: [u8; 10] = [0xeb, 0xfe, 0xe8, 0x02, 0x00, 0x00, 0x00, 0xeb, 0xfe, 0xc3];
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    enum LenBoundKind {
        None,
        Ule(u64),
        Ult(u64),
    }

    let run_case = |pr_off: u64,
                    len_bound: LenBoundKind,
                    const_off: u32,
                    cal_len: u64,
                    dyn_hi: Option<u64>|
     -> bool {
        let dynamic = dyn_hi.is_some();
        let caller_rip = CODE_BASE + 2;
        let fallthrough_rip = CODE_BASE + 7;
        let callee_rip = CODE_BASE + 9;
        let rps: [ReleasePointSpec; 0] = [];
        let cal_flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };

        // Root function (funcs[0]): `jmp CODE_BASE` matching SteadyStateLayoutExec.
        let root_fn_nodes = [
            SymNode::Const(SENTINEL_RIP), // 0
            SymNode::Const(STACK_BASE),   // 1
            SymNode::Const(STACK_LEN),    // 2
        ];
        let root_regions = [MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 1,
            len_node: 2,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        }];
        let root_preconds = [Constraint::RegionValid { base: 1, len: 2 }];
        let root_psteps = premise_steps(&root_preconds);
        let mut root_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut root_regs, 4, 1);
        let root_core = SymCoreState {
            regs: root_regs,
            flags: cal_flags,
            rip: CODE_BASE,
        };
        let root_edge = EdgeCert {
            target_block: 0,
            var_subst: &[],
            node_map: &[0, 1, 2],
            edge_hyps: &root_preconds,
            edge_hyp_sources: &[Some(0)],
            edge_steps: &root_psteps,
            assumption_proofs: &[0],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let root_b0 = BlockCert {
            num_vars: 0,
            num_entry_vars: 0,
            num_entry_assumptions: 1,
            fresh_vars: &[],
            entry_node_len: 3,
            nodes: &root_fn_nodes,
            assumptions: &root_preconds,
            entry_core: root_core,
            entry_overrides: &[],
            steps: &root_psteps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: root_edge },
        };
        let root_func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(SENTINEL_RIP),
            isr_frame_region: None,
            num_func_vars: 0,
            num_exit_vars: 0,
            entry_func_node_len: 3,
            ret_addr_node: 0,
            func_nodes: &root_fn_nodes,
            preconditions: &root_preconds,
            precond_steps: &root_psteps,
            postconditions: &[],
            regions: &root_regions,
            region_invs: &[],
            entry_core: root_core,
            entry_overrides: &[],
            exit_core: root_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &[root_b0],
        };
        let m3_root_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &[M3BlockCert {
                entry_pub_ranges: &[],
                entry_untouched_regions: 0,
                inst_certs: &[],
                term_releases: &[],
                term_pub_range_load: None,
                term_pub_range_write: None,
                term_rep_strided_copy: None,
                term_pub_range_ops: &[],
                edge_ranges: &[],
                edge2_ranges: &[],
                call_cert: None,
                exit_ranges: &[],
            }],
        };

        // Callee function (funcs[2]): `ret` at callee_rip with writable BufferRw cr[1].
        let cal_fn_nodes = [
            SymNode::Var(0),         // 0: ret_addr
            SymNode::Var(1),         // 1: stk_base
            SymNode::Const(8),       // 2
            SymNode::Var(2),         // 3: cal_buf_base
            SymNode::Const(cal_len), // 4
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 5: RSP + 8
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
        let cal_psteps = premise_steps(&cal_preconds);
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
                len_node: 4,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
        ];
        let mut cal_entry_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut cal_entry_regs, 4, 1);
        let mut cal_exit_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut cal_exit_regs, 4, 5);
        let cal_entry_core = SymCoreState {
            regs: cal_entry_regs,
            flags: cal_flags,
            rip: callee_rip,
        };
        let cal_exit_core = SymCoreState {
            regs: cal_exit_regs,
            flags: cal_flags,
            rip: 0,
        };
        let cal_ret_mem = MemAccessCert {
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
            load_pub_node: Some(0),
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        };
        let cal_b0 = BlockCert {
            num_vars: 3,
            num_entry_vars: 3,
            num_entry_assumptions: cal_preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: cal_fn_nodes.len() as u16,
            nodes: &cal_fn_nodes,
            assumptions: &cal_preconds,
            entry_core: cal_entry_core,
            entry_overrides: &[],
            steps: &cal_psteps,
            inst_hints: &[],
            term: BlockTermCert::Ret {
                use_alt_exit: false,
                rsp_hint: PubOpHint {
                    node: 1,
                    eq_step: None,
                },
                ret_mem: cal_ret_mem,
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
        let cal_func = FuncCert {
            entry_rip: callee_rip,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 3,
            num_exit_vars: 3,
            entry_func_node_len: cal_fn_nodes.len() as u16,
            ret_addr_node: 0,
            func_nodes: &cal_fn_nodes,
            preconditions: &cal_preconds,
            precond_steps: &cal_psteps,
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
            blocks: &[cal_b0],
        };
        let m3_cal_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &[M3BlockCert {
                entry_pub_ranges: &[],
                entry_untouched_regions: 0,
                inst_certs: &[],
                term_releases: &[],
                term_pub_range_load: None,
                term_pub_range_write: None,
                term_rep_strided_copy: None,
                term_pub_range_ops: &[],
                edge_ranges: &[],
                edge2_ranges: &[],
                call_cert: None,
                exit_ranges: &[],
            }],
        };

        // Caller function (funcs[1]): entry_pub_ranges has symbolic-len pr (off=pr_off, len=Var(2)),
        // calls callee at CODE_BASE+2, and maps pr into b1 (`jmp CODE_BASE+7`) via ret_edge_ranges.
        // Caller nodes:
        //   0: Const(fallthrough_rip), 1: Var(0) (stk_base), 2: Const(BUF_LEN), 3: Var(1) (buf_base),
        //   4: Var(2) (pr_len), 5: Var(3) (dyn_sub_off), 6: RSP0 (stk+128), 7: Const(120),
        //   8: Const(8), 9: Const(pr_off), 10: RSP0-8, 11: stk+120, 12: pop_rsp_raw ((stk+120)+8),
        //   13: Const(128), 14: Add(120,8), 15: Const(0), 16: Const(const_off), 17: Const(cal_len),
        //   18: Const(ub), 19: Const(const_off + cal_len), 20: Const(dyn_hi),
        //   21: sub_base (buf+sub_off), 22: sub_end_off (sub_off+cal_len), 23: pr_end (pr_off+pr_len)
        let sub_off_n: u16 = if dynamic { 5 } else { 16 };
        let ub_const_val: u64 = match len_bound {
            LenBoundKind::None => 0,
            LenBoundKind::Ule(u) | LenBoundKind::Ult(u) => u,
        };
        let caller_fn_nodes = [
            SymNode::Const(fallthrough_rip), // 0
            SymNode::Var(0),                 // 1: stk_base
            SymNode::Const(BUF_LEN),         // 2: 256
            SymNode::Var(1),                 // 3: buf_base
            SymNode::Var(2),                 // 4: pr_len (symbolic!)
            SymNode::Var(3),                 // 5: dyn_sub_off
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 128,
                mask: u64::MAX,
            }, // 6: RSP0
            SymNode::Const(120),             // 7
            SymNode::Const(8),               // 8
            SymNode::Const(pr_off),          // 9
            SymNode::AddrVal {
                base: Some(6),
                index: None,
                scale: 1,
                disp: (-8i64) as u64,
                mask: u64::MAX,
            }, // 10
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 120,
                mask: u64::MAX,
            }, // 11: push addr / callee RSP
            SymNode::AddrVal {
                base: Some(11),
                index: None,
                scale: 1,
                disp: 8,
                mask: u64::MAX,
            }, // 12
            SymNode::Const(128),             // 13
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 7,
                b: 8,
                cf_in: AbsFlagPub::Const(false),
            }, // 14
            SymNode::Const(0),               // 15
            SymNode::Const(const_off as u64), // 16
            SymNode::Const(cal_len),         // 17
            SymNode::Const(ub_const_val),    // 18
            SymNode::Const((const_off as u64) + cal_len), // 19
            SymNode::Const(dyn_hi.unwrap_or(0)), // 20
            if dynamic {
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: 3,
                    b: sub_off_n,
                    cf_in: AbsFlagPub::Const(false),
                }
            } else {
                SymNode::AddrVal {
                    base: Some(3),
                    index: None,
                    scale: 1,
                    disp: const_off as u64,
                    mask: u64::MAX,
                }
            }, // 21: sub_base
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: sub_off_n,
                b: 17,
                cf_in: AbsFlagPub::Const(false),
            }, // 22: sub_end_off
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 9,
                b: 4,
                cf_in: AbsFlagPub::Const(false),
            }, // 23: pr_end
        ];
        let mut c_preconds = vec![
            Constraint::RegionValid { base: 1, len: 2 }, // 0
            Constraint::RegionValid { base: 3, len: 2 }, // 1
            Constraint::Disjoint {
                b1: 1,
                l1: 2,
                b2: 3,
                l2: 2,
            }, // 2
            Constraint::Disjoint {
                b1: 3,
                l1: 2,
                b2: 1,
                l2: 2,
            }, // 3
            Constraint::NoOverflowAdd { a: 9, b: 4 },    // 4: pr_off + pr_len no ovf
        ];
        match len_bound {
            LenBoundKind::None => {}
            LenBoundKind::Ule(_) => {
                c_preconds.push(Constraint::Ule { a: 4, b: 18 }); // 5
            }
            LenBoundKind::Ult(_) => {
                c_preconds.push(Constraint::Ult { a: 4, b: 18 }); // 5
            }
        }
        if dynamic {
            c_preconds.push(Constraint::NoOverflowAdd { a: 5, b: 17 });
            c_preconds.push(Constraint::Ule { a: 22, b: 2 });
            c_preconds.push(Constraint::Ule { a: 22, b: 20 });
        }
        let num_pre = c_preconds.len();
        let mut b0_steps: Vec<VerifiedStep> = (0..num_pre)
            .map(|i| VerifiedStep {
                out: c_preconds[i],
                rule: ProofRule::Premise { idx: i as u16 },
            })
            .collect();
        let add_step = |steps: &mut Vec<VerifiedStep>, s: VerifiedStep| -> u16 {
            let idx = steps.len() as u16;
            steps.push(s);
            idx
        };
        let eq_push_step = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 10, b: 11 },
                rule: ProofRule::RingAddrId { aux_node: None },
            },
        );
        let eq_pop_step = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 12, b: 6 },
                rule: ProofRule::RingAddrId { aux_node: None },
            },
        );
        let eq_14_13 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 14, b: 13 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let stk_no_ovf = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::NoOverflowAdd { a: 7, b: 8 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let stk_ule = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Ule { a: 14, b: 2 },
                rule: ProofRule::EvalConst {
                    eq1: Some(eq_14_13),
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let zero_lt_8 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Ult { a: 15, b: 8 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let cal_stk_valid = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::RegionValid { base: 11, len: 8 },
                rule: ProofRule::OverflowAndRegion {
                    p1: 0,
                    p2: Some(stk_no_ovf),
                    p3: Some(stk_ule),
                    p4: Some(zero_lt_8),
                },
            },
        );
        let eq_11_11 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 11, b: 11 },
                rule: ProofRule::EqRefl,
            },
        );
        let disj_stk_buf = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 11,
                    l1: 8,
                    b2: 3,
                    l2: 2,
                },
                rule: ProofRule::DisjointRule {
                    p1: 2,
                    p2: Some(0),
                    p3: Some(eq_11_11),
                    p4: Some(stk_no_ovf),
                    p5: Some(stk_ule),
                },
            },
        );
        let disj_buf_stk = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 3,
                    l1: 2,
                    b2: 11,
                    l2: 8,
                },
                rule: ProofRule::DisjointRule {
                    p1: disj_stk_buf,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            },
        );
        let (sub_no_ovf, sub_ule) = if dynamic {
            // Preconds 5, 6 (or 5, 6 after Ule) hold NoOverflowAdd + Ule.
            let base_idx = match len_bound {
                LenBoundKind::None => 5u16,
                LenBoundKind::Ule(_) | LenBoundKind::Ult(_) => 6u16,
            };
            (base_idx, base_idx + 1)
        } else {
            let eq_22_19 = add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::Eq { a: 22, b: 19 },
                    rule: ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                },
            );
            let no_ovf = add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::NoOverflowAdd { a: 16, b: 17 },
                    rule: ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                },
            );
            let ule = add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::Ule { a: 22, b: 2 },
                    rule: ProofRule::EvalConst {
                        eq1: Some(eq_22_19),
                        eq2: None,
                        eq3: None,
                    },
                },
            );
            (no_ovf, ule)
        };
        let zero_lt_cal = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Ult { a: 15, b: 17 },
                rule: ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            },
        );
        let cal_buf_valid = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::RegionValid { base: 21, len: 17 },
                rule: ProofRule::OverflowAndRegion {
                    p1: 1,
                    p2: Some(sub_no_ovf),
                    p3: Some(sub_ule),
                    p4: Some(zero_lt_cal),
                },
            },
        );
        let eq_21_21 = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Eq { a: 21, b: 21 },
                rule: ProofRule::EqRefl,
            },
        );
        let disj_sub_stk = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 21,
                    l1: 17,
                    b2: 11,
                    l2: 8,
                },
                rule: ProofRule::DisjointRule {
                    p1: disj_buf_stk,
                    p2: Some(1),
                    p3: Some(eq_21_21),
                    p4: Some(sub_no_ovf),
                    p5: Some(sub_ule),
                },
            },
        );
        let disj_stk_sub = add_step(
            &mut b0_steps,
            VerifiedStep {
                out: Constraint::Disjoint {
                    b1: 11,
                    l1: 8,
                    b2: 21,
                    l2: 17,
                },
                rule: ProofRule::DisjointRule {
                    p1: disj_sub_stk,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            },
        );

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
                len_node: 2,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
        ];
        let mut caller_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut caller_regs, 4, 6); // RSP = stk + 128
        let caller_b0_core = SymCoreState {
            regs: caller_regs,
            flags: cal_flags,
            rip: caller_rip,
        };
        let caller_b1_core = SymCoreState {
            regs: caller_regs,
            flags: cal_flags,
            rip: fallthrough_rip,
        };
        let hyp_srcs: Vec<Option<u16>> = (0..num_pre).map(|i| Some(i as u16)).collect();
        let assum_proofs: Vec<u16> = (0..num_pre).map(|i| i as u16).collect();
        let caller_nm: Vec<u16> = (0..caller_fn_nodes.len() as u16).collect();
        let caller_vs: [u16; 4] = [1, 3, 4, 5];
        let mut ret_reg_eq = [None; 128];
        for r in ret_reg_eq[32..40].iter_mut() {
            *r = Some(eq_pop_step);
        }
        let eq_21_3_opt = if !dynamic && const_off == 0 {
            Some(add_step(
                &mut b0_steps,
                VerifiedStep {
                    out: Constraint::Eq { a: 21, b: 3 },
                    rule: ProofRule::RingAddrId { aux_node: None },
                },
            ))
        } else {
            None
        };
        let b0_ret_edge = EdgeCert {
            target_block: 1,
            var_subst: &caller_vs,
            node_map: &caller_nm,
            edge_hyps: &c_preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &b0_steps,
            assumption_proofs: &assum_proofs,
            reg_eq_steps: &ret_reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let b1_self_edge = EdgeCert {
            target_block: 1,
            var_subst: &caller_vs,
            node_map: &caller_nm,
            edge_hyps: &c_preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &b0_steps[..num_pre],
            assumption_proofs: &assum_proofs,
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let push_mem = MemAccessCert {
            base_node: Some(1),
            index_node: None,
            raw_addr_node: 11,
            addr_node: 11,
            addr_eq_step: None,
            region_idx: 0,
            const_off: Some(120),
            off_node: 0,
            off_add_node: 11,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: None,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        };
        let caller_binds = [
            CalleeRegionBind {
                caller_region_idx: 0,
                const_sub_off: Some(120),
                sub_off_node: None,
                sub_base_add_node: 11,
                base_eq_step: None,
                sub_end_add_node: 0,
                end_no_ovf_step: None,
                end_bound_step: None,
                sub_stride_slot: None,
            },
            CalleeRegionBind {
                caller_region_idx: 1,
                const_sub_off: if dynamic { None } else { Some(const_off) },
                sub_off_node: if dynamic { Some(sub_off_n) } else { None },
                sub_base_add_node: 21,
                base_eq_step: eq_21_3_opt,
                sub_end_add_node: 22,
                end_no_ovf_step: Some(sub_no_ovf),
                end_bound_step: Some(sub_ule),
                sub_stride_slot: None,
            },
        ];
        let callee_var_subst = [0u16, 11, 21];
        let callee_node_map = [0u16, 11, 8, 21, 17, 12];
        let callee_precond_proofs = [cal_stk_valid, cal_buf_valid, disj_stk_sub];
        let caller_b0 = BlockCert {
            num_vars: 4,
            num_entry_vars: 4,
            num_entry_assumptions: num_pre as u16,
            fresh_vars: &[],
            entry_node_len: caller_fn_nodes.len() as u16,
            nodes: &caller_fn_nodes,
            assumptions: &c_preconds,
            entry_core: caller_b0_core,
            entry_overrides: &[],
            steps: &b0_steps,
            inst_hints: &[],
            term: BlockTermCert::Call(CallCert {
                callee_idx: 2,
                rsp_hint: PubOpHint {
                    node: 6,
                    eq_step: None,
                },
                new_rsp_raw_node: 10,
                new_rsp_node: 11,
                new_rsp_eq_step: Some(eq_push_step),
                push_mem,
                ret_addr_const_node: 0,
                ret_addr_eq_step: None,
                callee_var_subst: &callee_var_subst,
                callee_node_map: &callee_node_map,
                callee_precond_proofs: &callee_precond_proofs,
                entry_reg_eq_steps: &reg_eq,
                entry_flag_eq_steps: [None; 8],
                entry_ov_eq_steps: &[],
                region_binds: &caller_binds,
                exit_mem_transfers: &[],
                callee_exit_var_nodes: &[],
                callee_exit_node_map: &[],
                ret_edge: b0_ret_edge,
                alt_ret: None,
            }),
        };
        let caller_b1 = BlockCert {
            num_vars: 4,
            num_entry_vars: 4,
            num_entry_assumptions: num_pre as u16,
            fresh_vars: &[],
            entry_node_len: caller_fn_nodes.len() as u16,
            nodes: &caller_fn_nodes,
            assumptions: &c_preconds,
            entry_core: caller_b1_core,
            entry_overrides: &[],
            steps: &b0_steps[..num_pre],
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: b1_self_edge },
        };
        let caller_func = FuncCert {
            entry_rip: caller_rip,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 4,
            num_exit_vars: 4,
            entry_func_node_len: caller_fn_nodes.len() as u16,
            ret_addr_node: 0,
            func_nodes: &caller_fn_nodes,
            preconditions: &c_preconds,
            precond_steps: &b0_steps[..num_pre],
            postconditions: &[],
            regions: &caller_regions,
            region_invs: &[],
            entry_core: caller_b0_core,
            entry_overrides: &[],
            exit_core: caller_b0_core,
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &[caller_b0, caller_b1],
        };
        let sym_pr = [PubMemRange {
            region_idx: 1,
            off_node: 9,
            len_node: 4,
        }];
        let keep_sym_pr = [M3EdgeRangeMap {
            src_idx: 0,
            lo_ule_step: None,
            dst_end_node: 23,
            dst_end_no_ovf_step: Some(4),
            src_end_node: 23,
            src_end_no_ovf_step: Some(4),
            hi_ule_step: None,
        }];
        let m3_caller_func = M3FuncCert {
            entry_pub_ranges: &sym_pr,
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &[
                M3BlockCert {
                    entry_pub_ranges: &sym_pr,
                    entry_untouched_regions: 0,
                    inst_certs: &[],
                    term_releases: &[],
                    term_pub_range_load: None,
                    term_pub_range_write: None,
                    term_rep_strided_copy: None,
                    term_pub_range_ops: &[],
                    edge_ranges: &[],
                    edge2_ranges: &[],
                    call_cert: Some(M3CallCert {
                        pre_releases: &[],
                        region_pub_binds: &[None, None],
                        entry_range_binds: &[],
                        exit_range_transfers: &[],
                        ret_edge_ranges: &keep_sym_pr,
                        post_call_pub_range_ops: &[],
                        alt_exit_range_transfers: &[],
                        alt_ret_edge_ranges: &[],
                        alt_post_call_pub_range_ops: &[],
                    }),
                    exit_ranges: &[],
                },
                M3BlockCert {
                    entry_pub_ranges: &sym_pr,
                    entry_untouched_regions: 0,
                    inst_certs: &[],
                    term_releases: &[],
                    term_pub_range_load: None,
                    term_pub_range_write: None,
                    term_rep_strided_copy: None,
                    term_pub_range_ops: &[],
                    edge_ranges: &keep_sym_pr,
                    edge2_ranges: &[],
                    call_cert: None,
                    exit_ranges: &[],
                },
            ],
        };

        let layout = SteadyStateLayoutExec {
            stack_top: STACK_TOP,
            run_network_rip: CODE_BASE,
            isr_entry_rip: SENTINEL_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 0,
            func_nodes: &root_fn_nodes,
            preconditions: &root_preconds,
            regions: &root_regions,
            region_invs: &[],
            entry_core: root_core,
            entry_overrides: &[],
        };
        let bundle = CertBundle {
            funcs: &[root_func, caller_func, cal_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root_func, m3_caller_func, m3_cal_func]),
        };
        check_m3_bundle(&bundle, &layout, &rps, &code, CODE_BASE, &rdata, RDATA_BASE)
    };

    // Positive 1 (B6a): static callee [0, 16) and dynamic callee <= 64 below pr [64, 64+Var).
    assert!(run_case(64, LenBoundKind::None, 0, 16, None));
    assert!(run_case(64, LenBoundKind::None, 0, 16, Some(64)));
    // Positive 2 (B6b): Ule(pr_len, 32) and Ult(pr_len, 33) with pr [0, 0+Var) below callee [32, 48).
    assert!(run_case(0, LenBoundKind::Ule(32), 32, 16, None));
    assert!(run_case(0, LenBoundKind::Ult(33), 32, 16, None));
    // Negative 1 (B6a): static callee [49, 65) overlaps pr [64, 64+Var) at byte 64.
    assert!(!run_case(64, LenBoundKind::None, 49, 16, None));
    // Negative 2 (B6b overflow): pr_off + len_ub (64 + (u64::MAX - 32)) wraps in u64 -> rejected.
    assert!(!run_case(
        64,
        LenBoundKind::Ule(u64::MAX - 32),
        128,
        16,
        None
    ));
    // Negative 3 (B6b): Ule(pr_len, 33) -> pr_hi == c_off + 1 (33 == 32 + 1) -> rejected.
    assert!(!run_case(0, LenBoundKind::Ule(33), 32, 16, None));
    // Negative 4 (B6b): pr [0, 0+Var) below callee [32, 48) with NO upper bound step -> rejected.
    assert!(!run_case(0, LenBoundKind::None, 32, 16, None));
    // Negative 5 (B6a dynamic): dynamic callee best_hi == pr_off + 1 (65 > 64) -> rejected.
    assert!(!run_case(64, LenBoundKind::None, 0, 16, Some(65)));
}

#[test]
fn m3_b7b_alu_zero_positive_and_negative_tests() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{M3BlockCert, M3FuncCert, M3InstCert};
    use crate::symbolic::theorems::secrecy::check_m3_bundle;

    const STACK_TOP: u64 = 0x10_0000;
    const ISR_RIP: u64 = 0xdead_0000;
    const SENTINEL_RIP: u64 = 0xdead_beef;
    const CODE_BASE: u64 = 0x40_0000;
    const RDATA_BASE: u64 = 0x50_0000;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    let set_reg_bytes = |regs: &mut [AbsByte; 128], r: usize, bytes: [AbsByte; 8]| {
        regs[r * 8..(r + 1) * 8].copy_from_slice(&bytes);
    };

    let run_b7b = |inst: &[u8],
                   in_rax: [AbsByte; 8],
                   in_rcx: [AbsByte; 8],
                   out_rax: [AbsByte; 8],
                   out_rcx: [AbsByte; 8],
                   claimed_af: AbsFlag,
                   claimed_zf: AbsFlag|
     -> bool {
        let mut code_buf = [0u8; 32];
        code_buf[..inst.len()].copy_from_slice(inst);
        let b1_off = inst.len() + 2;
        code_buf[inst.len()..inst.len() + 2].copy_from_slice(&[0xeb, 0x00]); // jmp +0 -> b1
        code_buf[b1_off..b1_off + 2].copy_from_slice(&[0xeb, 0xfe]); // b1: jmp -2
        let code = &code_buf[..b1_off + 2];

        let func_nodes = [
            SymNode::Const(STACK_TOP - 64), // 0: stack base
            SymNode::Const(64),             // 1: stack len
            SymNode::Const(STACK_TOP - 8),  // 2: rsp
            SymNode::Const(SENTINEL_RIP),   // 3: ret addr
        ];
        let regions = [MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 0,
            len_node: 1,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        }];
        let preconds = [Constraint::RegionValid { base: 0, len: 1 }];
        let precond_steps = premise_steps(&preconds);

        let in_flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let out_flags = SymFlags {
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Const(true),
            af: claimed_af,
            zf: claimed_zf,
            sf: AbsFlag::Const(false),
            of: AbsFlag::Const(false),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        };

        let mut entry_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut entry_regs, 4, 2); // RSP
        set_reg_bytes(&mut entry_regs, 0, in_rax);
        set_reg_bytes(&mut entry_regs, 1, in_rcx);
        let entry_core = SymCoreState {
            regs: entry_regs,
            flags: in_flags,
            rip: CODE_BASE,
        };

        let mut b1_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut b1_regs, 4, 2);
        set_reg_bytes(&mut b1_regs, 0, out_rax);
        set_reg_bytes(&mut b1_regs, 1, out_rcx);
        let b1_core = SymCoreState {
            regs: b1_regs,
            flags: out_flags,
            rip: CODE_BASE + b1_off as u64,
        };

        let exit_core = SymCoreState {
            regs: [AbsByte::Secret; 128],
            flags: in_flags,
            rip: 0,
        };
        let hints = [empty_hint()];
        let empty_m3_cert = M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        };
        let inst_certs = [empty_m3_cert];
        let hyp_srcs = [Some(0u16)];
        let b0_edge = EdgeCert {
            target_block: 1,
            var_subst: &[],
            node_map: &[0, 1, 2, 3],
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &precond_steps,
            assumption_proofs: &[0],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let b1_edge = EdgeCert {
            target_block: 1,
            var_subst: &[],
            node_map: &[0, 1, 2, 3],
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &precond_steps,
            assumption_proofs: &[0],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let b0 = BlockCert {
            num_vars: 0,
            num_entry_vars: 0,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &func_nodes,
            assumptions: &preconds,
            entry_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: &hints,
            term: BlockTermCert::Jmp { edge: b0_edge },
        };
        let b1 = BlockCert {
            num_vars: 0,
            num_entry_vars: 0,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &func_nodes,
            assumptions: &preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: b1_edge },
        };
        let blocks = [b0, b1];
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &inst_certs,
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_blocks = [m3_b0, m3_b1];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(ISR_RIP),
            isr_frame_region: None,
            num_func_vars: 0,
            num_exit_vars: 0,
            entry_func_node_len: func_nodes.len() as u16,
            ret_addr_node: 3,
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
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let funcs = [func];
        let m3_funcs = [m3_func];
        let bundle = CertBundle {
            funcs: &funcs,
            irq_cert_idx: None,
            m3_funcs: Some(&m3_funcs),
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_TOP,
            run_network_rip: CODE_BASE,
            isr_entry_rip: ISR_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 0,
            func_nodes: &func_nodes,
            preconditions: &preconds,
            regions: &regions,
            region_invs: &[],
            entry_core,
            entry_overrides: &[],
        };
        check_m3_bundle(&bundle, &layout, &[], code, CODE_BASE, &rdata, RDATA_BASE)
    };

    let sec8 = [AbsByte::Secret; 8];
    let zero8 = [AbsByte::Const(0); 8];
    let mut al_zero = [AbsByte::Secret; 8];
    al_zero[0] = AbsByte::Const(0);

    // Positive 1 (Test + Reg): `test %al, %cl` (84 c1 -> dst=CL, src=AL), both zero placements.
    assert!(run_b7b(
        &[0x84, 0xc1],
        al_zero,
        sec8,
        al_zero,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    assert!(run_b7b(
        &[0x84, 0xc1],
        sec8,
        al_zero,
        sec8,
        al_zero,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    // Positive 1b (Test + Reg W64): `test %rax, %rcx` (48 85 c1).
    assert!(run_b7b(
        &[0x48, 0x85, 0xc1],
        zero8,
        sec8,
        zero8,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));

    // Positive 2 (Test + Imm): `test $0, %al` (a8 00) and `test $0, %rax` (48 f7 c0 00 00 00 00).
    assert!(run_b7b(
        &[0xa8, 0x00],
        sec8,
        sec8,
        sec8,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    assert!(run_b7b(
        &[0x48, 0xf7, 0xc0, 0x00, 0x00, 0x00, 0x00],
        sec8,
        sec8,
        sec8,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));

    // Positive 3 (And + Reg): `and %rcx, %rax` (48 21 c8 -> dst=RAX, src=RCX), both zero placements.
    assert!(run_b7b(
        &[0x48, 0x21, 0xc8],
        sec8,
        zero8,
        zero8,
        zero8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    assert!(run_b7b(
        &[0x48, 0x21, 0xc8],
        zero8,
        sec8,
        zero8,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));

    // Positive 4 (And + Imm): `and $0, %rax` (48 83 e0 00).
    assert!(run_b7b(
        &[0x48, 0x83, 0xe0, 0x00],
        sec8,
        sec8,
        zero8,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));

    // Positive 5 (W8 high-byte registers AH/CH with has_rex = false):
    // RAX = [Const(0x42), Secret (AH), Const(0x77)*6]; RCX = [Secret, Const(0) (CH), Secret*6].
    let mut hi_in_rax = [AbsByte::Const(0x77); 8];
    hi_in_rax[0] = AbsByte::Const(0x42);
    hi_in_rax[1] = AbsByte::Secret;
    let mut hi_in_rcx = [AbsByte::Secret; 8];
    hi_in_rcx[1] = AbsByte::Const(0);
    // `test %ch, %ah` (84 ec) preserves AH=Secret and all other bytes.
    assert!(run_b7b(
        &[0x84, 0xec],
        hi_in_rax,
        hi_in_rcx,
        hi_in_rax,
        hi_in_rcx,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    // `and %ch, %ah` (20 ec) zeroes ONLY AH (byte 1) and preserves AL=Const(0x42) and bytes 2..8=Const(0x77).
    let mut hi_out_rax = hi_in_rax;
    hi_out_rax[1] = AbsByte::Const(0);
    assert!(run_b7b(
        &[0x20, 0xec],
        hi_in_rax,
        hi_in_rcx,
        hi_out_rax,
        hi_in_rcx,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));

    // Positive 6 (W16 And preserving bytes 2..8):
    // RAX = [Secret, Secret, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66].
    let w16_in_rax = [
        AbsByte::Secret,
        AbsByte::Secret,
        AbsByte::Const(0x11),
        AbsByte::Const(0x22),
        AbsByte::Const(0x33),
        AbsByte::Const(0x44),
        AbsByte::Const(0x55),
        AbsByte::Const(0x66),
    ];
    let mut w16_out_rax = w16_in_rax;
    w16_out_rax[0] = AbsByte::Const(0);
    w16_out_rax[1] = AbsByte::Const(0);
    // `and %cx, %ax` (66 21 c8) and `and $0, %ax` (66 83 e0 00) preserve bytes 2..8.
    assert!(run_b7b(
        &[0x66, 0x21, 0xc8],
        w16_in_rax,
        zero8,
        w16_out_rax,
        zero8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    assert!(run_b7b(
        &[0x66, 0x83, 0xe0, 0x00],
        w16_in_rax,
        sec8,
        w16_out_rax,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));

    // Negative 1: neither operand Const(0) -> rejected.
    let mut al_one = [AbsByte::Secret; 8];
    al_one[0] = AbsByte::Const(1);
    assert!(!run_b7b(
        &[0x84, 0xc1],
        al_one,
        sec8,
        al_one,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    assert!(!run_b7b(
        &[0x48, 0x83, 0xe0, 0x01],
        sec8,
        sec8,
        zero8,
        sec8,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));
    // W16 partial zero (byte 0 = Const(0), byte 1 = Const(1)) -> NOT Const(0) word -> rejected.
    let mut ax_partial = [AbsByte::Secret; 8];
    ax_partial[0] = AbsByte::Const(0);
    ax_partial[1] = AbsByte::Const(1);
    assert!(!run_b7b(
        &[0x66, 0x21, 0xc8],
        w16_in_rax,
        ax_partial,
        w16_out_rax,
        ax_partial,
        AbsFlag::Secret,
        AbsFlag::Const(true),
    ));

    // Negative 2: claiming AF is public (Const(false) or Const(true)) -> rejected.
    assert!(!run_b7b(
        &[0xa8, 0x00],
        sec8,
        sec8,
        sec8,
        sec8,
        AbsFlag::Const(false),
        AbsFlag::Const(true),
    ));
    assert!(!run_b7b(
        &[0xa8, 0x00],
        sec8,
        sec8,
        sec8,
        sec8,
        AbsFlag::Const(true),
        AbsFlag::Const(true),
    ));
    assert!(!run_b7b(
        &[0x48, 0x21, 0xc8],
        sec8,
        zero8,
        zero8,
        zero8,
        AbsFlag::Const(false),
        AbsFlag::Const(true),
    ));
}

#[test]
fn m3_b7a_mixed_pub_prefix_load_positive_and_negative_tests() {
    use crate::isa::decoder::decode_x86_64;
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{M3BlockCert, M3FuncCert, M3InstCert, MAX_PUB_RANGES, PubMemRange};
    use crate::symbolic::domain::{
        FreshLoadBind, FreshVarDecl, MAX_BLOCK_NODES, SecRange, SecRangeTable, TrackedMemByte,
    };
    use crate::symbolic::step::{MAX_OVERRIDES, StepBlockCtx};
    use crate::symbolic::step_precise::step_m3_mixed_pub_prefix_load_exec;
    use crate::symbolic::theorems::secrecy::check_m3_bundle;

    const STACK_TOP: u64 = 0x10_0000;
    const ISR_RIP: u64 = 0xdead_0000;
    const SENTINEL_RIP: u64 = 0xdead_beef;
    const CODE_BASE: u64 = 0x40_0000;
    const RDATA_BASE: u64 = 0x50_0000;
    const BUF_BASE: u64 = 0x20_0000;
    const SINK_BASE: u64 = 0x30_0000;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // StridedSecretRanges on a 64B non-DMA BufferRw: [0..32) default-public, [32..64) Secret.
    let mixed_default = RegionDefault::StridedSecretRanges {
        stride: 64,
        num_ranges: 1,
        ranges: SecRangeTable {
            r0: SecRange { start: 32, end: 64 },
            ..SecRangeTable::EMPTY
        },
    };

    let addr_node_for_off = |off: u32| -> usize {
        match off {
            0 => 3,
            28 => 6,
            30 => 7,
            31 => 8,
            32 => 9,
            _ => panic!("unsupported test offset"),
        }
    };

    // End-to-end M3 bundle harness: executes `[load_inst, ...post_insts, store_sink_inst, jmp b1]`
    // where `load_inst` loads from `[rsi + off]` using B7a (`Var(0)`).
    // `b1_rax_tail_expect` can optionally require RAX/R8 bytes 2..8 to stay `Const(0x42)` or `Const(0)`.
    let run_e2e = |load_inst: &[u8],
                   post_insts: &[&[u8]],
                   store_sink_inst: &[u8],
                   c_off: u32,
                   fresh_decl: FreshVarDecl,
                   init_const42_on_rax_r8: bool,
                   check_upper_zero_rax: bool,
                   check_upper42_rax: bool|
     -> bool {
        let mut code_buf = [0u8; 48];
        let mut clen = 0usize;
        code_buf[clen..clen + load_inst.len()].copy_from_slice(load_inst);
        clen += load_inst.len();
        for pi in post_insts {
            code_buf[clen..clen + pi.len()].copy_from_slice(pi);
            clen += pi.len();
        }
        code_buf[clen..clen + store_sink_inst.len()].copy_from_slice(store_sink_inst);
        clen += store_sink_inst.len();
        let b1_off = clen + 2;
        code_buf[clen..clen + 2].copy_from_slice(&[0xeb, 0x00]); // jmp +0 -> b1
        clen += 2;
        code_buf[clen..clen + 2].copy_from_slice(&[0xeb, 0xfe]); // b1: jmp -2
        clen += 2;
        let code = &code_buf[..clen];

        let mk_disp = |disp: u64| SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp,
            mask: u64::MAX,
        };
        let func_nodes = [
            SymNode::Const(STACK_TOP - 64), // 0: stack base
            SymNode::Const(64),             // 1: len
            SymNode::Const(STACK_TOP - 8),  // 2: rsp
            SymNode::Const(BUF_BASE),       // 3: rsi = buf base
            SymNode::Const(SINK_BASE),      // 4: rdi = sink base
            SymNode::Const(SENTINEL_RIP),   // 5: ret addr
            mk_disp(28),                    // 6: BUF_BASE + 28 (4 pub bytes before 32)
            mk_disp(30),                    // 7: BUF_BASE + 30 (2 pub bytes before 32)
            mk_disp(31),                    // 8: BUF_BASE + 31 (1 pub byte before 32)
            mk_disp(32),                    // 9: BUF_BASE + 32 (0 pub bytes before 32)
        ];
        let block_nodes = [
            func_nodes[0],
            func_nodes[1],
            func_nodes[2],
            func_nodes[3],
            func_nodes[4],
            func_nodes[5],
            func_nodes[6],
            func_nodes[7],
            func_nodes[8],
            func_nodes[9],
            SymNode::Var(0), // 10: fresh var bound by B7a
        ];
        let regions = [
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: 0,
                len_node: 1,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: 3,
                len_node: 1,
                default_class: mixed_default,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: 4,
                len_node: 1,
                default_class: RegionDefault::PubUnknown,
                is_sink: true,
                is_dma: false,
            },
        ];
        let preconds = [
            Constraint::RegionValid { base: 0, len: 1 },
            Constraint::RegionValid { base: 3, len: 1 },
            Constraint::RegionValid { base: 4, len: 1 },
            Constraint::Disjoint {
                b1: 0,
                l1: 1,
                b2: 3,
                l2: 1,
            },
            Constraint::Disjoint {
                b1: 0,
                l1: 1,
                b2: 4,
                l2: 1,
            },
            Constraint::Disjoint {
                b1: 3,
                l1: 1,
                b2: 4,
                l2: 1,
            },
        ];
        let precond_steps = premise_steps(&preconds);

        let mut entry_regs = [AbsByte::Secret; 128];
        if init_const42_on_rax_r8 {
            for r in [0usize, 8usize] {
                entry_regs[r * 8..(r + 1) * 8].copy_from_slice(&[AbsByte::Const(0x42); 8]);
            }
        }
        set_reg_w64(&mut entry_regs, 4, 2); // RSP
        set_reg_w64(&mut entry_regs, 6, 3); // RSI = BUF_BASE
        set_reg_w64(&mut entry_regs, 7, 4); // RDI = SINK_BASE
        let flags = SymFlags {
            if_flag: AbsFlag::Const(false),
            ..default_sym_flags()
        };
        let entry_core = SymCoreState {
            regs: entry_regs,
            flags,
            rip: CODE_BASE,
        };
        let exit_core = SymCoreState {
            regs: [AbsByte::Secret; 128],
            flags,
            rip: 0,
        };

        let mut b1_regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut b1_regs, 4, 2);
        set_reg_w64(&mut b1_regs, 6, 3);
        set_reg_w64(&mut b1_regs, 7, 4);
        let dst_r = if load_inst.contains(&0x44) {
            8usize
        } else {
            0usize
        };
        if check_upper_zero_rax {
            b1_regs[dst_r * 8 + 4..dst_r * 8 + 8].copy_from_slice(&[AbsByte::Const(0); 4]);
        }
        if check_upper42_rax {
            b1_regs[dst_r * 8 + 2..dst_r * 8 + 8].copy_from_slice(&[AbsByte::Const(0x42); 6]);
        }
        let b1_core = SymCoreState {
            regs: b1_regs,
            flags,
            rip: CODE_BASE + b1_off as u64,
        };

        let src_node = addr_node_for_off(c_off) as u16;
        let mut h_load = empty_hint();
        h_load.mem_src = Some(MemAccessCert {
            base_node: Some(3),
            index_node: None,
            raw_addr_node: src_node,
            addr_node: src_node,
            addr_eq_step: None,
            region_idx: 1,
            const_off: Some(c_off),
            off_node: 0,
            off_add_node: src_node,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: Some(10),
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        });
        let mut h_sink = empty_hint();
        h_sink.mem_dst = Some(MemAccessCert {
            base_node: Some(4),
            index_node: None,
            raw_addr_node: 4,
            addr_node: 4,
            addr_eq_step: None,
            region_idx: 2,
            const_off: Some(0),
            off_node: 0,
            off_add_node: 4,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: None,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        });

        let n_insts = 1 + post_insts.len() + 1;
        let mut hints_buf = [empty_hint(); 4];
        hints_buf[0] = h_load;
        hints_buf[1 + post_insts.len()] = h_sink;
        let empty_m3 = M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        };
        let inst_certs_buf = [empty_m3; 4];

        let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
        let b0_edge = EdgeCert {
            target_block: 1,
            var_subst: &[],
            node_map: &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &precond_steps,
            assumption_proofs: &[0, 1, 2, 3, 4, 5],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };
        let b1_edge = EdgeCert {
            target_block: 1,
            var_subst: &[],
            node_map: &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
            edge_hyps: &preconds,
            edge_hyp_sources: &hyp_srcs,
            edge_steps: &precond_steps,
            assumption_proofs: &[0, 1, 2, 3, 4, 5],
            reg_eq_steps: &reg_eq,
            flag_eq_steps: [None; 8],
            ov_eq_steps: &[],
        };

        let fresh_vars = [fresh_decl];
        let b0 = BlockCert {
            num_vars: 1,
            num_entry_vars: 0,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &fresh_vars,
            entry_node_len: func_nodes.len() as u16,
            nodes: &block_nodes,
            assumptions: &preconds,
            entry_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: &hints_buf[..n_insts],
            term: BlockTermCert::Jmp { edge: b0_edge },
        };
        let b1 = BlockCert {
            num_vars: 0,
            num_entry_vars: 0,
            num_entry_assumptions: preconds.len() as u16,
            fresh_vars: &[],
            entry_node_len: func_nodes.len() as u16,
            nodes: &func_nodes,
            assumptions: &preconds,
            entry_core: b1_core,
            entry_overrides: &[],
            steps: &precond_steps,
            inst_hints: &[],
            term: BlockTermCert::Jmp { edge: b1_edge },
        };
        let blocks = [b0, b1];
        let m3_b0 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &inst_certs_buf[..n_insts],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_b1 = M3BlockCert {
            entry_pub_ranges: &[],
            entry_untouched_regions: 0,
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
        };
        let m3_blocks = [m3_b0, m3_b1];
        let func = FuncCert {
            entry_rip: CODE_BASE,
            expected_irq_rip: Some(ISR_RIP),
            isr_frame_region: None,
            num_func_vars: 0,
            num_exit_vars: 0,
            entry_func_node_len: func_nodes.len() as u16,
            ret_addr_node: 5,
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
        let m3_func = M3FuncCert {
            entry_pub_ranges: &[],
            exit_pub_ranges: &[],
            alt_exit_pub_ranges: &[],
            alt_exit_untouched_regions: 0,
            blocks: &m3_blocks,
        };
        let funcs = [func];
        let m3_funcs = [m3_func];
        let bundle = CertBundle {
            funcs: &funcs,
            irq_cert_idx: None,
            m3_funcs: Some(&m3_funcs),
        };
        let layout = SteadyStateLayoutExec {
            stack_top: STACK_TOP,
            run_network_rip: CODE_BASE,
            isr_entry_rip: ISR_RIP,
            sentinel_rip: SENTINEL_RIP,
            num_func_vars: 0,
            func_nodes: &func_nodes,
            preconditions: &preconds,
            regions: &regions,
            region_invs: &[],
            entry_core,
            entry_overrides: &[],
        };
        check_m3_bundle(&bundle, &layout, &[], code, CODE_BASE, &rdata, RDATA_BASE)
    };

    let store_al: &[u8] = &[0x88, 0x07]; // mov %al, (%rdi)
    let store_ax: &[u8] = &[0x66, 0x89, 0x07]; // mov %ax, (%rdi)
    let store_eax: &[u8] = &[0x89, 0x07]; // mov %eax, (%rdi)
    let store_rax: &[u8] = &[0x48, 0x89, 0x07]; // mov %rax, (%rdi)
    let store_r8b: &[u8] = &[0x44, 0x88, 0x07]; // mov %r8b, (%rdi)
    let store_r8w: &[u8] = &[0x66, 0x44, 0x89, 0x07]; // mov %r8w, (%rdi)
    let store_r8d: &[u8] = &[0x44, 0x89, 0x07]; // mov %r8d, (%rdi)

    // Positive 1: Mov W64 (has_rex=true) with W32/W16/W8 default-public prefixes.
    let mov64_rax_28: &[u8] = &[0x48, 0x8b, 0x46, 28]; // mov 28(%rsi), %rax
    let mov64_rax_30: &[u8] = &[0x48, 0x8b, 0x46, 30]; // mov 30(%rsi), %rax
    let mov64_rax_31: &[u8] = &[0x48, 0x8b, 0x46, 31]; // mov 31(%rsi), %rax
    assert!(run_e2e(
        mov64_rax_28,
        &[],
        store_eax,
        28,
        FreshVarDecl::Unconstrained,
        false,
        false,
        false,
    ));
    assert!(!run_e2e(
        mov64_rax_28,
        &[],
        store_rax,
        28,
        FreshVarDecl::Unconstrained,
        false,
        false,
        false,
    ));
    assert!(run_e2e(
        mov64_rax_30,
        &[],
        store_ax,
        30,
        FreshVarDecl::Unconstrained,
        false,
        false,
        false,
    ));
    assert!(!run_e2e(
        mov64_rax_30,
        &[],
        store_eax,
        30,
        FreshVarDecl::Unconstrained,
        false,
        false,
        false,
    ));
    assert!(run_e2e(
        mov64_rax_31,
        &[],
        store_al,
        31,
        FreshVarDecl::Unconstrained,
        false,
        false,
        false,
    ));
    assert!(!run_e2e(
        mov64_rax_31,
        &[],
        store_ax,
        31,
        FreshVarDecl::Unconstrained,
        false,
        false,
        false,
    ));

    // Positive 2: Mov W32 without REX (`mov disp(%rsi), %eax`) and with REX (`mov disp(%rsi), %r8d`)
    // for W16 and W8 prefixes; upper 4 bytes zeroed (`check_upper_zero_rax = true`).
    let mov32_eax_30: &[u8] = &[0x8b, 0x46, 30];
    let mov32_r8d_30: &[u8] = &[0x44, 0x8b, 0x46, 30];
    let mov32_eax_31: &[u8] = &[0x8b, 0x46, 31];
    let mov32_r8d_31: &[u8] = &[0x44, 0x8b, 0x46, 31];
    assert!(run_e2e(
        mov32_eax_30,
        &[],
        store_ax,
        30,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));
    assert!(!run_e2e(
        mov32_eax_30,
        &[],
        store_eax,
        30,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));
    assert!(run_e2e(
        mov32_r8d_30,
        &[],
        store_r8w,
        30,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));
    assert!(!run_e2e(
        mov32_r8d_30,
        &[],
        store_r8d,
        30,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));
    assert!(run_e2e(
        mov32_eax_31,
        &[],
        store_al,
        31,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));
    assert!(!run_e2e(
        mov32_eax_31,
        &[],
        store_ax,
        31,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));
    assert!(run_e2e(
        mov32_r8d_31,
        &[],
        store_r8b,
        31,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));
    assert!(!run_e2e(
        mov32_r8d_31,
        &[],
        store_r8w,
        31,
        FreshVarDecl::Unconstrained,
        true,
        true,
        false,
    ));

    // Positive 3: Mov W16 without REX (`mov 31(%rsi), %ax`) and with REX (`mov 31(%rsi), %r8w`)
    // for W8 prefix; bytes 2..8 preserved (`check_upper42_rax = true`).
    let mov16_ax_31: &[u8] = &[0x66, 0x8b, 0x46, 31];
    let mov16_r8w_31: &[u8] = &[0x66, 0x44, 0x8b, 0x46, 31];
    assert!(run_e2e(
        mov16_ax_31,
        &[],
        store_al,
        31,
        FreshVarDecl::Unconstrained,
        true,
        false,
        true,
    ));
    assert!(!run_e2e(
        mov16_ax_31,
        &[],
        store_ax,
        31,
        FreshVarDecl::Unconstrained,
        true,
        false,
        true,
    ));
    assert!(run_e2e(
        mov16_r8w_31,
        &[],
        store_r8b,
        31,
        FreshVarDecl::Unconstrained,
        true,
        false,
        true,
    ));
    assert!(!run_e2e(
        mov16_r8w_31,
        &[],
        store_r8w,
        31,
        FreshVarDecl::Unconstrained,
        true,
        false,
        true,
    ));

    // End-to-end Negatives:
    // (1) Fresh variable not Unconstrained -> rejected.
    let non_unconstrained = FreshVarDecl::RegionInv {
        inv_idx: 0,
        var_node: 10,
        lo_const_node: 0,
        hi_const_node: 0,
        ptr_off_node: 0,
        ptr_end_node: 0,
    };
    assert!(!run_e2e(
        mov64_rax_28,
        &[],
        store_al,
        28,
        non_unconstrained,
        false,
        false,
        false,
    ));
    // (2) Offset starts in secret bytes (`c_off = 32`) -> prefix not default-public -> rejected.
    let mov64_rax_32: &[u8] = &[0x48, 0x8b, 0x46, 32];
    assert!(!run_e2e(
        mov64_rax_32,
        &[],
        store_al,
        32,
        FreshVarDecl::Unconstrained,
        false,
        false,
        false,
    ));

    // Direct `step_m3_mixed_pub_prefix_load_exec` negative & state-unchanged tests:
    let run_direct = |c_off: u32, fresh_decl: FreshVarDecl, use_u16_max: bool, expect_ok: bool| {
        let enc: &[u8] = match c_off {
            0 => &[0x48, 0x8b, 0x06], // mov (%rsi), %rax (all 8 bytes default-public)
            28 => &[0x48, 0x8b, 0x46, 28], // mov 28(%rsi), %rax
            32 => &[0x48, 0x8b, 0x46, 32], // mov 32(%rsi), %rax
            _ => panic!("unexpected c_off"),
        };
        let (inst, inst_len) = decode_x86_64(enc, 0, CODE_BASE).expect("decode mov");
        let cur_v: u16 = if use_u16_max { u16::MAX } else { 0 };
        let num_v: u16 = if use_u16_max { u16::MAX } else { 1 };
        let addr_nd_idx: u16 = if c_off == 0 {
            1
        } else if c_off == 28 {
            3
        } else {
            4
        };
        let nodes = [
            SymNode::Const(STACK_TOP - 64), // 0: stack base
            SymNode::Const(BUF_BASE),       // 1: buf base
            SymNode::Const(64),             // 2: len
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 28,
                mask: u64::MAX,
            }, // 3: BUF_BASE + 28
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 32,
                mask: u64::MAX,
            }, // 4: BUF_BASE + 32
            SymNode::Var(cur_v),            // 5: fresh var node
        ];
        let regions = [
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: 0,
                len_node: 2,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: 1,
                len_node: 2,
                default_class: mixed_default,
                is_sink: false,
                is_dma: false,
            },
        ];
        let preconds = [
            Constraint::RegionValid { base: 0, len: 2 },
            Constraint::RegionValid { base: 1, len: 2 },
        ];
        let steps = premise_steps(&preconds);
        let mut regs = [AbsByte::Secret; 128];
        set_reg_w64(&mut regs, 4, 0);
        set_reg_w64(&mut regs, 6, 1);
        let mut core = SymCoreState {
            regs,
            flags: default_sym_flags(),
            rip: CODE_BASE,
        };
        let mut overrides = [TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Secret,
        }; MAX_OVERRIDES];
        let mut ov_len: usize = 0;
        let mut pub_ranges = [PubMemRange {
            region_idx: 0,
            off_node: 0,
            len_node: 0,
        }; MAX_PUB_RANGES];
        let mut pr_len: usize = 0;
        let fv_arr = [fresh_decl];
        let bctx = StepBlockCtx {
            num_entry_vars: cur_v,
            fresh_vars: &fv_arr,
            region_invs: &[],
        };
        let mut cur_var: u16 = cur_v;
        let var_bounds = [0u16; MAX_BLOCK_NODES];
        let mut bound_load: Option<FreshLoadBind> = None;
        let mut used_pub_r_idx: Option<u8> = None;
        let mut hint = empty_hint();
        hint.mem_src = Some(MemAccessCert {
            base_node: Some(1),
            index_node: None,
            raw_addr_node: addr_nd_idx,
            addr_node: addr_nd_idx,
            addr_eq_step: None,
            region_idx: 1,
            const_off: Some(c_off),
            off_node: 0,
            off_add_node: addr_nd_idx,
            off_eq_step: None,
            wb_add_node: 0,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: Some(5),
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        });
        let m3_inst = M3InstCert {
            releases: &[],
            pub_range_load: None,
            pub_range_write: None,
            secret_store_survive: &[],
        };

        let snap_core = core;
        let snap_ovs = overrides;
        let snap_ov_len = ov_len;
        let snap_prs = pub_ranges;
        let snap_pr_len = pr_len;
        let snap_cur_var = cur_var;
        let snap_bound_load = bound_load;
        let snap_used_pub_r_idx = used_pub_r_idx;

        let ok = step_m3_mixed_pub_prefix_load_exec(
            &nodes,
            num_v,
            &regions,
            &steps,
            RDATA_BASE,
            &rdata,
            &mut core,
            &mut overrides,
            &mut ov_len,
            &mut pub_ranges,
            &mut pr_len,
            bctx,
            &mut cur_var,
            &var_bounds,
            &mut bound_load,
            &mut used_pub_r_idx,
            inst,
            inst_len as u64,
            &hint,
            &m3_inst,
        );
        assert_eq!(ok, expect_ok);
        if !expect_ok {
            assert_eq!(core, snap_core);
            assert_eq!(overrides, snap_ovs);
            assert_eq!(ov_len, snap_ov_len);
            assert_eq!(pub_ranges, snap_prs);
            assert_eq!(pr_len, snap_pr_len);
            assert_eq!(cur_var, snap_cur_var);
            assert_eq!(bound_load, snap_bound_load);
            assert_eq!(used_pub_r_idx, snap_used_pub_r_idx);
        }
    };

    // Direct positive baseline (mixed prefix at c_off=28):
    run_direct(28, FreshVarDecl::Unconstrained, false, true);
    // Negative 1: fresh var not Unconstrained -> rejected, state unchanged.
    run_direct(
        28,
        FreshVarDecl::RegionInv {
            inv_idx: 0,
            var_node: 5,
            lo_const_node: 0,
            hi_const_node: 0,
            ptr_off_node: 0,
            ptr_end_node: 0,
        },
        false,
        false,
    );
    // Negative 2: prefix not default-public (`c_off = 32`) -> rejected, state unchanged.
    run_direct(32, FreshVarDecl::Unconstrained, false, false);
    // Negative 3: all bytes already public (`c_off = 0`) -> rejected, state unchanged.
    run_direct(0, FreshVarDecl::Unconstrained, false, false);
    // Negative 4: variable counter at `u16::MAX` -> rejected, state unchanged.
    run_direct(28, FreshVarDecl::Unconstrained, true, false);
}

#[test]
fn verify_function_ct_with_release_single_point_and_rejects_unreleased() {
    use super::*;
    let rdata = [0u8; 64];
    let stack_perm = [3u8; 4096];
    let arena_perm = [3u8; 4096];
    let cfg = MemLayout {
        rdata: &rdata,
        rdata_base: RDATA_BASE,
        extra_pub: &[],
        extra_pub_base: 0,
        stack_perm: &stack_perm,
        stack_base: STACK_BASE,
        arena_perm: &arena_perm,
        arena_base: ARENA_BASE,
    };
    let entry_rsp = STACK_BASE + 4000;
    let mut sbx_stack = [SecByte::Secret; 4096];
    let mut sbx_stack_perm = [0u8; 4096];
    let mut sbx_arena = [SecByte::Secret; 4096];
    let mut sbx_arena_perm = [0u8; 4096];
    let mut cache = [CachedCallSite::empty(); 8];
    let mut cache_len = 0usize;

    let release = NamedReleaseSpec {
        callee_rip: CODE_BASE + 0x40,
        dst_reg: 1, // RCX
        release_len: 1,
        released_bytes: [0x42u8; 32],
    };

    let init_state = || {
        let mut stack = [SecByte::Secret; 4096];
        let mut arena = [SecByte::Secret; 4096];
        let mut cpu = RelCpu {
            regs: [SecByte::Secret; 128],
            ymm: crate::concrete::verifier::init_ms_x64_ymm(),
            flags: RelFlags {
                cf: SecBit::Secret,
                pf: SecBit::Secret,
                af: SecBit::Secret,
                zf: SecBit::Secret,
                sf: SecBit::Secret,
                of: SecBit::Secret,
                df: SecBit::Public(false),
            },
            rip: CODE_BASE,
        };
        init_ms_x64_nonvolatile_params(&mut cpu.regs);
        write_reg_rel_exec(
            &mut cpu.regs,
            4,
            Width::W64,
            true,
            word_from_public_exec(entry_rsp),
        );
        write_reg_rel_exec(
            &mut cpu.regs,
            1,
            Width::W64,
            true,
            word_from_public_exec(ARENA_BASE),
        );
        write_reg_rel_exec(
            &mut cpu.regs,
            2,
            Width::W64,
            true,
            word_from_public_exec(ARENA_BASE + 64),
        );
        assert!(write_mem_rel_exec(
            &cpu,
            &cfg,
            &mut stack,
            &mut arena,
            entry_rsp,
            Width::W64,
            word_from_public_exec(SENTINEL_RIP),
        ));
        (cpu, stack, arena)
    };

    // 1. Valid: call release helper at +0x40, then branch on released byte [rcx] == 0x42 -> Ok(())
    let mut code = [0x90u8; 128];
    // +0x00: call +0x3b -> 0x40; mov al, [rcx]; cmp al, 0x42; je +1; ret; ret
    let caller_ok: &[u8] = &[
        0xe8, 0x3b, 0x00, 0x00, 0x00, // call 0x40
        0x8a, 0x01, // mov al, [rcx]
        0x3c, 0x42, // cmp al, 0x42
        0x74, 0x01, // je +1
        0xc3, // ret
        0xc3, // ret
    ];
    let callee_copy: &[u8] = &[
        0x8a, 0x02, // mov al, [rdx]
        0x88, 0x01, // mov [rcx], al
        0xc3, // ret
    ];
    code[0..caller_ok.len()].copy_from_slice(caller_ok);
    code[0x40..0x40 + callee_copy.len()].copy_from_slice(callee_copy);
    let (mut cpu1, mut stack1, mut arena1) = init_state();
    assert_eq!(
        verify_function_ct_with_release(
            &mut cpu1,
            &cfg,
            &mut stack1,
            &mut arena1,
            &code,
            CODE_BASE,
            entry_rsp,
            SENTINEL_RIP,
            1000,
            &[],
            &release,
            &mut sbx_stack,
            &mut sbx_stack_perm,
            &mut sbx_arena,
            &mut sbx_arena_perm,
            &mut cache,
            &mut cache_len,
        ),
        Ok(())
    );

    // 2. Negative: branch on secret [rdx] BEFORE release -> SecretBranch
    let caller_pre_leak: &[u8] = &[
        0x8a, 0x02, // mov al, [rdx]
        0x3c, 0x42, // cmp al, 0x42
        0x74, 0x01, // je +1
        0xc3, 0xc3,
    ];
    code[0..caller_pre_leak.len()].copy_from_slice(caller_pre_leak);
    let (mut cpu2, mut stack2, mut arena2) = init_state();
    let res2 = verify_function_ct_with_release(
        &mut cpu2,
        &cfg,
        &mut stack2,
        &mut arena2,
        &code,
        CODE_BASE,
        entry_rsp,
        SENTINEL_RIP,
        1000,
        &[],
        &release,
        &mut sbx_stack,
        &mut sbx_stack_perm,
        &mut sbx_arena,
        &mut sbx_arena_perm,
        &mut cache,
        &mut cache_len,
    );
    assert_eq!(res2.unwrap_err().kind, CtViolationKind::SecretBranch);

    // 3. Negative: branch on non-released byte [rcx + 1] AFTER release -> SecretBranch
    let caller_post_leak: &[u8] = &[
        0xe8, 0x3b, 0x00, 0x00, 0x00, // call 0x40
        0x8a, 0x41, 0x01, // mov al, [rcx + 1]
        0x3c, 0x42, // cmp al, 0x42
        0x74, 0x01, // je +1
        0xc3, 0xc3,
    ];
    code[0..caller_post_leak.len()].copy_from_slice(caller_post_leak);
    let (mut cpu3, mut stack3, mut arena3) = init_state();
    let res3 = verify_function_ct_with_release(
        &mut cpu3,
        &cfg,
        &mut stack3,
        &mut arena3,
        &code,
        CODE_BASE,
        entry_rsp,
        SENTINEL_RIP,
        1000,
        &[],
        &release,
        &mut sbx_stack,
        &mut sbx_stack_perm,
        &mut sbx_arena,
        &mut sbx_arena_perm,
        &mut cache,
        &mut cache_len,
    );
    assert_eq!(res3.unwrap_err().kind, CtViolationKind::SecretBranch);
}

#[test]
fn test_m3_alt_exit_untouched_regions_call_and_negatives() {
    use crate::isa::model::{ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat};
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::{AltCallRet, AltExitSpec};
    use crate::symbolic::cert::{
        M3BlockCert, M3CallCert, M3CallRangeBind, M3EdgeRangeMap, M3FuncCert, M3InstCert,
        PubMemRange, PubRangeAccessCert, PubRangeOp, PubRangeWriteCert, PubRangeWriteMode,
        ReleaseWitness,
    };
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    const CODE_BASE: u64 = 0x1_0000;
    const FALLTHROUGH: u64 = CODE_BASE + 12;
    const SPIN_RIP: u64 = CODE_BASE + 16;
    const ALT_READ_RIP: u64 = CODE_BASE + 18;
    const CALLEE_RIP: u64 = 0x1_1000;
    const CAL_WRITE_RIP: u64 = CALLEE_RIP + 4;
    const CAL_ALT_RIP: u64 = CALLEE_RIP + 12;
    const RDATA_BASE: u64 = 0x2_0000;
    const BUF_LEN: u64 = 128;
    const STACK_TOP: u64 = 0x10_1000;
    const STACK_BASE: u64 = 0x10_0000;
    const STACK_LEN: u64 = 0x1000;
    const SENTINEL_RIP: u64 = 0x9_0000;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Caller CODE_BASE (0x10000):
    //   0..3:   48 89 06       mov [rsi], rax       (writes override on region 1 [0..8])
    //   3..7:   48 89 46 08    mov [rsi + 8], rax   (creates PubMemRange [8, 16) on region 1)
    //   7..12:  e8 f4 0f 00 00 call CALLEE_RIP (0x11000) -> FALLTHROUGH = 0x1000c
    //   12..14: a8 01          test al, 1
    //   14..16: 74 02          jz +2 -> 0x10012 (ALT_READ_RIP)
    //   16..18: eb fe          jmp -2 -> 0x10010 (SPIN_RIP)
    //   18..21: 48 8b 1e       mov rbx, [rsi]
    //   21..24: 48 89 1f       mov [rdi], rbx
    //   24..28: 48 8b 5e 08    mov rbx, [rsi + 8]
    //   28..31: 48 89 1f       mov [rdi], rbx
    //   31..33: eb f1          jmp -15 -> 0x10012 (ALT_READ_RIP)
    // Callee CALLEE_RIP (0x11000):
    //   0..2:   a8 01          test al, 1
    //   2..4:   74 08          jz +8 -> 0x1100c (CAL_ALT_RIP)
    //   4..11:  48 c7 06 00 00 00 00  mov qword ptr [rsi], 0  (writes region 1)
    //   11..12: c3             ret (primary exit)
    //   12..13: c3             ret (alt exit, untouched region 1)
    let mut code = [0x90u8; 0x1020];
    let root_bytes: [u8; 33] = [
        0x48, 0x89, 0x06, 0x48, 0x89, 0x46, 0x08, 0xe8, 0xf4, 0x0f, 0x00, 0x00, 0xa8, 0x01, 0x74,
        0x02, 0xeb, 0xfe, 0x48, 0x8b, 0x1e, 0x48, 0x89, 0x1f, 0x48, 0x8b, 0x5e, 0x08, 0x48, 0x89,
        0x1f, 0xeb, 0xf1,
    ];
    let cal_bytes: [u8; 13] = [
        0xa8, 0x01, 0x74, 0x08, 0x48, 0xc7, 0x06, 0x00, 0x00, 0x00, 0x00, 0xc3, 0xc3,
    ];
    code[0..root_bytes.len()].copy_from_slice(&root_bytes);
    code[0x1000..0x1000 + cal_bytes.len()].copy_from_slice(&cal_bytes);

    let mk_mc = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };

    // Callee nodes:
    //   0: Var(0) (ret_addr = FALLTHROUGH), 1: Var(1) (stack_base), 2: Const(8),
    //   3: Var(2) (buf_base), 4: Const(128), 5: Var(3) (public rax arg),
    //   6: Const(1), 7: Const(0), 8: stack_base + 8,
    //   9: AluFlag(Test W8, 5, 6, Zf), 10: CondCode(0x4, Zf=Sym(9))
    let cal_fn_nodes = [
        SymNode::Var(0),
        SymNode::Var(1),
        SymNode::Const(8),
        SymNode::Var(2),
        SymNode::Const(BUF_LEN),
        SymNode::Var(3),
        SymNode::Const(1),
        SymNode::Const(0),
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 5,
            b: 6,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        },
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(9),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        },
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
    let cal_psteps = premise_steps(&cal_preconds);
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
            len_node: 4,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let mut cal_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_entry_regs, 0, 5); // RAX = Var(3) (public)
    set_reg_w64(&mut cal_entry_regs, 4, 1); // RSP
    set_reg_w64(&mut cal_entry_regs, 6, 3); // RSI = buf_base
    for i in 56..64 {
        cal_entry_regs[i] = AbsByte::Param(i as u8);
    }
    let cal_flags = SymFlags {
        if_flag: AbsFlag::Const(false),
        ..default_sym_flags()
    };
    let cal_entry_core = SymCoreState {
        regs: cal_entry_regs,
        flags: cal_flags,
        rip: CALLEE_RIP,
    };
    let cal_b_flags = SymFlags {
        zf: AbsFlag::Sym(9),
        cf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        af: AbsFlag::Secret,
    };
    let mut cal_exit_regs_pri = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_exit_regs_pri, 0, 6); // RAX = Const(1)
    set_reg_w64(&mut cal_exit_regs_pri, 4, 8); // RSP + 8
    cal_exit_regs_pri[48..64].copy_from_slice(&cal_entry_regs[48..64]);
    let cal_exit_core = SymCoreState {
        regs: cal_exit_regs_pri,
        flags: cal_b_flags,
        rip: 0,
    };
    let mut cal_exit_regs_alt = cal_exit_regs_pri;
    set_reg_w64(&mut cal_exit_regs_alt, 0, 7); // RAX = Const(0)
    let cal_alt_exit = AltExitSpec {
        postconditions: &[],
        exit_core: SymCoreState {
            regs: cal_exit_regs_alt,
            flags: cal_b_flags,
            rip: 0,
        },
        exit_overrides: &[],
    };
    let cal_ret_mem = mk_mc(0, 1, 0, 1);
    let mut cal_h_test = empty_hint();
    cal_h_test.op1_pub = Some(PubOpHint {
        node: 5,
        eq_step: None,
    });
    cal_h_test.op2_pub = Some(PubOpHint {
        node: 6,
        eq_step: None,
    });
    cal_h_test.flag_nodes[3] = Some(9);
    let cal_hyp_srcs: [Option<u16>; 3] = [Some(0), Some(1), Some(2)];
    let cal_assum_proofs: [u16; 3] = [0, 1, 2];
    let cal_nm: [u16; 11] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    let cal_edge_b1 = EdgeCert {
        target_block: 1,
        var_subst: &[0, 1, 3, 5],
        node_map: &cal_nm,
        edge_hyps: &cal_preconds,
        edge_hyp_sources: &cal_hyp_srcs,
        edge_steps: &cal_psteps,
        assumption_proofs: &cal_assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let cal_edge_b2 = EdgeCert {
        target_block: 2,
        ..cal_edge_b1
    };
    let cal_b0 = BlockCert {
        num_vars: 4,
        num_entry_vars: 4,
        num_entry_assumptions: cal_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: cal_fn_nodes.len() as u16,
        nodes: &cal_fn_nodes,
        assumptions: &cal_preconds,
        entry_core: cal_entry_core,
        entry_overrides: &[],
        steps: &cal_psteps,
        inst_hints: &[cal_h_test],
        term: BlockTermCert::Jcc {
            cond_node: Some(10),
            flag_eq_step: None,
            taken_edge: Some(cal_edge_b2),
            not_taken_edge: Some(cal_edge_b1),
        },
    };
    let mut cal_h_st = empty_hint();
    cal_h_st.mem_dst = Some(mk_mc(1, 3, 0, 3));
    let mut cal_b1_regs = cal_entry_regs;
    set_reg_w64(&mut cal_b1_regs, 0, 6); // RAX = Const(1) after write branch sets return flag
    //Wait: keep RAX=5 in b1_regs matching cal_edge_b1, or simply load Const(1) via alt check:
    //Use CAL_WRITE_RIP writes `[rsi]` then we use RAX=Const(1) only if b1 sets or wait: test instruction didn't modify RAX, so keep RAX=5 and set exit_core's RAX=5!
    cal_b1_regs = cal_entry_regs;
    let cal_exit_core = SymCoreState {
        regs: {
            let mut r = cal_exit_regs_pri;
            set_reg_w64(&mut r, 0, 5);
            r
        },
        flags: cal_b_flags,
        rip: 0,
    };
    let mk_cal_ret = |use_alt_exit: bool| BlockTermCert::Ret {
        use_alt_exit,
        rsp_hint: PubOpHint {
            node: 1,
            eq_step: None,
        },
        ret_mem: cal_ret_mem,
        ret_val_eq_step: None,
        new_rsp_raw_node: 8,
        new_rsp_node: 8,
        new_rsp_eq_step: None,
        exit_extra_var_subst: &[],
        exit_extra_node_map: &[],
        exit_postcond_proofs: &[],
        exit_reg_eq_steps: &reg_eq,
        exit_flag_eq_steps: [None; 8],
        exit_ov_eq_steps: &[],
    };
    let cal_b1 = BlockCert {
        num_vars: 4,
        num_entry_vars: 4,
        num_entry_assumptions: cal_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: cal_fn_nodes.len() as u16,
        nodes: &cal_fn_nodes,
        assumptions: &cal_preconds,
        entry_core: SymCoreState {
            regs: cal_b1_regs,
            flags: cal_b_flags,
            rip: CAL_WRITE_RIP,
        },
        entry_overrides: &[],
        steps: &cal_psteps,
        inst_hints: &[cal_h_st],
        term: mk_cal_ret(false),
    };
    let cal_b2 = BlockCert {
        num_vars: 4,
        num_entry_vars: 4,
        num_entry_assumptions: cal_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: cal_fn_nodes.len() as u16,
        nodes: &cal_fn_nodes,
        assumptions: &cal_preconds,
        entry_core: SymCoreState {
            regs: cal_entry_regs,
            flags: cal_b_flags,
            rip: CAL_ALT_RIP,
        },
        entry_overrides: &[],
        steps: &cal_psteps,
        inst_hints: &[],
        term: mk_cal_ret(true),
    };
    let cal_alt_exit = AltExitSpec {
        postconditions: &[],
        exit_core: cal_exit_core,
        exit_overrides: &[],
    };
    let m3_nop_inst = M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: None,
        secret_store_survive: &[],
    };
    let m3_empty_block = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let m3_cal_b0 = M3BlockCert {
        entry_untouched_regions: 1u64 << 1,
        inst_certs: &[m3_nop_inst],
        ..m3_empty_block
    };
    let m3_cal_b1 = M3BlockCert {
        entry_untouched_regions: 1u64 << 1,
        inst_certs: &[m3_nop_inst],
        ..m3_empty_block
    };
    let m3_cal_b2 = M3BlockCert {
        entry_untouched_regions: 1u64 << 1,
        ..m3_empty_block
    };
    let cal_func = FuncCert {
        entry_rip: CALLEE_RIP,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 4,
        num_exit_vars: 4,
        entry_func_node_len: cal_fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &cal_fn_nodes,
        preconditions: &cal_preconds,
        precond_steps: &cal_psteps,
        postconditions: &[],
        regions: &cal_regions,
        region_invs: &[],
        entry_core: cal_entry_core,
        entry_overrides: &[],
        exit_core: cal_exit_core,
        exit_overrides: &[],
        alt_exit: Some(cal_alt_exit),
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[cal_b0, cal_b1, cal_b2],
    };
    let m3_cal_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 1u64 << 1,
        blocks: &[m3_cal_b0, m3_cal_b1, m3_cal_b2],
    };

    // Root nodes:
    //   0: SENTINEL_RIP, 1: STACK_BASE, 2: STACK_LEN, 3: Var(0) (BUF_BASE), 4: Const(BUF_LEN=128),
    //   5: Var(1) (SINK_BASE), 6: RSP0 (STACK_BASE + 128), 7: FALLTHROUGH,
    //   8: Const(8), 9: Const(120), 10: Const(0), 11: Const(16), 12: Var(2) (public rax),
    //   13: BUF_BASE + 8, 14: RSP0 - 8 (raw), 15: STACK_BASE + 120 (sub_base),
    //   16: (STACK_BASE + 120) + 8, 17: Const(1)
    let root_fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Var(0),              // 3: BUF_BASE
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Var(1),              // 5: SINK_BASE
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 6: RSP0
        SymNode::Const(FALLTHROUGH),  // 7
        SymNode::Const(8),            // 8
        SymNode::Const(120),          // 9
        SymNode::Const(0),            // 10
        SymNode::Const(16),           // 11
        SymNode::Var(2),              // 12: public rax
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 13: BUF_BASE + 8
        SymNode::AddrVal {
            base: Some(6),
            index: None,
            scale: 1,
            disp: (-8i64) as u64,
            mask: u64::MAX,
        }, // 14
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 120,
            mask: u64::MAX,
        }, // 15
        SymNode::AddrVal {
            base: Some(15),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 16
        SymNode::Const(1),            // 17
    ];
    // Extra root nodes for sub-stack proofs and Test/CondCode:
    //   18: AluVal(Add W64, 9, 8) = 128, 19: Const(128),
    //   20: AluFlag(Test W8, 12, 17, Zf) (cal node 9), 21: CondCode(cc=0x4, zf=Sym(20)) (cal node 10),
    //   22: AluFlag(Test W8, 17, 17, Zf) (b1), 23: CondCode(cc=0x4, zf=Sym(22)) (b1),
    //   24: Var(3) (b4 fresh load of [rsi+8] via PubMemRange)
    let mut root_b4_nodes = [SymNode::Const(0); 25];
    root_b4_nodes[..18].copy_from_slice(&root_fn_nodes);
    root_b4_nodes[18] = SymNode::AluVal {
        bin_op: AluOp::Add,
        w: Width::W64,
        a: 9,
        b: 8,
        cf_in: AbsFlagPub::Const(false),
    };
    root_b4_nodes[19] = SymNode::Const(128);
    root_b4_nodes[20] = SymNode::AluFlag {
        bin_op: AluOp::Test,
        w: Width::W8,
        a: 12,
        b: 17,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    };
    root_b4_nodes[21] = SymNode::CondCode {
        cc: 0x4,
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        zf: AbsFlag::Sym(20),
        sf: AbsFlag::Secret,
        of: AbsFlag::Const(false),
    };
    root_b4_nodes[22] = SymNode::AluFlag {
        bin_op: AluOp::Test,
        w: Width::W8,
        a: 17,
        b: 17,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    };
    root_b4_nodes[23] = SymNode::CondCode {
        cc: 0x4,
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        zf: AbsFlag::Sym(22),
        sf: AbsFlag::Secret,
        of: AbsFlag::Const(false),
    };
    root_b4_nodes[24] = SymNode::Var(3);
    let root_fn_nodes2: [SymNode; 22] = core::array::from_fn(|i| root_b4_nodes[i]);
    let root_b1_nodes: [SymNode; 24] = core::array::from_fn(|i| root_b4_nodes[i]);

    let root_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let root_psteps = premise_steps(&root_preconds);
    let root_b0_steps = [
        root_psteps[0],
        root_psteps[1],
        root_psteps[2],
        root_psteps[3],
        root_psteps[4],
        root_psteps[5],
        VerifiedStep {
            out: Constraint::Eq { a: 14, b: 15 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 6
        VerifiedStep {
            out: Constraint::Eq { a: 16, b: 6 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 7
        VerifiedStep {
            out: Constraint::Eq { a: 18, b: 19 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 8: 120+8 == 128
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 9, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 9
        VerifiedStep {
            out: Constraint::Ule { a: 18, b: 2 },
            rule: ProofRule::EvalConst {
                eq1: Some(8),
                eq2: None,
                eq3: None,
            },
        }, // 10: 128 <= 0x1000
        VerifiedStep {
            out: Constraint::Ult { a: 10, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 11: 0 < 8
        VerifiedStep {
            out: Constraint::RegionValid { base: 15, len: 8 },
            rule: ProofRule::OverflowAndRegion {
                p1: 0,
                p2: Some(9),
                p3: Some(10),
                p4: Some(11),
            },
        }, // 12
        VerifiedStep {
            out: Constraint::Eq { a: 15, b: 15 },
            rule: ProofRule::EqRefl,
        }, // 13
        VerifiedStep {
            out: Constraint::Disjoint {
                b1: 15,
                l1: 8,
                b2: 3,
                l2: 4,
            },
            rule: ProofRule::DisjointRule {
                p1: 3,
                p2: Some(0),
                p3: Some(13),
                p4: Some(9),
                p5: Some(10),
            },
        }, // 14
        VerifiedStep {
            out: Constraint::Ule { a: 11, b: 4 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 15: 16 <= 128
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 8, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 16: 8 + 8 = 16
    ];
    let root_b1_steps = [
        root_psteps[0],
        root_psteps[1],
        root_psteps[2],
        root_psteps[3],
        root_psteps[4],
        root_psteps[5],
        VerifiedStep {
            out: Constraint::FlagEq {
                flag_node: 22,
                val: false,
            },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 6
        VerifiedStep {
            out: Constraint::FlagEq {
                flag_node: 23,
                val: false,
            },
            rule: ProofRule::EvalConst {
                eq1: Some(6),
                eq2: None,
                eq3: None,
            },
        }, // 7
    ];
    let root_b4_steps = [
        root_psteps[0],
        root_psteps[1],
        root_psteps[2],
        root_psteps[3],
        root_psteps[4],
        root_psteps[5],
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 8, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 6
    ];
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::Secret,
            is_sink: true,
            is_dma: false,
        },
    ];
    let mut root_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut root_regs, 0, 12); // RAX = Var(2)
    set_reg_w64(&mut root_regs, 4, 6); // RSP = STACK_BASE + 128
    set_reg_w64(&mut root_regs, 6, 3); // RSI = BUF_BASE
    set_reg_w64(&mut root_regs, 7, 5); // RDI = SINK_BASE
    let root_entry_core = SymCoreState {
        regs: root_regs,
        flags: cal_flags,
        rip: CODE_BASE,
    };
    let mut h_st0 = empty_hint();
    h_st0.mem_dst = Some(mk_mc(1, 3, 0, 3));
    let mut h_st8 = empty_hint();
    h_st8.mem_dst = Some(mk_mc(1, 3, 8, 13));
    let push_mem = MemAccessCert {
        base_node: Some(1),
        raw_addr_node: 15,
        addr_node: 15,
        addr_eq_step: None,
        const_off: Some(120),
        off_add_node: 15,
        ..mk_mc(0, 1, 120, 15)
    };
    let root_hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let root_assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let root_nm22: [u16; 22] = core::array::from_fn(|i| i as u16);

    let mut ov_b2 = [TrackedMemByte {
        region_idx: 1,
        off: 0,
        val: AbsByte::Secret,
    }; 8];
    for k in 0..8 {
        ov_b2[k] = TrackedMemByte {
            region_idx: 1,
            off: k as u32,
            val: root_regs[k],
        };
    }
    let b2_prs = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 8,
    }];
    let mut cal_exit_regs_1 = [AbsByte::Secret; 128];
    set_reg_w64(&mut cal_exit_regs_1, 0, 6); // Const(1)
    set_reg_w64(&mut cal_exit_regs_1, 4, 8); // RSP + 8
    cal_exit_regs_1[48..64].copy_from_slice(&cal_entry_regs[48..64]);
    let cal_exit_core1 = SymCoreState {
        regs: cal_exit_regs_1,
        flags: cal_b_flags,
        rip: 0,
    };
    let mut cal_exit_regs_0 = cal_exit_regs_1;
    set_reg_w64(&mut cal_exit_regs_0, 0, 7); // Const(0)
    let cal_alt_exit0 = AltExitSpec {
        postconditions: &[],
        exit_core: SymCoreState {
            regs: cal_exit_regs_0,
            flags: cal_b_flags,
            rip: 0,
        },
        exit_overrides: &[],
    };
    let cal_bytes2: [u8; 27] = [
        0xa8, 0x01, 0x74, 0x0f, 0x48, 0xc7, 0x06, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0xc0, 0x01,
        0x00, 0x00, 0x00, 0xc3, 0x48, 0xc7, 0xc0, 0x00, 0x00, 0x00, 0x00, 0xc3,
    ];
    code[0x1000..0x1000 + cal_bytes2.len()].copy_from_slice(&cal_bytes2);
    let cal_alt_rip2 = CALLEE_RIP + 19;
    let cal_b1_2 = BlockCert {
        inst_hints: &[cal_h_st, empty_hint()],
        ..cal_b1
    };
    let cal_b2_2 = BlockCert {
        entry_core: SymCoreState {
            regs: cal_entry_regs,
            flags: cal_b_flags,
            rip: cal_alt_rip2,
        },
        inst_hints: &[empty_hint()],
        ..cal_b2
    };
    let cal_func2 = FuncCert {
        exit_core: cal_exit_core1,
        alt_exit: Some(cal_alt_exit0),
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[cal_b0, cal_b1_2, cal_b2_2],
        ..cal_func
    };
    let m3_cal_func2 = M3FuncCert {
        blocks: &[
            m3_cal_b0,
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                inst_certs: &[m3_nop_inst, m3_nop_inst],
                ..m3_empty_block
            },
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                inst_certs: &[m3_nop_inst],
                ..m3_empty_block
            },
        ],
        ..m3_cal_func
    };

    let _ = &root_b1_nodes;
    let cal_binds = [
        CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(120),
            sub_off_node: None,
            sub_base_add_node: 15,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
        CalleeRegionBind {
            caller_region_idx: 1,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: 3,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
    ];
    let mut ret_reg_eq = [None; 128];
    for k in 32..40 {
        ret_reg_eq[k] = Some(7);
    }
    let ret_edge_pri = EdgeCert {
        target_block: 1,
        var_subst: &[3, 5, 12],
        node_map: &root_nm22,
        edge_hyps: &root_preconds,
        edge_hyp_sources: &root_hyp_srcs,
        edge_steps: &root_b0_steps,
        assumption_proofs: &root_assum_proofs,
        reg_eq_steps: &ret_reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let alt_ret_edge = EdgeCert {
        target_block: 2,
        ov_eq_steps: &[None; 8],
        ..ret_edge_pri
    };
    let pr_map_b0_alt = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 11,
        dst_end_no_ovf_step: None,
        src_end_node: 11,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let pr_map_b4 = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 11,
        dst_end_no_ovf_step: None,
        src_end_node: 11,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let call_cert_ok = CallCert {
        callee_idx: 1,
        rsp_hint: PubOpHint {
            node: 6,
            eq_step: None,
        },
        new_rsp_raw_node: 14,
        new_rsp_node: 15,
        new_rsp_eq_step: Some(6),
        push_mem,
        ret_addr_const_node: 7,
        ret_addr_eq_step: None,
        callee_var_subst: &[7, 15, 3, 12],
        callee_node_map: &[7, 15, 8, 3, 4, 12, 17, 10, 16, 20, 21],
        callee_precond_proofs: &[12, 1, 14],
        entry_reg_eq_steps: &reg_eq,
        entry_flag_eq_steps: [None; 8],
        entry_ov_eq_steps: &[],
        region_binds: &cal_binds,
        exit_mem_transfers: &[],
        callee_exit_var_nodes: &[],
        callee_exit_node_map: &[],
        ret_edge: ret_edge_pri,
        alt_ret: Some(AltCallRet {
            exit_mem_transfers: &[],
            callee_exit_var_nodes: &[],
            callee_exit_node_map: &[],
            ret_edge: alt_ret_edge,
        }),
    };
    let reg_pub_binds_2: [Option<M3CallRangeBind>; 2] = [None, None];
    let m3_call_ok = M3CallCert {
        pre_releases: &[],
        region_pub_binds: &reg_pub_binds_2,
        entry_range_binds: &[],
        exit_range_transfers: &[],
        ret_edge_ranges: &[],
        post_call_pub_range_ops: &[],
        alt_exit_range_transfers: &[],
        alt_ret_edge_ranges: &pr_map_b0_alt,
        alt_post_call_pub_range_ops: &[],
    };
    let m3_b0_st8 = M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: Some(PubRangeWriteCert {
            mode: PubRangeWriteMode::Create,
            target_range_idx: 0,
            new_off_node: 8,
            new_len_node: 8,
            write_off_node: 8,
            write_len_node: 8,
            write_end_node: 11,
            write_end_no_ovf_step: Some(16),
            old_end_node: 0,
            old_end_no_ovf_step: None,
            new_end_node: 11,
            new_end_no_ovf_step: Some(16),
            lo_ule_step: None,
            mid_ule_step: None,
            hi_ule_step: Some(15),
        }),
        secret_store_survive: &[],
    };
    let root_b0 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: root_fn_nodes2.len() as u16,
        nodes: &root_fn_nodes2,
        assumptions: &root_preconds,
        entry_core: root_entry_core,
        entry_overrides: &[],
        steps: &root_b0_steps,
        inst_hints: &[h_st0, h_st8],
        term: BlockTermCert::Call(call_cert_ok),
    };
    let m3_root_b0 = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[m3_nop_inst, m3_b0_st8],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: Some(m3_call_ok),
        exit_ranges: &[],
    };

    // root_b1 (primary ret at FALLTHROUGH, RAX = Const(1)) -> root_b3 (SPIN_RIP)
    let root_ret_flags = SymFlags {
        zf: AbsFlag::Sym(20),
        ..cal_b_flags
    };
    let mut root_b1_regs = root_regs;
    set_reg_w64(&mut root_b1_regs, 0, 17);
    let mut h_b1_test = empty_hint();
    h_b1_test.op1_pub = Some(PubOpHint {
        node: 17,
        eq_step: None,
    });
    h_b1_test.op2_pub = Some(PubOpHint {
        node: 17,
        eq_step: None,
    });
    h_b1_test.flag_nodes[3] = Some(22);
    let edge_b1_spin = EdgeCert {
        target_block: 3,
        var_subst: &[3, 5, 12],
        node_map: &root_nm22,
        edge_hyps: &root_preconds,
        edge_hyp_sources: &root_hyp_srcs,
        edge_steps: &root_psteps,
        assumption_proofs: &root_assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let root_b1 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: root_fn_nodes2.len() as u16,
        nodes: &root_b1_nodes,
        assumptions: &root_preconds,
        entry_core: SymCoreState {
            regs: root_b1_regs,
            flags: root_ret_flags,
            rip: FALLTHROUGH,
        },
        entry_overrides: &[],
        steps: &root_b1_steps,
        inst_hints: &[h_b1_test],
        term: BlockTermCert::Jcc {
            cond_node: Some(23),
            flag_eq_step: Some(7),
            taken_edge: None,
            not_taken_edge: Some(edge_b1_spin),
        },
    };
    let m3_root_b1 = M3BlockCert {
        inst_certs: &[m3_nop_inst],
        ..m3_empty_block
    };

    // root_b2 (alt ret at FALLTHROUGH, RAX = Const(0), ov_b2 + b2_prs preserved!) -> root_b4 (ALT_READ_RIP)
    let mut root_b2_nodes = root_b1_nodes;
    root_b2_nodes[22] = SymNode::AluFlag {
        bin_op: AluOp::Test,
        w: Width::W8,
        a: 10,
        b: 17,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    };
    root_b2_nodes[23] = SymNode::CondCode {
        cc: 0x4,
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        zf: AbsFlag::Sym(22),
        sf: AbsFlag::Secret,
        of: AbsFlag::Const(false),
    };
    let mut root_b2_steps = root_b1_steps;
    root_b2_steps[6] = VerifiedStep {
        out: Constraint::FlagEq {
            flag_node: 22,
            val: true,
        },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    };
    root_b2_steps[7] = VerifiedStep {
        out: Constraint::FlagEq {
            flag_node: 23,
            val: true,
        },
        rule: ProofRule::EvalConst {
            eq1: Some(6),
            eq2: None,
            eq3: None,
        },
    };
    let mut h_b2_test = empty_hint();
    h_b2_test.op1_pub = Some(PubOpHint {
        node: 10,
        eq_step: None,
    });
    h_b2_test.op2_pub = Some(PubOpHint {
        node: 17,
        eq_step: None,
    });
    h_b2_test.flag_nodes[3] = Some(22);
    let mut root_b2_regs = root_regs;
    set_reg_w64(&mut root_b2_regs, 0, 10);
    let edge_b2_alt_read = EdgeCert {
        target_block: 4,
        var_subst: &[3, 5, 12],
        node_map: &root_nm22,
        edge_hyps: &root_preconds,
        edge_hyp_sources: &root_hyp_srcs,
        edge_steps: &root_psteps,
        assumption_proofs: &root_assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[None; 8],
    };
    let root_b2 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: root_fn_nodes2.len() as u16,
        nodes: &root_b2_nodes,
        assumptions: &root_preconds,
        entry_core: SymCoreState {
            regs: root_b2_regs,
            flags: root_ret_flags,
            rip: FALLTHROUGH,
        },
        entry_overrides: &ov_b2,
        steps: &root_b2_steps,
        inst_hints: &[h_b2_test],
        term: BlockTermCert::Jcc {
            cond_node: Some(23),
            flag_eq_step: Some(7),
            taken_edge: Some(edge_b2_alt_read),
            not_taken_edge: None,
        },
    };
    let m3_root_b2 = M3BlockCert {
        entry_pub_ranges: &b2_prs,
        inst_certs: &[m3_nop_inst],
        edge_ranges: &pr_map_b0_alt,
        ..m3_empty_block
    };

    // root_b3 (SPIN_RIP)
    let b2_zf_true_flags = SymFlags {
        zf: AbsFlag::Secret,
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let b1_post_test_flags = SymFlags {
        zf: AbsFlag::Secret,
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let root_b3 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: root_fn_nodes2.len() as u16,
        nodes: &root_fn_nodes2,
        assumptions: &root_preconds,
        entry_core: SymCoreState {
            regs: root_b1_regs,
            flags: b1_post_test_flags,
            rip: SPIN_RIP,
        },
        entry_overrides: &[],
        steps: &root_psteps,
        inst_hints: &[],
        term: BlockTermCert::Jmp { edge: edge_b1_spin },
    };
    let m3_root_b3 = m3_empty_block;

    // root_b4 (ALT_READ_RIP): loads [rsi] via ov_b2 and [rsi+8] via PubMemRange, stores both to SINK!
    let mut h_b4_ld0 = empty_hint();
    h_b4_ld0.mem_src = Some(mk_mc(1, 3, 0, 3));
    let mut h_b4_st0 = empty_hint();
    h_b4_st0.mem_dst = Some(mk_mc(2, 5, 0, 5));
    let mut h_b4_ld8 = empty_hint();
    h_b4_ld8.mem_src = Some(MemAccessCert {
        load_pub_node: Some(24),
        ..mk_mc(1, 3, 8, 13)
    });
    let edge_b4_self = EdgeCert {
        target_block: 4,
        var_subst: &[3, 5, 12],
        node_map: &root_nm22,
        edge_hyps: &root_preconds,
        edge_hyp_sources: &root_hyp_srcs,
        edge_steps: &root_b4_steps,
        assumption_proofs: &root_assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[None; 8],
    };
    let root_b4 = BlockCert {
        num_vars: 4,
        num_entry_vars: 3,
        num_entry_assumptions: root_preconds.len() as u16,
        fresh_vars: &[FreshVarDecl::Unconstrained],
        entry_node_len: root_fn_nodes2.len() as u16,
        nodes: &root_b4_nodes,
        assumptions: &root_preconds,
        entry_core: SymCoreState {
            regs: root_b2_regs,
            flags: b2_zf_true_flags,
            rip: ALT_READ_RIP,
        },
        entry_overrides: &ov_b2,
        steps: &root_b4_steps,
        inst_hints: &[h_b4_ld0, h_b4_st0, h_b4_ld8, h_b4_st0],
        term: BlockTermCert::Jmp { edge: edge_b4_self },
    };
    let m3_b4_ld8 = M3InstCert {
        releases: &[],
        pub_range_load: Some(PubRangeAccessCert {
            pub_range_idx: 0,
            lo_ule_step: None,
            access_end_node: 11,
            access_end_no_ovf_step: None,
            range_end_node: 11,
            range_end_no_ovf_step: None,
            hi_ule_step: None,
        }),
        pub_range_write: None,
        secret_store_survive: &[],
    };
    let m3_root_b4 = M3BlockCert {
        entry_pub_ranges: &b2_prs,
        inst_certs: &[m3_nop_inst, m3_nop_inst, m3_b4_ld8, m3_nop_inst],
        edge_ranges: &pr_map_b4,
        ..m3_empty_block
    };

    let root_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: root_fn_nodes2.len() as u16,
        ret_addr_node: 0,
        func_nodes: &root_fn_nodes2,
        preconditions: &root_preconds,
        precond_steps: &root_psteps,
        postconditions: &[],
        regions: &root_regions,
        region_invs: &[],
        entry_core: root_entry_core,
        entry_overrides: &[],
        exit_core: root_entry_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[root_b0, root_b1, root_b2, root_b3, root_b4],
    };
    let m3_root_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &[m3_root_b0, m3_root_b1, m3_root_b2, m3_root_b3, m3_root_b4],
    };
    let layout = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 3,
        func_nodes: &root_fn_nodes2,
        preconditions: &root_preconds,
        regions: &root_regions,
        region_invs: &[],
        entry_core: root_entry_core,
        entry_overrides: &[],
    };

    // Positive 1: caller preserves both override [0..8] and PubMemRange [8..16) across callee's alt_exit.
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[root_func, cal_func2],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root_func, m3_cal_func2]),
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative: callee clears alt_exit_untouched_regions = 0 while caller assumes override + range survived -> REJECTED.
    let bad_cal_m3 = M3FuncCert {
        alt_exit_untouched_regions: 0,
        ..m3_cal_func2
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[root_func, cal_func2],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root_func, bad_cal_m3]),
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative: caller assumes overrides survived primary ret (which always passes 0u64) -> REJECTED.
    let bad_pri_ret_b1 = BlockCert {
        entry_overrides: &ov_b2,
        ..root_b1
    };
    let bad_pri_ret_edge = EdgeCert {
        ov_eq_steps: &[None; 8],
        ..ret_edge_pri
    };
    let bad_pri_root = FuncCert {
        blocks: &[
            BlockCert {
                term: BlockTermCert::Call(CallCert {
                    ret_edge: bad_pri_ret_edge,
                    ..call_cert_ok
                }),
                ..root_b0
            },
            bad_pri_ret_b1,
            root_b2,
            root_b3,
            root_b4,
        ],
        ..root_func
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[bad_pri_root, cal_func2],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root_func, m3_cal_func2]),
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 1: store to region 1 on one path reaching alt_exit (cal_b1 writes region 1 then uses alt_exit) -> REJECTED.
    let mut cal_b1_alt_regs = cal_b1_regs;
    set_reg_w64(&mut cal_b1_alt_regs, 0, 7); // Const(0), matches cal_alt_exit0 if tested alone
    let bad_cal_store_b1 = BlockCert {
        entry_core: SymCoreState {
            regs: cal_b1_alt_regs,
            ..cal_b1_2.entry_core
        },
        term: mk_cal_ret(true),
        ..cal_b1_2
    };
    let bad_cal_store_func = FuncCert {
        blocks: &[cal_b0, bad_cal_store_b1, cal_b2_2],
        ..cal_func2
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[root_func, bad_cal_store_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root_func, m3_cal_func2]),
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 3b: setting a DMA region bit in alt_exit_untouched_regions or entry_untouched_regions -> REJECTED.
    let dma_cal_regions = [
        cal_regions[0],
        MemRegionSpec {
            is_dma: true,
            ..cal_regions[1]
        },
    ];
    let bad_dma_cal = FuncCert {
        regions: &dma_cal_regions,
        ..cal_func2
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[root_func, bad_dma_cal],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root_func, m3_cal_func2]),
        },
        &layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
    let dma_root_regions = [
        root_regions[0],
        MemRegionSpec {
            is_dma: true,
            ..root_regions[1]
        },
        root_regions[2],
    ];
    let bad_dma_root_layout = SteadyStateLayoutExec {
        regions: &dma_root_regions,
        ..layout
    };
    let bad_dma_root = FuncCert {
        regions: &dma_root_regions,
        ..root_func
    };
    let bad_dma_m3_root = M3FuncCert {
        blocks: &[
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                ..m3_root_b0
            },
            m3_root_b1,
            m3_root_b2,
            m3_root_b3,
            m3_root_b4,
        ],
        ..m3_root_func
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[bad_dma_root, cal_func2],
            irq_cert_idx: None,
            m3_funcs: Some(&[bad_dma_m3_root, m3_cal_func2]),
        },
        &bad_dma_root_layout,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn test_m3_alt_exit_untouched_regions_transitive_and_rep() {
    use crate::symbolic::bundle::SteadyStateLayoutExec;
    use crate::symbolic::cert::RepCert;
    use crate::symbolic::cert::{M3BlockCert, M3FuncCert};
    use crate::symbolic::theorems::secrecy::check_m3_bundle;
    // Negative 3a (`RepStos` writing region 1): standalone 1-function RepStos cert
    // trying to claim `entry_untouched_regions = 1 << 1` on post-rep block -> REJECTED.
    const CODE_BASE: u64 = 0x1_0000;
    const RDATA_BASE: u64 = 0x2_0000;
    const STACK_TOP: u64 = 0x10_1000;
    const STACK_BASE: u64 = 0x10_0000;
    const STACK_LEN: u64 = 0x1000;
    const BUF_LEN: u64 = 128;
    const SENTINEL_RIP: u64 = 0x9_0000;
    let rdata = [0u8; 16];
    let reg_eq = [None; 128];

    // Code:
    //   0..2: f3 aa   rep stosb  (writes [rdi], rcx bytes, DF=0)
    //   2..4: eb fe   jmp -2 -> CODE_BASE + 2
    let mut code = [0x90u8; 16];
    code[0..4].copy_from_slice(&[0xf3, 0xaa, 0xeb, 0xfe]);

    // Nodes:
    //   0: SENTINEL_RIP, 1: STACK_BASE, 2: STACK_LEN, 3: Var(0) (BUF_BASE),
    //   4: Const(BUF_LEN=128), 5: RSP0 (STACK_BASE+128), 6: Const(0), 7: Const(1),
    //   8: FALLTHROUGH (CODE_BASE+2), 9: Var(0) - 1? no: Var(0)+1 (new_rdi_raw = Add(3,7)),
    //   10: Const(0)+(-1) = ... better: use RepStos count = Const(8) (node 10),
    //   new_rcx_raw = Sub/Add(10, -1), new_rcx = Const(7) (node 11),
    //   new_rdi = Add(3, 7) (node 9), Var(1) SINK at node 12!
    let fn_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Var(0),              // 3: BUF_BASE
        SymNode::Const(BUF_LEN),      // 4: 128
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 5: RSP0
        SymNode::Const(0),            // 6: Const(0)
        SymNode::Const(1),            // 7: Const(1)
        SymNode::Const(8),            // 8: Const(8)
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 3,
            b: 7,
            cf_in: AbsFlagPub::Const(false),
        }, // 9: new_rdi (BUF_BASE + 1)
        SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: 7,
            b: 7,
            cf_in: AbsFlagPub::Const(false),
        }, // 10: new_rcx_raw (1 - 1)
        SymNode::Const(7),            // 11: Const(7)
        SymNode::Const(u64::MAX),     // 12: Const(-1)
        SymNode::Var(1),              // 13: SINK_BASE
    ];
    let preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 13, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 13,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 13,
            l2: 4,
        },
    ];
    let psteps = premise_steps(&preconds);
    let b0_steps = [
        psteps[0],
        psteps[1],
        psteps[2],
        psteps[3],
        psteps[4],
        psteps[5],
        VerifiedStep {
            out: Constraint::Eq { a: 10, b: 6 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 6: 1 + (-1) == 0
        VerifiedStep {
            out: Constraint::Ult { a: 6, b: 4 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 7: 0 < 128
        VerifiedStep {
            out: Constraint::Ule { a: 7, b: 4 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 8: 1 <= 128
        VerifiedStep {
            out: Constraint::Ne { a: 7, b: 6 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 9: 1 != 0
        VerifiedStep {
            out: Constraint::Eq { a: 9, b: 9 },
            rule: ProofRule::EqRefl,
        }, // 10
    ];
    let regions = [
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 13,
            len_node: 4,
            default_class: RegionDefault::Secret,
            is_sink: true,
            is_dma: false,
        },
    ];
    let flags = SymFlags {
        if_flag: AbsFlag::Const(false),
        df: AbsFlag::Const(false),
        ..default_sym_flags()
    };
    let mut b0_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut b0_regs, 0, 6); // RAX = 0
    set_reg_w64(&mut b0_regs, 1, 7); // RCX = 1
    set_reg_w64(&mut b0_regs, 4, 5); // RSP0
    set_reg_w64(&mut b0_regs, 7, 3); // RDI = BUF_BASE
    let mut b1_regs = b0_regs;
    set_reg_w64(&mut b1_regs, 1, 6); // RCX = 0
    set_reg_w64(&mut b1_regs, 7, 9); // RDI = BUF_BASE + 1

    let hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let nm: [u16; 14] = core::array::from_fn(|i| i as u16);
    let edge_b0_to_b1 = EdgeCert {
        target_block: 1,
        var_subst: &[3, 13],
        node_map: &nm,
        edge_hyps: &preconds,
        edge_hyp_sources: &hyp_srcs,
        edge_steps: &b0_steps,
        assumption_proofs: &assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let edge_b1_to_b2 = EdgeCert {
        target_block: 2,
        edge_steps: &psteps,
        ..edge_b0_to_b1
    };
    let edge_b2_self = EdgeCert {
        target_block: 2,
        edge_steps: &psteps,
        ..edge_b0_to_b1
    };
    let dst_mc = MemAccessCert {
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
    };
    let rc_b0 = RepCert {
        rcx_hint: PubOpHint {
            node: 7,
            eq_step: None,
        },
        zero_node: 6,
        done_edge: None,
        body_hyps: &preconds,
        body_hyp_sources: &hyp_srcs,
        body_steps: &b0_steps,
        rsi_hint: None,
        rdi_hint: Some(PubOpHint {
            node: 3,
            eq_step: None,
        }),
        src_mem: None,
        dst_mem: Some(dst_mc),
        new_rsi_raw_node: 0,
        new_rsi_node: 0,
        new_rsi_eq_step: None,
        new_rdi_raw_node: 9,
        new_rdi_node: 9,
        new_rdi_eq_step: Some(10),
        new_rcx_raw_node: 10,
        new_rcx_node: 6,
        new_rcx_eq_step: Some(6),
        loop_edge: Some(edge_b0_to_b1),
    };
    let rc_b1 = RepCert {
        rcx_hint: PubOpHint {
            node: 6,
            eq_step: None,
        },
        zero_node: 6,
        done_edge: Some(edge_b1_to_b2),
        body_hyps: &preconds,
        body_hyp_sources: &hyp_srcs,
        body_steps: &psteps,
        rsi_hint: None,
        rdi_hint: None,
        src_mem: None,
        dst_mem: None,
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
    let rep_b0 = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &fn_nodes,
        assumptions: &preconds,
        entry_core: SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        },
        entry_overrides: &[],
        steps: &b0_steps,
        inst_hints: &[],
        term: BlockTermCert::Rep(rc_b0),
    };
    let rep_b1 = BlockCert {
        num_vars: 2,
        num_entry_vars: 2,
        num_entry_assumptions: preconds.len() as u16,
        fresh_vars: &[],
        entry_node_len: fn_nodes.len() as u16,
        nodes: &fn_nodes,
        assumptions: &preconds,
        entry_core: SymCoreState {
            regs: b1_regs,
            flags,
            rip: CODE_BASE,
        },
        entry_overrides: &[],
        steps: &psteps,
        inst_hints: &[],
        term: BlockTermCert::Rep(rc_b1),
    };
    let rep_b2 = BlockCert {
        entry_core: SymCoreState {
            regs: b1_regs,
            flags,
            rip: CODE_BASE + 2,
        },
        term: BlockTermCert::Jmp { edge: edge_b2_self },
        ..rep_b1
    };
    let m3_empty_blk = M3BlockCert {
        entry_pub_ranges: &[],
        entry_untouched_regions: 0,
        inst_certs: &[],
        term_releases: &[],
        term_pub_range_load: None,
        term_pub_range_write: None,
        term_rep_strided_copy: None,
        term_pub_range_ops: &[],
        edge_ranges: &[],
        edge2_ranges: &[],
        call_cert: None,
        exit_ranges: &[],
    };
    let rep_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 2,
        num_exit_vars: 2,
        entry_func_node_len: fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        precond_steps: &psteps,
        postconditions: &[],
        regions: &regions,
        region_invs: &[],
        entry_core: SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        },
        entry_overrides: &[],
        exit_core: SymCoreState {
            regs: b0_regs,
            flags,
            rip: 0,
        },
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[rep_b0, rep_b1, rep_b2],
    };
    let layout_rep = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 2,
        func_nodes: &fn_nodes,
        preconditions: &preconds,
        regions: &regions,
        region_invs: &[],
        entry_core: SymCoreState {
            regs: b0_regs,
            flags,
            rip: CODE_BASE,
        },
        entry_overrides: &[],
    };
    // Baseline (`entry_untouched_regions = 0` on rep_b1/rep_b2) PASSES.
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[rep_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                entry_pub_ranges: &[],
                exit_pub_ranges: &[],
                alt_exit_pub_ranges: &[],
                alt_exit_untouched_regions: 0,
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 1u64 << 1,
                        ..m3_empty_blk
                    },
                    m3_empty_blk,
                    m3_empty_blk,
                ],
            }]),
        },
        &layout_rep,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
    // Negative 3a: claiming `rep_b1.entry_untouched_regions = 1 << 1` after `RepStos` wrote region 1 -> REJECTED!
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[rep_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[M3FuncCert {
                entry_pub_ranges: &[],
                exit_pub_ranges: &[],
                alt_exit_pub_ranges: &[],
                alt_exit_untouched_regions: 0,
                blocks: &[
                    M3BlockCert {
                        entry_untouched_regions: 1u64 << 1,
                        ..m3_empty_blk
                    },
                    M3BlockCert {
                        entry_untouched_regions: 1u64 << 1,
                        ..m3_empty_blk
                    },
                    m3_empty_blk,
                ],
            }]),
        },
        &layout_rep,
        &[],
        &code,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // ------------------------------------------------------------------------
    // Positive 2 & Negative 2: transitive 3-function call `root -> mid -> leaf`
    // ------------------------------------------------------------------------
    use crate::symbolic::cert::{AltCallRet, AltExitSpec};
    use crate::symbolic::cert::{
        M3CallCert, M3CallRangeBind, M3EdgeRangeMap, M3InstCert, PubMemRange, PubRangeAccessCert,
        PubRangeWriteCert, PubRangeWriteMode,
    };
    const FALLTHROUGH: u64 = CODE_BASE + 12;
    const SPIN_RIP: u64 = CODE_BASE + 16;
    const ALT_READ_RIP: u64 = CODE_BASE + 18;
    const LEAF_RIP: u64 = 0x1_1000;
    const LEAF_WRITE_RIP: u64 = LEAF_RIP + 4;
    const LEAF_ALT_RIP: u64 = LEAF_RIP + 19;
    const MID_RIP: u64 = 0x1_2000;
    const MID_FALLTHROUGH: u64 = MID_RIP + 5;

    let mut code2 = [0x90u8; 0x2010];
    let root_bytes2: [u8; 33] = [
        0x48, 0x89, 0x06, 0x48, 0x89, 0x46, 0x08, 0xe8, 0xf4, 0x1f, 0x00, 0x00, 0xa8, 0x01, 0x74,
        0x02, 0xeb, 0xfe, 0x48, 0x8b, 0x1e, 0x48, 0x89, 0x1f, 0x48, 0x8b, 0x5e, 0x08, 0x48, 0x89,
        0x1f, 0xeb, 0xf1,
    ];
    let leaf_bytes: [u8; 27] = [
        0xa8, 0x01, 0x74, 0x0f, 0x48, 0xc7, 0x06, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0xc0, 0x01,
        0x00, 0x00, 0x00, 0xc3, 0x48, 0xc7, 0xc0, 0x00, 0x00, 0x00, 0x00, 0xc3,
    ];
    let mid_bytes: [u8; 6] = [0xe8, 0xfb, 0xef, 0xff, 0xff, 0xc3];
    code2[0..root_bytes2.len()].copy_from_slice(&root_bytes2);
    code2[0x1000..0x1000 + leaf_bytes.len()].copy_from_slice(&leaf_bytes);
    code2[0x2000..0x2000 + mid_bytes.len()].copy_from_slice(&mid_bytes);

    let mk_mc2 = |region_idx: u8, base: u16, const_off: u32, addr_node: u16| MemAccessCert {
        base_node: Some(base),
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
        load_pub_node: None,
        sub_range: None,
        stride_slot: None,
        inv_val_cert: None,
    };
    let m3_nop = M3InstCert {
        releases: &[],
        pub_range_load: None,
        pub_range_write: None,
        secret_store_survive: &[],
    };

    // --- Leaf function (idx 2, 0x11000) ---
    let leaf_fn_nodes = [
        SymNode::Var(0),         // 0: ret_addr
        SymNode::Var(1),         // 1: ret_base
        SymNode::Const(8),       // 2: 8
        SymNode::Var(2),         // 3: buf_base
        SymNode::Const(BUF_LEN), // 4: 128
        SymNode::Var(3),         // 5: pub_rax
        SymNode::Const(1),       // 6: 1
        SymNode::Const(0),       // 7: 0
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 8: ret_base + 8
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 5,
            b: 6,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        }, // 9
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(9),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        }, // 10
    ];
    let leaf_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
    ];
    let leaf_psteps = premise_steps(&leaf_preconds);
    let leaf_regions = [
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
    let mut leaf_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut leaf_entry_regs, 0, 5);
    set_reg_w64(&mut leaf_entry_regs, 4, 1);
    set_reg_w64(&mut leaf_entry_regs, 6, 3);
    for i in 56..64 {
        leaf_entry_regs[i] = AbsByte::Param(i as u8);
    }
    let leaf_b_flags = SymFlags {
        zf: AbsFlag::Sym(9),
        cf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        af: AbsFlag::Secret,
    };
    let mut leaf_exit_regs_1 = [AbsByte::Secret; 128];
    set_reg_w64(&mut leaf_exit_regs_1, 0, 6);
    set_reg_w64(&mut leaf_exit_regs_1, 4, 8);
    leaf_exit_regs_1[48..64].copy_from_slice(&leaf_entry_regs[48..64]);
    let mut leaf_exit_regs_0 = leaf_exit_regs_1;
    set_reg_w64(&mut leaf_exit_regs_0, 0, 7);
    let mut leaf_h_test = empty_hint();
    leaf_h_test.op1_pub = Some(PubOpHint {
        node: 5,
        eq_step: None,
    });
    leaf_h_test.op2_pub = Some(PubOpHint {
        node: 6,
        eq_step: None,
    });
    leaf_h_test.flag_nodes[3] = Some(9);
    let mut leaf_h_st = empty_hint();
    leaf_h_st.mem_dst = Some(mk_mc2(1, 3, 0, 3));
    let leaf_hyp_srcs: [Option<u16>; 3] = [Some(0), Some(1), Some(2)];
    let leaf_assum_proofs: [u16; 3] = [0, 1, 2];
    let leaf_nm: [u16; 11] = core::array::from_fn(|i| i as u16);
    let leaf_edge_b1 = EdgeCert {
        target_block: 1,
        var_subst: &[0, 1, 3, 5],
        node_map: &leaf_nm,
        edge_hyps: &leaf_preconds,
        edge_hyp_sources: &leaf_hyp_srcs,
        edge_steps: &leaf_psteps,
        assumption_proofs: &leaf_assum_proofs,
        reg_eq_steps: &reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let leaf_edge_b2 = EdgeCert {
        target_block: 2,
        ..leaf_edge_b1
    };
    let mk_leaf_ret = |use_alt_exit: bool| BlockTermCert::Ret {
        use_alt_exit,
        rsp_hint: PubOpHint {
            node: 1,
            eq_step: None,
        },
        ret_mem: mk_mc2(0, 1, 0, 1),
        ret_val_eq_step: None,
        new_rsp_raw_node: 8,
        new_rsp_node: 8,
        new_rsp_eq_step: None,
        exit_extra_var_subst: &[],
        exit_extra_node_map: &[],
        exit_postcond_proofs: &[],
        exit_reg_eq_steps: &reg_eq,
        exit_flag_eq_steps: [None; 8],
        exit_ov_eq_steps: &[],
    };
    let leaf_b0 = BlockCert {
        num_vars: 4,
        num_entry_vars: 4,
        num_entry_assumptions: 3,
        fresh_vars: &[],
        entry_node_len: leaf_fn_nodes.len() as u16,
        nodes: &leaf_fn_nodes,
        assumptions: &leaf_preconds,
        entry_core: SymCoreState {
            regs: leaf_entry_regs,
            flags,
            rip: LEAF_RIP,
        },
        entry_overrides: &[],
        steps: &leaf_psteps,
        inst_hints: &[leaf_h_test],
        term: BlockTermCert::Jcc {
            cond_node: Some(10),
            flag_eq_step: None,
            taken_edge: Some(leaf_edge_b2),
            not_taken_edge: Some(leaf_edge_b1),
        },
    };
    let leaf_b1 = BlockCert {
        entry_core: SymCoreState {
            regs: leaf_entry_regs,
            flags: leaf_b_flags,
            rip: LEAF_WRITE_RIP,
        },
        inst_hints: &[leaf_h_st, empty_hint()],
        term: mk_leaf_ret(false),
        ..leaf_b0
    };
    let leaf_b2 = BlockCert {
        entry_core: SymCoreState {
            regs: leaf_entry_regs,
            flags: leaf_b_flags,
            rip: LEAF_ALT_RIP,
        },
        inst_hints: &[empty_hint()],
        term: mk_leaf_ret(true),
        ..leaf_b0
    };
    let leaf_func = FuncCert {
        entry_rip: LEAF_RIP,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 4,
        num_exit_vars: 4,
        entry_func_node_len: leaf_fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &leaf_fn_nodes,
        preconditions: &leaf_preconds,
        precond_steps: &leaf_psteps,
        postconditions: &[],
        regions: &leaf_regions,
        region_invs: &[],
        entry_core: leaf_b0.entry_core,
        entry_overrides: &[],
        exit_core: SymCoreState {
            regs: leaf_exit_regs_1,
            flags: leaf_b_flags,
            rip: 0,
        },
        exit_overrides: &[],
        alt_exit: Some(AltExitSpec {
            postconditions: &[],
            exit_core: SymCoreState {
                regs: leaf_exit_regs_0,
                flags: leaf_b_flags,
                rip: 0,
            },
            exit_overrides: &[],
        }),
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[leaf_b0, leaf_b1, leaf_b2],
    };
    let m3_leaf_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 1u64 << 1,
        blocks: &[
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                inst_certs: &[m3_nop],
                ..m3_empty_blk
            },
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                inst_certs: &[m3_nop, m3_nop],
                ..m3_empty_blk
            },
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                inst_certs: &[m3_nop],
                ..m3_empty_blk
            },
        ],
    };

    // --- Mid function (idx 1, 0x12000): `call LEAF_RIP; ret` ---
    let mid_b0_nodes = [
        SymNode::Var(0),         // 0: mid_ret_addr
        SymNode::Var(1),         // 1: mid_ret_base (STACK_BASE + 120)
        SymNode::Const(8),       // 2: 8
        SymNode::Var(2),         // 3: buf_base
        SymNode::Const(BUF_LEN), // 4: 128
        SymNode::Var(3),         // 5: pub_rax
        SymNode::Var(4),         // 6: frame_base (STACK_BASE)
        SymNode::Const(120),     // 7: 120
        SymNode::AddrVal {
            base: Some(6),
            index: None,
            scale: 1,
            disp: 120,
            mask: u64::MAX,
        }, // 8: mid RSP0 = frame_base + 120
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 9: mid_ret_base + 8
        SymNode::Const(1),       // 10: 1
        SymNode::Const(0),       // 11: 0
        SymNode::Const(MID_FALLTHROUGH), // 12
        SymNode::Const(112),     // 13: 112
        SymNode::AddrVal {
            base: Some(6),
            index: None,
            scale: 1,
            disp: 112,
            mask: u64::MAX,
        }, // 14: leaf sub_base = frame_base + 112
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 13,
            b: 2,
            cf_in: AbsFlagPub::Const(false),
        }, // 15: 112 + 8
        SymNode::AddrVal {
            base: Some(8),
            index: None,
            scale: 1,
            disp: (-8i64) as u64,
            mask: u64::MAX,
        }, // 16: new_rsp_raw
        SymNode::AddrVal {
            base: Some(14),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 17: leaf exit RSP = (frame_base+112)+8
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 5,
            b: 10,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        }, // 18: leaf node 9
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(18),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        }, // 19: leaf node 10
    ];
    let mid_fn_nodes: [SymNode; 12] = core::array::from_fn(|i| mid_b0_nodes[i]);
    let mid_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 6, len: 7 },
        Constraint::Disjoint {
            b1: 1,
            l1: 2,
            b2: 3,
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 6,
            l1: 7,
            b2: 1,
            l2: 2,
        },
        Constraint::Disjoint {
            b1: 6,
            l1: 7,
            b2: 3,
            l2: 4,
        },
        Constraint::Eq { a: 8, b: 1 },
    ];
    let mid_psteps = premise_steps(&mid_preconds);
    let mid_b0_steps = [
        mid_psteps[0],
        mid_psteps[1],
        mid_psteps[2],
        mid_psteps[3],
        mid_psteps[4],
        mid_psteps[5],
        mid_psteps[6],
        VerifiedStep {
            out: Constraint::Eq { a: 16, b: 14 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 7
        VerifiedStep {
            out: Constraint::Eq { a: 17, b: 8 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 8
        VerifiedStep {
            out: Constraint::Eq { a: 15, b: 7 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 9: 112+8 == 120
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 13, b: 2 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 10
        VerifiedStep {
            out: Constraint::Ule { a: 15, b: 7 },
            rule: ProofRule::EvalConst {
                eq1: Some(9),
                eq2: None,
                eq3: None,
            },
        }, // 11
        VerifiedStep {
            out: Constraint::Ult { a: 11, b: 2 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 12
        VerifiedStep {
            out: Constraint::RegionValid { base: 14, len: 2 },
            rule: ProofRule::OverflowAndRegion {
                p1: 2,
                p2: Some(10),
                p3: Some(11),
                p4: Some(12),
            },
        }, // 13
        VerifiedStep {
            out: Constraint::Eq { a: 14, b: 14 },
            rule: ProofRule::EqRefl,
        }, // 14
        VerifiedStep {
            out: Constraint::Disjoint {
                b1: 14,
                l1: 2,
                b2: 3,
                l2: 4,
            },
            rule: ProofRule::DisjointRule {
                p1: 5,
                p2: Some(2),
                p3: Some(14),
                p4: Some(10),
                p5: Some(11),
            },
        }, // 15
    ];
    let mid_regions = [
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
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 6,
            len_node: 7,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let mut mid_entry_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut mid_entry_regs, 0, 5); // RAX = pub_rax
    set_reg_w64(&mut mid_entry_regs, 4, 8); // RSP = frame_base + 120
    set_reg_w64(&mut mid_entry_regs, 6, 3); // RSI = buf_base
    for i in 56..64 {
        mid_entry_regs[i] = AbsByte::Param(i as u8);
    }
    let mid_ret_flags = SymFlags {
        zf: AbsFlag::Secret,
        cf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        af: AbsFlag::Secret,
    };
    let mut mid_b1_regs = mid_entry_regs;
    set_reg_w64(&mut mid_b1_regs, 0, 10); // RAX = Const(1)
    let mut mid_b2_regs = mid_entry_regs;
    set_reg_w64(&mut mid_b2_regs, 0, 11); // RAX = Const(0)
    let mut mid_exit_regs_1 = [AbsByte::Secret; 128];
    set_reg_w64(&mut mid_exit_regs_1, 0, 10);
    set_reg_w64(&mut mid_exit_regs_1, 4, 9);
    mid_exit_regs_1[48..64].copy_from_slice(&mid_entry_regs[48..64]);
    let mut mid_exit_regs_0 = mid_exit_regs_1;
    set_reg_w64(&mut mid_exit_regs_0, 0, 11);

    let mid_hyp_srcs: [Option<u16>; 7] = [
        Some(0),
        Some(1),
        Some(2),
        Some(3),
        Some(4),
        Some(5),
        Some(6),
    ];
    let mid_assum_proofs: [u16; 7] = [0, 1, 2, 3, 4, 5, 6];
    let mid_nm12: [u16; 12] = core::array::from_fn(|i| i as u16);
    let mut mid_ret_reg_eq = [None; 128];
    for k in 32..40 {
        mid_ret_reg_eq[k] = Some(8);
    }
    let mid_ret_edge = EdgeCert {
        target_block: 1,
        var_subst: &[0, 1, 3, 5, 6],
        node_map: &mid_nm12,
        edge_hyps: &mid_preconds,
        edge_hyp_sources: &mid_hyp_srcs,
        edge_steps: &mid_b0_steps,
        assumption_proofs: &mid_assum_proofs,
        reg_eq_steps: &mid_ret_reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let mid_alt_ret_edge = EdgeCert {
        target_block: 2,
        ..mid_ret_edge
    };
    let mid_push_mem = MemAccessCert {
        base_node: Some(6),
        raw_addr_node: 14,
        addr_node: 14,
        addr_eq_step: None,
        const_off: Some(112),
        off_add_node: 14,
        ..mk_mc2(2, 6, 112, 14)
    };
    let mid_binds = [
        CalleeRegionBind {
            caller_region_idx: 2,
            const_sub_off: Some(112),
            sub_off_node: None,
            sub_base_add_node: 14,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
        CalleeRegionBind {
            caller_region_idx: 1,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: 3,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
    ];
    let mid_call_cert = CallCert {
        callee_idx: 2,
        rsp_hint: PubOpHint {
            node: 8,
            eq_step: None,
        },
        new_rsp_raw_node: 16,
        new_rsp_node: 14,
        new_rsp_eq_step: Some(7),
        push_mem: mid_push_mem,
        ret_addr_const_node: 12,
        ret_addr_eq_step: None,
        callee_var_subst: &[12, 14, 3, 5],
        callee_node_map: &[12, 14, 2, 3, 4, 5, 10, 11, 17, 18, 19],
        callee_precond_proofs: &[13, 1, 15],
        entry_reg_eq_steps: &reg_eq,
        entry_flag_eq_steps: [None; 8],
        entry_ov_eq_steps: &[],
        region_binds: &mid_binds,
        exit_mem_transfers: &[],
        callee_exit_var_nodes: &[],
        callee_exit_node_map: &[],
        ret_edge: mid_ret_edge,
        alt_ret: Some(AltCallRet {
            exit_mem_transfers: &[],
            callee_exit_var_nodes: &[],
            callee_exit_node_map: &[],
            ret_edge: mid_alt_ret_edge,
        }),
    };
    let mid_reg_pub_binds: [Option<M3CallRangeBind>; 2] = [None, None];
    let m3_mid_call = M3CallCert {
        pre_releases: &[],
        region_pub_binds: &mid_reg_pub_binds,
        entry_range_binds: &[],
        exit_range_transfers: &[],
        ret_edge_ranges: &[],
        post_call_pub_range_ops: &[],
        alt_exit_range_transfers: &[],
        alt_ret_edge_ranges: &[],
        alt_post_call_pub_range_ops: &[],
    };
    let mk_mid_ret = |use_alt_exit: bool| BlockTermCert::Ret {
        use_alt_exit,
        rsp_hint: PubOpHint {
            node: 1,
            eq_step: Some(6),
        },
        ret_mem: mk_mc2(0, 1, 0, 1),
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
    };
    let mid_b0 = BlockCert {
        num_vars: 5,
        num_entry_vars: 5,
        num_entry_assumptions: 7,
        fresh_vars: &[],
        entry_node_len: mid_fn_nodes.len() as u16,
        nodes: &mid_b0_nodes,
        assumptions: &mid_preconds,
        entry_core: SymCoreState {
            regs: mid_entry_regs,
            flags,
            rip: MID_RIP,
        },
        entry_overrides: &[],
        steps: &mid_b0_steps,
        inst_hints: &[],
        term: BlockTermCert::Call(mid_call_cert),
    };
    let mid_b1 = BlockCert {
        nodes: &mid_fn_nodes,
        entry_core: SymCoreState {
            regs: mid_b1_regs,
            flags: mid_ret_flags,
            rip: MID_FALLTHROUGH,
        },
        steps: &mid_psteps,
        term: mk_mid_ret(false),
        ..mid_b0
    };
    let mid_b2 = BlockCert {
        nodes: &mid_fn_nodes,
        entry_core: SymCoreState {
            regs: mid_b2_regs,
            flags: mid_ret_flags,
            rip: MID_FALLTHROUGH,
        },
        steps: &mid_psteps,
        term: mk_mid_ret(true),
        ..mid_b0
    };
    let mid_func = FuncCert {
        entry_rip: MID_RIP,
        expected_irq_rip: None,
        isr_frame_region: None,
        num_func_vars: 5,
        num_exit_vars: 5,
        entry_func_node_len: mid_fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &mid_fn_nodes,
        preconditions: &mid_preconds,
        precond_steps: &mid_psteps,
        postconditions: &[],
        regions: &mid_regions,
        region_invs: &[],
        entry_core: mid_b0.entry_core,
        entry_overrides: &[],
        exit_core: SymCoreState {
            regs: mid_exit_regs_1,
            flags: mid_ret_flags,
            rip: 0,
        },
        exit_overrides: &[],
        alt_exit: Some(AltExitSpec {
            postconditions: &[],
            exit_core: SymCoreState {
                regs: mid_exit_regs_0,
                flags: mid_ret_flags,
                rip: 0,
            },
            exit_overrides: &[],
        }),
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[mid_b0, mid_b1, mid_b2],
    };
    let m3_mid_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 1u64 << 1,
        blocks: &[
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                call_cert: Some(m3_mid_call),
                ..m3_empty_blk
            },
            m3_empty_blk,
            M3BlockCert {
                entry_untouched_regions: 1u64 << 1,
                ..m3_empty_blk
            },
        ],
    };

    // --- Root function (idx 0, 0x10000) calling `mid` ---
    // Root nodes (matching mid's 20-node signature via root_mid_nm):
    //   0: SENTINEL_RIP, 1: STACK_BASE, 2: STACK_LEN, 3: Var(0) BUF_BASE, 4: Const(128),
    //   5: Var(1) SINK_BASE, 6: RSP0 (STACK_BASE+128), 7: FALLTHROUGH, 8: Const(8),
    //   9: Const(120), 10: Const(0), 11: Const(16), 12: Var(2) pub_rax,
    //   13: BUF_BASE+8, 14: RSP0-8, 15: STACK_BASE+120, 16: (STACK_BASE+120)+8,
    //   17: Const(1), 18: Add(9,8)=128, 19: Const(128), 20: AluFlag(Test,12,17,Zf),
    //   21: CondCode(0x4, zf=Sym(20)), 22: STACK_BASE+120 AluVal(Add,1,9) for DisjointFromOrder,
    //   23: STACK_BASE+0 AddrVal(1,+0)=STACK_BASE (for bind sub_base of mid.r2),
    //   24: STACK_BASE+112 AddrVal(1,+112), 25: (STACK_BASE+112)+8 AddrVal(24,+8),
    //   26: Const(MID_FALLTHROUGH), 27: AddrVal(15,+8) [unused; use 16], 28: Const(120) dup [use 9],
    //   27: AluFlag(Test,17,17,Zf), 28: CondCode(0x4, zf=Sym(27)), 29: Var(3) b4 load
    let root2_all_nodes = [
        SymNode::Const(SENTINEL_RIP), // 0
        SymNode::Const(STACK_BASE),   // 1
        SymNode::Const(STACK_LEN),    // 2
        SymNode::Var(0),              // 3: BUF_BASE
        SymNode::Const(BUF_LEN),      // 4
        SymNode::Var(1),              // 5: SINK_BASE
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 128,
            mask: u64::MAX,
        }, // 6: RSP0
        SymNode::Const(FALLTHROUGH),  // 7
        SymNode::Const(8),            // 8
        SymNode::Const(120),          // 9
        SymNode::Const(0),            // 10
        SymNode::Const(16),           // 11
        SymNode::Var(2),              // 12: pub_rax
        SymNode::AddrVal {
            base: Some(3),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 13: BUF_BASE+8
        SymNode::AddrVal {
            base: Some(6),
            index: None,
            scale: 1,
            disp: (-8i64) as u64,
            mask: u64::MAX,
        }, // 14: RSP0-8
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 120,
            mask: u64::MAX,
        }, // 15: STACK_BASE+120
        SymNode::AddrVal {
            base: Some(15),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 16: (STACK_BASE+120)+8
        SymNode::Const(1),            // 17
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 9,
            b: 8,
            cf_in: AbsFlagPub::Const(false),
        }, // 18: 120+8
        SymNode::Const(128),          // 19
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 12,
            b: 17,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        }, // 20: leaf Zf
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(20),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        }, // 21: leaf CondCode
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: 1,
            b: 9,
            cf_in: AbsFlagPub::Const(false),
        }, // 22: STACK_BASE + 120 (AluVal for DisjointFromOrder)
        SymNode::Const(MID_FALLTHROUGH), // 23
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 112,
            mask: u64::MAX,
        }, // 24
        SymNode::AddrVal {
            base: Some(24),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        }, // 25
        SymNode::Const(STACK_BASE + 120), // 26: Const(STACK_BASE+120)
        SymNode::AluFlag {
            bin_op: AluOp::Test,
            w: Width::W8,
            a: 17,
            b: 17,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        }, // 27: b1 Zf
        SymNode::CondCode {
            cc: 0x4,
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            zf: AbsFlag::Sym(27),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
        }, // 28: b1 CondCode
        SymNode::Var(3),              // 29: b4 PubMemRange load
    ];
    let root2_fn_nodes: [SymNode; 27] = core::array::from_fn(|i| root2_all_nodes[i]);
    let mut root2_b0_nodes = [SymNode::Const(0); 29];
    root2_b0_nodes[..27].copy_from_slice(&root2_fn_nodes);
    root2_b0_nodes[27] = SymNode::AluVal {
        bin_op: AluOp::Add,
        w: Width::W64,
        a: 1,
        b: 10,
        cf_in: AbsFlagPub::Const(false),
    };
    root2_b0_nodes[28] = SymNode::AluVal {
        bin_op: AluOp::Add,
        w: Width::W64,
        a: 10,
        b: 9,
        cf_in: AbsFlagPub::Const(false),
    };
    let root2_b1_nodes: [SymNode; 29] = core::array::from_fn(|i| root2_all_nodes[i]);
    let root2_preconds = [
        Constraint::RegionValid { base: 1, len: 2 },
        Constraint::RegionValid { base: 3, len: 4 },
        Constraint::RegionValid { base: 5, len: 4 },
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
            l2: 4,
        },
        Constraint::Disjoint {
            b1: 3,
            l1: 4,
            b2: 5,
            l2: 4,
        },
    ];
    let root2_psteps = premise_steps(&root2_preconds);
    let root2_b0_steps = [
        root2_psteps[0],
        root2_psteps[1],
        root2_psteps[2],
        root2_psteps[3],
        root2_psteps[4],
        root2_psteps[5],
        VerifiedStep {
            out: Constraint::Eq { a: 14, b: 15 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 6
        VerifiedStep {
            out: Constraint::Eq { a: 16, b: 6 },
            rule: ProofRule::RingAddrId { aux_node: None },
        }, // 7
        VerifiedStep {
            out: Constraint::Eq { a: 18, b: 19 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 8: 120+8 == 128
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 9, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 9
        VerifiedStep {
            out: Constraint::Ule { a: 18, b: 2 },
            rule: ProofRule::EvalConst {
                eq1: Some(8),
                eq2: None,
                eq3: None,
            },
        }, // 10
        VerifiedStep {
            out: Constraint::Ult { a: 10, b: 8 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 11
        VerifiedStep {
            out: Constraint::RegionValid { base: 15, len: 8 },
            rule: ProofRule::OverflowAndRegion {
                p1: 0,
                p2: Some(9),
                p3: Some(10),
                p4: Some(11),
            },
        }, // 12: mid.r0 valid
        VerifiedStep {
            out: Constraint::Eq { a: 15, b: 15 },
            rule: ProofRule::EqRefl,
        }, // 13
        VerifiedStep {
            out: Constraint::Disjoint {
                b1: 15,
                l1: 8,
                b2: 3,
                l2: 4,
            },
            rule: ProofRule::DisjointRule {
                p1: 3,
                p2: Some(0),
                p3: Some(13),
                p4: Some(9),
                p5: Some(10),
            },
        }, // 14: mid.r0 disjoint mid.r1
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 1, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 15: STACK_BASE + 120 no ovf
        VerifiedStep {
            out: Constraint::Ule { a: 9, b: 2 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 16: 120 <= 0x1000
        VerifiedStep {
            out: Constraint::Ult { a: 10, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 17: 0 < 120
        VerifiedStep {
            out: Constraint::RegionValid { base: 1, len: 9 },
            rule: ProofRule::OverflowAndRegion {
                p1: 15,
                p2: None,
                p3: None,
                p4: None,
            },
        }, // 18: mid.r2 valid (STACK_BASE, 120)
        VerifiedStep {
            out: Constraint::Eq { a: 27, b: 1 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 19: STACK_BASE + 0 == STACK_BASE
        VerifiedStep {
            out: Constraint::Eq { a: 1, b: 27 },
            rule: ProofRule::EqSym { idx: 19 },
        }, // 20: STACK_BASE == Add(STACK_BASE, 0)
        VerifiedStep {
            out: Constraint::NoOverflowAdd { a: 10, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 21: 0 + 120 no ovf
        VerifiedStep {
            out: Constraint::Eq { a: 28, b: 9 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 22: 0 + 120 == 120
        VerifiedStep {
            out: Constraint::Ule { a: 28, b: 2 },
            rule: ProofRule::EvalConst {
                eq1: Some(22),
                eq2: None,
                eq3: None,
            },
        }, // 23: 0 + 120 <= 0x1000
        VerifiedStep {
            out: Constraint::Disjoint {
                b1: 1,
                l1: 9,
                b2: 3,
                l2: 4,
            },
            rule: ProofRule::DisjointRule {
                p1: 3,
                p2: Some(0),
                p3: Some(20),
                p4: Some(21),
                p5: Some(23),
            },
        }, // 24: mid.r2 disjoint mid.r1
        VerifiedStep {
            out: Constraint::Eq { a: 22, b: 26 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 25
        VerifiedStep {
            out: Constraint::Eq { a: 15, b: 26 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 26
        VerifiedStep {
            out: Constraint::Ule { a: 22, b: 15 },
            rule: ProofRule::EvalConst {
                eq1: Some(25),
                eq2: Some(26),
                eq3: None,
            },
        }, // 27
        VerifiedStep {
            out: Constraint::Disjoint {
                b1: 1,
                l1: 9,
                b2: 15,
                l2: 8,
            },
            rule: ProofRule::DisjointRule {
                p1: 15,
                p2: Some(27),
                p3: None,
                p4: None,
                p5: None,
            },
        }, // 28: mid.r2 disjoint mid.r0
        VerifiedStep {
            out: Constraint::Ule { a: 11, b: 4 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 29: 16 <= 128
    ];
    let root2_b1_steps = [
        root2_psteps[0],
        root2_psteps[1],
        root2_psteps[2],
        root2_psteps[3],
        root2_psteps[4],
        root2_psteps[5],
        VerifiedStep {
            out: Constraint::FlagEq {
                flag_node: 27,
                val: false,
            },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }, // 6
        VerifiedStep {
            out: Constraint::FlagEq {
                flag_node: 28,
                val: false,
            },
            rule: ProofRule::EvalConst {
                eq1: Some(6),
                eq2: None,
                eq3: None,
            },
        }, // 7
    ];
    let mut root2_b2_nodes = root2_b1_nodes;
    root2_b2_nodes[27] = SymNode::AluFlag {
        bin_op: AluOp::Test,
        w: Width::W8,
        a: 10,
        b: 17,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    };
    root2_b2_nodes[28] = SymNode::CondCode {
        cc: 0x4,
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        zf: AbsFlag::Sym(27),
        sf: AbsFlag::Secret,
        of: AbsFlag::Const(false),
    };
    let mut root2_b2_steps = root2_b1_steps;
    root2_b2_steps[6] = VerifiedStep {
        out: Constraint::FlagEq {
            flag_node: 27,
            val: true,
        },
        rule: ProofRule::EvalConst {
            eq1: None,
            eq2: None,
            eq3: None,
        },
    };
    root2_b2_steps[7] = VerifiedStep {
        out: Constraint::FlagEq {
            flag_node: 28,
            val: true,
        },
        rule: ProofRule::EvalConst {
            eq1: Some(6),
            eq2: None,
            eq3: None,
        },
    };
    let root2_regions = [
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5,
            len_node: 4,
            default_class: RegionDefault::Secret,
            is_sink: true,
            is_dma: false,
        },
    ];
    let mut root2_regs = [AbsByte::Secret; 128];
    set_reg_w64(&mut root2_regs, 0, 12);
    set_reg_w64(&mut root2_regs, 4, 6);
    set_reg_w64(&mut root2_regs, 6, 3);
    set_reg_w64(&mut root2_regs, 7, 5);
    let mut root2_ov_b2 = [TrackedMemByte {
        region_idx: 1,
        off: 0,
        val: AbsByte::Secret,
    }; 8];
    for k in 0..8 {
        root2_ov_b2[k] = TrackedMemByte {
            region_idx: 1,
            off: k as u32,
            val: root2_regs[k],
        };
    }
    let root2_prs_b2 = [PubMemRange {
        region_idx: 1,
        off_node: 8,
        len_node: 8,
    }];
    let root2_pr_map = [M3EdgeRangeMap {
        src_idx: 0,
        lo_ule_step: None,
        dst_end_node: 11,
        dst_end_no_ovf_step: None,
        src_end_node: 11,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let mut h2_st0 = empty_hint();
    h2_st0.mem_dst = Some(mk_mc2(1, 3, 0, 3));
    let mut h2_st8 = empty_hint();
    h2_st8.mem_dst = Some(mk_mc2(1, 3, 8, 13));
    let root2_push_mem = MemAccessCert {
        base_node: Some(1),
        raw_addr_node: 15,
        addr_node: 15,
        addr_eq_step: None,
        const_off: Some(120),
        off_add_node: 15,
        ..mk_mc2(0, 1, 120, 15)
    };
    let root2_binds = [
        CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(120),
            sub_off_node: None,
            sub_base_add_node: 15,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
        CalleeRegionBind {
            caller_region_idx: 1,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: 3,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        },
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
    ];
    let root2_nm27: [u16; 27] = core::array::from_fn(|i| i as u16);
    let root2_hyp_srcs: [Option<u16>; 6] = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    let root2_assum_proofs: [u16; 6] = [0, 1, 2, 3, 4, 5];
    let mut root2_ret_reg_eq = [None; 128];
    for k in 32..40 {
        root2_ret_reg_eq[k] = Some(7);
    }
    let root2_ret_edge = EdgeCert {
        target_block: 1,
        var_subst: &[3, 5, 12],
        node_map: &root2_nm27,
        edge_hyps: &root2_preconds,
        edge_hyp_sources: &root2_hyp_srcs,
        edge_steps: &root2_b0_steps,
        assumption_proofs: &root2_assum_proofs,
        reg_eq_steps: &root2_ret_reg_eq,
        flag_eq_steps: [None; 8],
        ov_eq_steps: &[],
    };
    let root2_alt_ret_edge = EdgeCert {
        target_block: 2,
        ov_eq_steps: &[None; 8],
        ..root2_ret_edge
    };
    let root2_call_cert = CallCert {
        callee_idx: 1,
        rsp_hint: PubOpHint {
            node: 6,
            eq_step: None,
        },
        new_rsp_raw_node: 14,
        new_rsp_node: 15,
        new_rsp_eq_step: Some(6),
        push_mem: root2_push_mem,
        ret_addr_const_node: 7,
        ret_addr_eq_step: None,
        callee_var_subst: &[7, 15, 3, 12, 1],
        callee_node_map: &[7, 15, 8, 3, 4, 12, 1, 9, 15, 16, 17, 10],
        callee_precond_proofs: &[12, 1, 18, 14, 28, 24, 13],
        entry_reg_eq_steps: &reg_eq,
        entry_flag_eq_steps: [None; 8],
        entry_ov_eq_steps: &[],
        region_binds: &root2_binds,
        exit_mem_transfers: &[],
        callee_exit_var_nodes: &[],
        callee_exit_node_map: &[],
        ret_edge: root2_ret_edge,
        alt_ret: Some(AltCallRet {
            exit_mem_transfers: &[],
            callee_exit_var_nodes: &[],
            callee_exit_node_map: &[],
            ret_edge: root2_alt_ret_edge,
        }),
    };
    let root2_reg_pub_binds: [Option<M3CallRangeBind>; 3] = [None, None, None];
    let m3_root2_b0 = M3BlockCert {
        inst_certs: &[
            m3_nop,
            M3InstCert {
                releases: &[],
                pub_range_load: None,
                pub_range_write: Some(PubRangeWriteCert {
                    mode: PubRangeWriteMode::Create,
                    target_range_idx: 0,
                    new_off_node: 8,
                    new_len_node: 8,
                    write_off_node: 8,
                    write_len_node: 8,
                    write_end_node: 11,
                    write_end_no_ovf_step: None,
                    old_end_node: 0,
                    old_end_no_ovf_step: None,
                    new_end_node: 11,
                    new_end_no_ovf_step: None,
                    lo_ule_step: None,
                    mid_ule_step: None,
                    hi_ule_step: Some(29),
                }),
                secret_store_survive: &[],
            },
        ],
        call_cert: Some(M3CallCert {
            pre_releases: &[],
            region_pub_binds: &root2_reg_pub_binds,
            entry_range_binds: &[],
            exit_range_transfers: &[],
            ret_edge_ranges: &[],
            post_call_pub_range_ops: &[],
            alt_exit_range_transfers: &[],
            alt_ret_edge_ranges: &root2_pr_map,
            alt_post_call_pub_range_ops: &[],
        }),
        ..m3_empty_blk
    };
    let root2_b0 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: 6,
        fresh_vars: &[],
        entry_node_len: root2_fn_nodes.len() as u16,
        nodes: &root2_b0_nodes,
        assumptions: &root2_preconds,
        entry_core: SymCoreState {
            regs: root2_regs,
            flags,
            rip: CODE_BASE,
        },
        entry_overrides: &[],
        steps: &root2_b0_steps,
        inst_hints: &[h2_st0, h2_st8],
        term: BlockTermCert::Call(root2_call_cert),
    };
    let root2_ret_flags = SymFlags {
        zf: AbsFlag::Secret,
        cf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        af: AbsFlag::Secret,
    };
    let mut h2_b1_test = empty_hint();
    h2_b1_test.op1_pub = Some(PubOpHint {
        node: 17,
        eq_step: None,
    });
    h2_b1_test.op2_pub = Some(PubOpHint {
        node: 17,
        eq_step: None,
    });
    h2_b1_test.flag_nodes[3] = Some(27);
    let mut root2_b1_regs = root2_regs;
    set_reg_w64(&mut root2_b1_regs, 0, 17);
    let root2_b1 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: 6,
        fresh_vars: &[],
        entry_node_len: root2_fn_nodes.len() as u16,
        nodes: &root2_b1_nodes,
        assumptions: &root2_preconds,
        entry_core: SymCoreState {
            regs: root2_b1_regs,
            flags: root2_ret_flags,
            rip: FALLTHROUGH,
        },
        entry_overrides: &[],
        steps: &root2_b1_steps,
        inst_hints: &[h2_b1_test],
        term: BlockTermCert::Jcc {
            cond_node: Some(28),
            flag_eq_step: Some(7),
            taken_edge: None,
            not_taken_edge: Some(EdgeCert {
                target_block: 3,
                var_subst: &[3, 5, 12],
                node_map: &root2_nm27,
                edge_hyps: &root2_preconds,
                edge_hyp_sources: &root2_hyp_srcs,
                edge_steps: &root2_psteps,
                assumption_proofs: &root2_assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            }),
        },
    };
    let mut h2_b2_test = empty_hint();
    h2_b2_test.op1_pub = Some(PubOpHint {
        node: 10,
        eq_step: None,
    });
    h2_b2_test.op2_pub = Some(PubOpHint {
        node: 17,
        eq_step: None,
    });
    h2_b2_test.flag_nodes[3] = Some(27);
    let mut root2_b2_regs = root2_regs;
    set_reg_w64(&mut root2_b2_regs, 0, 10);
    let root2_b2 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: 6,
        fresh_vars: &[],
        entry_node_len: root2_fn_nodes.len() as u16,
        nodes: &root2_b2_nodes,
        assumptions: &root2_preconds,
        entry_core: SymCoreState {
            regs: root2_b2_regs,
            flags: root2_ret_flags,
            rip: FALLTHROUGH,
        },
        entry_overrides: &root2_ov_b2,
        steps: &root2_b2_steps,
        inst_hints: &[h2_b2_test],
        term: BlockTermCert::Jcc {
            cond_node: Some(28),
            flag_eq_step: Some(7),
            taken_edge: Some(EdgeCert {
                target_block: 4,
                var_subst: &[3, 5, 12],
                node_map: &root2_nm27,
                edge_hyps: &root2_preconds,
                edge_hyp_sources: &root2_hyp_srcs,
                edge_steps: &root2_psteps,
                assumption_proofs: &root2_assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[None; 8],
            }),
            not_taken_edge: None,
        },
    };
    let secret_test_flags = SymFlags {
        zf: AbsFlag::Secret,
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let root2_b3 = BlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: 6,
        fresh_vars: &[],
        entry_node_len: root2_fn_nodes.len() as u16,
        nodes: &root2_b0_nodes,
        assumptions: &root2_preconds,
        entry_core: SymCoreState {
            regs: root2_b1_regs,
            flags: secret_test_flags,
            rip: SPIN_RIP,
        },
        entry_overrides: &[],
        steps: &root2_psteps,
        inst_hints: &[],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 3,
                var_subst: &[3, 5, 12],
                node_map: &root2_nm27,
                edge_hyps: &root2_preconds,
                edge_hyp_sources: &root2_hyp_srcs,
                edge_steps: &root2_psteps,
                assumption_proofs: &root2_assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[],
            },
        },
    };
    let mut h2_b4_ld0 = empty_hint();
    h2_b4_ld0.mem_src = Some(mk_mc2(1, 3, 0, 3));
    let mut h2_b4_st0 = empty_hint();
    h2_b4_st0.mem_dst = Some(mk_mc2(2, 5, 0, 5));
    let mut h2_b4_ld8 = empty_hint();
    h2_b4_ld8.mem_src = Some(MemAccessCert {
        load_pub_node: Some(29),
        ..mk_mc2(1, 3, 8, 13)
    });
    let root2_b4 = BlockCert {
        num_vars: 4,
        num_entry_vars: 3,
        num_entry_assumptions: 6,
        fresh_vars: &[FreshVarDecl::Unconstrained],
        entry_node_len: root2_fn_nodes.len() as u16,
        nodes: &root2_all_nodes,
        assumptions: &root2_preconds,
        entry_core: SymCoreState {
            regs: root2_b2_regs,
            flags: secret_test_flags,
            rip: ALT_READ_RIP,
        },
        entry_overrides: &root2_ov_b2,
        steps: &root2_psteps,
        inst_hints: &[h2_b4_ld0, h2_b4_st0, h2_b4_ld8, h2_b4_st0],
        term: BlockTermCert::Jmp {
            edge: EdgeCert {
                target_block: 4,
                var_subst: &[3, 5, 12],
                node_map: &root2_nm27,
                edge_hyps: &root2_preconds,
                edge_hyp_sources: &root2_hyp_srcs,
                edge_steps: &root2_psteps,
                assumption_proofs: &root2_assum_proofs,
                reg_eq_steps: &reg_eq,
                flag_eq_steps: [None; 8],
                ov_eq_steps: &[None; 8],
            },
        },
    };
    let root2_func = FuncCert {
        entry_rip: CODE_BASE,
        expected_irq_rip: Some(SENTINEL_RIP),
        isr_frame_region: None,
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: root2_fn_nodes.len() as u16,
        ret_addr_node: 0,
        func_nodes: &root2_fn_nodes,
        preconditions: &root2_preconds,
        precond_steps: &root2_psteps,
        postconditions: &[],
        regions: &root2_regions,
        region_invs: &[],
        entry_core: root2_b0.entry_core,
        entry_overrides: &[],
        exit_core: root2_b0.entry_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[root2_b0, root2_b1, root2_b2, root2_b3, root2_b4],
    };
    let m3_root2_func = M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0,
        blocks: &[
            m3_root2_b0,
            M3BlockCert {
                inst_certs: &[m3_nop],
                ..m3_empty_blk
            },
            M3BlockCert {
                entry_pub_ranges: &root2_prs_b2,
                inst_certs: &[m3_nop],
                edge_ranges: &root2_pr_map,
                ..m3_empty_blk
            },
            m3_empty_blk,
            M3BlockCert {
                entry_pub_ranges: &root2_prs_b2,
                inst_certs: &[
                    m3_nop,
                    m3_nop,
                    M3InstCert {
                        releases: &[],
                        pub_range_load: Some(PubRangeAccessCert {
                            pub_range_idx: 0,
                            lo_ule_step: None,
                            access_end_node: 11,
                            access_end_no_ovf_step: None,
                            range_end_node: 11,
                            range_end_no_ovf_step: None,
                            hi_ule_step: None,
                        }),
                        pub_range_write: None,
                        secret_store_survive: &[],
                    },
                    m3_nop,
                ],
                edge_ranges: &root2_pr_map,
                ..m3_empty_blk
            },
        ],
    };
    let layout2 = SteadyStateLayoutExec {
        stack_top: STACK_TOP,
        run_network_rip: CODE_BASE,
        isr_entry_rip: SENTINEL_RIP,
        sentinel_rip: SENTINEL_RIP,
        num_func_vars: 3,
        func_nodes: &root2_fn_nodes,
        preconditions: &root2_preconds,
        regions: &root2_regions,
        region_invs: &[],
        entry_core: root2_b0.entry_core,
        entry_overrides: &[],
    };

    // Positive 2: `root -> mid -> leaf` preserves override + PubMemRange transitively across `alt_ret`.
    assert!(check_m3_bundle(
        &CertBundle {
            funcs: &[root2_func, mid_func, leaf_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root2_func, m3_mid_func, m3_leaf_func]),
        },
        &layout2,
        &[],
        &code2,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 2a: `leaf` drops `alt_exit_untouched_regions = 0` while `mid` still claims `1 << 1` -> REJECTED.
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[root2_func, mid_func, leaf_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[
                m3_root2_func,
                m3_mid_func,
                M3FuncCert {
                    alt_exit_untouched_regions: 0,
                    ..m3_leaf_func
                },
            ]),
        },
        &layout2,
        &[],
        &code2,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));

    // Negative 2b: routing `leaf`'s primary (writing) return into `mid_b2` while claiming `1 << 1` -> REJECTED.
    let mut bad_mid_ret_edge = mid_ret_edge;
    bad_mid_ret_edge.target_block = 2;
    let bad_mid_func = FuncCert {
        blocks: &[
            BlockCert {
                term: BlockTermCert::Call(CallCert {
                    ret_edge: bad_mid_ret_edge,
                    ..mid_call_cert
                }),
                ..mid_b0
            },
            mid_b1,
            mid_b2,
        ],
        ..mid_func
    };
    assert!(!check_m3_bundle(
        &CertBundle {
            funcs: &[root2_func, bad_mid_func, leaf_func],
            irq_cert_idx: None,
            m3_funcs: Some(&[m3_root2_func, m3_mid_func, m3_leaf_func]),
        },
        &layout2,
        &[],
        &code2,
        CODE_BASE,
        &rdata,
        RDATA_BASE,
    ));
}

#[test]
fn test_m3_prefix_ranges_proven_zero() {
    use crate::symbolic::cert::{M3EdgeRangeMap, MAX_PUB_RANGES, PubMemRange};
    use crate::symbolic::domain::{
        Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind, SymNode, VerifiedStep,
    };
    use crate::symbolic::edge::check_m3_prefix_ranges_exec;

    // nodes: 0 = Var(0) (base), 1 = Const(64) (region len), 2 = Const(0),
    //        3 = Var(1) (range len), 4 = Const(1), 5 = Var(2) (unrelated)
    let nodes = [
        SymNode::Var(0),
        SymNode::Const(64),
        SymNode::Const(0),
        SymNode::Var(1),
        SymNode::Const(1),
        SymNode::Var(2),
    ];
    let regions = [MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: 0,
        len_node: 1,
        default_class: RegionDefault::Secret,
        is_dma: false,
        is_sink: false,
    }];
    let src_prs = [PubMemRange {
        region_idx: 0,
        off_node: 2,
        len_node: 2,
    }; MAX_PUB_RANGES];
    let dst_prs = [PubMemRange {
        region_idx: 0,
        off_node: 2,
        len_node: 3,
    }];
    let steps_eq0 = [VerifiedStep {
        rule: ProofRule::EqSym { idx: 0 },
        out: Constraint::Eq { a: 3, b: 2 },
    }];
    let steps_ule0 = [VerifiedStep {
        rule: ProofRule::EqSym { idx: 0 },
        out: Constraint::Ule { a: 3, b: 2 },
    }];
    let steps_eq1 = [VerifiedStep {
        rule: ProofRule::EqSym { idx: 0 },
        out: Constraint::Eq { a: 3, b: 4 },
    }];
    let steps_unrel = [VerifiedStep {
        rule: ProofRule::EqSym { idx: 0 },
        out: Constraint::Eq { a: 5, b: 2 },
    }];
    let map_ok = [M3EdgeRangeMap {
        src_idx: u8::MAX,
        lo_ule_step: Some(0),
        dst_end_node: 0,
        dst_end_no_ovf_step: None,
        src_end_node: 0,
        src_end_no_ovf_step: None,
        hi_ule_step: None,
    }];
    let map_none = [M3EdgeRangeMap {
        src_idx: u8::MAX,
        lo_ule_step: None,
        ..map_ok[0]
    }];
    let map_oob = [M3EdgeRangeMap {
        src_idx: u8::MAX,
        lo_ule_step: Some(5),
        ..map_ok[0]
    }];

    // Positive: Eq(len, 0) and Ule(len, 0)
    assert!(check_m3_prefix_ranges_exec(
        &nodes, 3, &regions, &steps_eq0, &src_prs, 0, &dst_prs, &map_ok,
    ));
    assert!(check_m3_prefix_ranges_exec(
        &nodes,
        3,
        &regions,
        &steps_ule0,
        &src_prs,
        0,
        &dst_prs,
        &map_ok,
    ));
    // Negative: None, OOB step, Eq(len, 1), Eq(unrelated, 0)
    assert!(!check_m3_prefix_ranges_exec(
        &nodes, 3, &regions, &steps_eq0, &src_prs, 0, &dst_prs, &map_none,
    ));
    assert!(!check_m3_prefix_ranges_exec(
        &nodes, 3, &regions, &steps_eq0, &src_prs, 0, &dst_prs, &map_oob,
    ));
    assert!(!check_m3_prefix_ranges_exec(
        &nodes, 3, &regions, &steps_eq1, &src_prs, 0, &dst_prs, &map_ok,
    ));
    assert!(!check_m3_prefix_ranges_exec(
        &nodes,
        3,
        &regions,
        &steps_unrel,
        &src_prs,
        0,
        &dst_prs,
        &map_ok,
    ));
}
