#![allow(clippy::unusual_byte_groupings)]

//! Unit tests for loop-header synthesis, CFG liveness, and join widening.

use uws_ct_dag::dag::{SymDag, abs_word_from_node, write_reg_local};
use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::symbolic::domain::*;
use uws_x86_ct::symbolic::step::SymCoreState;

#[test]
fn test_synthesize_loop_header_two_iter_const_bound_br() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_const, abs_word_from_node, write_reg_local};
    use uws_ct_dag::loops::{BlockEntrySnap, HeaderVarKind, synthesize_loop_header};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, SymNode,
    };
    use uws_x86_ct::symbolic::step::SymCoreState;

    let flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Secret,
        if_flag: AbsFlag::Secret,
    };
    let mut snap_dag = SymDag::new(2);
    let n_rsp = snap_dag.var(1);
    let mut snap_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut snap_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(n_rsp),
    );
    write_reg_local(&mut snap_regs, 2, Width::W64, true, abs_word_const(1)); // rdx = 1
    write_reg_local(&mut snap_regs, 9, Width::W64, true, abs_word_const(0)); // r9 = 0
    let snap = BlockEntrySnap {
        rip: 0x1000,
        dag: snap_dag,
        assumptions: Vec::new(),
        steps: Vec::new(),
        core: SymCoreState {
            regs: snap_regs,
            flags,
            rip: 0x1000,
        },
        ovs: Vec::new(),
        prs: Vec::new(),
    };

    let mut back_dag = SymDag::new(2);
    let b_rsp = back_dag.var(1);
    let mut back_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut back_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(b_rsp),
    );
    write_reg_local(&mut back_regs, 2, Width::W64, true, abs_word_const(1)); // rdx = 1
    write_reg_local(&mut back_regs, 9, Width::W64, true, abs_word_const(1)); // r9 = 1
    let back_core = SymCoreState {
        regs: back_regs,
        flags,
        rip: 0x1000,
    };
    // Model an in-body early-exit `FlagEq` (like `cmp %r11b, %r10b; jne exit` inside
    // `slice_eq_ignore_ascii_case`), which previously set `had_sym_latch = true` despite the
    // concrete loop latch `cmp %r9, %rdx` (`last_flag_consts = [0, 1]`).
    let v_ch = back_dag.alloc_var();
    let ch_n = back_dag.var(v_ch);
    let c_b = back_dag.const_u64(0x62);
    let body_zf = back_dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W8,
        a: ch_n,
        b: c_b,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let mut back_ctx = ProofCtx::new(vec![Constraint::FlagEq {
        flag_node: body_zf,
        val: true,
    }]);
    back_ctx.import_premises_and_saturate(&mut back_dag);

    let mut synth = synthesize_loop_header(
        2,
        2,
        false,
        &[],
        &snap,
        &mut back_dag,
        &mut back_ctx,
        &back_core,
        &[],
        &[0, 1],
    )
    .expect("2-iter loop header synthesis should succeed");
    let iter_idx = synth
        .header_vars
        .iter()
        .position(|k| matches!(k, HeaderVarKind::RegVal { reg: 9 }))
        .expect("expected primary RegVal { reg: 9 } header var");
    let iter_node = synth.dag.var(synth.outer_vars + iter_idx as u16);
    assert!(
        synth.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ule { a, b } if *a == iter_node && synth.dag.eval_ground_u64(*b) == Some(1)
        )),
        "expected Ule(v_iter, 1) for 2-iter const bound, got {:?}",
        synth.assumptions
    );
    assert!(
        synth.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ult { a, b } if *a == iter_node && synth.dag.eval_ground_u64(*b) == Some(2)
        )),
        "expected Ult(v_iter, 2) for 2-iter const bound, got {:?}",
        synth.assumptions
    );

    let mut back_dag2 = SymDag::new(2);
    let _ = back_dag2.var(1);
    let mut back_ctx2 = ProofCtx::new(Vec::new());
    let mut synth_n5 = synthesize_loop_header(
        2,
        2,
        false,
        &[],
        &snap,
        &mut back_dag2,
        &mut back_ctx2,
        &back_core,
        &[],
        &[1, 5],
    )
    .expect("N>=3 loop header synthesis should succeed");
    let iter_idx2 = synth_n5
        .header_vars
        .iter()
        .position(|k| matches!(k, HeaderVarKind::RegVal { reg: 9 }))
        .expect("expected primary RegVal { reg: 9 } header var for N>=3");
    let iter_node2 = synth_n5.dag.var(synth_n5.outer_vars + iter_idx2 as u16);
    assert!(
        synth_n5.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ult { a, b } if *a == iter_node2 && synth_n5.dag.eval_ground_u64(*b) == Some(5)
        )),
        "expected Ult(v_iter, 5) when last_flag_consts=[1, 5], got {:?}",
        synth_n5.assumptions
    );
    assert!(
        !synth_n5.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ule { a, b } if *a == iter_node2 && synth_n5.dag.eval_ground_u64(*b) == Some(1)
        )),
        "must not emit spurious Ule(v_iter, 1) when last_flag_consts=[1, 5]"
    );
    assert!(
        !synth_n5.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ult { a, b } if *a == iter_node2 && synth_n5.dag.eval_ground_u64(*b) == Some(2)
        )),
        "must not emit spurious Ult(v_iter, 2) when last_flag_consts=[1, 5]"
    );

    // Single ground operand `[1]` (modeling symbolic post-inc `cmp %r9, %rbx`):
    // must NOT fire 2-iter heuristic or emit `Ule(v_iter, 1)` / `Ult(v_iter, 2)`.
    let mut back_dag3 = SymDag::new(2);
    let _ = back_dag3.var(1);
    let mut back_ctx3 = ProofCtx::new(Vec::new());
    let mut synth_sym = synthesize_loop_header(
        2,
        2,
        false,
        &[],
        &snap,
        &mut back_dag3,
        &mut back_ctx3,
        &back_core,
        &[],
        &[1],
    )
    .expect("single-const latch synthesis should succeed");
    let iter_idx3 = synth_sym
        .header_vars
        .iter()
        .position(|k| matches!(k, HeaderVarKind::RegVal { reg: 9 }))
        .expect("expected primary RegVal { reg: 9 } header var for symbolic latch");
    let iter_node3 = synth_sym.dag.var(synth_sym.outer_vars + iter_idx3 as u16);
    assert!(
        !synth_sym.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ule { a, b } if *a == iter_node3 && synth_sym.dag.eval_ground_u64(*b) == Some(1)
        )),
        "must not emit Ule(v_iter, 1) when last_flag_consts=[1]"
    );
    assert!(
        !synth_sym.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ult { a, b } if *a == iter_node3 && synth_sym.dag.eval_ground_u64(*b) == Some(2)
        )),
        "must not emit Ult(v_iter, 2) when last_flag_consts=[1]"
    );
}

#[test]
fn test_single_trace_zext_cand_reg_includes_lea_index() {
    use uws_ct_explorer::explorer::single_trace_zext_cand_reg;
    use uws_x86_ct::isa::model::{MemAddr, Width, X86Inst};

    let inst = X86Inst::Lea {
        width: Width::W64,
        dst_reg: 3,
        addr: MemAddr {
            base: Some(0),
            index: Some((11, 1)),
            disp: 0,
            rip_rel: false,
        },
    };
    assert_eq!(single_trace_zext_cand_reg(inst, |r| r == 11), Some(11));
    assert_eq!(single_trace_zext_cand_reg(inst, |r| r == 0), Some(0));
    assert_eq!(single_trace_zext_cand_reg(inst, |_| false), None);
}

#[test]
fn test_single_trace_sub_jcc_cand_reg() {
    use uws_ct_dag::dag::{REG_RAX, REG_RCX};
    use uws_ct_explorer::explorer::single_trace_sub_jcc_cand_reg;
    use uws_x86_ct::isa::model::{AluOp, Operand, RegOrMem, Width, X86Inst};

    let sub_reg = X86Inst::AluBin {
        bin_op: AluOp::Sub,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(REG_RCX),
        src_op: Operand::Reg(REG_RAX),
    };
    assert_eq!(
        single_trace_sub_jcc_cand_reg(sub_reg, true, |r, _| r == REG_RAX, |_, _| false, |_| false),
        Some((REG_RAX, Width::W64))
    );
    assert_eq!(
        single_trace_sub_jcc_cand_reg(sub_reg, false, |r, _| r == REG_RAX, |_, _| false, |_| false),
        None
    );
    assert_eq!(
        single_trace_sub_jcc_cand_reg(
            sub_reg,
            true,
            |r, _| r == REG_RCX || r == REG_RAX,
            |_, _| false,
            |_| false
        ),
        None
    );
    assert_eq!(
        single_trace_sub_jcc_cand_reg(
            sub_reg,
            true,
            |r, _| r == REG_RAX,
            |r, _| r == REG_RAX,
            |_| false
        ),
        None
    );
    assert_eq!(
        single_trace_sub_jcc_cand_reg(
            sub_reg,
            true,
            |r, _| r == REG_RAX,
            |_, _| false,
            |r| r == REG_RAX
        ),
        None
    );

    let sub_imm = X86Inst::AluBin {
        bin_op: AluOp::Sub,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(REG_RAX),
        src_op: Operand::Imm(8),
    };
    assert_eq!(
        single_trace_sub_jcc_cand_reg(sub_imm, true, |r, _| r == REG_RAX, |_, _| false, |_| false),
        Some((REG_RAX, Width::W64))
    );
}

#[test]
fn test_compute_entry_killed_regs_flags_and_widen_dead_callee_saved() {
    use uws_ct_dag::dag::{
        ProofCtx, REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13, REG_RAX, REG_RBX, REG_RCX,
        REG_RDI, REG_RDX, REG_RSI, REG_RSP, SymDag, abs_word_const, abs_word_from_node,
        write_reg_local,
    };
    use uws_ct_explorer::explorer::{
        BlockSlot, compute_entry_killed_regs_flags, widen_slot_for_join,
    };
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, FlagId, SymFlags, TrackedMemByte};

    // Part A: Static kill scan matching the inlined handle_frame entry block at 0x140032c71:
    //   +0x00: mov %rbx, %rcx      (48 89 d9)
    //   +0x03: mov %r13, %rdx      (4c 89 ea)
    //   +0x06: xor %r8d, %r8d      (45 31 c0)
    //   +0x09: call +0x10          (e8 02 00 00 00) -> callee @ +0x10: ret (c3)
    //   +0x0e: mov %rax, %rdi      (48 89 c7)
    //   +0x11: ret                 (c3) -- unreachable padding so +0x10 fits cleanly
    let code_base: u64 = 0x14000_1000;
    let code_calls = vec![
        0x48, 0x89, 0xd9, // +0x00: mov %rbx, %rcx
        0x4c, 0x89, 0xea, // +0x03: mov %r13, %rdx
        0x45, 0x31, 0xc0, // +0x06: xor %r8d, %r8d
        0xe8, 0x05, 0x00, 0x00, 0x00, // +0x09: call +0x13 (target = +0x0e + 5 = +0x13)
        0x48, 0x89, 0xc7, // +0x0e: mov %rax, %rdi
        0xc3, // +0x11: ret
        0x90, // +0x12: nop
        0xc3, // +0x13: callee ret
    ];
    for off in [0x00usize, 0x03, 0x06, 0x09, 0x0e, 0x11, 0x13] {
        assert!(
            decode_x86_64(&code_calls, off, code_base + (off as u64)).is_some(),
            "decode failed at +0x{off:x}"
        );
    }

    let (killed, flags_killed) =
        compute_entry_killed_regs_flags(code_base, &code_calls, code_base, true, |_| false);
    assert!(
        flags_killed,
        "xor %r8d, %r8d + call should kill status flags"
    );
    for r in [REG_RAX, REG_RCX, REG_RDX, REG_R8, REG_R10, REG_R11, REG_RDI] {
        assert!(
            killed[r as usize],
            "expected register {r} to be marked killed"
        );
    }
    for r in [REG_RBX, REG_RSP, REG_R9, REG_R12, REG_R13, REG_RSI] {
        assert!(
            !killed[r as usize],
            "expected register {r} NOT to be marked killed"
        );
    }

    let (killed_nostep, flags_killed_nostep) =
        compute_entry_killed_regs_flags(code_base, &code_calls, code_base, false, |_| false);
    assert!(flags_killed_nostep);
    assert!(killed_nostep[REG_RCX as usize]);
    assert!(killed_nostep[REG_RDX as usize]);
    assert!(killed_nostep[REG_R8 as usize]);
    assert!(!killed_nostep[REG_RAX as usize]);
    assert!(!killed_nostep[REG_RDI as usize]);

    // Leading `jcc` must leave `flags_killed == false` and stop before post-jcc writes.
    let code_jcc = vec![
        0x74, 0x02, // je +0x04
        0x31, 0xc0, // xor %eax, %eax
        0xc3, // ret
    ];
    let (killed_jcc, flags_killed_jcc) =
        compute_entry_killed_regs_flags(code_base, &code_jcc, code_base, true, |_| false);
    assert!(!flags_killed_jcc, "jcc reads flags before any write");
    assert!(!killed_jcc[REG_RAX as usize]);

    // UART latch `inc %r8; mov $0x3f8, %dx; mov %ecx, %eax; out %al, (%dx)` kills `rdx[0..2]`
    // (`0x03`) and full `rax` (`0xFF`) without killing `rdx[2..8]` or `rcx`/`r8`.
    let code_uart_latch = vec![
        0x49, 0xff, 0xc0, // inc %r8
        0x66, 0xba, 0xf8, 0x03, // mov $0x3f8, %dx
        0x89, 0xc8, // mov %ecx, %eax
        0xee, // out %al, (%dx)
        0x49, 0x83, 0xf8, 0x26, // cmp $0x26, %r8
        0x75, 0xf0, // jne -16
    ];
    let (kb_uart, fk_uart) = uws_ct_explorer::explorer::compute_entry_killed_reg_bytes_flags(
        code_base,
        &code_uart_latch,
        code_base,
        false,
        |_| false,
    );
    assert_eq!(
        kb_uart[REG_RDX as usize], 0x03,
        "mov $0x3f8, %dx kills dx bytes 0..2"
    );
    assert_eq!(
        kb_uart[REG_RAX as usize], 0xFF,
        "mov %ecx, %eax kills full rax"
    );
    assert_eq!(kb_uart[REG_RCX as usize], 0x00, "rcx is live-read");
    assert_eq!(kb_uart[REG_R8 as usize], 0x00, "r8 is live-read");
    assert!(fk_uart, "inc %r8 kills flags before cmp/jne");

    // Part B: `widen_slot_for_join` with killed `RDI` (Const vs PubExpr), `drop_all_flag_eqs`,
    // `drop_all_status_flags`, and `dead_stack_rsp_off`.
    let mut s_dag = SymDag::new(2);
    let v_sb = s_dag.var(0);
    let v_x = s_dag.var(1);
    let rsp_node = s_dag.addr_offset(v_sb, 0x100);
    let c_0 = s_dag.const_u64(0);
    let zf_cmp = s_dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        v_x,
        c_0,
        AbsFlagPub::Const(false),
    );
    let mut slot_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut slot_regs,
        REG_RDI,
        Width::W64,
        true,
        abs_word_const(0x10),
    );
    write_reg_local(
        &mut slot_regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_from_node(rsp_node),
    );
    write_reg_local(
        &mut slot_regs,
        REG_RAX,
        Width::W64,
        true,
        abs_word_from_node(v_x),
    );
    let base_slot = BlockSlot {
        entry_ymm: None,
        num_vars: 2,
        outer_vars: 2,
        header_vars: Vec::new(),
        entry_node_len: s_dag.nodes.len() as u16,
        entry_nodes: s_dag.nodes.clone().into(),
        assumptions: vec![Constraint::FlagEq {
            flag_node: zf_cmp,
            val: true,
        }],
        entry_core: SymCoreState {
            regs: slot_regs,
            flags: SymFlags {
                cf: AbsFlag::Const(true),
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Sym(zf_cmp),
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            },
            rip: code_base,
        },
        entry_overrides: vec![
            TrackedMemByte {
                region_idx: 0,
                off: 0x40, // below RSP (0x100)
                val: AbsByte::Const(0xaa),
            },
            TrackedMemByte {
                region_idx: 0,
                off: 0x120, // above RSP (0x100)
                val: AbsByte::Const(0xbb),
            },
        ],
        loop_scope: None,
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };

    let mut e_dag = s_dag.clone();
    let e_id_subst = vec![e_dag.var(0), e_dag.var(1)];
    let mut dest_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut dest_regs,
        REG_RDI,
        Width::W64,
        true,
        abs_word_from_node(v_x),
    );
    write_reg_local(
        &mut dest_regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_from_node(rsp_node),
    );
    write_reg_local(
        &mut dest_regs,
        REG_RAX,
        Width::W64,
        true,
        abs_word_from_node(v_x),
    );
    let dest_core = SymCoreState {
        regs: dest_regs,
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
    let dest_ovs = vec![TrackedMemByte {
        region_idx: 0,
        off: 0x120,
        val: AbsByte::Const(0xbb),
    }];

    // Without `extra_drop_regs[REG_RDI]`, the callee-saved Const-vs-PubExpr guard blocks widening.
    let mut slots_blocked = vec![base_slot.clone()];
    let mut ctx_blocked = ProofCtx::new(Vec::new());
    let no_extra = [false; 16];
    assert!(
        !widen_slot_for_join(
            &mut slots_blocked,
            0,
            &e_id_subst,
            &mut e_dag,
            &mut ctx_blocked,
            &dest_core,
            &dest_ovs,
            false,
            &no_extra,
            false,
            None,
        ),
        "callee-saved RDI Const vs PubExpr mismatch should block widening without extra_drop_regs"
    );

    // With `extra_drop_regs[REG_RDI] = true` + `drop_all_flag_eqs` + `drop_all_status_flags`
    // + `dead_stack_rsp_off = Some(0x100)`, widening succeeds in one shot!
    let mut slots_ok = vec![base_slot];
    let mut ctx_ok = ProofCtx::new(Vec::new());
    let mut drop_rdi = [false; 16];
    drop_rdi[REG_RDI as usize] = true;
    assert!(widen_slot_for_join(
        &mut slots_ok,
        0,
        &e_id_subst,
        &mut e_dag,
        &mut ctx_ok,
        &dest_core,
        &dest_ovs,
        true,
        &drop_rdi,
        true,
        Some(0x100),
    ));
    assert!(slots_ok[0].assumptions.is_empty());
    let rdi_base = (REG_RDI as usize) * 8;
    assert!((rdi_base..rdi_base + 8).all(|k| slots_ok[0].entry_core.regs[k] == AbsByte::Secret));
    assert_eq!(slots_ok[0].entry_core.flags.cf, AbsFlag::Secret);
    assert_eq!(slots_ok[0].entry_core.flags.zf, AbsFlag::Secret);
    assert_eq!(slots_ok[0].entry_core.flags.df, AbsFlag::Const(false));
    assert_eq!(slots_ok[0].entry_overrides.len(), 1);
    assert_eq!(slots_ok[0].entry_overrides[0].off, 0x120);
}

#[test]
fn test_stack_cmp_discriminant_mismatch() {
    use uws_ct_explorer::explorer::stack_cmp_discriminant_mismatch;
    use uws_x86_ct::symbolic::domain::{AbsByte, TrackedMemByte};

    let code_base: u64 = 0x14000_2000;
    let code = vec![
        0x48, 0x83, 0xbc, 0x24, 0x88, 0x00, 0x00, 0x00, 0x00, // +0x00: cmpq $0x0, 0x88(%rsp)
        0x66, 0x83, 0xbc, 0x24, 0x88, 0x00, 0x00, 0x00, 0x01, // +0x09: cmpw $0x1, 0x88(%rsp)
        0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, // +0x12: mov 0x88(%rsp), %rax
    ];
    for off in [0x00usize, 0x09, 0x12] {
        assert!(
            decode_x86_64(&code, off, code_base + (off as u64)).is_some(),
            "decode failed at +0x{off:x}"
        );
    }

    let rsp_off: u32 = 0x100;
    let field_off: u32 = rsp_off + 0x88;

    let make_const_ovs = |v: u64| -> Vec<TrackedMemByte> {
        (0u32..8)
            .map(|k| TrackedMemByte {
                region_idx: 0,
                off: field_off + k,
                val: AbsByte::Const(((v >> (8 * k)) & 0xff) as u8),
            })
            .collect()
    };
    let make_pub_ovs = |node: u16| -> Vec<TrackedMemByte> {
        (0u32..8)
            .map(|k| TrackedMemByte {
                region_idx: 0,
                off: field_off + k,
                val: AbsByte::PubExpr {
                    node,
                    byte_idx: k as u8,
                },
            })
            .collect()
    };

    let ovs_c0 = make_const_ovs(0);
    let ovs_c1 = make_const_ovs(1);
    let ovs_pub = make_pub_ovs(2);
    let ovs_pub_other = make_pub_ovs(5);

    let cmpq_rip = code_base;
    let cmpw_rip = code_base + 0x09;
    let mov_rip = code_base + 0x12;

    // Const(0) vs PubExpr at cmpq $0, 0x88(%rsp) -> true in both directions
    assert!(stack_cmp_discriminant_mismatch(
        code_base,
        &code,
        cmpq_rip,
        Some(rsp_off),
        &ovs_c0,
        &ovs_pub,
    ));
    assert!(stack_cmp_discriminant_mismatch(
        code_base,
        &code,
        cmpq_rip,
        Some(rsp_off),
        &ovs_pub,
        &ovs_c0,
    ));

    // Const(0) vs Const(1) at cmpw $1, 0x88(%rsp) -> true
    assert!(stack_cmp_discriminant_mismatch(
        code_base,
        &code,
        cmpw_rip,
        Some(rsp_off),
        &ovs_c0,
        &ovs_c1,
    ));

    // Const(0) vs Const(0) and PubExpr vs PubExpr at cmpq -> false
    assert!(!stack_cmp_discriminant_mismatch(
        code_base,
        &code,
        cmpq_rip,
        Some(rsp_off),
        &ovs_c0,
        &ovs_c0,
    ));
    assert!(!stack_cmp_discriminant_mismatch(
        code_base,
        &code,
        cmpq_rip,
        Some(rsp_off),
        &ovs_pub,
        &ovs_pub_other,
    ));

    // mov 0x88(%rsp), %rax -> false
    assert!(!stack_cmp_discriminant_mismatch(
        code_base,
        &code,
        mov_rip,
        Some(rsp_off),
        &ovs_c0,
        &ovs_pub,
    ));

    // rsp_off = None -> false
    assert!(!stack_cmp_discriminant_mismatch(
        code_base, &code, cmpq_rip, None, &ovs_c0, &ovs_pub,
    ));
}

#[test]
fn test_stack_qword_arg_zext_pack_bytes_subsumption() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, raw_word_node_w64_from_word};
    use uws_ct_explorer::explorer::prove_abs_byte_embed_subsumes;
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsWord, SymNode};
    use uws_x86_ct::symbolic::edge::check_abs_byte_embed_subsumes;

    let mut src_dag = SymDag::new(1);
    let v = src_dag.var(0);
    let aw = AbsWord {
        bytes: [
            AbsByte::PubExpr {
                node: v,
                byte_idx: 0,
            },
            AbsByte::PubExpr {
                node: v,
                byte_idx: 1,
            },
            AbsByte::PubExpr {
                node: v,
                byte_idx: 2,
            },
            AbsByte::PubExpr {
                node: v,
                byte_idx: 3,
            },
            AbsByte::Const(0),
            AbsByte::Const(0),
            AbsByte::Const(0),
            AbsByte::Const(0),
        ],
    };
    let pack_n = raw_word_node_w64_from_word(&mut src_dag, aw)
        .expect("raw_word_node_w64_from_word should pack zext qword");
    assert!(
        matches!(
            src_dag.nodes.get(pack_n as usize),
            Some(SymNode::PackBytes { .. })
        ),
        "expected SymNode::PackBytes, got {:?}",
        src_dag.nodes.get(pack_n as usize)
    );

    let dst_nodes = [SymNode::Var(0)];
    let var_subst = [pack_n];
    let node_map = [pack_n];
    let mut ctx = ProofCtx::new(Vec::new());

    for byte_idx in 0..8usize {
        let dst_b = AbsByte::PubExpr {
            node: 0,
            byte_idx: byte_idx as u8,
        };
        let src_b = aw.bytes[byte_idx];
        let eq_step =
            prove_abs_byte_embed_subsumes(&mut src_dag, &mut ctx, dst_b, &node_map, src_b)
                .unwrap_or_else(|()| {
                    panic!("prove_abs_byte_embed_subsumes failed for byte {byte_idx}")
                });
        assert!(
            check_abs_byte_embed_subsumes(
                &dst_nodes,
                dst_nodes.len(),
                1,
                &src_dag.nodes,
                src_dag.num_vars,
                &var_subst,
                &node_map,
                &ctx.steps,
                dst_b,
                src_b,
                eq_step,
            ),
            "check_abs_byte_embed_subsumes failed for byte {byte_idx}"
        );
    }
}

#[test]
fn test_select_primary_affine_gpr_prefers_latch_counter() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_ct_dag::loops::{AffineStride, ChangedGpr, select_primary_affine_gpr};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, FlagId};

    let mut h_dag = SymDag::new(1);
    let h_0 = h_dag.const_u64(0);
    let h_1 = h_dag.const_u64(1);

    let mut back_dag = SymDag::new(1);
    let v_lim = back_dag.var(0);
    let b_0 = back_dag.const_u64(0);
    let b_1 = back_dag.const_u64(1);
    let b_2 = back_dag.const_u64(2);
    let b_4 = back_dag.const_u64(4);

    let cg_r15 = ChangedGpr {
        reg: 15,
        snap_node: h_0,
        snap_in_back: b_0,
        back_node: b_1,
    };
    let cg_r11_s2 = ChangedGpr {
        reg: 11,
        snap_node: h_0,
        snap_in_back: b_0,
        back_node: b_2,
    };
    let gprs_s2 = [
        (cg_r15, AffineStride::Pos(1)),
        (cg_r11_s2, AffineStride::Pos(2)),
    ];

    // 1. Direct latch compare on `r11 = 2` prefers stride-2 counter (defers to `IterCount`).
    let f_direct = back_dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        b_2,
        v_lim,
        AbsFlagPub::Const(false),
    );
    let mut ctx1 = ProofCtx::new(vec![Constraint::FlagEq {
        flag_node: f_direct,
        val: true,
    }]);
    ctx1.import_premises_and_saturate(&mut back_dag);
    assert!(select_primary_affine_gpr(&h_dag, &back_dag, &ctx1, &gprs_s2).is_none());

    // 2. Stride-shifted latch compare on `r11 + 2 = 4` (`cs_off + 2 <= cs_bytes`) also skips flag `r15`.
    let f_shifted = back_dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        b_4,
        v_lim,
        AbsFlagPub::Const(false),
    );
    let mut ctx2 = ProofCtx::new(vec![Constraint::FlagEq {
        flag_node: f_shifted,
        val: true,
    }]);
    ctx2.import_premises_and_saturate(&mut back_dag);
    assert!(select_primary_affine_gpr(&h_dag, &back_dag, &ctx2, &gprs_s2).is_none());

    // 3. Unit-stride latch counter `r11` (`1 -> 2`) is chosen over non-latch boolean flag `r15`.
    let cg_r11_s1 = ChangedGpr {
        reg: 11,
        snap_node: h_1,
        snap_in_back: b_1,
        back_node: b_2,
    };
    let gprs_s1 = [
        (cg_r15, AffineStride::Pos(1)),
        (cg_r11_s1, AffineStride::Pos(1)),
    ];
    let picked = select_primary_affine_gpr(&h_dag, &back_dag, &ctx1, &gprs_s1)
        .expect("unit-stride latch counter selected");
    assert_eq!(picked.0.reg, 11);
}

#[test]
fn test_synthesize_loop_header_non_affine_stack_slot_and_offset_coupling() {
    use uws_ct_dag::dag::{
        ProofCtx, SymDag, abs_word_const, abs_word_from_node, lookup_override_local,
        raw_word_node_w64, write_reg_local,
    };
    use uws_ct_dag::loops::{BlockEntrySnap, HeaderVarKind, synthesize_loop_header};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, SymNode, TrackedMemByte,
    };
    use uws_x86_ct::symbolic::step::SymCoreState;

    let flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    };

    // Case 1: Extension loop header pattern:
    // - `0x60(%rsp)` holds non-affine cursor `pos` (`rdi_0 + 2` on entry, `next_pos` on back-edge)
    // - `%rdi` holds `pos + 4` (`Add(rdi_0, 6)` on entry, `AddrVal(next_pos, +4)` on back-edge)
    // - `%rax` holds an unrelated value on entry (`Const(3)`) and `next_pos` on back-edge
    // - `%r13` holds loop-invariant `rec_end <= 2048`
    // - `%r8` holds `%rcx + 4` (GPR-to-GPR non-affine offset coupling)
    // - `0x68(%rsp)` holds an exact stack spill of `%rcx` (non-affine GPR spill)
    let mut snap_dag = SymDag::new(5);
    let s_rsp = snap_dag.var(0);
    let s_rdi0 = snap_dag.var(1);
    let s_r13 = snap_dag.var(2);
    let s_rcx0 = snap_dag.var(3);
    let s_lim = snap_dag.var(4);
    let s_c2048 = snap_dag.const_u64(2048);
    let s_c6 = snap_dag.const_u64(6);
    let s_pos0 = snap_dag.addr_offset(s_rdi0, 2);
    let s_rdi_entry = snap_dag.alu_val(Width::W64, AluOp::Add, s_rdi0, s_c6);
    let s_r8_entry = snap_dag.addr_offset(s_rcx0, 4);
    let snap_assumps = vec![
        Constraint::Ule {
            a: s_r13,
            b: s_c2048,
        },
        Constraint::Ule {
            a: s_lim,
            b: s_c2048,
        },
        Constraint::Ule {
            a: s_pos0,
            b: s_r13,
        },
        Constraint::Ule {
            a: s_rdi_entry,
            b: s_r13,
        },
        Constraint::Ule {
            a: s_rcx0,
            b: s_lim,
        },
        Constraint::Ule {
            a: s_r8_entry,
            b: s_lim,
        },
    ];
    let mut snap_ctx = ProofCtx::new(snap_assumps.clone());
    snap_ctx.import_premises_and_saturate(&mut snap_dag);

    let mut snap_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut snap_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(s_rsp),
    );
    write_reg_local(&mut snap_regs, 0, Width::W64, true, abs_word_const(3)); // rax unrelated on entry
    write_reg_local(
        &mut snap_regs,
        7,
        Width::W64,
        true,
        abs_word_from_node(s_rdi_entry),
    ); // rdi = pos0 + 4
    write_reg_local(
        &mut snap_regs,
        1,
        Width::W64,
        true,
        abs_word_from_node(s_rcx0),
    ); // rcx
    write_reg_local(
        &mut snap_regs,
        8,
        Width::W64,
        true,
        abs_word_from_node(s_r8_entry),
    ); // r8 = rcx + 4
    write_reg_local(
        &mut snap_regs,
        13,
        Width::W64,
        true,
        abs_word_from_node(s_r13),
    ); // r13 = rec_end
    write_reg_local(
        &mut snap_regs,
        14,
        Width::W64,
        true,
        abs_word_from_node(s_lim),
    ); // r14 = lim
    let mut snap_ovs = Vec::new();
    let aw_pos0 = abs_word_from_node(s_pos0);
    let aw_rcx0 = abs_word_from_node(s_rcx0);
    for k in 0..8usize {
        snap_ovs.push(TrackedMemByte {
            region_idx: 0,
            off: 0x60 + k as u32,
            val: aw_pos0.bytes[k],
        });
        snap_ovs.push(TrackedMemByte {
            region_idx: 0,
            off: 0x68 + k as u32,
            val: aw_rcx0.bytes[k],
        });
    }
    let snap = BlockEntrySnap {
        rip: 0x2000,
        dag: snap_dag,
        assumptions: snap_assumps,
        steps: snap_ctx.steps,
        core: SymCoreState {
            regs: snap_regs,
            flags,
            rip: 0x2000,
        },
        ovs: snap_ovs,
        prs: Vec::new(),
    };

    // Back-edge: fresh symbolic `next_pos` (var 5) and `next_rcx` (var 6).
    let mut back_dag = SymDag::new(7);
    let b_rsp = back_dag.var(0);
    let b_r13 = back_dag.var(2);
    let b_lim = back_dag.var(4);
    let b_next_pos = back_dag.var(5);
    let b_next_rcx = back_dag.var(6);
    let b_c2048 = back_dag.const_u64(2048);
    let b_rdi_back = back_dag.addr_offset(b_next_pos, 4);
    let b_r8_back = back_dag.addr_offset(b_next_rcx, 4);
    let latch_cf = back_dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: b_rdi_back,
        b: b_r13,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let back_assumps = vec![
        Constraint::Ule {
            a: b_r13,
            b: b_c2048,
        },
        Constraint::Ule {
            a: b_lim,
            b: b_c2048,
        },
        Constraint::Ule {
            a: b_next_pos,
            b: b_r13,
        },
        Constraint::Ule {
            a: b_rdi_back,
            b: b_r13,
        },
        Constraint::Ule {
            a: b_next_rcx,
            b: b_lim,
        },
        Constraint::Ule {
            a: b_r8_back,
            b: b_lim,
        },
        Constraint::FlagEq {
            flag_node: latch_cf,
            val: true,
        },
    ];
    let mut back_ctx = ProofCtx::new(back_assumps);
    back_ctx.import_premises_and_saturate(&mut back_dag);

    let mut back_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut back_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(b_rsp),
    );
    write_reg_local(
        &mut back_regs,
        0,
        Width::W64,
        true,
        abs_word_from_node(b_next_pos),
    );
    write_reg_local(
        &mut back_regs,
        7,
        Width::W64,
        true,
        abs_word_from_node(b_rdi_back),
    );
    write_reg_local(
        &mut back_regs,
        1,
        Width::W64,
        true,
        abs_word_from_node(b_next_rcx),
    );
    write_reg_local(
        &mut back_regs,
        8,
        Width::W64,
        true,
        abs_word_from_node(b_r8_back),
    );
    write_reg_local(
        &mut back_regs,
        13,
        Width::W64,
        true,
        abs_word_from_node(b_r13),
    );
    write_reg_local(
        &mut back_regs,
        14,
        Width::W64,
        true,
        abs_word_from_node(b_lim),
    );
    let mut back_ovs = Vec::new();
    let aw_np = abs_word_from_node(b_next_pos);
    let aw_nr = abs_word_from_node(b_next_rcx);
    for k in 0..8usize {
        back_ovs.push(TrackedMemByte {
            region_idx: 0,
            off: 0x60 + k as u32,
            val: aw_np.bytes[k],
        });
        back_ovs.push(TrackedMemByte {
            region_idx: 0,
            off: 0x68 + k as u32,
            val: aw_nr.bytes[k],
        });
    }
    let back_core = SymCoreState {
        regs: back_regs,
        flags,
        rip: 0x2000,
    };

    let mut synth = synthesize_loop_header(
        5,
        5,
        false,
        &[],
        &snap,
        &mut back_dag,
        &mut back_ctx,
        &back_core,
        &back_ovs,
        &[],
    )
    .expect("non-affine stack slot + offset coupling synthesis should succeed");

    // 1) `0x60(%rsp)` is promoted to `HeaderVarKind::StackSlot { off: 0x60 }` and preserved in `ovs`.
    let slot60_idx = synth
        .header_vars
        .iter()
        .position(|k| *k == HeaderVarKind::StackSlot { off: 0x60 })
        .expect("expected HeaderVarKind::StackSlot { off: 0x60 }");
    let slot60_node = synth.dag.var(synth.outer_vars + slot60_idx as u16);
    for k in 0..8usize {
        assert_eq!(
            lookup_override_local(&synth.ovs, 0, 0x60 + k as u32),
            Some(AbsByte::PubExpr {
                node: slot60_node,
                byte_idx: k as u8
            }),
            "0x60(%rsp) byte {k} must preserve slot60_node"
        );
    }

    // 2) `%rdi` is coupled as `addr_offset(slot60_node, 4)` (not a separate RegVal { reg: 7 }).
    assert!(
        !synth
            .header_vars
            .contains(&HeaderVarKind::RegVal { reg: 7 }),
        "%rdi should be derived from 0x60(%rsp) + 4 rather than an independent RegVal"
    );
    let h_rdi = raw_word_node_w64(&mut synth.dag, &synth.core.regs, 7)
        .expect("%rdi must remain 64-bit public");
    let expected_rdi = synth.dag.addr_offset(slot60_node, 4);
    assert_eq!(h_rdi, expected_rdi);

    // 3) `Ule(slot60_node + 4, r13)` is emitted in `assumptions`.
    let h_r13 = synth.dag.var(2);
    assert!(
        synth
            .assumptions
            .iter()
            .any(|c| matches!(c, Constraint::Ule { a, b } if *a == expected_rdi && *b == h_r13)),
        "expected Ule(slot60 + 4, r13) in assumptions: {:?}",
        synth.assumptions
    );

    // 4) `%r8` is coupled as `addr_offset(%rcx, 4)` and `0x68(%rsp)` mirrors `%rcx` without a new StackSlot var.
    let h_rcx = raw_word_node_w64(&mut synth.dag, &synth.core.regs, 1)
        .expect("%rcx must remain 64-bit public");
    let h_r8 = raw_word_node_w64(&mut synth.dag, &synth.core.regs, 8)
        .expect("%r8 must remain 64-bit public");
    assert_eq!(h_r8, synth.dag.addr_offset(h_rcx, 4));
    assert!(
        !synth
            .header_vars
            .contains(&HeaderVarKind::RegVal { reg: 8 }),
        "%r8 should be derived from %rcx + 4"
    );
    assert!(
        !synth
            .header_vars
            .contains(&HeaderVarKind::StackSlot { off: 0x68 }),
        "0x68(%rsp) should mirror %rcx without a separate StackSlot var"
    );
    for k in 0..8usize {
        assert_eq!(
            lookup_override_local(&synth.ovs, 0, 0x68 + k as u32),
            Some(AbsByte::PubExpr {
                node: h_rcx,
                byte_idx: k as u8
            }),
            "0x68(%rsp) byte {k} must mirror %rcx"
        );
    }
}

#[test]
fn test_sha256_need1_sub_addrval_norm_and_affine_stride() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, raw_word_node_w64};
    use uws_ct_dag::loops::{BlockEntrySnap, HeaderVarKind, synthesize_loop_header};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, SymNode, check_proof_steps,
    };
    use uws_x86_ct::symbolic::step::SymCoreState;

    // Part 1: `Sub(AddrVal(n, -1), k) == AddrVal(Sub(n, k), -1)` and
    // `Ule(AddrVal(k, +65), n)` from `need == 1`, `Ule(k, n - need)`, `Ule(64, (n - need) - k)`.
    let mut dag = SymDag::new(3);
    let n = dag.var(0);
    let buf_len = dag.var(1);
    let k = dag.var(2);
    let c63 = dag.const_u64(63);
    let c64 = dag.const_u64(64);
    let c2048 = dag.const_u64(2048);
    let need = dag.alu_val(Width::W64, AluOp::Sub, c64, buf_len);
    let n_minus_need = dag.alu_val(Width::W64, AluOp::Sub, n, need);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, n_minus_need, k);
    let k_plus_65 = dag.addr_offset(k, 65);
    let eq_buf63_zf = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: buf_len,
        b: c63,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let assumps = vec![
        Constraint::Ule { a: n, b: c2048 },
        Constraint::Ule { a: buf_len, b: c63 },
        Constraint::FlagEq {
            flag_node: eq_buf63_zf,
            val: true,
        },
        Constraint::Ule { a: need, b: n },
        Constraint::Ule {
            a: k,
            b: n_minus_need,
        },
        Constraint::Ule { a: c64, b: rem },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let (norm_rem, eq_rem) = ctx.normalize_node(&mut dag, rem);
    let sub_nk = dag.alu_val(Width::W64, AluOp::Sub, n, k);
    let expected_norm = dag.addr_offset(sub_nk, 0u64.wrapping_sub(1));
    assert_eq!(
        norm_rem, expected_norm,
        "Sub(AddrVal(n, -1), k) should normalize to AddrVal(Sub(n, k), -1)"
    );
    assert!(eq_rem.is_some());

    let ule_step = ctx.prove_ule(&mut dag, k_plus_65, n);
    assert!(
        ule_step.is_some(),
        "expected Ule(AddrVal(k, +65), n) to prove via normalized diff_n"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Part 2: `synthesize_loop_header` detects affine stride `+64` when `snap_in_back` is
    // symbolic `Sub(64, buf_len)` (normalizing to `Const(1)`) and `back_node` is `Const(65)`.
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
    let mut s_dag = SymDag::new(3);
    let s_rsp = s_dag.var(0);
    let s_n = s_dag.var(1);
    let s_blen = s_dag.var(2);
    let s_c63 = s_dag.const_u64(63);
    let s_c64 = s_dag.const_u64(64);
    let s_c2048 = s_dag.const_u64(2048);
    let s_need = s_dag.alu_val(Width::W64, AluOp::Sub, s_c64, s_blen);
    let s_rem0 = s_dag.alu_val(Width::W64, AluOp::Sub, s_n, s_need);
    let s_zf = s_dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: s_blen,
        b: s_c63,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let s_assumps = vec![
        Constraint::Ule { a: s_n, b: s_c2048 },
        Constraint::Ule {
            a: s_blen,
            b: s_c63,
        },
        Constraint::FlagEq {
            flag_node: s_zf,
            val: true,
        },
        Constraint::Ule { a: s_need, b: s_n },
    ];
    let mut s_ctx = ProofCtx::new(s_assumps.clone());
    s_ctx.import_premises_and_saturate(&mut s_dag);
    let mut s_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut s_regs, 4, Width::W64, true, abs_word_from_node(s_rsp));
    write_reg_local(&mut s_regs, 6, Width::W64, true, abs_word_from_node(s_n));
    write_reg_local(&mut s_regs, 2, Width::W64, true, abs_word_from_node(s_need));
    write_reg_local(&mut s_regs, 3, Width::W64, true, abs_word_from_node(s_rem0));
    let snap = BlockEntrySnap {
        rip: 0x3000,
        dag: s_dag,
        assumptions: s_assumps,
        steps: s_ctx.steps,
        core: SymCoreState {
            regs: s_regs,
            flags,
            rip: 0x3000,
        },
        ovs: Vec::new(),
        prs: Vec::new(),
    };

    let mut b_dag = SymDag::new(3);
    let b_rsp = b_dag.var(0);
    let b_n = b_dag.var(1);
    let b_blen = b_dag.var(2);
    let b_c63 = b_dag.const_u64(63);
    let b_c64 = b_dag.const_u64(64);
    let b_c65 = b_dag.const_u64(65);
    let b_c2048 = b_dag.const_u64(2048);
    let b_need = b_dag.alu_val(Width::W64, AluOp::Sub, b_c64, b_blen);
    let b_rem0 = b_dag.alu_val(Width::W64, AluOp::Sub, b_n, b_need);
    let b_rem1 = b_dag.alu_val(Width::W64, AluOp::Sub, b_rem0, b_c64);
    let b_zf = b_dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: b_blen,
        b: b_c63,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let b_assumps = vec![
        Constraint::Ule { a: b_n, b: b_c2048 },
        Constraint::Ule {
            a: b_blen,
            b: b_c63,
        },
        Constraint::FlagEq {
            flag_node: b_zf,
            val: true,
        },
        Constraint::Ule { a: b_need, b: b_n },
        Constraint::Ule {
            a: b_c64,
            b: b_rem0,
        },
    ];
    let mut b_ctx = ProofCtx::new(b_assumps);
    b_ctx.import_premises_and_saturate(&mut b_dag);
    let mut b_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut b_regs, 4, Width::W64, true, abs_word_from_node(b_rsp));
    write_reg_local(&mut b_regs, 6, Width::W64, true, abs_word_from_node(b_n));
    write_reg_local(&mut b_regs, 2, Width::W64, true, abs_word_from_node(b_c65));
    write_reg_local(&mut b_regs, 3, Width::W64, true, abs_word_from_node(b_rem1));
    let b_core = SymCoreState {
        regs: b_regs,
        flags,
        rip: 0x3000,
    };

    let mut synth = synthesize_loop_header(
        3,
        3,
        false,
        &[],
        &snap,
        &mut b_dag,
        &mut b_ctx,
        &b_core,
        &[],
        &[],
    )
    .expect("affine loop header synthesis should succeed with normalized snap_in_back");
    assert!(
        synth.header_vars.contains(&HeaderVarKind::IterCount),
        "expected HeaderVarKind::IterCount for +64/-64 affine pair"
    );
    assert!(
        !synth
            .header_vars
            .contains(&HeaderVarKind::RegVal { reg: 2 }),
        "%rdx (snap=64-buf_len==1, back=65) should be synthesized as affine +64*iter, not non-affine RegVal"
    );
    let h_rdx = raw_word_node_w64(&mut synth.dag, &synth.core.regs, 2)
        .expect("%rdx must remain 64-bit public");
    assert!(
        !matches!(synth.dag.nodes.get(h_rdx as usize), Some(SymNode::Var(_))),
        "%rdx must be an affine expression of Iter, got {:?}",
        synth.dag.nodes.get(h_rdx as usize)
    );
}

#[test]
fn test_widen_header_slot_transfers_bounds_on_regval_demotion() {
    use std::collections::HashSet;
    use uws_ct_dag::dag::{
        ProofCtx, SymDag, abs_word_from_node, raw_word_node_w64, write_reg_local,
    };
    use uws_ct_dag::loops::HeaderVarKind;
    use uws_ct_explorer::explorer::{BlockSlot, HeaderBackEdgeFailure, widen_header_slot};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, Constraint, SymFlags, SymNode};
    use uws_x86_ct::symbolic::step::SymCoreState;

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
    let mut h_dag = SymDag::new(3);
    let h_rsp = h_dag.var(0);
    let h_pt_len = h_dag.var(1);
    let h_iter = h_dag.var(2);
    let h_c16 = h_dag.const_u64(16);
    let h_c81 = h_dag.const_u64(81);
    let h_rbp = h_dag.mul_lo(Width::W64, false, h_iter, h_c16);
    let h_non_outer_ub = h_dag.addr_offset(h_rbp, 16);

    let mut h_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut h_regs, 4, Width::W64, true, abs_word_from_node(h_rsp));
    write_reg_local(
        &mut h_regs,
        7,
        Width::W64,
        true,
        abs_word_from_node(h_pt_len),
    );
    write_reg_local(&mut h_regs, 5, Width::W64, true, abs_word_from_node(h_rbp));

    let mut slot = BlockSlot {
        entry_ymm: None,
        num_vars: 3,
        outer_vars: 2,
        header_vars: vec![HeaderVarKind::IterCount],
        entry_node_len: h_dag.nodes.len() as u16,
        entry_nodes: h_dag.nodes.clone().into(),
        assumptions: vec![
            Constraint::Ule {
                a: h_pt_len,
                b: h_c81,
            },
            Constraint::Ult {
                a: h_rbp,
                b: h_pt_len,
            },
            Constraint::Ule { a: h_rbp, b: h_c81 },
            Constraint::Ult {
                a: h_rbp,
                b: h_non_outer_ub,
            },
        ],
        entry_core: SymCoreState {
            regs: h_regs,
            flags,
            rip: 0x381af,
        },
        entry_overrides: Vec::new(),
        loop_scope: Some(1),
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: true,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: false,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };

    // Back-edge where `%rbp` becomes `Add(MulLo(v_iter, 16), step)` (non-affine),
    // failing `16 * (v_iter + 1) == back_rbp` while still satisfying `back_rbp < pt_len <= 81`.
    let mut b_dag = SymDag::new(4);
    let b_rsp = b_dag.var(0);
    let b_pt_len = b_dag.var(1);
    let b_iter = b_dag.var(2);
    let b_step = b_dag.var(3);
    let b_c16 = b_dag.const_u64(16);
    let b_c81 = b_dag.const_u64(81);
    let b_old_rbp = b_dag.mul_lo(Width::W64, false, b_iter, b_c16);
    let b_next_rbp = b_dag.alu_val(Width::W64, AluOp::Add, b_old_rbp, b_step);
    let b_next_iter = b_dag.addr_offset(b_iter, 1);

    let mut b_ctx = ProofCtx::new(vec![
        Constraint::Ule {
            a: b_pt_len,
            b: b_c81,
        },
        Constraint::Ult {
            a: b_next_rbp,
            b: b_pt_len,
        },
    ]);
    b_ctx.import_premises_and_saturate(&mut b_dag);

    let mut b_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut b_regs, 4, Width::W64, true, abs_word_from_node(b_rsp));
    write_reg_local(
        &mut b_regs,
        7,
        Width::W64,
        true,
        abs_word_from_node(b_pt_len),
    );
    write_reg_local(
        &mut b_regs,
        5,
        Width::W64,
        true,
        abs_word_from_node(b_next_rbp),
    );

    let fail = HeaderBackEdgeFailure {
        h_idx: 1,
        var_subst: vec![b_rsp, b_pt_len, b_next_iter],
        back_dag: b_dag,
        back_ctx: b_ctx,
        dest_core: SymCoreState {
            regs: b_regs,
            flags,
            rip: 0x381af,
        },
        dest_ovs: Vec::new(),
        dest_prs: Vec::new(),
        dest_ymm: None,
    };

    let empty_written = HashSet::new();
    assert!(widen_header_slot(
        &mut slot,
        2,
        &[],
        &empty_written,
        false,
        fail
    ));
    assert!(
        slot.header_vars.contains(&HeaderVarKind::RegVal { reg: 5 }),
        "expected %rbp to be demoted to HeaderVarKind::RegVal {{ reg: 5 }}"
    );
    let mut check_dag = SymDag::from_nodes(slot.num_vars, (*slot.entry_nodes).clone());
    let new_rbp = raw_word_node_w64(&mut check_dag, &slot.entry_core.regs, 5)
        .expect("demoted %rbp must remain 64-bit public");
    let new_pt_len = raw_word_node_w64(&mut check_dag, &slot.entry_core.regs, 7)
        .expect("%rdi (pt_len) must remain 64-bit public");
    assert!(
        slot.assumptions.contains(&Constraint::Ult {
            a: new_rbp,
            b: new_pt_len
        }),
        "expected Ult(new_rbp, pt_len) to be transferred on RegVal demotion, got {:?}",
        slot.assumptions
    );
    assert!(
        slot.assumptions.iter().any(|c| matches!(
            c,
            Constraint::Ule { a, b } if *a == new_rbp && matches!(slot.entry_nodes[*b as usize], SymNode::Const(81))
        )),
        "expected Ule(new_rbp, 81) to be transferred on RegVal demotion, got {:?}",
        slot.assumptions
    );
    // Non-outer bound (`h_rbp + 16`) must NOT be transferred onto `new_rbp`.
    assert_eq!(
        slot.assumptions
            .iter()
            .filter(|c| matches!(c, Constraint::Ult { a, .. } if *a == new_rbp))
            .count(),
        1
    );
}

#[test]
fn test_failed_widen_sig_and_sym_nodes_struct_eq() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_ct_explorer::explorer::{
        BlockSlot, FailedWidenSig, WidenJoinOutcome, sym_nodes_struct_eq,
        widen_slot_for_join_with_sig,
    };
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, SymFlags, SymNode};

    // 1. Structural equality distinguishes `AddrVal(Var(0), +13)` from `AddrVal(Var(0), +8)`.
    let nodes1 = vec![
        SymNode::Var(0),
        SymNode::AddrVal {
            base: Some(0),
            index: None,
            scale: 1,
            disp: 13,
            mask: u64::MAX,
        },
    ];
    let nodes2 = vec![
        SymNode::Var(0),
        SymNode::AddrVal {
            base: Some(0),
            index: None,
            scale: 1,
            disp: 13,
            mask: u64::MAX,
        },
        SymNode::AddrVal {
            base: Some(0),
            index: None,
            scale: 1,
            disp: 8,
            mask: u64::MAX,
        },
    ];
    assert!(sym_nodes_struct_eq(&nodes1, 1, &nodes2, 1, 4));
    assert!(!sym_nodes_struct_eq(&nodes1, 1, &nodes2, 2, 4));

    // 2. `widen_slot_for_join_with_sig` skips a drop set that is a superset of `failed_widens`.
    let mut s_dag = SymDag::new(1);
    let v0 = s_dag.var(0);
    let mut slot_regs = [AbsByte::Secret; 128];
    for k in 0..8usize {
        slot_regs[4 * 8 + k] = AbsByte::Const(if k == 0 { 0x10 } else { 0 });
        slot_regs[12 * 8 + k] = AbsByte::PubExpr {
            node: v0,
            byte_idx: k as u8,
        };
        slot_regs[3 * 8 + k] = AbsByte::Const(if k == 0 { 7 } else { 0 });
    }
    let base_flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let mut slots = vec![BlockSlot {
        entry_ymm: None,
        num_vars: 1,
        outer_vars: 1,
        header_vars: Vec::new(),
        entry_node_len: s_dag.nodes.len() as u16,
        entry_nodes: s_dag.nodes.clone().into(),
        assumptions: Vec::new(),
        entry_core: SymCoreState {
            regs: slot_regs,
            flags: base_flags,
            rip: 0x1000,
        },
        entry_overrides: Vec::new(),
        loop_scope: None,
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: vec![FailedWidenSig {
            drop_reg_lo: 0,
            drop_reg_hi: 0xffu64 << ((12 - 8) * 8), // dropping R12 previously failed
            drop_flag: 0,
            dropped_assumps: Vec::new(),
            dropped_ovs: Vec::new(),
        }],
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    }];

    // Incoming state mismatches BOTH R12 (secret) and RBX (Const(9)) => superset of failed R12 drop.
    let mut dest_regs = slot_regs;
    for k in 0..8usize {
        dest_regs[12 * 8 + k] = AbsByte::Secret;
        dest_regs[3 * 8 + k] = AbsByte::Const(if k == 0 { 9 } else { 0 });
    }
    let mut e_dag = s_dag.clone();
    let mut e_ctx = ProofCtx::new(Vec::new());
    let id_subst = vec![e_dag.var(0)];
    let outcome = widen_slot_for_join_with_sig(
        &mut slots,
        0,
        &id_subst,
        &mut e_dag,
        &mut e_ctx,
        &SymCoreState {
            regs: dest_regs,
            flags: base_flags,
            rip: 0x1000,
        },
        &[],
        false,
        &[false; 16],
        false,
        None,
        &[0u8; 16],
    );
    assert!(matches!(outcome, WidenJoinOutcome::SkippedFailed));
    assert_eq!(slots[0].widen_count, 0);

    // Incoming state matching R12 and only differing on RBX (Const(9)) is NOT subsumed => widens and clears `failed_widens`.
    let mut dest_regs2 = slot_regs;
    for k in 0..8usize {
        dest_regs2[3 * 8 + k] = AbsByte::Const(if k == 0 { 9 } else { 0 });
    }
    let outcome2 = widen_slot_for_join_with_sig(
        &mut slots,
        0,
        &id_subst,
        &mut e_dag,
        &mut e_ctx,
        &SymCoreState {
            regs: dest_regs2,
            flags: base_flags,
            rip: 0x1000,
        },
        &[],
        false,
        &[false; 16],
        false,
        None,
        &[0u8; 16],
    );
    assert!(matches!(outcome2, WidenJoinOutcome::Widened(_)));
    assert_eq!(slots[0].widen_count, 1);
    assert!(slots[0].failed_widens.is_empty());
}

#[test]
fn test_compute_entry_dead_regs_cfg_explicit_kill_vs_ret_live_out() {
    use uws_ct_explorer::explorer::compute_entry_dead_regs_cfg;

    // `xor %eax, %eax; mov $7, %ecx; ret`: RAX (0) and RCX (1) are explicitly overwritten
    // before read => dead; R9 (9) is untouched up to `ret` => conservatively live-out (false)
    // so special-ABI helpers like `___rust_probestack` never kill volatile caller args.
    // 31 c0 = xor %eax, %eax; b9 07 00 00 00 = mov $7, %ecx; c3 = ret
    let code: [u8; 8] = [0x31, 0xc0, 0xb9, 0x07, 0x00, 0x00, 0x00, 0xc3];
    let dead = compute_entry_dead_regs_cfg(0x1000, &code, 0x1000, |_| false);
    assert!(dead[0], "RAX overwritten by xor %eax,%eax must be dead");
    assert!(dead[1], "RCX overwritten by mov $7,%ecx must be dead");
    assert!(
        !dead[9],
        "R9 preserved across ret must stay live (not dead)"
    );
    assert!(!dead[4], "RSP must never be dead");
}

#[test]
fn test_widen_slot_for_join_protects_must_pub_bytes() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_ct_explorer::explorer::{BlockSlot, WidenJoinOutcome, widen_slot_for_join_with_sig};
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, SymFlags};
    use uws_x86_ct::symbolic::step::SymCoreState;

    let mut s_dag = SymDag::new(1);
    let v0 = s_dag.var(0);
    let mut slot_regs = [AbsByte::Secret; 128];
    for k in 0..8usize {
        slot_regs[4 * 8 + k] = AbsByte::PubExpr {
            node: v0,
            byte_idx: k as u8,
        };
        // RDX (reg 2) holds Const(1)
        slot_regs[2 * 8 + k] = AbsByte::Const(if k == 0 { 1 } else { 0 });
    }
    let base_flags = SymFlags {
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Const(false),
        af: AbsFlag::Const(false),
        zf: AbsFlag::Const(false),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let mut slots = vec![BlockSlot {
        entry_ymm: None,
        num_vars: 1,
        outer_vars: 1,
        header_vars: Vec::new(),
        entry_node_len: s_dag.nodes.len() as u16,
        entry_nodes: s_dag.nodes.clone().into(),
        assumptions: Vec::new(),
        entry_core: SymCoreState {
            regs: slot_regs,
            flags: base_flags,
            rip: 0x1000,
        },
        entry_overrides: Vec::new(),
        loop_scope: None,
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    }];

    // Incoming state differs on RDX (Const(2)); RDX byte 0 is marked must-pub => cannot drop to Secret!
    let mut dest_regs = slot_regs;
    dest_regs[2 * 8] = AbsByte::Const(2);
    let mut e_dag = s_dag.clone();
    let mut e_ctx = ProofCtx::new(Vec::new());
    let id_subst = vec![e_dag.var(0)];
    let mut must_pub = [0u8; 16];
    must_pub[2] = 0x01; // RDX low byte is must-pub
    let outcome = widen_slot_for_join_with_sig(
        &mut slots,
        0,
        &id_subst,
        &mut e_dag,
        &mut e_ctx,
        &SymCoreState {
            regs: dest_regs,
            flags: base_flags,
            rip: 0x1000,
        },
        &[],
        false,
        &[false; 16],
        false,
        None,
        &must_pub,
    );
    assert!(matches!(outcome, WidenJoinOutcome::Blocked));
    assert_eq!(slots[0].widen_count, 0);
}

#[test]
fn test_plan_and_apply_widen_slot_preserves_untouched_rc_blocks() {
    use std::rc::Rc;
    use uws_ct_dag::dag::ProofCtx;
    use uws_ct_explorer::explorer::{
        BlockSlot, OwnedBlockCert, OwnedEdgeCert, OwnedTermCert, WidenPlanOutcome,
        apply_widen_slot_plan, plan_widen_slot_for_join,
    };
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, SymFlags};
    use uws_x86_ct::symbolic::step::SymCoreState;

    let mut s_dag = SymDag::new(1);
    let v0 = s_dag.var(0);
    let mut slot_regs = [AbsByte::Secret; 128];
    for k in 0..8usize {
        slot_regs[4 * 8 + k] = AbsByte::PubExpr {
            node: v0,
            byte_idx: k as u8,
        };
        slot_regs[2 * 8 + k] = AbsByte::Const(if k == 0 { 1 } else { 0 });
    }
    let base_flags = SymFlags {
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Const(false),
        af: AbsFlag::Const(false),
        zf: AbsFlag::Const(false),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let mk_edge = |target_block: u16| OwnedEdgeCert {
        target_block,
        var_subst: vec![v0],
        node_map: vec![0],
        edge_hyps: Vec::new(),
        edge_hyp_sources: Vec::new(),
        edge_steps: Vec::new(),
        assumption_proofs: Vec::new(),
        reg_eq_steps: [None; 128],
        flag_eq_steps: [None; 8],
        ov_eq_steps: Vec::new(),
    };
    let mk_block = |rip: u64, term: OwnedTermCert| {
        Rc::new(OwnedBlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: 0,
            fresh_vars: Vec::new(),
            entry_node_len: s_dag.nodes.len() as u16,
            nodes: s_dag.nodes.clone(),
            assumptions: Vec::new(),
            entry_core: SymCoreState {
                regs: slot_regs,
                flags: base_flags,
                rip,
            },
            entry_overrides: Vec::new(),
            steps: Vec::new(),
            inst_hints: Vec::new(),
            term,
        })
    };
    let mk_slot = |rip: u64, blk: Rc<OwnedBlockCert>| BlockSlot {
        entry_ymm: None,
        num_vars: 1,
        outer_vars: 1,
        header_vars: Vec::new(),
        entry_node_len: s_dag.nodes.len() as u16,
        entry_nodes: s_dag.nodes.clone().into(),
        assumptions: Vec::new(),
        entry_core: SymCoreState {
            regs: slot_regs,
            flags: base_flags,
            rip,
        },
        entry_overrides: Vec::new(),
        loop_scope: None,
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: Some(uws_ct_explorer::explorer::OwnedCertifiedBlock {
            base: blk,
            release: None,
        }),
    };

    let blk0 = mk_block(0x1000, OwnedTermCert::Jmp(mk_edge(2)));
    let blk1 = mk_block(0x1010, OwnedTermCert::Jmp(mk_edge(0)));
    let blk2 = mk_block(0x1020, OwnedTermCert::Jmp(mk_edge(2)));
    let orig_slots = vec![
        mk_slot(0x1000, blk0),
        mk_slot(0x1010, blk1),
        mk_slot(0x1020, blk2),
    ];

    let mut dest_regs = slot_regs;
    dest_regs[2 * 8] = AbsByte::Const(2);
    let mut e_dag = s_dag.clone();
    let mut e_ctx = ProofCtx::new(Vec::new());
    let id_subst = vec![e_dag.var(0)];
    let plan = match plan_widen_slot_for_join(
        &orig_slots[0],
        &id_subst,
        &mut e_dag,
        &mut e_ctx,
        &SymCoreState {
            regs: dest_regs,
            flags: base_flags,
            rip: 0x1000,
        },
        &[],
        false,
        &[false; 16],
        false,
        None,
        &[0u8; 16],
    ) {
        WidenPlanOutcome::Ready(p) => p,
        _ => panic!("expected Ready plan for non-must-pub RDX widening"),
    };

    let mut slots = orig_slots.clone();
    let _sig = apply_widen_slot_plan(&mut slots, 0, plan);
    assert_eq!(slots[0].widen_count, 1);
    assert_eq!(slots[0].entry_core.regs[2 * 8], AbsByte::Secret);
    assert!(
        !Rc::ptr_eq(
            &slots[1].final_block.as_ref().unwrap().base,
            &orig_slots[1].final_block.as_ref().unwrap().base,
        ),
        "slot 1 targets slot 0 and must be copy-on-write mutated"
    );
    assert!(
        Rc::ptr_eq(
            &slots[2].final_block.as_ref().unwrap().base,
            &orig_slots[2].final_block.as_ref().unwrap().base,
        ),
        "slot 2 does not target slot 0 and must stay zero-copy shared"
    );
}

#[test]
fn test_compute_entry_must_pub_bytes_protects_win64_stack_arg_ptrs() {
    use uws_ct_explorer::explorer::compute_entry_must_pub_bytes;

    // `mov %rsi, 0x48(%rsp); call +0x1; ret; ret`
    // 48 89 74 24 48 = mov %rsi, 0x48(%rsp)
    // e8 01 00 00 00 = call +1 (target = 0x100b)
    // c3             = ret
    // c3             = ret (callee)
    let code: [u8; 12] = [
        0x48, 0x89, 0x74, 0x24, 0x48, 0xe8, 0x01, 0x00, 0x00, 0x00, 0xc3, 0xc3,
    ];
    let (_must_pub, ptr_combine) =
        compute_entry_must_pub_bytes(0x1000, &code, 0x1000, |_| false, |_| false, [0, 0]);
    assert_ne!(
        ptr_combine[6] & (1u16 << 6),
        0,
        "RSI stored to Win64 outgoing stack arg [rsp+0x48] before Call must be marked in ptr_combine"
    );

    // Guard-branch pattern (`process_rx_records @ 0x14002d3ce`):
    //   0x1000: test %rcx, %rcx          (48 85 c9)
    //   0x1003: je +0x0b -> 0x1010       (74 0b)      [non-panic early return]
    //   0x1005: mov %rsi, 0x48(%rsp)     (48 89 74 24 48)
    //   0x100a: call +0x02 -> 0x1011     (e8 02 00 00 00)
    //   0x100f: ret                      (c3)
    //   0x1010: ret                      (c3)         [early return target]
    //   0x1011: ret                      (c3)         [callee]
    let guarded_code: [u8; 18] = [
        0x48, 0x85, 0xc9, 0x74, 0x0b, 0x48, 0x89, 0x74, 0x24, 0x48, 0xe8, 0x02, 0x00, 0x00, 0x00,
        0xc3, 0xc3, 0xc3,
    ];
    let (must_pub_g, ptr_combine_g) =
        compute_entry_must_pub_bytes(0x1000, &guarded_code, 0x1000, |_| false, |_| false, [0, 0]);
    assert_ne!(
        ptr_combine_g[6] & (1u16 << 6),
        0,
        "RSI stored to Win64 stack arg [rsp+0x48] after non-panic guard Jcc must be marked in ptr_combine"
    );
    assert_eq!(
        must_pub_g[6], 0,
        "post-Jcc ptr_combine scan must not mark non-pointer must_pub for RSI"
    );
}

#[test]
fn test_single_trace_cmov_ptr_secret_flag() {
    use uws_ct_dag::dag::{SymDag, abs_word_from_node, write_reg_local};
    use uws_ct_explorer::explorer::single_trace_cmov_ptr_secret_flag;
    use uws_x86_ct::isa::model::{AluOp, RegOrMem, Width, X86Inst};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, FlagId, MemRegionSpec, RegionDefault, RegionKind, SymFlags,
    };
    use uws_x86_ct::symbolic::step::SymCoreState;

    let mut dag = SymDag::new(2);
    let base = dag.var(0);
    let scalar = dag.var(1);
    let reg_len = dag.const_u64(0x18f0);
    let c_cb = dag.const_u64(0x18cb);
    let ptr_a = dag.addr_offset(base, 0x18aa);
    let ptr_b = dag.alu_val(Width::W64, AluOp::Add, base, c_cb);
    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: base,
        len_node: reg_len,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let flags_secret_zf = SymFlags {
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(&mut regs, 6, Width::W64, true, abs_word_from_node(ptr_a)); // %rsi
    write_reg_local(&mut regs, 0, Width::W64, true, abs_word_from_node(ptr_b)); // %rax
    write_reg_local(&mut regs, 1, Width::W64, true, abs_word_from_node(scalar)); // %rcx
    let core = SymCoreState {
        regs,
        flags: flags_secret_zf,
        rip: 0x14002d3c6,
    };

    // 1. `cmove %rax, %rsi` with two region pointers and Secret ZF -> promotes ZF.
    let cmove_ptrs = X86Inst::Cmovcc {
        cc: 0x4,
        width: Width::W64,
        dst_reg: 6,
        src: RegOrMem::Reg(0),
    };
    assert_eq!(
        single_trace_cmov_ptr_secret_flag(cmove_ptrs, &mut dag, &core, &regions),
        Some(FlagId::Zf)
    );

    // 2. Non-pointer scalars (`cmove %rcx, %rcx`) -> None (must not promote non-pointer cmov).
    let cmove_scalars = X86Inst::Cmovcc {
        cc: 0x4,
        width: Width::W64,
        dst_reg: 1,
        src: RegOrMem::Reg(1),
    };
    assert_eq!(
        single_trace_cmov_ptr_secret_flag(cmove_scalars, &mut dag, &core, &regions),
        None
    );

    // 3. Secret destination (`cmove %rax, %rdx` where %rdx is Secret) -> None.
    let cmove_secret_dst = X86Inst::Cmovcc {
        cc: 0x4,
        width: Width::W64,
        dst_reg: 2,
        src: RegOrMem::Reg(0),
    };
    assert_eq!(
        single_trace_cmov_ptr_secret_flag(cmove_secret_dst, &mut dag, &core, &regions),
        None
    );

    // 4. Multi-secret-flag condition (`cmovl`: SF + OF both Secret) -> None.
    let cmovl_ptrs = X86Inst::Cmovcc {
        cc: 0xc,
        width: Width::W64,
        dst_reg: 6,
        src: RegOrMem::Reg(0),
    };
    assert_eq!(
        single_trace_cmov_ptr_secret_flag(cmovl_ptrs, &mut dag, &core, &regions),
        None
    );
}

#[test]
fn test_infer_slot_var_subst_prune_dead_assumps_and_bounded_call_args() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_from_node, write_reg_local};
    use uws_ct_explorer::explorer::{
        BlockSlot, infer_slot_var_subst, prune_dead_assumptions, slot_bounded_call_arg_mask,
    };
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, Constraint, SymFlags};
    use uws_x86_ct::symbolic::step::SymCoreState;

    let mut s_dag = SymDag::new(3);
    let v_fixed = s_dag.var(0);
    let v_live = s_dag.var(1);
    let v_dead = s_dag.var(2);
    let c32 = s_dag.const_u64(32);
    let c64 = s_dag.const_u64(64);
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
    let mut s_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut s_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(v_fixed),
    );
    write_reg_local(&mut s_regs, 5, Width::W64, true, abs_word_from_node(v_live)); // %rbp bounded
    let s_core = SymCoreState {
        regs: s_regs,
        flags,
        rip: 0x4000,
    };
    let assumps = vec![
        Constraint::Ule { a: v_live, b: c32 },
        Constraint::Ule { a: v_dead, b: c64 },
    ];

    // 1. `prune_dead_assumptions` keeps the bound on live `%rbp` and drops the dead var bound.
    let pruned = prune_dead_assumptions(1, &s_dag, &s_core, &[], &assumps);
    assert_eq!(pruned, vec![Constraint::Ule { a: v_live, b: c32 }]);

    // 2. `slot_bounded_call_arg_mask` protects `%rbp` when it feeds a callee arg (`ptr_combine_deps`).
    let slot = BlockSlot {
        entry_ymm: None,
        num_vars: s_dag.num_vars,
        outer_vars: 1,
        header_vars: Vec::new(),
        entry_node_len: s_dag.nodes.len() as u16,
        entry_nodes: s_dag.nodes.clone().into(),
        assumptions: pruned,
        entry_core: s_core,
        entry_overrides: Vec::new(),
        loop_scope: None,
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };
    let mut deps = [0u16; 16];
    deps[5] = 1u16 << 5; // %rbp flows into a call arg
    let mask = slot_bounded_call_arg_mask(&slot, &deps);
    assert_ne!(
        mask & (1u16 << 5),
        0,
        "bounded %rbp flowing into a call arg should be protected"
    );

    // 3. `infer_slot_var_subst` remaps block-local `v_live` (Var 1) to `src_v` in `src_dag`.
    let mut src_dag = SymDag::new(2);
    let src_fixed = src_dag.var(0);
    let src_v = src_dag.var(1);
    let mut src_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut src_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(src_fixed),
    );
    write_reg_local(
        &mut src_regs,
        5,
        Width::W64,
        true,
        abs_word_from_node(src_v),
    );
    let src_core = SymCoreState {
        regs: src_regs,
        flags,
        rip: 0x4000,
    };
    let src_ctx = ProofCtx::new(Vec::new());
    let subst = infer_slot_var_subst(1, &slot, &mut src_dag, &src_ctx, &src_core, &[])
        .expect("infer_slot_var_subst should remap v_live -> src_v");
    assert_eq!(subst[0], src_fixed);
    assert_eq!(subst[1], src_v);
}

#[test]
fn test_plan_widen_preserves_ret_val_ub_on_jmp_to_ret() {
    use uws_ct_dag::dag::{ProofCtx, abs_word_from_node, write_reg_local};
    use uws_ct_explorer::explorer::{
        BlockSlot, WidenPlanOutcome, plan_widen_slot_for_join_with_prune,
    };
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, Constraint, SymFlags};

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
    // Slot at a 1-hop `Jmp -> Ret` trampoline (`mov %rax, %rdx; mov $1, %eax; jmp epilogue`)
    // holding `RAX = v_ret` with `Ule(v_ret, 96)`.
    let mut s_dag = SymDag::new(2);
    let rsp_n = s_dag.var(0);
    let v_ret = s_dag.var(1);
    let c96 = s_dag.const_u64(96);
    let mut s_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut s_regs, 4, Width::W64, true, abs_word_from_node(rsp_n));
    write_reg_local(&mut s_regs, 0, Width::W64, true, abs_word_from_node(v_ret));
    let slot = BlockSlot {
        entry_ymm: None,
        num_vars: s_dag.num_vars,
        outer_vars: 1,
        header_vars: Vec::new(),
        entry_node_len: s_dag.nodes.len() as u16,
        entry_nodes: s_dag.nodes.clone().into(),
        assumptions: vec![Constraint::Ule { a: v_ret, b: c96 }],
        entry_core: SymCoreState {
            regs: s_regs,
            flags,
            rip: 0x5000,
        },
        entry_overrides: Vec::new(),
        loop_scope: None,
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };

    // Incoming edge arrives with `RAX = src_ret` bounded only by `Ule(src_ret, 1460)` (not `<= 96`).
    let mut src_dag = SymDag::new(2);
    let src_rsp = src_dag.var(0);
    let src_ret = src_dag.var(1);
    let c1460 = src_dag.const_u64(1460);
    let mut src_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut src_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(src_rsp),
    );
    write_reg_local(
        &mut src_regs,
        0,
        Width::W64,
        true,
        abs_word_from_node(src_ret),
    );
    let src_core = SymCoreState {
        regs: src_regs,
        flags,
        rip: 0x5000,
    };
    let mut src_ctx = ProofCtx::new(vec![Constraint::Ule {
        a: src_ret,
        b: c1460,
    }]);
    src_ctx.import_premises_and_saturate(&mut src_dag);

    let killed = [false; 16];
    let must_pub = [0u8; 16];
    let subst = [src_rsp, src_ret];

    let blocked = plan_widen_slot_for_join_with_prune(
        &slot,
        &subst,
        &mut src_dag,
        &mut src_ctx,
        &src_core,
        &[],
        false,
        &killed,
        false,
        None,
        &must_pub,
        Some(1),
        None,
        true,
    );
    assert!(
        matches!(blocked, WidenPlanOutcome::Blocked),
        "is_jmp_to_ret=true must block dropping Ule(RAX, 96)"
    );

    let allowed = plan_widen_slot_for_join_with_prune(
        &slot,
        &subst,
        &mut src_dag,
        &mut src_ctx,
        &src_core,
        &[],
        false,
        &killed,
        false,
        None,
        &must_pub,
        Some(1),
        None,
        false,
    );
    assert!(
        matches!(allowed, WidenPlanOutcome::Ready(_)),
        "is_jmp_to_ret=false may drop non-essential Ule assumption on join"
    );
}

#[test]
fn test_compute_entry_dead_regs_cfg_with_ret_mask_win64() {
    use uws_ct_explorer::explorer::compute_entry_dead_regs_cfg_with_ret_mask;

    // 0x1000: mov eax, 1 (b8 01 00 00 00)
    // 0x1005: ret        (c3)
    // Under default mask (rax + Win64 callee-saved live-out), `r12` is live-out (not dead),
    // while `rcx`/`rdx`/`r8`/`r9`/`r10`/`r11` are dead, and `rax` is overwritten before `ret` (dead).
    // Under a custom ret_live_mask that omits `r12`, `r12` is dead too.
    let code = [0xb8u8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let win64_ret_mask: u16 = (1 << 0)
        | (1 << 3)
        | (1 << 4)
        | (1 << 5)
        | (1 << 6)
        | (1 << 7)
        | (1 << 12)
        | (1 << 13)
        | (1 << 14)
        | (1 << 15);
    let dead_win64 =
        compute_entry_dead_regs_cfg_with_ret_mask(0x1000, &code, 0x1000, win64_ret_mask, |_| false);
    assert!(dead_win64[0], "rax overwritten before ret is dead at entry");
    assert!(dead_win64[1], "rcx is caller-saved, dead at ret");
    assert!(
        !dead_win64[12],
        "r12 is Win64 callee-saved, live-out at ret"
    );

    let dead_no_r12 = compute_entry_dead_regs_cfg_with_ret_mask(
        0x1000,
        &code,
        0x1000,
        win64_ret_mask & !(1 << 12),
        |_| false,
    );
    assert!(
        dead_no_r12[12],
        "r12 is dead when excluded from ret_live_mask"
    );
}

#[test]
fn test_plan_widen_blocks_option_tag_gpr_with_bounded_stack_payload() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_from_node, write_reg_local};
    use uws_ct_explorer::explorer::{
        BlockSlot, WidenPlanOutcome, plan_widen_slot_for_join_with_prune,
    };
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, Constraint, SymFlags, TrackedMemByte};
    use uws_x86_ct::symbolic::step::SymCoreState;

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

    // Build `Some(n <= 1514)` state: `rbx = 1`, stack `[0xc8..0xd0] = PubExpr(n)`, `Ule(n, 1514)`.
    let mut some_dag = SymDag::new(2);
    let s_rsp = some_dag.var(0);
    let s_n = some_dag.var(1);
    let s_1514 = some_dag.const_u64(1514);
    let mut some_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut some_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(s_rsp),
    );
    some_regs[3 * 8] = AbsByte::Const(1);
    for k in 1..8 {
        some_regs[3 * 8 + k] = AbsByte::Const(0);
    }
    let some_ovs: Vec<TrackedMemByte> = (0..8u32)
        .map(|k| TrackedMemByte {
            region_idx: 0,
            off: 0xc8 + k,
            val: AbsByte::PubExpr {
                node: s_n,
                byte_idx: k as u8,
            },
        })
        .collect();
    let some_core = SymCoreState {
        regs: some_regs,
        flags,
        rip: 0x140010f50,
    };

    // Build `None` state: `rbx = 0`, stack `[0xc8..0xd0]` absent (`Secret`).
    let mut none_dag = SymDag::new(1);
    let n_rsp = none_dag.var(0);
    let mut none_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut none_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(n_rsp),
    );
    for k in 0..8 {
        none_regs[3 * 8 + k] = AbsByte::Const(0);
    }
    let none_core = SymCoreState {
        regs: none_regs,
        flags,
        rip: 0x140010f50,
    };

    let killed = [false; 16];
    let must_pub = [0u8; 16];

    // Direction 1: `Some(n <= 1514)` slot widened by incoming `None` edge -> Blocked.
    let some_slot = BlockSlot {
        entry_ymm: None,
        num_vars: 2,
        outer_vars: 1,
        header_vars: Vec::new(),
        entry_node_len: some_dag.nodes.len() as u16,
        entry_nodes: some_dag.nodes.clone().into(),
        assumptions: vec![Constraint::Ule { a: s_n, b: s_1514 }],
        entry_core: some_core,
        entry_overrides: some_ovs.clone(),
        loop_scope: Some(0),
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };
    let mut e_none_dag = none_dag.clone();
    let mut e_none_ctx = ProofCtx::new(Vec::new());
    let subst1 = [n_rsp, n_rsp];
    let out1 = plan_widen_slot_for_join_with_prune(
        &some_slot,
        &subst1,
        &mut e_none_dag,
        &mut e_none_ctx,
        &none_core,
        &[],
        false,
        &killed,
        false,
        None,
        &must_pub,
        Some(1),
        None,
        false,
    );
    assert!(
        matches!(out1, WidenPlanOutcome::Blocked),
        "Direction 1 (Some slot <- None edge) must block merging Option tag + bounded stack payload"
    );

    // Direction 2: `None` slot widened by incoming `Some(n <= 1514)` edge -> Blocked.
    let mut none_slot = BlockSlot {
        entry_ymm: None,
        num_vars: 1,
        outer_vars: 1,
        header_vars: Vec::new(),
        entry_node_len: none_dag.nodes.len() as u16,
        entry_nodes: none_dag.nodes.clone().into(),
        assumptions: Vec::new(),
        entry_core: none_core,
        entry_overrides: Vec::new(),
        loop_scope: Some(0),
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: true,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };
    let mut e_some_dag = some_dag.clone();
    let mut e_some_ctx = ProofCtx::new(vec![Constraint::Ule { a: s_n, b: s_1514 }]);
    e_some_ctx.import_premises_and_saturate(&mut e_some_dag);
    let subst2 = [s_rsp];
    let out2 = plan_widen_slot_for_join_with_prune(
        &none_slot,
        &subst2,
        &mut e_some_dag,
        &mut e_some_ctx,
        &some_core,
        &some_ovs,
        false,
        &killed,
        false,
        None,
        &must_pub,
        Some(1),
        None,
        false,
    );
    assert!(
        matches!(out2, WidenPlanOutcome::Blocked),
        "Direction 2 (None slot <- Some edge) must block merging Option tag + bounded stack payload"
    );

    // Loop header slot (`is_loop_header = true`) is NOT blocked so loop-carried bools still widen.
    none_slot.is_loop_header = true;
    let out3 = plan_widen_slot_for_join_with_prune(
        &none_slot,
        &subst2,
        &mut e_some_dag,
        &mut e_some_ctx,
        &some_core,
        &some_ovs,
        false,
        &killed,
        false,
        None,
        &must_pub,
        Some(1),
        None,
        false,
    );
    assert!(
        matches!(out3, WidenPlanOutcome::Ready(_)),
        "Loop header slot must still allow widening boolean GPR"
    );
}

#[test]
fn test_synthesize_loop_header_non_affine_const_gpr_cap_under_sym_latch() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_const, abs_word_from_node, write_reg_local};
    use uws_ct_dag::loops::{BlockEntrySnap, HeaderVarKind, synthesize_loop_header};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, SymNode,
    };
    use uws_x86_ct::symbolic::step::SymCoreState;

    let flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    };

    // Outer loop pattern (`http_copy_body_from_desc`):
    // - `r11` = symbolic latch bound `chunk_count` (`had_sym_latch = true`)
    // - `rdx` = unchanged constant capacity `4096`
    // - `r12` = affine IV (`0` -> `1`, stride `+1`, `r12 < r11`)
    // - `r10` = non-affine accumulator `out_pos` (`0` -> `var(2)` with `var(2) <= 4096`)
    let mut snap_dag = SymDag::new(2);
    let s_rsp = snap_dag.var(0);
    let s_cnt = snap_dag.var(1);
    let mut snap_ctx = ProofCtx::new(Vec::new());
    snap_ctx.import_premises_and_saturate(&mut snap_dag);
    let mut snap_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut snap_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(s_rsp),
    );
    write_reg_local(
        &mut snap_regs,
        11,
        Width::W64,
        true,
        abs_word_from_node(s_cnt),
    );
    write_reg_local(&mut snap_regs, 2, Width::W64, true, abs_word_const(4096));
    write_reg_local(&mut snap_regs, 12, Width::W64, true, abs_word_const(0));
    write_reg_local(&mut snap_regs, 10, Width::W64, true, abs_word_const(0));
    let snap = BlockEntrySnap {
        rip: 0x3000,
        dag: snap_dag,
        assumptions: Vec::new(),
        steps: snap_ctx.steps,
        core: SymCoreState {
            regs: snap_regs,
            flags,
            rip: 0x3000,
        },
        ovs: Vec::new(),
        prs: Vec::new(),
    };

    let mut back_dag = SymDag::new(3);
    let b_rsp = back_dag.var(0);
    let b_cnt = back_dag.var(1);
    let b_out_pos = back_dag.var(2);
    let b_c1 = back_dag.const_u64(1);
    let b_c4096 = back_dag.const_u64(4096);
    let latch_cf = back_dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: b_c1,
        b: b_cnt,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let back_assumps = vec![
        Constraint::Ule {
            a: b_out_pos,
            b: b_c4096,
        },
        Constraint::FlagEq {
            flag_node: latch_cf,
            val: true,
        },
    ];
    let mut back_ctx = ProofCtx::new(back_assumps);
    back_ctx.import_premises_and_saturate(&mut back_dag);
    let mut back_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut back_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(b_rsp),
    );
    write_reg_local(
        &mut back_regs,
        11,
        Width::W64,
        true,
        abs_word_from_node(b_cnt),
    );
    write_reg_local(&mut back_regs, 2, Width::W64, true, abs_word_const(4096));
    write_reg_local(&mut back_regs, 12, Width::W64, true, abs_word_const(1));
    write_reg_local(
        &mut back_regs,
        10,
        Width::W64,
        true,
        abs_word_from_node(b_out_pos),
    );
    let back_core = SymCoreState {
        regs: back_regs,
        flags,
        rip: 0x3000,
    };

    let mut synth = synthesize_loop_header(
        2,
        2,
        false,
        &[],
        &snap,
        &mut back_dag,
        &mut back_ctx,
        &back_core,
        &[],
        &[],
    )
    .expect("loop header synthesis should succeed");

    let r10_idx = synth
        .header_vars
        .iter()
        .position(|k| *k == HeaderVarKind::RegVal { reg: 10 })
        .expect("expected HeaderVarKind::RegVal { reg: 10 } for non-affine out_pos");
    let r10_node = synth.dag.var(synth.outer_vars + r10_idx as u16);
    let h_c4096 = synth.dag.const_u64(4096);
    assert!(
        synth.assumptions.contains(&Constraint::Ule {
            a: r10_node,
            b: h_c4096
        }),
        "non-affine GPR must inherit Ule(..., 4096) from unchanged const GPR rdx even when had_sym_latch is true; got assumptions={:?}",
        synth.assumptions
    );
}

#[test]
fn test_cmovcc_body_cmp_guard_and_widen_header_const_gpr_cap() {
    use std::collections::HashSet;
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_const, abs_word_from_node, write_reg_local};
    use uws_ct_dag::loops::HeaderVarKind;
    use uws_ct_explorer::explorer::{
        BlockSlot, HeaderBackEdgeFailure, collect_loop_body_cmp_imm_guards, widen_header_slot,
    };
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, Constraint, SymFlags};
    use uws_x86_ct::symbolic::step::SymCoreState;

    // Part 1: `cmp $0x1000, %rbx; mov $0x1000, %r14d; cmovb %rbx, %r14; ret`
    // (exact inlined `http_copy_body_from_desc` clamp at `fetch_metadata_oauth_token @ 0x1400198a8`)
    let code: [u8; 18] = [
        0x48, 0x81, 0xfb, 0x00, 0x10, 0x00, 0x00, // cmp $0x1000, %rbx
        0x41, 0xbe, 0x00, 0x10, 0x00, 0x00, // mov $0x1000, %r14d
        0x4c, 0x0f, 0x42, 0xf3, // cmovb %rbx, %r14
        0xc3, // ret
    ];
    let guards = collect_loop_body_cmp_imm_guards(0x1000, &code, 0x1000);
    assert!(
        guards.contains(&(3, 0x1000)),
        "expected Cmovcc unsigned clamp to record (RBX=3, 0x1000), got {guards:?}"
    );

    // Part 2: `widen_header_slot` promoting `rbx = Const(0)` (from zero-length fast-skip back-edge)
    // to `RegVal { reg: 3 }` against symbolic `back_rbx` with `Ule(back_rbx, 4096)` inherits `Ule(vp_n, 4096)`.
    let flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    };
    let mut h_dag = SymDag::new(2);
    let h_rsp = h_dag.var(0);
    let h_iter = h_dag.var(1);
    let mut h_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut h_regs, 4, Width::W64, true, abs_word_from_node(h_rsp));
    write_reg_local(&mut h_regs, 3, Width::W64, true, abs_word_const(0));
    write_reg_local(&mut h_regs, 9, Width::W64, true, abs_word_from_node(h_iter));
    let mut slot = BlockSlot {
        entry_ymm: None,
        num_vars: 2,
        outer_vars: 1,
        header_vars: vec![HeaderVarKind::IterCount],
        entry_node_len: h_dag.nodes.len() as u16,
        entry_nodes: h_dag.nodes.clone().into(),
        assumptions: Vec::new(),
        entry_core: SymCoreState {
            regs: h_regs,
            flags,
            rip: 0x1986f,
        },
        entry_overrides: Vec::new(),
        loop_scope: Some(1),
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: true,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: false,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };

    let mut b_dag = SymDag::new(3);
    let b_rsp = b_dag.var(0);
    let b_iter = b_dag.var(1);
    let b_chunk_len = b_dag.var(2);
    let b_c4096 = b_dag.const_u64(4096);
    let b_next_iter = b_dag.addr_offset(b_iter, 1);
    let mut b_ctx = ProofCtx::new(vec![Constraint::Ule {
        a: b_chunk_len,
        b: b_c4096,
    }]);
    b_ctx.import_premises_and_saturate(&mut b_dag);
    let mut b_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut b_regs, 4, Width::W64, true, abs_word_from_node(b_rsp));
    write_reg_local(
        &mut b_regs,
        3,
        Width::W64,
        true,
        abs_word_from_node(b_chunk_len),
    );
    write_reg_local(
        &mut b_regs,
        9,
        Width::W64,
        true,
        abs_word_from_node(b_next_iter),
    );

    let fail = HeaderBackEdgeFailure {
        h_idx: 1,
        var_subst: vec![b_rsp, b_next_iter],
        back_dag: b_dag,
        back_ctx: b_ctx,
        dest_core: SymCoreState {
            regs: b_regs,
            flags,
            rip: 0x1986f,
        },
        dest_ovs: Vec::new(),
        dest_prs: Vec::new(),
        dest_ymm: None,
    };
    let empty_written = HashSet::new();
    assert!(widen_header_slot(
        &mut slot,
        1,
        &[],
        &empty_written,
        false,
        fail
    ));
    let rbx_pos = slot
        .header_vars
        .iter()
        .position(|k| *k == HeaderVarKind::RegVal { reg: 3 })
        .expect("expected RBX promoted to HeaderVarKind::RegVal { reg: 3 }");
    let rbx_var = (slot.outer_vars as usize + rbx_pos) as u16;
    let rbx_node = slot
        .entry_nodes
        .iter()
        .position(|n| *n == uws_x86_ct::symbolic::domain::SymNode::Var(rbx_var))
        .expect("rbx var node") as u16;
    let c4096_node = slot
        .entry_nodes
        .iter()
        .position(|n| *n == uws_x86_ct::symbolic::domain::SymNode::Const(4096))
        .expect("Const(4096) node in widened header") as u16;
    assert!(
        slot.assumptions.contains(&Constraint::Ule {
            a: rbx_node,
            b: c4096_node
        }),
        "expected Ule(rbx, 4096) inherited from symbolic back_n; got {:?}",
        slot.assumptions
    );
}

#[test]
fn test_widen_header_slot_regval8_m3_only() {
    use std::collections::HashSet;
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_const, abs_word_from_node, write_reg_local};
    use uws_ct_dag::loops::HeaderVarKind;
    use uws_ct_explorer::explorer::{
        BlockSlot, HeaderBackEdgeFailure, infer_header_var_subst, widen_header_slot,
    };
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, SymFlags, SymNode};
    use uws_x86_ct::symbolic::step::SymCoreState;

    let flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    };
    let mut h_dag = SymDag::new(2);
    let h_rsp = h_dag.var(0);
    let h_iter = h_dag.var(1);
    let mut h_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut h_regs, 4, Width::W64, true, abs_word_from_node(h_rsp));
    write_reg_local(&mut h_regs, 9, Width::W64, true, abs_word_from_node(h_iter));
    // `r11` (`reg 11`) enters the header as `Const(0)` (`0x00` in byte 0, `0x00` in bytes `1..8`).
    write_reg_local(&mut h_regs, 11, Width::W64, true, abs_word_const(0));

    let base_slot = BlockSlot {
        entry_ymm: None,
        num_vars: 2,
        outer_vars: 1,
        header_vars: vec![HeaderVarKind::IterCount],
        entry_node_len: h_dag.nodes.len() as u16,
        entry_nodes: h_dag.nodes.clone().into(),
        assumptions: Vec::new(),
        entry_core: SymCoreState {
            regs: h_regs,
            flags,
            rip: 0x14002d02c,
        },
        entry_overrides: Vec::new(),
        loop_scope: Some(1),
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: true,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: false,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };

    let mut b_dag = SymDag::new(2);
    let b_rsp = b_dag.var(0);
    let b_iter = b_dag.var(1);
    let b_next_iter = b_dag.addr_offset(b_iter, 1);
    let mut b_ctx = ProofCtx::new(Vec::new());
    b_ctx.import_premises_and_saturate(&mut b_dag);
    let mut b_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut b_regs, 4, Width::W64, true, abs_word_from_node(b_rsp));
    write_reg_local(
        &mut b_regs,
        9,
        Width::W64,
        true,
        abs_word_from_node(b_next_iter),
    );
    // Back-edge has `r11` byte 0 = `Const(1)`, bytes `1..8` = `Secret` (e.g. `mov r11b, 1`).
    b_regs[11 * 8] = AbsByte::Const(1);

    let make_fail = || HeaderBackEdgeFailure {
        h_idx: 1,
        var_subst: vec![b_rsp, b_next_iter],
        back_dag: b_dag.clone(),
        back_ctx: b_ctx.clone(),
        dest_core: SymCoreState {
            regs: b_regs,
            flags,
            rip: 0x14002d02c,
        },
        dest_ovs: Vec::new(),
        dest_prs: Vec::new(),
        dest_ymm: None,
    };
    let empty_written = HashSet::new();

    // M3 mode: promotes `r11` byte 0 to `HeaderVarKind::RegVal8 { reg: 11 }`, keeping bytes 1..8 `Secret`.
    let mut m3_slot = base_slot.clone();
    assert!(widen_header_slot(
        &mut m3_slot,
        1,
        &[],
        &empty_written,
        true,
        make_fail(),
    ));
    let r11_pos = m3_slot
        .header_vars
        .iter()
        .position(|k| *k == HeaderVarKind::RegVal8 { reg: 11 })
        .expect("expected r11 promoted to HeaderVarKind::RegVal8 { reg: 11 }");
    let r11_var = (m3_slot.outer_vars as usize + r11_pos) as u16;
    let vp_n = m3_slot
        .entry_nodes
        .iter()
        .position(|n| *n == SymNode::Var(r11_var))
        .expect("expected RegVal8 var node in entry_nodes") as u16;
    assert_eq!(
        m3_slot.entry_core.regs[11 * 8],
        AbsByte::PubExpr {
            node: vp_n,
            byte_idx: 0,
        }
    );
    for k in 1..8 {
        assert_eq!(m3_slot.entry_core.regs[11 * 8 + k], AbsByte::Secret);
    }

    let mut s_dag0 = SymDag::new(1);
    let s_ctx0 = ProofCtx::new(Vec::new());
    let mut s_core0 = base_slot.entry_core;
    s_core0.regs[11 * 8] = AbsByte::Const(0);
    for k in 1..8 {
        s_core0.regs[11 * 8 + k] = AbsByte::Secret;
    }
    let subst0 = infer_header_var_subst(
        1,
        &m3_slot,
        &mut s_dag0,
        &s_ctx0,
        &s_core0,
        &[],
        false,
        false,
    )
    .expect("infer_header_var_subst on Const(0) entry edge");
    assert_eq!(s_dag0.eval_ground_u64(subst0[r11_var as usize]), Some(0));

    let mut s_dag1 = SymDag::new(2);
    let s_ctx1 = ProofCtx::new(Vec::new());
    let subst1 = infer_header_var_subst(
        1,
        &m3_slot,
        &mut s_dag1,
        &s_ctx1,
        &SymCoreState {
            regs: b_regs,
            flags,
            rip: 0x14002d02c,
        },
        &[],
        true,
        false,
    )
    .expect("infer_header_var_subst on Const(1) back-edge");
    assert_eq!(s_dag1.eval_ground_u64(subst1[r11_var as usize]), Some(1));

    // Non-M3 mode: M1/M2 behavior preserved (drops `r11` bytes to `Secret`, no `RegVal8` var added).
    let mut m2_slot = base_slot;
    assert!(widen_header_slot(
        &mut m2_slot,
        1,
        &[],
        &empty_written,
        false,
        make_fail(),
    ));
    assert!(
        !m2_slot
            .header_vars
            .iter()
            .any(|k| matches!(k, HeaderVarKind::RegVal8 { .. }))
    );
    assert_eq!(m2_slot.entry_core.regs[11 * 8], AbsByte::Secret);
}

#[test]
fn m3_synth_header_promotes_reg_val8_for_public_low_byte_with_secret_upper_bytes() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_from_node, write_reg_local};
    use uws_ct_dag::loops::{BlockEntrySnap, HeaderVarKind, synthesize_loop_header_with_guards};
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, MemRegionSpec, RegionDefault, RegionKind, SymFlags, SymNode,
    };
    use uws_x86_ct::symbolic::step::SymCoreState;

    let mut snap_dag = SymDag::new(1);
    let s_rsp = snap_dag.var(0);
    let mut snap_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut snap_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(s_rsp),
    );
    for k in 0..8 {
        snap_regs[13 * 8 + k] = AbsByte::Const(0);
    }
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
    let snap = BlockEntrySnap {
        rip: 0x1400015a0,
        dag: snap_dag,
        assumptions: Vec::new(),
        steps: Vec::new(),
        core: SymCoreState {
            regs: snap_regs,
            flags,
            rip: 0x1400015a0,
        },
        ovs: Vec::new(),
        prs: Vec::new(),
    };
    let mut back_dag = SymDag::new(1);
    let b_rsp = back_dag.var(0);
    let mut back_ctx = ProofCtx::new(Vec::new());
    let mut back_regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut back_regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(b_rsp),
    );
    back_regs[13 * 8] = AbsByte::Const(1);
    let back_core = SymCoreState {
        regs: back_regs,
        flags,
        rip: 0x1400015a0,
    };
    let regions = [MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: s_rsp,
        len_node: snap.dag.nodes.len() as u16,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let killed = [false; 16];

    let synth_m3 = synthesize_loop_header_with_guards(
        1,
        1,
        false,
        &regions[..0],
        &snap,
        &mut back_dag,
        &mut back_ctx,
        &back_core,
        &[],
        &[],
        &[],
        &killed,
        &[],
        true,
    )
    .expect("m3 header synthesis");
    let r13_pos = synth_m3
        .header_vars
        .iter()
        .position(|k| *k == HeaderVarKind::RegVal8 { reg: 13 })
        .expect("expected HeaderVarKind::RegVal8 { reg: 13 } in M3");
    let r13_var = synth_m3.outer_vars + (r13_pos as u16);
    let vp_n = synth_m3
        .dag
        .nodes
        .iter()
        .position(|n| *n == SymNode::Var(r13_var))
        .expect("expected var node for RegVal8 r13") as u16;
    assert_eq!(
        synth_m3.core.regs[13 * 8],
        AbsByte::PubExpr {
            node: vp_n,
            byte_idx: 0,
        }
    );
    for k in 1..8 {
        assert_eq!(synth_m3.core.regs[13 * 8 + k], AbsByte::Secret);
    }

    let synth_m2 = synthesize_loop_header_with_guards(
        1,
        1,
        false,
        &regions[..0],
        &snap,
        &mut back_dag,
        &mut back_ctx,
        &back_core,
        &[],
        &[],
        &[],
        &killed,
        &[],
        false,
    )
    .expect("m2 header synthesis");
    assert!(
        !synth_m2
            .header_vars
            .iter()
            .any(|k| matches!(k, HeaderVarKind::RegVal8 { .. }))
    );
    assert_eq!(synth_m2.core.regs[13 * 8], AbsByte::Secret);
}

#[test]
fn m3_widen_header_demotes_reg_val_to_reg_val8_preserving_public_low_byte() {
    use std::collections::HashSet;
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_from_node, write_reg_local};
    use uws_ct_dag::loops::HeaderVarKind;
    use uws_ct_explorer::explorer::{
        BlockSlot, HeaderBackEdgeFailure, infer_header_var_subst, widen_header_slot,
    };
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{AbsByte, AbsFlag, SymFlags, SymNode};
    use uws_x86_ct::symbolic::step::SymCoreState;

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
    let mut h_dag = SymDag::new(2);
    let h_rsp = h_dag.var(0);
    let h_r13 = h_dag.var(1);
    let mut h_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut h_regs, 4, Width::W64, true, abs_word_from_node(h_rsp));
    write_reg_local(&mut h_regs, 13, Width::W64, true, abs_word_from_node(h_r13));

    let base_slot = BlockSlot {
        entry_ymm: None,
        num_vars: 2,
        outer_vars: 1,
        header_vars: vec![HeaderVarKind::RegVal { reg: 13 }],
        entry_node_len: h_dag.nodes.len() as u16,
        entry_nodes: h_dag.nodes.clone().into(),
        assumptions: Vec::new(),
        entry_core: SymCoreState {
            regs: h_regs,
            flags,
            rip: 0x1400015a0,
        },
        entry_overrides: Vec::new(),
        loop_scope: Some(1),
        parent_loop_scope: None,
        rep_done_slot: None,
        is_loop_header: true,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: false,
        entry_pub_ranges: Vec::new(),
        final_block: None,
    };

    let mut b_dag = SymDag::new(2);
    let b_rsp = b_dag.var(0);
    let b_r13 = b_dag.var(1);
    let mut b_ctx = ProofCtx::new(Vec::new());
    b_ctx.import_premises_and_saturate(&mut b_dag);
    let mut b_regs = [AbsByte::Secret; 128];
    write_reg_local(&mut b_regs, 4, Width::W64, true, abs_word_from_node(b_rsp));
    b_regs[13 * 8] = AbsByte::Const(1);

    let make_fail = || HeaderBackEdgeFailure {
        h_idx: 1,
        var_subst: vec![b_rsp, b_r13],
        back_dag: b_dag.clone(),
        back_ctx: b_ctx.clone(),
        dest_core: SymCoreState {
            regs: b_regs,
            flags,
            rip: 0x1400015a0,
        },
        dest_ovs: Vec::new(),
        dest_prs: Vec::new(),
        dest_ymm: None,
    };
    let empty_written = HashSet::new();

    // M3 mode: demotes existing `RegVal { reg: 13 }` to `RegVal8 { reg: 13 }`.
    let mut m3_slot = base_slot.clone();
    assert!(widen_header_slot(
        &mut m3_slot,
        1,
        &[],
        &empty_written,
        true,
        make_fail(),
    ));
    assert_eq!(
        m3_slot.header_vars,
        vec![HeaderVarKind::RegVal8 { reg: 13 }]
    );
    let vp_n = m3_slot
        .entry_nodes
        .iter()
        .position(|n| *n == SymNode::Var(1))
        .expect("expected demoted RegVal8 var node in entry_nodes") as u16;
    assert_eq!(
        m3_slot.entry_core.regs[13 * 8],
        AbsByte::PubExpr {
            node: vp_n,
            byte_idx: 0,
        }
    );
    for k in 1..8 {
        assert_eq!(m3_slot.entry_core.regs[13 * 8 + k], AbsByte::Secret);
    }

    let mut s_dag0 = SymDag::new(1);
    let s_ctx0 = ProofCtx::new(Vec::new());
    let mut s_core0 = m3_slot.entry_core;
    for k in 0..8 {
        s_core0.regs[13 * 8 + k] = AbsByte::Const(0);
    }
    let subst0 = infer_header_var_subst(
        1,
        &m3_slot,
        &mut s_dag0,
        &s_ctx0,
        &s_core0,
        &[],
        false,
        false,
    )
    .expect("infer_header_var_subst on Const(0) entry");
    assert_eq!(s_dag0.eval_ground_u64(subst0[1]), Some(0));

    let mut s_dag1 = SymDag::new(2);
    let s_ctx1 = ProofCtx::new(Vec::new());
    let subst1 = infer_header_var_subst(
        1,
        &m3_slot,
        &mut s_dag1,
        &s_ctx1,
        &SymCoreState {
            regs: b_regs,
            flags,
            rip: 0x1400015a0,
        },
        &[],
        true,
        false,
    )
    .expect("infer_header_var_subst on Const(1) back-edge");
    assert_eq!(s_dag1.eval_ground_u64(subst1[1]), Some(1));

    // Non-M3 mode: M1/M2 behavior preserved (drops r13 to Secret).
    let mut m2_slot = base_slot;
    assert!(widen_header_slot(
        &mut m2_slot,
        1,
        &[],
        &empty_written,
        false,
        make_fail(),
    ));
    assert_eq!(m2_slot.entry_core.regs[13 * 8], AbsByte::Secret);
}

#[test]
fn test_pass2_id_subst_interns_vars_before_rollback_boundary() {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
            use std::collections::HashMap;
            use uws_ct_dag::dag::{SymDag, abs_word_const, abs_word_from_node, write_reg_local};
            use uws_ct_explorer::explorer::{
                BundleBuilder, SafetyExplorerConfig, SecrecyExplorerConfig,
            };
            use uws_x86_ct::isa::model::Width;
            use uws_x86_ct::symbolic::domain::{
                AbsByte, AbsFlag, Constraint, MemRegionSpec, RegionDefault, RegionKind, SymFlags,
                TrackedMemByte,
            };
            use uws_x86_ct::symbolic::step::SymCoreState;

            // Synthetic function where `num_func_vars` has uninterned variables (var 4, var 5 not yet in
            // `dag.nodes`) and a 2-arm diamond writes distinct values to `rax` before converging on a
            // shared `ret` epilogue, triggering Pass-2 widening with `id_subst_opt`.
            // Previously `id_subst_opt` called `src_dag.var(v)` *after* capturing `saved_nodes_len`, so
            // `edge_ctx.rollback_to(..., saved_nodes_len)` truncated away the newly interned `Var(v)`
            // nodes and later caused `embed_nodes_into_dag` -> `SymDag::intern` to panic!
            let code_base: u64 = 0x1_4000_1000;
            let code: Vec<u8> = vec![
                // 0x00: test dil, 1       (4 B -> next 0x04)
                0x40, 0xf6, 0xc7, 0x01,
                // 0x04: je +0x07          (2 B -> next 0x06, target 0x0d)
                0x74, 0x07, // 0x06: mov eax, 1        (5 B -> next 0x0b)
                0xb8, 0x01, 0x00, 0x00, 0x00,
                // 0x0b: jmp +0x05         (2 B -> next 0x0d, target 0x12)
                0xeb, 0x05, // 0x0d: mov eax, 2        (5 B -> next 0x12)
                0xb8, 0x02, 0x00, 0x00, 0x00, // 0x12: ret               (1 B)
                0xc3,
            ];
            let stack_top: u64 = 0x1_4090_0000;
            let sentinel_rip: u64 = 0xdead_beef_0000_0000;
            let mut dag = SymDag::new(6);
            let n_ret = dag.var(0);
            let n_rsp_base = dag.var(1);
            let n_dil = dag.var(2);
            // Intentionally leave var(3), var(4), var(5) uninterned in `dag.nodes`!
            let n_stack_len = dag.const_u64(0x1000);
            let n_ret_base = dag.addr_offset(n_rsp_base, 0x1000);
            let n_ret_len = dag.const_u64(8);
            let n_rsp_init = n_ret_base;
            let n_min_sp = dag.const_u64(stack_top - 0x2000);
            let n_max_sp = dag.const_u64(stack_top - 0x1008);
            let pre = vec![
                Constraint::NoOverflowAdd {
                    a: n_rsp_base,
                    b: n_stack_len,
                },
                Constraint::Ule {
                    a: n_min_sp,
                    b: n_rsp_base,
                },
                Constraint::Ule {
                    a: n_rsp_base,
                    b: n_max_sp,
                },
            ];
            let n_home_base = dag.addr_offset(n_rsp_base, 0x1008);
            let n_home_len = dag.const_u64(32);
            let regions = vec![
                MemRegionSpec {
                    kind: RegionKind::StackFrame,
                    base_node: n_rsp_base,
                    len_node: n_stack_len,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                },
                MemRegionSpec {
                    kind: RegionKind::StackRetAddr { ret_node: n_ret },
                    base_node: n_ret_base,
                    len_node: n_ret_len,
                    default_class: RegionDefault::PubUnknown,
                    is_sink: false,
                    is_dma: false,
                },
                MemRegionSpec {
                    kind: RegionKind::StackArgRo,
                    base_node: n_home_base,
                    len_node: n_home_len,
                    default_class: RegionDefault::PubUnknown,
                    is_sink: false,
                    is_dma: false,
                },
            ];
            let mut regs = [AbsByte::Secret; 128];
            write_reg_local(
                &mut regs,
                4,
                Width::W64,
                true,
                abs_word_from_node(n_rsp_init),
            );
            write_reg_local(&mut regs, 7, Width::W64, true, abs_word_from_node(n_dil));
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
            let core = SymCoreState {
                regs,
                flags,
                rip: code_base,
            };
            let mut ovs = Vec::new();
            let ret_aw = abs_word_const(sentinel_rip);
            for k in 0..8usize {
                ovs.push(TrackedMemByte {
                    region_idx: 1,
                    off: k as u32,
                    val: ret_aw.bytes[k],
                });
            }
            let syms: Vec<(u64, String)> = Vec::new();
            let mut b = BundleBuilder::new(code_base, &code, 0, &[], &syms);
            b.m2 = Some(SafetyExplorerConfig {
                stack_top,
                nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
                isr_entry_rip: 0,
                isr_postorder_idx: 0,
                isr_scratch_bytes: 0,
                single_trace_pub_rng: false,
                verbose: false,
                func_static_refs: HashMap::new(),
            });
            b.m3 = Some(SecrecyExplorerConfig {
                rps: Vec::new(),
                rps_by_rip: HashMap::new(),
            });
            let (f, _mf) = b
                .certify_secrecy_function_with_entry_prs(
                    "pass2_id_subst_uninterned_vars".to_string(),
                    code_base,
                    dag,
                    n_ret,
                    pre,
                    regions,
                    Vec::new(),
                    core,
                    ovs,
                    Vec::new(),
                )
                .expect(
                    "Pass-2 join with uninterned vars in id_subst_opt must succeed without panic",
                );
            assert!(!f.blocks.is_empty());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn test_m3_secret_rw_sret_pub_split_cap_above_24() {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
    use std::collections::HashMap;
    use uws_ct_dag::dag::{SymDag, abs_word_const, abs_word_from_node, write_reg_local};
    use uws_ct_explorer::explorer::{BundleBuilder, SafetyExplorerConfig, SecrecyExplorerConfig};
    use uws_x86_ct::isa::model::Width;
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, Constraint, MemRegionSpec, RegionDefault, RegionKind, SymFlags,
        TrackedMemByte,
    };
    use uws_x86_ct::symbolic::step::SymCoreState;

    // 5 sequential public bit-tests (`2^5 = 32 > 24` distinct `rbx` values) converging on a
    // shared epilogue that stores `rbx` to a secret-default `sret` output buffer (`[rsi]`) and
    // returns. Under the old `pub_split_cap = 24`, Pass-2 widening dropped `rbx` to `Secret` at
    // split #24, tainting `sret[0..8]` (exact failure mode seen in `ServerBuildHsFlight`).
    let code_base: u64 = 0x1_4000_2000;
    let mut code: Vec<u8> = Vec::new();
    // xor ebx, ebx (2 B)
    code.extend_from_slice(&[0x31, 0xdb]);
    for bit in 0..5u8 {
        let mask = 1u8 << bit;
        // test dil, mask (4 B)
        code.extend_from_slice(&[0x40, 0xf6, 0xc7, mask]);
        // je +4 (skip `add rbx, imm8` which is 4 B)
        code.extend_from_slice(&[0x74, 0x04]);
        // add rbx, mask (4 B: 48 83 c3 imm8)
        code.extend_from_slice(&[0x48, 0x83, 0xc3, mask]);
    }
    // Shared epilogue: mov [rsi], rbx (3 B: 48 89 1e); ret (1 B: c3)
    code.extend_from_slice(&[0x48, 0x89, 0x1e, 0xc3]);

    let stack_top: u64 = 0x1_4090_0000;
    let sentinel_rip: u64 = 0xdead_beef_0000_0000;
    let mut dag = SymDag::new(4);
    let n_ret = dag.var(0);
    let n_rsp_base = dag.var(1);
    let n_dil = dag.var(2);
    let n_sret_base = dag.var(3);
    let n_stack_len = dag.const_u64(0x1000);
    let n_ret_base = dag.addr_offset(n_rsp_base, 0x1000);
    let n_ret_len = dag.const_u64(8);
    let n_sret_len = dag.const_u64(8);
    let n_min_sp = dag.const_u64(stack_top - 0x2000);
    let n_max_sp = dag.const_u64(stack_top - 0x1008);
    // Region 3 (`>= 3`) is a secret-default `BufferRw` sret output (`has_secret_rw_out = true`).
    let n_dummy_base = dag.const_u64(0x1_4010_0000);
    let n_dummy_len = dag.const_u64(64);
    let pre = vec![
        Constraint::NoOverflowAdd {
            a: n_rsp_base,
            b: n_stack_len,
        },
        Constraint::Ule {
            a: n_min_sp,
            b: n_rsp_base,
        },
        Constraint::Ule {
            a: n_rsp_base,
            b: n_max_sp,
        },
        Constraint::RegionValid {
            base: n_sret_base,
            len: n_sret_len,
        },
        Constraint::NoOverflowAdd {
            a: n_sret_base,
            b: n_sret_len,
        },
        Constraint::Disjoint {
            b1: n_rsp_base,
            l1: n_stack_len,
            b2: n_sret_base,
            l2: n_sret_len,
        },
        Constraint::Disjoint {
            b1: n_ret_base,
            l1: n_ret_len,
            b2: n_sret_base,
            l2: n_sret_len,
        },
        Constraint::Disjoint {
            b1: n_dummy_base,
            l1: n_dummy_len,
            b2: n_sret_base,
            l2: n_sret_len,
        },
        Constraint::Disjoint {
            b1: n_rsp_base,
            l1: n_stack_len,
            b2: n_dummy_base,
            l2: n_dummy_len,
        },
        Constraint::Disjoint {
            b1: n_ret_base,
            l1: n_ret_len,
            b2: n_dummy_base,
            l2: n_dummy_len,
        },
    ];
    let regions = vec![
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: n_rsp_base,
            len_node: n_stack_len,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: n_ret },
            base_node: n_ret_base,
            len_node: n_ret_len,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::ImageRdata,
            base_node: n_dummy_base,
            len_node: n_dummy_len,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: n_sret_base,
            len_node: n_sret_len,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs,
        4,
        Width::W64,
        true,
        abs_word_from_node(n_ret_base),
    );
    write_reg_local(
        &mut regs,
        6,
        Width::W64,
        true,
        abs_word_from_node(n_sret_base),
    );
    write_reg_local(&mut regs, 7, Width::W64, true, abs_word_from_node(n_dil));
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
    let core = SymCoreState {
        regs,
        flags,
        rip: code_base,
    };
    let mut ovs = Vec::new();
    let ret_aw = abs_word_const(sentinel_rip);
    for k in 0..8usize {
        ovs.push(TrackedMemByte {
            region_idx: 1,
            off: k as u32,
            val: ret_aw.bytes[k],
        });
    }
    let syms: Vec<(u64, String)> = Vec::new();
    let rdata = [0u8; 64];
    let mut b = BundleBuilder::new(code_base, &code, 0x1_4010_0000, &rdata, &syms);
    b.m2 = Some(SafetyExplorerConfig {
        stack_top,
        nic_base: uws_ct_dag::pe::NIC_STRUCT_BASE,
        isr_entry_rip: 0,
        isr_postorder_idx: 0,
        isr_scratch_bytes: 0,
        single_trace_pub_rng: false,
        verbose: false,
        func_static_refs: HashMap::new(),
    });
    b.m3 = Some(SecrecyExplorerConfig {
        rps: Vec::new(),
        rps_by_rip: HashMap::new(),
    });
    let (f, _mf) = b
        .certify_secrecy_function_with_entry_prs(
            "m3_sret_32_splits".to_string(),
            code_base,
            dag,
            n_ret,
            pre,
            regions,
            Vec::new(),
            core,
            ovs,
            Vec::new(),
        )
        .expect("M3 certification with 32 public sret splits must succeed");

    // Verify every Ret block's entry preserves `rbx` (reg 3, bytes 24..32) as non-Secret so
    // `mov [rsi], rbx` writes public bytes into `sret[0..8]` on all 32 paths!
    let ret_blocks: Vec<_> = f
        .blocks
        .iter()
        .filter(|blk| matches!(blk.term, uws_ct_explorer::explorer::OwnedTermCert::Ret(_)))
        .collect();
    assert!(!ret_blocks.is_empty());
    for blk in ret_blocks {
        for byte_i in 0..8usize {
            assert!(
                !matches!(blk.entry_core.regs[3 * 8 + byte_i], AbsByte::Secret),
                "rbx byte {byte_i} must stay public at shared sret epilogue block (entry_rip=0x{:x})",
                blk.entry_core.rip
            );
        }
    }
        })
        .unwrap()
        .join()
        .unwrap();
}
