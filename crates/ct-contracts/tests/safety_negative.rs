//! Milestone M2 (P6.4) fail-closed negative tests exercising `xtask`'s M2 certificate
//! synthesis and the Verus-verified `uws_x86_ct::symbolic::safety_cfi::check_m2_bundle` checker:
//!
//! 1. **1-byte out-of-bounds store rejected** (`neg_m2_one_byte_oob_store_rejected`):
//!    - Constant-offset control (`mov byte ptr [rsi + 15], 0x42` on a 16-byte `BufferRw`)
//!      certifies and passes `check_m2_bundle`, while a 1-byte OOB mutation (`[rsi + 16]`)
//!      is rejected by both M2 certificate synthesis and `check_m2_bundle` (even with a
//!      forged `MemAccessCert` pointing at offset 16).
//!    - Symbolic-offset control (`mov byte ptr [rsi + rdx], 0x42` with `rdx <= 15`)
//!      certifies and passes `check_m2_bundle`, while weakening the bound by 1 byte
//!      (`rdx <= 16`) is rejected by both M2 synthesis and `check_m2_bundle`.
//! 2. **Jump into the middle of an instruction rejected** (`neg_m2_mid_instruction_jump_rejected`):
//!    - Control loop jumping to the start of `mov byte ptr [rsi + 15], 0x42` (`CODE_BASE + 5`)
//!      certifies and passes `check_m2_bundle`, while mutating the jump target to mid-instruction
//!      offset `CODE_BASE + 6` is rejected by `check_m2_bundle` (both against the original
//!      certificate and when tampering the loop-header block's entry RIP).
//!    - Control loop jumping to the start of `mov eax, 0x0000e0ff` (`b8 ff e0 00 00`) passes
//!      `check_m2_bundle`, while mutating the jump target to mid-instruction `CODE_BASE + 6`
//!      (interior bytes `ff e0` = indirect `jmp rax`) is rejected by both `check_m2_bundle`
//!      and fresh M2 synthesis.

use std::collections::HashMap;

use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, Constraint, MemRegionSpec, RegionDefault, RegionKind, SymFlags, SymNode,
    TrackedMemByte,
};
use uws_x86_ct::symbolic::step::SymCoreState;

mod common;
use common::{TEST_SENTINEL_RIP, run_on_large_stack};
use uws_ct_contracts::steady_state::{
    NIC_STRUCT_BASE, STEADY_STATE_NON_ISR_STACK_FLOOR, STEADY_STATE_STACK_TOP,
    build_uws_irq_eoi_isr_cert,
};
use uws_ct_dag::dag::{
    REG_RDX, REG_RSI, REG_RSP, SymDag, abs_word_const, abs_word_from_node, write_reg_local,
};
use uws_ct_dag::pe::PeSections;
use uws_ct_explorer::explorer::{
    BundleBuilder, OwnedBlockReleaseCert, OwnedFuncCert, OwnedFuncReleaseCert,
    OwnedInstReleaseCert, OwnedSteadyStateLayout, SafetyExplorerConfig, check_owned_safety_bundle,
    check_owned_secrecy_bundle, diagnose_owned_bundle, diagnose_owned_secrecy_bundle,
};

const SYNTH_IMAGE_BASE: u64 = 0x0001_4000_0000;
const SYNTH_CODE_BASE: u64 = 0x0001_4000_1000;
const SYNTH_RDATA_BASE: u64 = 0x0001_4000_2000;
const SYNTH_BUF_BASE: u64 = 0x0000_0000_7000_0000;
const SYNTH_BUF_LEN: u64 = 16;
const SYNTH_ISR_OFF: usize = 16;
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

fn make_synthetic_m2_pe(loop_bytes: &[u8]) -> (PeSections, Vec<(u64, String)>) {
    assert!(
        loop_bytes.len() <= SYNTH_ISR_OFF,
        "synthetic loop ({} B) exceeds ISR offset ({SYNTH_ISR_OFF} B)",
        loop_bytes.len()
    );
    let mut code = vec![0x90u8; SYNTH_ISR_OFF + UWS_IRQ_EOI_ISR_BYTES.len()];
    code[..loop_bytes.len()].copy_from_slice(loop_bytes);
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
        (SYNTH_ISR_RIP, "uws_irq_eoi_isr".to_string()),
    ];
    (pe, symbols)
}

/// Build a minimal `H-BOOT-1` steady-state layout with:
/// - `regions[0]`: `StackFrame` `[STEADY_STATE_NON_ISR_STACK_FLOOR, STEADY_STATE_STACK_TOP - 8)` (`PubUnknown`)
/// - `regions[1]`: `StackRetAddr` `[STEADY_STATE_STACK_TOP - 8, STEADY_STATE_STACK_TOP)`
/// - `regions[2]`: `ImageRdata` `[pe.rdata_base, pe.rdata_base + pe.rdata.len())`
/// - `regions[3]`: `BufferRw` `[SYNTH_BUF_BASE, SYNTH_BUF_BASE + SYNTH_BUF_LEN)` (`PubUnknown`)
///
/// Entry state sets `RSI = SYNTH_BUF_BASE`, `RSP = STEADY_STATE_STACK_TOP - 8`, `DF = false`, `IF = false`.
/// If `sym_rdx_max` is `Some(max_idx)`, allocates symbolic public variable `v0` in `RDX` with
/// precondition `Ule(v0, Const(max_idx))`.
fn build_synthetic_m2_layout(
    pe: &PeSections,
    sym_rdx_max: Option<u64>,
) -> (OwnedSteadyStateLayout, u16, u16) {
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
    let _rsp_plus_8 = dag.addr_offset(ret_slot_base, 8);
    let _stack_top_c = dag.const_u64(STEADY_STATE_STACK_TOP);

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
        abs_word_const(STEADY_STATE_STACK_TOP - 8),
    );

    let mut preconditions = Vec::new();
    if let Some(max_idx) = sym_rdx_max {
        let v = dag.alloc_var();
        let vn = dag.var(v);
        let cn = dag.const_u64(max_idx);
        preconditions.push(Constraint::Ule { a: vn, b: cn });
        write_reg_local(&mut regs, REG_RDX, Width::W64, true, abs_word_from_node(vn));
    }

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
        stack_top: STEADY_STATE_STACK_TOP,
        run_network_rip: SYNTH_CODE_BASE,
        isr_entry_rip: SYNTH_ISR_RIP,
        sentinel_rip: TEST_SENTINEL_RIP,
        num_func_vars: dag.num_vars,
        func_nodes: dag.nodes,
        preconditions,
        regions,
        region_invs: Vec::new(),
        entry_core,
        entry_overrides: Vec::<TrackedMemByte>::new(),
    };
    (layout, ret_addr_node, buf_b)
}

fn certify_synthetic_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sym_rdx_max: Option<u64>,
) -> Result<(OwnedSteadyStateLayout, Vec<OwnedFuncCert>, Option<u16>, u16), String> {
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let (mut layout, ret_addr_node, buf_b) = build_synthetic_m2_layout(pe, sym_rdx_max);

    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    let isr_postorder_idx = builder.postorder_callees.len();
    builder
        .postorder_callees
        .push(uws_ct_explorer::explorer::OwnedCertifiedFunc::base_only(
            isr_cert,
        ));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: layout.stack_top,
        nic_base: NIC_STRUCT_BASE,
        isr_entry_rip: SYNTH_ISR_RIP,
        isr_postorder_idx,
        isr_scratch_bytes: 8,
        single_trace_pub_rng: true,
        verbose: false,
        func_static_refs: HashMap::new(),
    });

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
    let (funcs, irq_cert_idx) = builder.finalize_safety_bundle(root_cert);
    Ok((layout, funcs, irq_cert_idx, buf_b))
}

#[test]
fn neg_m2_one_byte_oob_store_rejected() {
    run_on_large_stack("neg_m2_one_byte_oob_store_rejected", || {
        // --- Part 1: Constant-offset 1-byte store at last valid byte (+15) vs 1 byte OOB (+16) ---
        //   0..5:   48 8d 64 24 f0   lea rsp, [rsp - 16]   (enters StackFrame without modifying flags)
        //   5..9:   c6 46 0f 42      mov byte ptr [rsi + 15], 0x42
        //   9..10:  fb               sti
        //   10..11: f4               hlt
        //   11..12: fa               cli
        //   12..14: eb f7            jmp -9 -> SYNTH_CODE_BASE + 5
        let ok_loop: [u8; 14] = [
            0x48, 0x8d, 0x64, 0x24, 0xf0, // lea rsp, [rsp - 16]
            0xc6, 0x46, 0x0f,
            0x42, // mov byte ptr [rsi + 15], 0x42 (last valid byte of 16B buf)
            0xfb, // sti
            0xf4, // hlt
            0xfa, // cli
            0xeb, 0xf7, // jmp -9 -> +5
        ];
        let (ok_pe, symbols) = make_synthetic_m2_pe(&ok_loop);
        let (layout, funcs, irq_idx, buf_base_node) = certify_synthetic_m2(&ok_pe, &symbols, None)
            .expect("control M2 function storing at last valid byte (+15) must certify");
        assert!(
            check_owned_safety_bundle(
                ok_pe.code_base,
                &ok_pe.code,
                ok_pe.rdata_base,
                &ok_pe.rdata,
                &layout,
                &funcs,
                irq_idx,
            ),
            "Verus `check_m2_bundle` must accept valid control store at offset 15 of 16-byte buffer: {}",
            diagnose_owned_bundle(
                ok_pe.code_base,
                &ok_pe.code,
                ok_pe.rdata_base,
                &ok_pe.rdata,
                TEST_SENTINEL_RIP,
                &funcs,
            )
        );

        // Mutate store displacement by +1 byte: `[rsi + 16]` (1 byte past end of 16-byte buffer).
        let mut oob_loop = ok_loop;
        oob_loop[7] = 0x10;
        let (oob_pe, _) = make_synthetic_m2_pe(&oob_loop);

        // 1a. M2 synthesis MUST reject the 1-byte OOB store.
        assert!(
            certify_synthetic_m2(&oob_pe, &symbols, None).is_err(),
            "M2 synthesis must reject 1-byte OOB store at [rsi + 16]"
        );

        // 1b. Verus `check_m2_bundle` MUST reject `oob_pe` against the control certificate.
        assert!(
            !check_owned_safety_bundle(
                oob_pe.code_base,
                &oob_pe.code,
                oob_pe.rdata_base,
                &oob_pe.rdata,
                &layout,
                &funcs,
                irq_idx,
            ),
            "Verus `check_m2_bundle` must reject 1-byte OOB code against control cert"
        );

        // 1c. Even if an attacker mutates the control certificate's `MemAccessCert` to match
        //     `[rsi + 16]` (`const_off = Some(16)`), `check_m2_bundle` MUST still reject it!
        let mut forged_funcs = funcs.clone();
        let mut forged_hint = false;
        for blk in forged_funcs[0].blocks.iter_mut() {
            if let Some(hint_idx) = blk.inst_hints.iter().position(|h| h.mem_dst.is_some()) {
                let oob_addr_node = blk.nodes.len() as u16;
                blk.nodes.push(SymNode::AddrVal {
                    base: Some(buf_base_node),
                    index: None,
                    scale: 1,
                    disp: SYNTH_BUF_LEN,
                    mask: u64::MAX,
                });
                let mc = blk.inst_hints[hint_idx].mem_dst.as_mut().unwrap();
                mc.raw_addr_node = oob_addr_node;
                mc.addr_node = oob_addr_node;
                mc.addr_eq_step = None;
                mc.const_off = Some(SYNTH_BUF_LEN as u32);
                mc.off_add_node = oob_addr_node;
                mc.off_eq_step = None;
                forged_hint = true;
                break;
            }
        }
        assert!(
            forged_hint,
            "control M2 certificate must contain a mem_dst hint for the store"
        );
        assert!(
            !check_owned_safety_bundle(
                oob_pe.code_base,
                &oob_pe.code,
                oob_pe.rdata_base,
                &oob_pe.rdata,
                &layout,
                &forged_funcs,
                irq_idx,
            ),
            "Verus `check_m2_bundle` must reject forged MemAccessCert claiming offset 16 in 16-byte buffer"
        );

        // --- Part 2: Symbolic-offset 1-byte store (`rdx <= 15` passes; `rdx <= 16` rejected) ---
        //   0..5:   48 8d 64 24 f0   lea rsp, [rsp - 16]
        //   5..9:   c6 04 16 42      mov byte ptr [rsi + rdx], 0x42
        //   9..10:  fb               sti
        //   10..11: f4               hlt
        //   11..12: fa               cli
        //   12..14: eb f7            jmp -9 -> SYNTH_CODE_BASE + 5
        let sym_loop: [u8; 14] = [
            0x48, 0x8d, 0x64, 0x24, 0xf0, // lea rsp, [rsp - 16]
            0xc6, 0x04, 0x16, 0x42, // mov byte ptr [rsi + rdx], 0x42
            0xfb, // sti
            0xf4, // hlt
            0xfa, // cli
            0xeb, 0xf7, // jmp -9 -> +5
        ];
        let (sym_pe, sym_symbols) = make_synthetic_m2_pe(&sym_loop);
        let (sym_layout, sym_funcs, sym_irq_idx, _) =
            certify_synthetic_m2(&sym_pe, &sym_symbols, Some(SYNTH_BUF_LEN - 1))
                .expect("symbolic store with rdx <= 15 (last valid byte) must certify");
        assert!(
            check_owned_safety_bundle(
                sym_pe.code_base,
                &sym_pe.code,
                sym_pe.rdata_base,
                &sym_pe.rdata,
                &sym_layout,
                &sym_funcs,
                sym_irq_idx,
            ),
            "Verus `check_m2_bundle` must accept symbolic store with rdx <= 15: {}",
            diagnose_owned_bundle(
                sym_pe.code_base,
                &sym_pe.code,
                sym_pe.rdata_base,
                &sym_pe.rdata,
                TEST_SENTINEL_RIP,
                &sym_funcs,
            )
        );

        // Weakening the symbolic upper bound by 1 byte (`rdx <= 16`) MUST fail synthesis.
        assert!(
            certify_synthetic_m2(&sym_pe, &sym_symbols, Some(SYNTH_BUF_LEN)).is_err(),
            "M2 synthesis must reject symbolic 1-byte OOB store with rdx <= 16"
        );

        // Tampering the control certificate's `Const(15)` precondition bound to `Const(16)`
        // MUST be rejected by `check_m2_bundle`.
        let mut weakened_layout = sym_layout.clone();
        let mut weakened_funcs = sym_funcs.clone();
        let mut patched = false;
        for n in weakened_layout.func_nodes.iter_mut() {
            if *n == SymNode::Const(SYNTH_BUF_LEN - 1) {
                *n = SymNode::Const(SYNTH_BUF_LEN);
                patched = true;
            }
        }
        assert!(patched, "expected Const(15) in symbolic control layout");
        for n in weakened_funcs[0].func_nodes.iter_mut() {
            if *n == SymNode::Const(SYNTH_BUF_LEN - 1) {
                *n = SymNode::Const(SYNTH_BUF_LEN);
            }
        }
        for b in weakened_funcs[0].blocks.iter_mut() {
            for n in b.nodes.iter_mut() {
                if *n == SymNode::Const(SYNTH_BUF_LEN - 1) {
                    *n = SymNode::Const(SYNTH_BUF_LEN);
                }
            }
        }
        assert!(
            !check_owned_safety_bundle(
                sym_pe.code_base,
                &sym_pe.code,
                sym_pe.rdata_base,
                &sym_pe.rdata,
                &weakened_layout,
                &weakened_funcs,
                sym_irq_idx,
            ),
            "Verus `check_m2_bundle` must reject symbolic cert weakened from rdx <= 15 to rdx <= 16"
        );
    });
}

#[test]
fn neg_m2_mid_instruction_jump_rejected() {
    run_on_large_stack("neg_m2_mid_instruction_jump_rejected", || {
        // --- Part 1: Jump into the middle of `mov byte ptr [rsi + 15], 0x42` (`+6` inside `+5..+9`) ---
        //   0..5:   48 8d 64 24 f0   lea rsp, [rsp - 16]
        //   5..9:   c6 46 0f 42      mov byte ptr [rsi + 15], 0x42
        //   9..10:  fb               sti
        //   10..11: f4               hlt
        //   11..12: fa               cli
        //   12..14: eb f7            jmp -9 -> SYNTH_CODE_BASE + 5
        let ok_loop: [u8; 14] = [
            0x48, 0x8d, 0x64, 0x24, 0xf0, // lea rsp, [rsp - 16]
            0xc6, 0x46, 0x0f, 0x42, // mov byte ptr [rsi + 15], 0x42
            0xfb, // sti
            0xf4, // hlt
            0xfa, // cli
            0xeb, 0xf7, // jmp -9 -> +5 (valid instruction boundary)
        ];
        let (ok_pe, symbols) = make_synthetic_m2_pe(&ok_loop);
        let (layout, funcs, irq_idx, _) = certify_synthetic_m2(&ok_pe, &symbols, None)
            .expect("control M2 function jumping to instruction boundary +5 must certify");
        assert!(
            check_owned_safety_bundle(
                ok_pe.code_base,
                &ok_pe.code,
                ok_pe.rdata_base,
                &ok_pe.rdata,
                &layout,
                &funcs,
                irq_idx,
            ),
            "Verus `check_m2_bundle` must accept control loop jumping to valid boundary +5: {}",
            diagnose_owned_bundle(
                ok_pe.code_base,
                &ok_pe.code,
                ok_pe.rdata_base,
                &ok_pe.rdata,
                TEST_SENTINEL_RIP,
                &funcs,
            )
        );

        // Mutate `jmp -9` (`eb f7` -> +5) to `jmp -8` (`eb f8` -> +6, middle of 4-byte `mov`).
        let mut mid_loop = ok_loop;
        mid_loop[13] = 0xf8;
        let (mid_pe, _) = make_synthetic_m2_pe(&mid_loop);

        // 1a. Verus `check_m2_bundle` MUST reject the mid-instruction jump against the control cert.
        assert!(
            !check_owned_safety_bundle(
                mid_pe.code_base,
                &mid_pe.code,
                mid_pe.rdata_base,
                &mid_pe.rdata,
                &layout,
                &funcs,
                irq_idx,
            ),
            "Verus `check_m2_bundle` must reject jump to mid-instruction offset +6"
        );

        // 1b. Even if an attacker shifts the loop-header block's `entry_core.rip` from `+5`
        //     to `+6` to match the mutated `jmp` target, `check_m2_bundle` MUST reject the bundle!
        let mut shifted_funcs = funcs.clone();
        let mut shifted = false;
        for blk in shifted_funcs[0].blocks.iter_mut() {
            if blk.entry_core.rip == SYNTH_CODE_BASE + 5 {
                blk.entry_core.rip = SYNTH_CODE_BASE + 6;
                shifted = true;
            }
        }
        assert!(shifted, "expected certified loop-header block at +5");
        assert!(
            !check_owned_safety_bundle(
                mid_pe.code_base,
                &mid_pe.code,
                mid_pe.rdata_base,
                &mid_pe.rdata,
                &layout,
                &shifted_funcs,
                irq_idx,
            ),
            "Verus `check_m2_bundle` must reject bundle with loop-header block shifted to mid-instruction +6"
        );

        // --- Part 2: Mid-instruction jump into an embedded indirect-jump gadget (`ff e0` = `jmp rax`) ---
        //   0..5:   48 8d 64 24 f0   lea rsp, [rsp - 16]
        //   5..10:  b8 ff e0 00 00   mov eax, 0x0000e0ff  (valid 5-byte immediate load!)
        //                            (interior offset +6 decodes as `ff e0` = indirect `jmp rax`!)
        //   10..11: fb               sti
        //   11..12: f4               hlt
        //   12..13: fa               cli
        //   13..15: eb f6            jmp -10 -> SYNTH_CODE_BASE + 5
        let ok_imm_loop: [u8; 15] = [
            0x48, 0x8d, 0x64, 0x24, 0xf0, // lea rsp, [rsp - 16]
            0xb8, 0xff, 0xe0, 0x00, 0x00, // mov eax, 0x0000e0ff
            0xfb, // sti
            0xf4, // hlt
            0xfa, // cli
            0xeb, 0xf6, // jmp -10 -> +5 (valid instruction boundary)
        ];
        let (ok_imm_pe, imm_symbols) = make_synthetic_m2_pe(&ok_imm_loop);
        let (imm_layout, imm_funcs, imm_irq_idx, _) =
            certify_synthetic_m2(&ok_imm_pe, &imm_symbols, None)
                .expect("control M2 function jumping to start of `mov eax, 0xe0ff` must certify");
        assert!(
            check_owned_safety_bundle(
                ok_imm_pe.code_base,
                &ok_imm_pe.code,
                ok_imm_pe.rdata_base,
                &ok_imm_pe.rdata,
                &imm_layout,
                &imm_funcs,
                imm_irq_idx,
            ),
            "Verus `check_m2_bundle` must accept control loop jumping to +5 (`mov eax, 0xe0ff`): {}",
            diagnose_owned_bundle(
                ok_imm_pe.code_base,
                &ok_imm_pe.code,
                ok_imm_pe.rdata_base,
                &ok_imm_pe.rdata,
                TEST_SENTINEL_RIP,
                &imm_funcs,
            )
        );

        // Mutate `jmp -10` (`eb f6` -> +5) to `jmp -9` (`eb f7` -> +6, landing on `ff e0` = `jmp rax`).
        let mut gadget_mid_loop = ok_imm_loop;
        gadget_mid_loop[14] = 0xf7;
        let (gadget_mid_pe, _) = make_synthetic_m2_pe(&gadget_mid_loop);

        // 2a. Verus `check_m2_bundle` MUST reject against the control certificate.
        assert!(
            !check_owned_safety_bundle(
                gadget_mid_pe.code_base,
                &gadget_mid_pe.code,
                gadget_mid_pe.rdata_base,
                &gadget_mid_pe.rdata,
                &imm_layout,
                &imm_funcs,
                imm_irq_idx,
            ),
            "Verus `check_m2_bundle` must reject mid-instruction jump into `ff e0` gadget"
        );

        // 2b. Fresh M2 certificate synthesis MUST also fail closed on the mid-instruction gadget jump.
        assert!(
            certify_synthetic_m2(&gadget_mid_pe, &imm_symbols, None).is_err(),
            "M2 synthesis must fail closed when a jump lands mid-instruction on `ff e0` (`jmp rax`)"
        );
    });
}

fn empty_m3_funcs_for_m2(funcs: &[OwnedFuncCert]) -> Vec<OwnedFuncReleaseCert> {
    funcs
        .iter()
        .map(|f| OwnedFuncReleaseCert {
            blocks: f
                .blocks
                .iter()
                .map(|b| OwnedBlockReleaseCert {
                    inst_certs: vec![OwnedInstReleaseCert::default(); b.inst_hints.len()],
                    ..OwnedBlockReleaseCert::default()
                })
                .collect(),
            ..OwnedFuncReleaseCert::default()
        })
        .collect()
}

#[test]
fn neg_m2_and_m3_sti_without_immediate_hlt_cli_rejected() {
    run_on_large_stack(
        "neg_m2_and_m3_sti_without_immediate_hlt_cli_rejected",
        || {
            // Control: `lea rsp, [rsp-16]; sti; hlt; cli; jmp -5 -> +5`
            let ok_loop: [u8; 10] = [
                0x48, 0x8d, 0x64, 0x24, 0xf0, // 0..5: lea rsp, [rsp - 16]
                0xfb, // 5..6: sti
                0xf4, // 6..7: hlt
                0xfa, // 7..8: cli
                0xeb, 0xfb, // 8..10: jmp -5 -> +5
            ];
            let (ok_pe, symbols) = make_synthetic_m2_pe(&ok_loop);
            let (layout, funcs, irq_idx, _) = certify_synthetic_m2(&ok_pe, &symbols, None)
                .expect("control `sti; hlt; cli` loop must certify");
            // M3 requires interruptible `Hlt` stack frames to default to `Secret` (not `PubUnknown`).
            let mut m3_layout = layout.clone();
            m3_layout.regions[0].default_class = RegionDefault::Secret;
            let mut m3_funcs = funcs.clone();
            m3_funcs[0].regions[0].default_class = RegionDefault::Secret;
            let ok_m3 = empty_m3_funcs_for_m2(&m3_funcs);
            assert!(check_owned_safety_bundle(
                ok_pe.code_base,
                &ok_pe.code,
                ok_pe.rdata_base,
                &ok_pe.rdata,
                &layout,
                &funcs,
                irq_idx,
            ));
            assert!(
                check_owned_secrecy_bundle(
                    ok_pe.code_base,
                    &ok_pe.code,
                    ok_pe.rdata_base,
                    &ok_pe.rdata,
                    &m3_layout,
                    &[],
                    &m3_funcs,
                    &ok_m3,
                    irq_idx,
                ),
                "control check_m3_bundle failed: {}",
                diagnose_owned_secrecy_bundle(
                    ok_pe.code_base,
                    &ok_pe.code,
                    ok_pe.rdata_base,
                    &ok_pe.rdata,
                    &m3_layout,
                    &[],
                    &m3_funcs,
                    &ok_m3,
                    irq_idx,
                )
            );

            // Case A: `sti; nop; cli; jmp -5 -> +5` (real synthesized certificate must be rejected by both M2 and M3).
            let sti_nop_cli: [u8; 10] = [
                0x48, 0x8d, 0x64, 0x24, 0xf0, // 0..5: lea rsp, [rsp - 16]
                0xfb, // 5..6: sti
                0x90, // 6..7: nop (interrupts enabled across non-hlt!)
                0xfa, // 7..8: cli
                0xeb, 0xfb, // 8..10: jmp -5 -> +5
            ];
            let (bad_pe, bad_syms) = make_synthetic_m2_pe(&sti_nop_cli);
            let (bad_l, bad_f, bad_i, _) = certify_synthetic_m2(&bad_pe, &bad_syms, None)
                .expect("synthesizer builds unverified cert for `sti; nop; cli`");
            assert!(
                !check_owned_safety_bundle(
                    bad_pe.code_base,
                    &bad_pe.code,
                    bad_pe.rdata_base,
                    &bad_pe.rdata,
                    &bad_l,
                    &bad_f,
                    bad_i,
                ),
                "Verus `check_m2_bundle` must reject synthesized `sti; nop; cli`"
            );
            let mut bad_m3_l = bad_l;
            bad_m3_l.regions[0].default_class = RegionDefault::Secret;
            let mut bad_m3_f = bad_f;
            bad_m3_f[0].regions[0].default_class = RegionDefault::Secret;
            let bad_m3_c = empty_m3_funcs_for_m2(&bad_m3_f);
            assert!(
                !check_owned_secrecy_bundle(
                    bad_pe.code_base,
                    &bad_pe.code,
                    bad_pe.rdata_base,
                    &bad_pe.rdata,
                    &bad_m3_l,
                    &[],
                    &bad_m3_f,
                    &bad_m3_c,
                    bad_i,
                ),
                "Verus `check_m3_bundle` must reject synthesized `sti; nop; cli`"
            );

            // Case B: `sti; hlt; nop; cli; jmp -6 -> +5` (`hlt` resumes into `nop` instead of `cli`).
            let sti_hlt_nop_cli: [u8; 11] = [
                0x48, 0x8d, 0x64, 0x24, 0xf0, // 0..5: lea rsp, [rsp - 16]
                0xfb, // 5..6: sti
                0xf4, // 6..7: hlt
                0x90, // 7..8: nop (resumes with IF=1 into non-cli!)
                0xfa, // 8..9: cli
                0xeb, 0xfa, // 9..11: jmp -6 -> +5
            ];
            let (bad2_pe, bad2_syms) = make_synthetic_m2_pe(&sti_hlt_nop_cli);
            let (bad2_l, bad2_f, bad2_i, _) = certify_synthetic_m2(&bad2_pe, &bad2_syms, None)
                .expect("synthesizer builds unverified cert for `sti; hlt; nop; cli`");
            assert!(
                !check_owned_safety_bundle(
                    bad2_pe.code_base,
                    &bad2_pe.code,
                    bad2_pe.rdata_base,
                    &bad2_pe.rdata,
                    &bad2_l,
                    &bad2_f,
                    bad2_i,
                ),
                "Verus `check_m2_bundle` must reject synthesized `sti; hlt; nop; cli`"
            );
            let mut bad2_m3_l = bad2_l;
            bad2_m3_l.regions[0].default_class = RegionDefault::Secret;
            let mut bad2_m3_f = bad2_f;
            bad2_m3_f[0].regions[0].default_class = RegionDefault::Secret;
            let bad2_m3_c = empty_m3_funcs_for_m2(&bad2_m3_f);
            assert!(
                !check_owned_secrecy_bundle(
                    bad2_pe.code_base,
                    &bad2_pe.code,
                    bad2_pe.rdata_base,
                    &bad2_pe.rdata,
                    &bad2_m3_l,
                    &[],
                    &bad2_m3_f,
                    &bad2_m3_c,
                    bad2_i,
                ),
                "Verus `check_m3_bundle` must reject synthesized `sti; hlt; nop; cli`"
            );
        },
    );
}
