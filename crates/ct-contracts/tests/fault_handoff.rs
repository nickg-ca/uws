//! Positive and fail-closed negative tests for:
//! 1. `scrub_live_secrets()` zeroed-memory postcondition & CT proof (`5,337,408 B` zeroed,
//!    covering all `15` writable `BufferRw` entries in `M3_SECRET_FIELDS` = `2,142,992 B`).
//! 2. `uws_cpu_exception_handler` on the 16 KiB `IST1` `DF_STACK` (`check_m2_bundle`).
//! 3. `panic_claim_and_scrub` (`IF == false` and `IF == true` entry variants).
//! 4. `post_ebs_stage_handoff` and `uws_post_ebs_enter_run_network` -> `run_network` M2 handoff.
//! 5. Zero-`unsafe` verification of `Option<uws_tls::Secret<[u8; 32 | 64]>>` `Some` payload offset.

mod common;

use common::{load_built_kernel, run_on_large_stack};
use uws_ct_contracts::boundaries::{
    DEFAULT_MODULE_DEADLINE_SECS, verify_safety_compositional_on_pe_opts_with_bundle,
    verify_serve_loop_safety_compositional_on_pe_with_bundle,
};
use uws_ct_contracts::fault_handoff::{
    DF_HANDLER_STACK_FRAME_BYTES, DF_STACK_USABLE_BYTES, SCRUB_EXPECTED_RW_SECRET_BYTES,
    SCRUB_EXPECTED_RW_SECRET_FIELDS, SCRUB_EXPECTED_ZEROED_BYTES,
    decode_ap_enter_serve_loop_trampoline, decode_enter_serve_loop_trampoline,
    decode_post_ebs_enter_trampoline, resolve_ap_enter_serve_loop_trampoline_ret_rip,
    resolve_enter_serve_loop_trampoline_ret_rip, resolve_post_ebs_trampoline_ret_rip,
    verify_ap_enter_serve_loop_trampoline_m2, verify_cpu_exception_handler_m2,
    verify_cpu_exception_handler_m2_on_stack, verify_enter_serve_loop_trampoline_m2,
    verify_panic_claim_and_scrub, verify_post_ebs_enter_trampoline_m2,
    verify_post_ebs_stage_handoff, verify_scrub_live_secrets_zeroization,
};
use uws_ct_contracts::secrecy_policy::LIVE_TLS_CFG_BYTES;
use uws_ct_contracts::steady_state::{find_static_symbol_span, find_symbol_vma};
use uws_ct_explorer::explorer::decode_at_rip;
use uws_x86_ct::isa::model::{Operand, RegOrMem, X86Inst};

#[test]
fn option_secret_payload_offset_is_one_safe() {
    assert_eq!(
        core::mem::size_of::<Option<uws_tls::Secret<[u8; 32]>>>(),
        33
    );
    assert_eq!(
        core::mem::align_of::<Option<uws_tls::Secret<[u8; 32]>>>(),
        1
    );
    let opt32: Option<uws_tls::Secret<[u8; 32]>> = Some(uws_tls::Secret::new([0xA5u8; 32]));
    let off32 = match &opt32 {
        Some(inner) => (inner as *const _ as usize) - (&opt32 as *const _ as usize),
        None => unreachable!(),
    };
    assert_eq!(off32, 1, "Option<Secret<[u8; 32]>> payload offset drifted");

    assert_eq!(
        core::mem::size_of::<Option<uws_tls::Secret<[u8; 64]>>>(),
        65
    );
    assert_eq!(
        core::mem::align_of::<Option<uws_tls::Secret<[u8; 64]>>>(),
        1
    );
    let opt64: Option<uws_tls::Secret<[u8; 64]>> = Some(uws_tls::Secret::new([0x5Au8; 64]));
    let off64 = match &opt64 {
        Some(inner) => (inner as *const _ as usize) - (&opt64 as *const _ as usize),
        None => unreachable!(),
    };
    assert_eq!(off64, 1, "Option<Secret<[u8; 64]>> payload offset drifted");
}

fn find_scrub_store_zero_and_cfg_cmp(
    pe: &uws_ct_dag::pe::PeSections,
    scrub_rip: u64,
) -> (usize, usize) {
    let mut store_zero_byte_off: Option<usize> = None;
    let mut cfg_cmp_imm_off: Option<usize> = None;
    let mut cur = scrub_rip;
    let mut seen = std::collections::HashSet::new();
    let mut work = vec![cur];
    while let Some(mut rip) = work.pop() {
        while seen.insert(rip) {
            let (inst, len) = decode_at_rip(pe.code_base, &pe.code, rip).expect("decode scrub");
            let off = (rip - pe.code_base) as usize;
            let raw = &pe.code[off..off + len];
            if store_zero_byte_off.is_none()
                && matches!(
                    inst,
                    X86Inst::Mov {
                        dst: RegOrMem::Mem(_),
                        src_op: Operand::Imm(0),
                        ..
                    }
                )
            {
                // Immediate byte is the final byte of `mov [mem], 0`.
                if raw.last() == Some(&0) {
                    store_zero_byte_off = Some(off + len - 1);
                }
            }
            if cfg_cmp_imm_off.is_none()
                && let X86Inst::AluBin {
                    src_op: Operand::Imm(imm),
                    ..
                } = inst
                && imm == LIVE_TLS_CFG_BYTES
            {
                let pat = (LIVE_TLS_CFG_BYTES as u32).to_le_bytes();
                if let Some(pos) = raw.windows(4).position(|w| w == pat) {
                    cfg_cmp_imm_off = Some(off + pos);
                }
            }
            cur = rip.wrapping_add(len as u64);
            match inst {
                X86Inst::Jmp { target } => {
                    work.push(target);
                    break;
                }
                X86Inst::Jcc { target, .. } => {
                    work.push(target);
                    rip = cur;
                }
                X86Inst::Ret | X86Inst::Ud2 => break,
                _ => rip = cur,
            }
        }
    }
    (
        store_zero_byte_off.expect("locate mov [mem], 0 in scrub_live_secrets"),
        cfg_cmp_imm_off.expect("locate LIVE_TLS_CFG (0x1920) cmp immediate in scrub_live_secrets"),
    )
}

#[test]
fn scrub_live_secrets_zeroization_positive_and_negative() {
    run_on_large_stack("scrub-zeroize-tests", || {
        let (pe, symbols) = load_built_kernel();
        let stats = verify_scrub_live_secrets_zeroization(&pe, &symbols)
            .expect("positive scrub_live_secrets zeroization proof failed");
        assert_eq!(stats.total_zeroed_bytes, SCRUB_EXPECTED_ZEROED_BYTES);
        assert_eq!(
            stats.rw_secret_fields_covered,
            SCRUB_EXPECTED_RW_SECRET_FIELDS
        );
        assert_eq!(
            stats.rw_secret_bytes_covered,
            SCRUB_EXPECTED_RW_SECRET_BYTES
        );
        assert_eq!(stats.rdata_secret_fields, 1);
        assert_eq!(stats.rdata_secret_bytes, 64);

        let scrub_rip = find_symbol_vma(&symbols, "scrub_live_secrets").expect("scrub sym");
        let (store_zero_off, cfg_cmp_off) = find_scrub_store_zero_and_cfg_cmp(&pe, scrub_rip);

        // Negative 1: mutate stored byte `0x00` -> `0x01`.
        let mut pe_nonzero = pe.clone();
        pe_nonzero.code[store_zero_off] = 0x01;
        let err1 = verify_scrub_live_secrets_zeroization(&pe_nonzero, &symbols)
            .expect_err("mutated store 0x01 MUST be rejected");
        assert!(
            err1.contains("zeroization") || err1.contains("Public(1)"),
            "unexpected error for store 0x01 mutation: {err1}"
        );

        // Negative 2: shrink `LIVE_TLS_CFG` loop bound by 8 bytes (`0x1920` -> `0x1918`).
        let mut pe_short = pe.clone();
        let short_bytes = ((LIVE_TLS_CFG_BYTES - 8) as u32).to_le_bytes();
        pe_short.code[cfg_cmp_off..cfg_cmp_off + 4].copy_from_slice(&short_bytes);
        let err2 = verify_scrub_live_secrets_zeroization(&pe_short, &symbols)
            .expect_err("shrunk loop bound MUST be rejected");
        assert!(
            err2.contains("zeroization") || err2.contains("Secret"),
            "unexpected error for shrunk loop mutation: {err2}"
        );

        // Negative 3: grow `LIVE_TLS_CFG` loop bound by 1 byte (`0x1920` -> `0x1921`, OOB write).
        let mut pe_oob = pe.clone();
        let oob_bytes = ((LIVE_TLS_CFG_BYTES + 1) as u32).to_le_bytes();
        pe_oob.code[cfg_cmp_off..cfg_cmp_off + 4].copy_from_slice(&oob_bytes);
        let err3 = verify_scrub_live_secrets_zeroization(&pe_oob, &symbols)
            .expect_err("1-byte OOB scrub past LIVE_TLS_CFG MUST be rejected");
        assert!(
            err3.contains("REJECTED") || err3.contains("Fault") || err3.contains("OutOfBounds"),
            "unexpected error for 1-byte OOB mutation: {err3}"
        );
    });
}

#[test]
fn fault_and_panic_handlers_positive_and_negative() {
    run_on_large_stack("fault-panic-tests", || {
        let (pe, symbols) = load_built_kernel();

        // 1. `uws_cpu_exception_handler` on 16 KiB IST1 DF_STACK.
        let exc = verify_cpu_exception_handler_m2(&pe, &symbols)
            .expect("positive uws_cpu_exception_handler M2 proof failed");
        assert_eq!(exc.indirect_branches, 0);
        assert!(exc.max_stack_bytes <= DF_STACK_USABLE_BYTES);
        assert!(exc.stack_headroom_bytes > 0);

        let handler_rip = find_symbol_vma(&symbols, "uws_cpu_exception_handler").expect("handler");
        let (df_stack_base, _) =
            find_static_symbol_span(&symbols, "DF_STACK", DF_STACK_USABLE_BYTES).expect("df_stack");
        // Negative 1a: StackFrame exceeding 16 KiB DF_STACK usable space (encroaches on df_guard).
        assert!(
            verify_cpu_exception_handler_m2_on_stack(
                &pe,
                &symbols,
                handler_rip,
                df_stack_base,
                DF_HANDLER_STACK_FRAME_BYTES + 1,
            )
            .is_err(),
            "oversized DF_STACK frame MUST be rejected"
        );
        // Negative 1b: Tight StackFrame (64 B < actual 144 B usage) rejected by BundleBuilder/check_m2_bundle.
        assert!(
            verify_cpu_exception_handler_m2_on_stack(&pe, &symbols, handler_rip, df_stack_base, 64)
                .is_err(),
            "insufficient DF_STACK frame budget (64 B) MUST be rejected"
        );
        // Negative 1c: Actual machine-code stack store below `df_stack_top - 16384` (into unmapped `df_guard`):
        // `mov byte ptr [rsp - 0x4000], 0` (`c6 84 24 00 c0 ff ff 00`) touches `entry_rsp - 16384 = df_guard_end - 72`.
        let mut pe_guard_touch = pe.clone();
        let h_off = (handler_rip - pe.code_base) as usize;
        pe_guard_touch.code[h_off..h_off + 8]
            .copy_from_slice(&[0xc6, 0x84, 0x24, 0x00, 0xc0, 0xff, 0xff, 0x00]);
        assert!(
            verify_cpu_exception_handler_m2(&pe_guard_touch, &symbols).is_err(),
            "machine-code store into df_guard below df_stack_top - 16384 MUST be rejected"
        );
        // Negative 1d: missing leading `cli` in `uws_exc_common`.
        let common_rip = find_symbol_vma(&symbols, "uws_exc_common").expect("uws_exc_common");
        let mut pe_no_cli = pe.clone();
        pe_no_cli.code[(common_rip - pe.code_base) as usize] = 0x90;
        assert!(
            verify_cpu_exception_handler_m2(&pe_no_cli, &symbols).is_err(),
            "uws_exc_common missing leading cli MUST be rejected"
        );
        // Negative 1e: corrupted argument load (`mov rdi, [rsp]`) in `uws_exc_common` (`cli` = 1B, `cld` = 1B -> +2).
        let mut pe_bad_common_mov = pe.clone();
        pe_bad_common_mov.code[(common_rip - pe.code_base) as usize + 2] = 0x90;
        assert!(
            verify_cpu_exception_handler_m2(&pe_bad_common_mov, &symbols).is_err(),
            "uws_exc_common corrupted mov rdi, [rsp] MUST be rejected"
        );
        // Negative 1f: corrupted IST1 #PF vector stub (`uws_exc_14`).
        let exc14_rip = find_symbol_vma(&symbols, "uws_exc_14").expect("uws_exc_14");
        let mut pe_bad_exc14 = pe.clone();
        pe_bad_exc14.code[(exc14_rip - pe.code_base) as usize] = 0x90;
        assert!(
            verify_cpu_exception_handler_m2(&pe_bad_exc14, &symbols).is_err(),
            "corrupted uws_exc_14 vector stub MUST be rejected"
        );
        // Negative 1g: injected indirect `jmp rax` (`0xff 0xe0`) inside `uws_cpu_exception_handler`.
        let mut pe_ind = pe.clone();
        pe_ind.code[h_off] = 0xff;
        pe_ind.code[h_off + 1] = 0xe0;
        assert!(
            verify_cpu_exception_handler_m2(&pe_ind, &symbols).is_err(),
            "injected indirect branch in uws_cpu_exception_handler MUST be rejected"
        );

        // 2. `panic_claim_and_scrub` (both IF=false and IF=true).
        let pan = verify_panic_claim_and_scrub(&pe, &symbols)
            .expect("positive panic_claim_and_scrub proof failed");
        assert!(pan.if_false_verified && pan.if_true_verified);
        assert_eq!(pan.indirect_branches, 0);
        // Negative: missing `cli` (replace `cli` opcode `0xfa` with `nop` `0x90`).
        let mut pe_pan_no_cli = pe.clone();
        let (inst0, len0) = decode_at_rip(pe.code_base, &pe.code, pan.entry_rip).expect("dec0");
        let cli_rip = if matches!(inst0, X86Inst::Cli) {
            pan.entry_rip
        } else {
            pan.entry_rip + (len0 as u64)
        };
        assert_eq!(pe_pan_no_cli.code[(cli_rip - pe.code_base) as usize], 0xfa);
        pe_pan_no_cli.code[(cli_rip - pe.code_base) as usize] = 0x90;
        assert!(
            verify_panic_claim_and_scrub(&pe_pan_no_cli, &symbols).is_err(),
            "panic_claim_and_scrub missing cli MUST be rejected"
        );
    });
}

#[test]
fn post_ebs_trampoline_fast_check_m2_bundle() {
    run_on_large_stack("post-ebs-tramp-fast", || {
        use uws_ct_contracts::steady_state::{
            SteadyStatePlacement, build_steady_state_layout, build_uws_irq_eoi_isr_cert,
            collect_steady_state_globals,
        };
        use uws_ct_explorer::explorer::{
            OwnedBlockCert, OwnedEdgeCert, OwnedFuncCert, OwnedHltCert, OwnedTermCert,
        };
        use uws_x86_ct::symbolic::domain::{AbsFlag, ProofRule, VerifiedStep};

        let (mut pe, symbols) = load_built_kernel();
        let ret_rip = resolve_post_ebs_trampoline_ret_rip(&pe, &symbols).expect("ret_rip");
        let globals = collect_steady_state_globals(&symbols).expect("globals");
        let placement = SteadyStatePlacement::from_kernel_map(&symbols).expect("placement");
        let isr_cert = build_uws_irq_eoi_isr_cert(&pe, &symbols).expect("isr");
        let (mut layout, ret_node) =
            build_steady_state_layout(&pe, &symbols, ret_rip, &globals, placement).expect("layout");
        let mut rn_dag =
            uws_ct_dag::dag::SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
        let mut rn_ctx = uws_ct_dag::dag::ProofCtx::new(layout.preconditions.clone());
        uws_ct_explorer::explorer::prove_all_func_regions_valid(
            &mut rn_dag,
            &mut rn_ctx,
            &layout.regions,
            pe.rdata_base,
            &pe.rdata,
        )
        .expect("prove rn_stub regions");
        for inv in &mut layout.region_invs {
            if let uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_const_node,
                target_len_bound_step,
                ..
            } = &mut inv.kind
            {
                let tgt_len_n = layout.regions[*target_region as usize].len_node;
                *target_len_bound_step = rn_ctx
                    .prove_ule(&mut rn_dag, *min_rem_const_node, tgt_len_n)
                    .expect("ptr inv bound");
            }
        }
        let zero_pre = rn_dag.const_u64(0);
        layout.func_nodes = rn_dag.nodes.clone();
        let rn_precond_steps = rn_ctx.steps;
        let _ = (
            ProofRule::Premise { idx: 0 },
            VerifiedStep {
                out: uws_x86_ct::symbolic::domain::Constraint::Eq { a: 0, b: 0 },
                rule: ProofRule::Premise { idx: 0 },
            },
        );
        // Put `hlt` (`0xf4`) at `run_network_rip` in a cloned PE so `rn_stub` is a valid 1-block
        // diverging M2 root matching `cert_emit.rs:2036-2064` and the exact `SteadyStateLayout` contract.
        let rn_off = (layout.run_network_rip - pe.code_base) as usize;
        pe.code[rn_off] = 0xf4;
        let mut rn_exit_regs = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
        rn_exit_regs[32..40].copy_from_slice(&layout.entry_core.regs[32..40]);
        let rn_exit_core = uws_x86_ct::symbolic::step::SymCoreState {
            regs: rn_exit_regs,
            flags: uws_x86_ct::symbolic::domain::SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            },
            rip: 0,
        };
        let stay_edge = OwnedEdgeCert {
            target_block: 0,
            var_subst: (0..layout.num_func_vars).collect(),
            node_map: (0..layout.func_nodes.len() as u16).collect(),
            edge_hyps: Vec::new(),
            edge_hyp_sources: Vec::new(),
            edge_steps: Vec::new(),
            assumption_proofs: Vec::new(),
            reg_eq_steps: [None; 128],
            flag_eq_steps: [None; 8],
            ov_eq_steps: vec![None; layout.entry_overrides.len()],
        };
        let rn_stub = OwnedFuncCert {
            name: "run_network".to_string(),
            entry_rip: layout.run_network_rip,
            expected_irq_rip: Some(layout.isr_entry_rip),
            isr_frame_region: None,
            num_func_vars: layout.num_func_vars,
            num_exit_vars: layout.num_func_vars,
            entry_func_node_len: layout.func_nodes.len() as u16,
            ret_addr_node: ret_node,
            func_nodes: layout.func_nodes.clone(),
            preconditions: layout.preconditions.clone(),
            precond_steps: rn_precond_steps,
            postconditions: vec![uws_x86_ct::symbolic::domain::Constraint::Ne {
                a: zero_pre,
                b: zero_pre,
            }],
            regions: layout.regions.clone(),
            region_invs: layout.region_invs.clone(),
            entry_core: layout.entry_core,
            entry_overrides: layout.entry_overrides.clone(),
            exit_core: rn_exit_core,
            exit_overrides: Vec::new(),
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: Vec::new(),
            exit_ymm: None,
            blocks: vec![OwnedBlockCert {
                num_vars: layout.num_func_vars,
                num_entry_vars: layout.num_func_vars,
                num_entry_assumptions: layout.preconditions.len() as u16,
                fresh_vars: Vec::new(),
                entry_node_len: layout.func_nodes.len() as u16,
                nodes: layout.func_nodes.clone(),
                assumptions: layout.preconditions.clone(),
                entry_core: layout.entry_core,
                entry_overrides: layout.entry_overrides.clone(),
                steps: Vec::new(),
                inst_hints: Vec::new(),
                term: OwnedTermCert::Hlt(Box::new(OwnedHltCert {
                    stay_edge,
                    irq: None,
                })),
            }],
        };
        let _ = AbsFlag::Const(false);
        let tramp = verify_post_ebs_enter_trampoline_m2(
            &pe,
            &symbols,
            &layout,
            &[rn_stub, isr_cert],
            Some(1),
        )
        .expect("fast trampoline check_m2_bundle failed");
        assert!(tramp.if_true_df_true_verified);
        assert_eq!(tramp.combined_num_funcs, 3);
    });
}

#[test]
fn post_ebs_stage_and_trampoline_positive_and_negative() {
    run_on_large_stack("post-ebs-handoff-tests", || {
        let (pe, symbols) = load_built_kernel();

        // 1. `post_ebs_stage_handoff` positive + indirect-branch negative.
        let stage = verify_post_ebs_stage_handoff(&pe, &symbols)
            .expect("positive post_ebs_stage_handoff proof failed");
        assert_eq!(stage.indirect_branches, 0);
        let mut pe_stage_ind = pe.clone();
        let s_off = (stage.entry_rip - pe.code_base) as usize;
        pe_stage_ind.code[s_off] = 0xff;
        pe_stage_ind.code[s_off + 1] = 0xe0;
        assert!(
            verify_post_ebs_stage_handoff(&pe_stage_ind, &symbols).is_err(),
            "injected indirect branch in post_ebs_stage_handoff MUST be rejected"
        );

        // 2. `uws_post_ebs_enter_run_network` decode mutation negatives.
        let (tramp_rip, _call_ret_rip, _rn_rip, _st, _nic, _cnt) =
            decode_post_ebs_enter_trampoline(&pe, &symbols).expect("decode trampoline");
        let mut cur = tramp_rip;
        let mut lens = Vec::new();
        for _ in 0..7 {
            let (_, l) = decode_at_rip(pe.code_base, &pe.code, cur).expect("decode inst");
            lens.push(((cur - pe.code_base) as usize, l));
            cur += l as u64;
        }
        // Mutate `cli` -> `nop`.
        let mut pe_t = pe.clone();
        pe_t.code[lens[0].0] = 0x90;
        assert!(decode_post_ebs_enter_trampoline(&pe_t, &symbols).is_err());
        // Mutate `cld` -> `nop`.
        let mut pe_t = pe.clone();
        pe_t.code[lens[1].0] = 0x90;
        assert!(decode_post_ebs_enter_trampoline(&pe_t, &symbols).is_err());
        // Shift `lea rsp, [rip + kstack + 528384]` disp by -8.
        let mut pe_t = pe.clone();
        let d_off = lens[2].0 + lens[2].1 - 4;
        let old_d = i32::from_le_bytes(pe_t.code[d_off..d_off + 4].try_into().unwrap());
        pe_t.code[d_off..d_off + 4].copy_from_slice(&(old_d - 8).to_le_bytes());
        assert!(decode_post_ebs_enter_trampoline(&pe_t, &symbols).is_err());
        // Shift `lea rcx, [rip + live_nic]` disp by +8.
        let mut pe_t = pe.clone();
        let d_off = lens[3].0 + lens[3].1 - 4;
        let old_d = i32::from_le_bytes(pe_t.code[d_off..d_off + 4].try_into().unwrap());
        pe_t.code[d_off..d_off + 4].copy_from_slice(&(old_d + 8).to_le_bytes());
        assert!(decode_post_ebs_enter_trampoline(&pe_t, &symbols).is_err());
        // Shift `lea rdx, [rip + live_content]` disp by +8.
        let mut pe_t = pe.clone();
        let d_off = lens[4].0 + lens[4].1 - 4;
        let old_d = i32::from_le_bytes(pe_t.code[d_off..d_off + 4].try_into().unwrap());
        pe_t.code[d_off..d_off + 4].copy_from_slice(&(old_d + 8).to_le_bytes());
        assert!(decode_post_ebs_enter_trampoline(&pe_t, &symbols).is_err());
        // Shift `call run_network` rel32 by +1.
        let mut pe_t = pe.clone();
        let d_off = lens[5].0 + lens[5].1 - 4;
        let old_d = i32::from_le_bytes(pe_t.code[d_off..d_off + 4].try_into().unwrap());
        pe_t.code[d_off..d_off + 4].copy_from_slice(&(old_d + 1).to_le_bytes());
        assert!(decode_post_ebs_enter_trampoline(&pe_t, &symbols).is_err());
        // Replace `ud2` with `nop; nop`.
        let mut pe_t = pe.clone();
        pe_t.code[lens[6].0] = 0x90;
        pe_t.code[lens[6].0 + 1] = 0x90;
        assert!(decode_post_ebs_enter_trampoline(&pe_t, &symbols).is_err());

        // 3. Full linked `uws_post_ebs_enter_run_network` -> `run_network` `check_m2_bundle` proof
        //    (+ `IF=true, DF=true` entry verified by `check_symbolic_block_cert`).
        let ret_rip = resolve_post_ebs_trampoline_ret_rip(&pe, &symbols).expect("ret_rip");
        let (_summary, layout, funcs, irq_idx) =
            verify_safety_compositional_on_pe_opts_with_bundle(
                &pe,
                &symbols,
                ret_rip,
                DEFAULT_MODULE_DEADLINE_SECS,
                false,
            )
            .expect("compositional M2 bundle");
        let tramp = verify_post_ebs_enter_trampoline_m2(&pe, &symbols, &layout, &funcs, irq_idx)
            .expect("positive trampoline -> run_network M2 proof failed");
        assert!(tramp.if_true_df_true_verified);
        assert_eq!(tramp.combined_num_funcs, funcs.len() + 1);

        // 4. `uws_enter_serve_loop` and `uws_ap_enter_serve_loop` decode negatives + linked M2 proofs.
        let (bsp_rip, _, _, _, _, _) =
            decode_enter_serve_loop_trampoline(&pe, &symbols).expect("decode bsp trampoline");
        let mut pe_mut = pe.clone();
        pe_mut.code[(bsp_rip - pe.code_base) as usize] = 0x90; // cli -> nop
        assert!(decode_enter_serve_loop_trampoline(&pe_mut, &symbols).is_err());

        let (ap_rip, _, _, _, _, _) =
            decode_ap_enter_serve_loop_trampoline(&pe, &symbols).expect("decode ap trampoline");
        let mut pe_mut = pe.clone();
        pe_mut.code[(ap_rip - pe.code_base) as usize] = 0x90; // cli -> nop
        assert!(decode_ap_enter_serve_loop_trampoline(&pe_mut, &symbols).is_err());

        let bsp_ret =
            resolve_enter_serve_loop_trampoline_ret_rip(&pe, &symbols).expect("bsp ret_rip");
        let (_s1, sl_l1, sl_f1, sl_i1) = verify_serve_loop_safety_compositional_on_pe_with_bundle(
            &pe,
            &symbols,
            bsp_ret,
            DEFAULT_MODULE_DEADLINE_SECS,
            false,
        )
        .expect("bsp serve_loop M2 bundle");
        let bsp_tramp = verify_enter_serve_loop_trampoline_m2(&pe, &symbols, &sl_l1, &sl_f1, sl_i1)
            .expect("positive uws_enter_serve_loop -> serve_loop M2 proof failed");
        assert!(bsp_tramp.if_true_df_true_verified);
        assert_eq!(bsp_tramp.combined_num_funcs, sl_f1.len() + 1);

        let ap_ret =
            resolve_ap_enter_serve_loop_trampoline_ret_rip(&pe, &symbols).expect("ap ret_rip");
        let (_s2, sl_l2, sl_f2, sl_i2) = verify_serve_loop_safety_compositional_on_pe_with_bundle(
            &pe,
            &symbols,
            ap_ret,
            DEFAULT_MODULE_DEADLINE_SECS,
            false,
        )
        .expect("ap serve_loop M2 bundle");
        let ap_tramp =
            verify_ap_enter_serve_loop_trampoline_m2(&pe, &symbols, &sl_l2, &sl_f2, sl_i2)
                .expect("positive uws_ap_enter_serve_loop -> serve_loop M2 proof failed");
        assert!(ap_tramp.if_true_df_true_verified);
        assert_eq!(ap_tramp.combined_num_funcs, sl_f2.len() + 1);
    });
}
