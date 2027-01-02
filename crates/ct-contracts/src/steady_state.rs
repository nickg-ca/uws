//! Milestone M2 Steady-State Certificate Generator (`run_network` + `uws_irq_eoi_isr`).
//!
//! Synthesizes the `H-BOOT-1` steady-state layout, the `uws_irq_eoi_isr` interrupt-handler
//! certificate, and the whole-image steady-state `CertBundle` rooted at `run_network`, and
//! validates the complete bundle through the Verus-verified `uws_x86_ct::symbolic::safety_cfi::check_m2_bundle`.

use std::collections::{HashMap, HashSet, VecDeque};

use uws_x86_ct::isa::model::{MemAddr, MulForm, Width, X86Inst};
use uws_x86_ct::symbolic::cert::check_func_wf_exec;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind,
    RegionValInv, RegionValInvKind, SymFlags, SymNode, TrackedMemByte, VerifiedStep,
};
use uws_x86_ct::symbolic::step::{MemAccessCert, PubOpHint, SymCoreState};

use uws_ct_dag::dag::{
    ProofCtx, REG_RCX, REG_RDX, REG_RSP, SymDag, abs_word_const, write_reg_local,
};
use uws_ct_dag::pe::PeSections;
use uws_ct_dag::pe::find_origin_verify_token_vma;
use uws_ct_explorer::explorer::{
    BundleBuilder, OwnedBlockCert, OwnedFuncCert, OwnedIretqCert, OwnedSteadyStateLayout,
    OwnedTermCert, SafetyExplorerConfig, check_owned_safety_bundle, decode_at_rip,
    diagnose_owned_bundle,
};

/// Concrete fallback layout constants re-exported from `uws_ct_dag::pe` (single source of truth).
pub use uws_ct_dag::pe::{
    BOOT_SEED_BASE, BOOT_SEED_LEN, BUDDY_RX_CT_BASE, BUDDY_RX_CT_LEN, BUDDY_RX_PUB_BASE,
    BUDDY_RX_PUB_LEN, BUDDY_RX_SEC_BASE, BUDDY_RX_SEC_LEN, BUDDY_TX_CT_BASE, BUDDY_TX_CT_LEN,
    BUDDY_TX_PUB_BASE, BUDDY_TX_PUB_LEN, BUDDY_TX_SEC_BASE, BUDDY_TX_SEC_LEN, CONTENT_REF_BASE,
    CONTENT_REF_LEN, CORE0_CTRL_READ_BASE, CORE0_CTRL_READ_LEN, CORE0_CTRL_WRITE_BASE,
    CORE0_CTRL_WRITE_LEN, LIVE_BUDDY_STATE_BYTES, MMIO_ISR_BASE, MMIO_ISR_LEN, MMIO_LAPIC_BASE,
    MMIO_LAPIC_LEN, MMIO_NOTIFY_BASE, MMIO_NOTIFY_LEN, NIC_STRUCT_BASE, NIC_STRUCT_LEN,
    SG_TX_HDRS_BYTES, STEADY_STATE_STACK_BYTES, STEADY_STATE_STACK_TOP, SteadyStatePlacement,
    is_dead_panic_symbol,
};
pub const STEADY_STATE_MIN_STACK_HEADROOM_BYTES: u64 = 16 * 1024;
#[allow(dead_code)]
pub const STEADY_STATE_NON_ISR_STACK_FLOOR: u64 =
    (STEADY_STATE_STACK_TOP - STEADY_STATE_STACK_BYTES) + 128;
pub const QUEUE_MEM_BYTES: u64 = 131_072;
pub const BUFFERS_RX_BYTES: u64 = 256 * 2048; // 524,288
pub const BUFFERS_TX_BYTES: u64 = 128 * 16_384; // 2,097,152

/// Total wall-clock budget for the M2 `run_network` steady-state certification
/// (M1's per-entry budget `DEFAULT_PER_ENTRY_TIMEOUT_SECS` is unchanged).
pub const SAFETY_RUN_NETWORK_DEADLINE_SECS: u64 = 900;

#[derive(Clone, Debug)]
pub struct SafetyCertSummary {
    pub num_funcs: usize,
    pub unique_funcs: usize,
    pub total_blocks: usize,
    pub total_insts: usize,
    pub max_stack_bytes: u64,
    pub stack_headroom_bytes: u64,
    pub critical_stack_path: Vec<(String, u64)>,
    pub run_network_rip: u64,
    pub isr_entry_rip: u64,
    pub indirect_branches: usize,
}

/// Find a module-qualified static symbol VMA using ordered `<len><part>` tags (matching
/// `find_crate_symbol` style, e.g. `10virtio_net` + `7BUFFERS`).
pub fn find_module_static_vma(
    symbols: &[(u64, String)],
    module: &str,
    sym_name: &str,
) -> Result<u64, String> {
    let mod_tag = format!("{}{}", module.len(), module);
    let sym_tag = format!("{}{}", sym_name.len(), sym_name);
    let mut matches: Vec<u64> = Vec::new();
    for (vma, sym) in symbols {
        let base = sym.split(".llvm.").next().unwrap_or(sym.as_str());
        if let Some(mpos) = base.find(&mod_tag) {
            let after_mod = &base[mpos + mod_tag.len()..];
            if after_mod.contains(&sym_tag) && !matches.contains(vma) {
                matches.push(*vma);
            }
        }
    }
    match matches.as_slice() {
        [vma] => Ok(*vma),
        [] => Err(format!(
            "missing static symbol `{module}::{sym_name}` in build/uws-kernel.map"
        )),
        many => Err(format!(
            "ambiguous static symbol `{module}::{sym_name}` matched multiple VMAs in build/uws-kernel.map: {many:x?}"
        )),
    }
}

pub fn find_symbol_vma(symbols: &[(u64, String)], needle: &str) -> Result<u64, String> {
    symbols
        .iter()
        .find(|(_, name)| name == needle || name.contains(needle))
        .map(|(vma, _)| *vma)
        .ok_or_else(|| format!("missing symbol matching `{needle}` in build/uws-kernel.map"))
}

/// Compute exact `.data`/`.bss` symbol span by looking at the next symbol address in `symbols`.
pub fn find_static_symbol_span(
    symbols: &[(u64, String)],
    needle: &str,
    min_len: u64,
) -> Result<(u64, u64), String> {
    let mut sorted: Vec<(u64, &str)> = symbols
        .iter()
        .map(|(vma, name)| (*vma, name.as_str()))
        .collect();
    sorted.sort_by_key(|(vma, _)| *vma);
    let pos = sorted
        .iter()
        .position(|(_, name)| *name == needle || name.contains(needle))
        .ok_or_else(|| format!("missing static symbol `{needle}` in build/uws-kernel.map"))?;
    let base = sorted[pos].0;
    let next_vma = sorted
        .iter()
        .skip(pos + 1)
        .find(|(v, _)| *v > base)
        .map(|(v, _)| *v);
    let len = match next_vma {
        Some(nv) if nv > base => nv - base,
        _ => min_len,
    };
    Ok((base, len))
}

/// Find the baked-in `UWSC` content blob slice `(vma, len)` inside `.rdata`.
pub fn find_content_blob_slice(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<(u64, u64), String> {
    // Look up the `CONTENT` static symbol in `.rdata`, which starts with `b"UWSC"`.
    if let Ok(vma) = find_symbol_vma(symbols, "7CONTENT0") {
        let rdata_end = pe.rdata_base + (pe.rdata.len() as u64);
        if vma >= pe.rdata_base && vma + 16 <= rdata_end {
            let off = (vma - pe.rdata_base) as usize;
            if &pe.rdata[off..off + 4] == b"UWSC" {
                let len = (rdata_end - vma).min(compute_uwsc_blob_len(&pe.rdata[off..]) as u64);
                return Ok((vma, len));
            }
        }
    }
    // Fallback: scan `.rdata` for `b"UWSC"` followed by version `1u32`.
    for off in (0..pe.rdata.len().saturating_sub(16)).step_by(4) {
        if &pe.rdata[off..off + 4] == b"UWSC"
            && u32::from_le_bytes(pe.rdata[off + 4..off + 8].try_into().unwrap()) == 1
        {
            let len = compute_uwsc_blob_len(&pe.rdata[off..]) as u64;
            return Ok((pe.rdata_base + (off as u64), len));
        }
    }
    Err("could not locate UWSC content blob in .rdata".to_string())
}

fn compute_uwsc_blob_len(slice: &[u8]) -> usize {
    if slice.len() < 16 {
        return slice.len();
    }
    let count = u32::from_le_bytes(slice[8..12].try_into().unwrap()) as usize;
    let table_end = 16usize.saturating_add(count.saturating_mul(40));
    let mut max_end = table_end.min(slice.len());
    for i in 0..count {
        let eb = 16 + i * 40;
        if eb + 40 > slice.len() {
            break;
        }
        for r in 0..5 {
            let ro = eb + r * 8;
            let off = u32::from_le_bytes(slice[ro..ro + 4].try_into().unwrap()) as usize;
            let len = u32::from_le_bytes(slice[ro + 4..ro + 8].try_into().unwrap()) as usize;
            let end = off.saturating_add(len);
            if end <= slice.len() && end > max_end {
                max_end = end;
            }
        }
    }
    max_end
}

/// Synthesize the exact Verus-verifiable `OwnedFuncCert` for `uws_irq_eoi_isr`:
/// Supports both the 9-instruction PIC-masking ISR (`push rax; mov al, 0xff; out 0x21, al;
/// out 0xa1, al; mov al, 0x20; out 0xa0, al; out 0x20, al; pop rax; iretq`) and the legacy
/// 6-instruction synthetic test ISR (`push rax; mov al, 0x20; out 0xa0, al; out 0x20, al;
/// pop rax; iretq`), failing closed on any unexpected opcode or length > 16.
pub fn build_uws_irq_eoi_isr_cert(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<OwnedFuncCert, String> {
    let isr_rip = find_symbol_vma(symbols, "uws_irq_eoi_isr")?;

    // Scan straight-line ISR instructions until `Iretq` (max 16 instructions).
    let mut cur = isr_rip;
    let mut decoded = Vec::new();
    let mut saw_iretq = false;
    for idx in 0..16 {
        let (inst, len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
        let is_iret = matches!(inst, X86Inst::Iretq);
        if !is_iret
            && !matches!(
                inst,
                X86Inst::Push { .. }
                    | X86Inst::Mov { .. }
                    | X86Inst::PortOut { .. }
                    | X86Inst::Pop { .. }
            )
        {
            return Err(format!(
                "uws_irq_eoi_isr @ 0x{isr_rip:x} inst[{idx}]: unexpected opcode {inst:?}"
            ));
        }
        decoded.push((cur, inst, len));
        cur = cur.wrapping_add(len as u64);
        if is_iret {
            saw_iretq = true;
            break;
        }
    }
    if !saw_iretq || decoded.len() < 2 {
        return Err(format!(
            "uws_irq_eoi_isr @ 0x{isr_rip:x}: did not terminate with Iretq within 16 instructions"
        ));
    }
    let body_len = decoded.len() - 1;

    // Exact 8-node `spec_isr_func_shape_ok(..., 8)` layout:
    //   n0 = Var(0) = ret_rip
    //   n1 = Var(1) = frame_rsp
    //   n2 = Var(2) = orig_rsp
    //   n3 = Const(8) = scratch_bytes
    //   n4 = AddrVal { base: Some(1), index: None, scale: 1, disp: -8, mask: u64::MAX }
    //   n5 = Const(40) = frame_len
    //   n6 = Const(0x08) = KERNEL_CS_SEL
    //   n7 = Const(0x10) = KERNEL_SS_SEL
    let scratch_bytes: u64 = 8;
    let func_nodes = vec![
        SymNode::Var(0),
        SymNode::Var(1),
        SymNode::Var(2),
        SymNode::Const(scratch_bytes),
        SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 0u64.wrapping_sub(scratch_bytes),
            mask: u64::MAX,
        },
        SymNode::Const(40),
        SymNode::Const(0x08),
        SymNode::Const(0x10),
    ];

    let preconditions = vec![
        Constraint::RegionValid { base: 4, len: 3 },
        Constraint::RegionValid { base: 1, len: 5 },
        Constraint::Disjoint {
            b1: 4,
            l1: 3,
            b2: 1,
            l2: 5,
        },
    ];
    let precond_steps = preconditions
        .iter()
        .enumerate()
        .map(|(i, &c)| VerifiedStep {
            out: c,
            rule: ProofRule::Premise { idx: i as u16 },
        })
        .collect();

    let regions = vec![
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

    let mut entry_regs = [AbsByte::Secret; 128];
    for slot in 0u8..128u8 {
        entry_regs[slot as usize] = AbsByte::Param(slot);
    }
    for k in 0u8..8u8 {
        entry_regs[32 + (k as usize)] = AbsByte::PubExpr {
            node: 1,
            byte_idx: k,
        };
    }
    let entry_core = SymCoreState {
        regs: entry_regs,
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
        rip: isr_rip,
    };

    let mut entry_overrides = Vec::with_capacity(32);
    // Hardware interrupt frame at `regions[1]`:
    //   +0..8: ret_rip (n0)
    //   +8..16: CS = 0x08 (n6)
    //   +16..24: RFLAGS (untracked/Secret, verified via `spec_isr_frame_inv_holds`)
    //   +24..32: orig_rsp (n2)
    //   +32..40: SS = 0x10 (n7)
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: 1,
            off: k as u32,
            val: AbsByte::PubExpr {
                node: 0,
                byte_idx: k,
            },
        });
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: 1,
            off: 8 + (k as u32),
            val: AbsByte::PubExpr {
                node: 6,
                byte_idx: k,
            },
        });
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: 1,
            off: 24 + (k as u32),
            val: AbsByte::PubExpr {
                node: 2,
                byte_idx: k,
            },
        });
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: 1,
            off: 32 + (k as u32),
            val: AbsByte::PubExpr {
                node: 7,
                byte_idx: k,
            },
        });
    }

    let mut exit_regs = [AbsByte::Secret; 128];
    for slot in 0u8..128u8 {
        exit_regs[slot as usize] = AbsByte::Param(slot);
    }
    for k in 0u8..8u8 {
        exit_regs[32 + (k as usize)] = AbsByte::PubExpr {
            node: 2,
            byte_idx: k,
        };
    }
    let exit_core = SymCoreState {
        regs: exit_regs,
        flags: SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(true),
        },
        rip: 0,
    };

    // Build the single block executing the 5 non-terminator instructions + `iretq`.
    let mut b_dag = SymDag::from_nodes(3, func_nodes.clone());
    let mut b_ctx = ProofCtx::new(preconditions.clone());
    b_ctx.import_premises_and_saturate(&mut b_dag);
    let mut b_assumptions = preconditions.clone();
    let mut b_fresh = Vec::new();

    let mut core = entry_core;
    let mut ov_buf = vec![
        TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Secret,
        };
        uws_x86_ct::symbolic::step::MAX_OVERRIDES
    ];
    let mut ov_len = entry_overrides.len();
    ov_buf[..ov_len].copy_from_slice(&entry_overrides);

    let mut inst_hints = Vec::with_capacity(body_len);
    let mut cur_var = 3u16;
    for &(rip, inst, inst_len) in &decoded[..body_len] {
        assert_eq!(core.rip, rip);
        let hint = uws_ct_explorer::explorer::build_inst_hint(
            &mut b_dag,
            &mut b_ctx,
            &mut b_fresh,
            &mut b_assumptions,
            &regions,
            &[],
            pe.rdata_base,
            &pe.rdata,
            &core,
            &ov_buf[..ov_len],
            inst,
            inst_len,
            false,
            false,
            false,
        )?;
        let bctx = uws_x86_ct::symbolic::step::StepBlockCtx {
            num_entry_vars: 3,
            fresh_vars: &b_fresh,
            region_invs: &[],
        };
        let mut bound_load = None;
        if !uws_x86_ct::symbolic::step::step_sym_inst(
            &b_dag.nodes,
            b_dag.num_vars,
            &regions,
            &b_ctx.steps,
            pe.rdata_base,
            &pe.rdata,
            &mut core,
            &mut ov_buf,
            &mut ov_len,
            bctx,
            &mut cur_var,
            &mut bound_load,
            inst,
            inst_len as u64,
            &hint,
        ) {
            return Err(format!(
                "uws_irq_eoi_isr: step_sym_inst failed on {inst:?} @ 0x{rip:x}"
            ));
        }
        inst_hints.push(hint);
    }

    // Build `OwnedIretqCert` at `decoded[body_len]` (`iretq`).
    let aw_rsp = uws_ct_dag::dag::read_reg_local(&core.regs, REG_RSP, Width::W64, true);
    let rsp_hint = b_ctx
        .prove_word_pub_masked(&mut b_dag, &aw_rsp, Width::W64)
        .ok_or_else(|| "uws_irq_eoi_isr: RSP not public before iretq".to_string())?;
    let iret_fallthrough = core.rip.wrapping_add(decoded[body_len].2 as u64);
    let mk_frame_mem =
        |dag: &mut SymDag, ctx: &mut ProofCtx, disp: i64| -> Result<MemAccessCert, String> {
            ctx.prove_mem_access(
                dag,
                &regions,
                pe.rdata_base,
                &pe.rdata,
                &core.regs,
                MemAddr {
                    base: Some(REG_RSP),
                    index: None,
                    disp,
                    rip_rel: false,
                },
                iret_fallthrough,
                Width::W64,
                true,
            )
            .ok_or_else(|| format!("uws_irq_eoi_isr: iretq frame read +{disp} failed"))
        };
    let frame_rip_mem = mk_frame_mem(&mut b_dag, &mut b_ctx, 0)?;
    let frame_cs_mem = mk_frame_mem(&mut b_dag, &mut b_ctx, 8)?;
    let frame_rflags_mem = mk_frame_mem(&mut b_dag, &mut b_ctx, 16)?;
    let frame_rsp_mem = mk_frame_mem(&mut b_dag, &mut b_ctx, 24)?;
    let frame_ss_mem = mk_frame_mem(&mut b_dag, &mut b_ctx, 32)?;

    let iretq_cert = OwnedIretqCert {
        rsp_hint,
        cs_const_node: 6,
        ss_const_node: 7,
        frame_rip_mem,
        rip_val_eq_step: None,
        frame_cs_mem,
        cs_val_eq_step: None,
        frame_rflags_mem,
        frame_rsp_mem,
        new_rsp_hint: PubOpHint {
            node: 2,
            eq_step: None,
        },
        frame_ss_mem,
        ss_val_eq_step: None,
        exit_postcond_proofs: Vec::new(),
        exit_reg_eq_steps: [None; 128],
        exit_flag_eq_steps: [None; 8],
        exit_ov_eq_steps: Vec::new(),
    };

    let blk = OwnedBlockCert {
        num_vars: 3,
        num_entry_vars: 3,
        num_entry_assumptions: preconditions.len() as u16,
        fresh_vars: b_fresh,
        entry_node_len: 8,
        nodes: b_dag.nodes,
        assumptions: b_assumptions,
        entry_core,
        entry_overrides: entry_overrides.clone(),
        steps: b_ctx.steps,
        inst_hints,
        term: OwnedTermCert::Iretq(Box::new(iretq_cert)),
    };

    Ok(OwnedFuncCert {
        name: "uws_irq_eoi_isr".to_string(),
        entry_rip: isr_rip,
        expected_irq_rip: None,
        isr_frame_region: Some(1),
        num_func_vars: 3,
        num_exit_vars: 3,
        entry_func_node_len: 8,
        ret_addr_node: 0,
        func_nodes,
        preconditions,
        precond_steps,
        postconditions: Vec::new(),
        regions,
        region_invs: Vec::new(),
        entry_core,
        entry_overrides,
        exit_core,
        exit_overrides: Vec::new(),
        alt_exit: None,
        blocks: vec![blk],
        uses_simd: false,
        block_entry_ymms: Vec::new(),
        exit_ymm: None,
    })
}

/// Static `.data`/`.bss` steady-state global region descriptor.
pub use uws_ct_dag::pe::StaticGlobalRegion;

/// Discover all static `.data`/`.bss` globals for `H-BOOT-1` from `build/uws-kernel.map`.
pub fn collect_steady_state_globals(
    symbols: &[(u64, String)],
) -> Result<Vec<StaticGlobalRegion>, String> {
    let (ephem_base, _) = find_static_symbol_span(symbols, "EPHEMERAL_RNG_COUNTER", 8)?;
    let (out_seq_base, _) = find_static_symbol_span(symbols, "OUTBOUND_RNG_SEQ", 8)?;
    let (tls_cfg_base, tls_cfg_len) = find_static_symbol_span(
        symbols,
        "LIVE_TLS_CFG",
        crate::secrecy_policy::LIVE_TLS_CFG_BYTES,
    )?;
    let (hs_started_base, _) = find_static_symbol_span(symbols, "LAST_TLS_HANDSHAKES_STARTED", 8)?;
    let (live_net_base, live_net_len) =
        find_static_symbol_span(symbols, "LIVE_NET", crate::secrecy_policy::LIVE_NET_BYTES)?;
    let (live_drbg_base, live_drbg_len) =
        find_static_symbol_span(symbols, "LIVE_DRBG", crate::secrecy_policy::LIVE_DRBG_BYTES)?;
    let (rxq_base, _) = find_static_symbol_span(symbols, "RX_QUEUE_MEM", QUEUE_MEM_BYTES)?;
    let (txq_base, _) = find_static_symbol_span(symbols, "TX_QUEUE_MEM", QUEUE_MEM_BYTES)?;
    let bufs_base = find_module_static_vma(symbols, "virtio_net", "BUFFERS")?;
    let (last_unix_base, _) = find_static_symbol_span(symbols, "LAST_UNIX_SECS", 8)?;
    let (cpu_rng_caps_base, _) = find_static_symbol_span(symbols, "CPU_RNG_CAPS", 8)?;
    let cpu_simd_caps_opt = find_static_symbol_span(symbols, "CPU_SIMD_CAPS", 8).ok();
    let tls_simd_caps_opt = find_static_symbol_span(symbols, "TLS_SIMD_CAPS", 8).ok();
    let lapic_active_opt = find_static_symbol_span(symbols, "LAPIC_ACTIVE", 1).ok();
    let core0_ctrl_active_opt = find_static_symbol_span(symbols, "CORE0_CTRL_ACTIVE", 1).ok();
    let buddy_slabs_active_opt = find_static_symbol_span(symbols, "BUDDY_SLABS_ACTIVE", 1).ok();
    let sg_tx_hdrs_opt = find_module_static_vma(symbols, "virtio_net", "SG_TX_HDRS").ok();
    let live_buddy_state_opt =
        find_static_symbol_span(symbols, "LIVE_BUDDY_STATE", LIVE_BUDDY_STATE_BYTES).ok();

    let mut globals = vec![
        StaticGlobalRegion {
            name: "EPHEMERAL_RNG_COUNTER",
            base: ephem_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "OUTBOUND_RNG_SEQ",
            base: out_seq_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_TLS_CFG",
            base: tls_cfg_base,
            len: tls_cfg_len,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_DRBG",
            base: live_drbg_base,
            len: live_drbg_len.min(crate::secrecy_policy::LIVE_DRBG_BYTES),
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LAST_TLS_HANDSHAKES_STARTED",
            base: hs_started_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_NET.tls",
            base: live_net_base,
            len: 0x517468,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_NET.tcp",
            base: live_net_base + 0x517468,
            len: 0x51f868 - 0x517468,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_NET.meta",
            base: live_net_base + 0x51f868,
            len: live_net_len.saturating_sub(0x51f868),
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "RX_QUEUE_MEM",
            base: rxq_base,
            len: QUEUE_MEM_BYTES,
            is_dma: true,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "TX_QUEUE_MEM",
            base: txq_base,
            len: QUEUE_MEM_BYTES,
            is_dma: true,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "BUFFERS.rx",
            base: bufs_base,
            len: BUFFERS_RX_BYTES,
            is_dma: true,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "BUFFERS.tx",
            base: bufs_base + BUFFERS_RX_BYTES,
            len: BUFFERS_TX_BYTES,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LAST_UNIX_SECS",
            base: last_unix_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "CPU_RNG_CAPS",
            base: cpu_rng_caps_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        },
    ];
    if let Some((cpu_simd_caps_base, _)) = cpu_simd_caps_opt {
        globals.push(StaticGlobalRegion {
            name: "CPU_SIMD_CAPS",
            base: cpu_simd_caps_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Some((tls_simd_caps_base, _)) = tls_simd_caps_opt {
        globals.push(StaticGlobalRegion {
            name: "TLS_SIMD_CAPS",
            base: tls_simd_caps_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Some((lapic_active_base, _)) = lapic_active_opt {
        globals.push(StaticGlobalRegion {
            name: "LAPIC_ACTIVE",
            base: lapic_active_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Some((core0_ctrl_active_base, _)) = core0_ctrl_active_opt {
        globals.push(StaticGlobalRegion {
            name: "CORE0_CTRL_ACTIVE",
            base: core0_ctrl_active_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Some((buddy_slabs_active_base, _)) = buddy_slabs_active_opt {
        globals.push(StaticGlobalRegion {
            name: "BUDDY_SLABS_ACTIVE",
            base: buddy_slabs_active_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Some(sg_tx_hdrs_base) = sg_tx_hdrs_opt {
        globals.push(StaticGlobalRegion {
            name: "SG_TX_HDRS",
            base: sg_tx_hdrs_base,
            len: SG_TX_HDRS_BYTES,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Some((live_buddy_state_base, live_buddy_state_len)) = live_buddy_state_opt {
        globals.push(StaticGlobalRegion {
            name: "LIVE_BUDDY_STATE",
            base: live_buddy_state_base,
            len: live_buddy_state_len.min(LIVE_BUDDY_STATE_BYTES),
            is_dma: false,
            is_sink: false,
        });
    }
    if let Ok((pod_role_base, _)) = find_static_symbol_span(symbols, "POD_VAULT_SCRUB_ROLE", 8) {
        globals.push(StaticGlobalRegion {
            name: "POD_VAULT_SCRUB_ROLE",
            base: pod_role_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        });
    }
    Ok(globals)
}

/// Discover static `.data`/`.bss` globals mapped on Frontend Core `2p` under `--features pod-vault`:
/// **strictly omits `LIVE_TLS_CFG`** so ANY instruction reachable from `frontend_serve_loop`
/// touching `LongTermKeyVault` fails M2 and M3 closed!
pub fn collect_frontend_globals(
    symbols: &[(u64, String)],
) -> Result<Vec<StaticGlobalRegion>, String> {
    let mut globals = collect_steady_state_globals(symbols)?;
    globals.retain(|g| g.name != "LIVE_TLS_CFG");
    Ok(globals)
}

/// Discover static `.data`/`.bss` globals mapped on Vault Core `2p + 1` under `--features pod-vault`:
/// includes `LIVE_TLS_CFG`, `LIVE_DRBG`, `LIVE_BUDDY_STATE`, and CPU/timer/buddy flags while
/// **strictly omitting** `LIVE_NET.*`, `BUFFERS.*`, `{RX,TX}_QUEUE_MEM`, `SG_TX_HDRS`,
/// `OUTBOUND_RNG_SEQ`, `LAST_TLS_HANDSHAKES_STARTED`, and `LAST_UNIX_SECS`!
pub fn collect_pod_vault_globals(
    symbols: &[(u64, String)],
) -> Result<Vec<StaticGlobalRegion>, String> {
    let mut globals = collect_steady_state_globals(symbols)?;
    globals.retain(|g| {
        matches!(
            g.name,
            "LIVE_TLS_CFG"
                | "LIVE_DRBG"
                | "EPHEMERAL_RNG_COUNTER"
                | "CPU_RNG_CAPS"
                | "CPU_SIMD_CAPS"
                | "TLS_SIMD_CAPS"
                | "LAPIC_ACTIVE"
                | "CORE0_CTRL_ACTIVE"
                | "BUDDY_SLABS_ACTIVE"
                | "LIVE_BUDDY_STATE"
                | "POD_VAULT_SCRUB_ROLE"
        )
    });
    Ok(globals)
}

/// Return `true` iff the instruction bytes at `rip` encode an x86-64 `0xFF /2../5`
/// indirect `CALL`/`JMP` (after skipping any legacy/REX prefixes).
fn is_indirect_branch_ff(code_base: u64, code: &[u8], rip: u64) -> bool {
    let Some(off) = rip.checked_sub(code_base) else {
        return false;
    };
    let mut i = off as usize;
    while i < code.len() {
        match code[i] {
            0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 | 0x66 | 0x67 | 0xf0 | 0xf2 | 0xf3 => i += 1,
            0x40..=0x4f => {
                i += 1;
                break;
            }
            _ => break,
        }
    }
    if i + 1 < code.len() && code[i] == 0xff {
        let ext = (code[i + 1] >> 3) & 7;
        matches!(ext, 2..=5)
    } else {
        false
    }
}

/// Walk the direct call/branch graph from `root_rip` and compute, for every reachable function,
/// the transitive set of static `.data`/`.bss` global base VMAs it references via RIP-relative
/// addressing. Also fails closed on any unmodeled instruction or indirect branch.
pub fn compute_transitive_static_refs(
    pe: &PeSections,
    symbols: &[(u64, String)],
    root_rip: u64,
    globals: &[StaticGlobalRegion],
) -> Result<(HashMap<u64, HashSet<u64>>, usize), String> {
    let mut direct_calls: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut direct_refs: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut func_queue: VecDeque<u64> = VecDeque::new();
    let mut seen_funcs: HashSet<u64> = HashSet::new();
    let mut indirect_branches: usize = 0;

    let placement_opt = SteadyStatePlacement::from_kernel_map(symbols).ok();
    let sym_entries: HashSet<u64> = symbols.iter().map(|(a, _)| *a).collect();

    func_queue.push_back(root_rip);
    seen_funcs.insert(root_rip);

    let record_mem = |addr: MemAddr, fallthrough: u64, refs: &mut HashSet<u64>| {
        if addr.rip_rel {
            let ea = fallthrough.wrapping_add(addr.disp as u64);
            for g in globals {
                if ea >= g.base && ea < g.base + g.len {
                    refs.insert(g.base);
                }
            }
            // Also track RIP-relative accesses to `LIVE_CONTENT` and `LIVE_NIC` when LLVM
            // IPSCCP/DAE replaces `content` / `nic` pointer arguments on internal helpers
            // (e.g. under `--features verbose-serial`).
            if let Some(ref p) = placement_opt {
                if ea >= p.content_base && ea < p.content_base + CONTENT_REF_LEN {
                    refs.insert(p.content_base);
                }
                if ea >= p.nic_base && ea < p.nic_base + NIC_STRUCT_LEN {
                    refs.insert(p.nic_base);
                    refs.insert(p.nic_base + 0x08);
                    refs.insert(p.nic_base + 0x70);
                }
            }
            // Note: `VirtioNet::send` computes `lea BUFFERS(%rip), %rax; ... add $0x10000`
            // to reach `BUFFERS.tx` from `BUFFERS.rx`'s base!
            if let Some(rx_g) = globals.iter().find(|g| g.name == "BUFFERS.rx") {
                if ea == rx_g.base {
                    if let Some(tx_g) = globals.iter().find(|g| g.name == "BUFFERS.tx") {
                        refs.insert(tx_g.base);
                    }
                }
            }
            // Similarly, functions computing `lea LIVE_NET(%rip)` plus constant offsets
            // may access `LIVE_NET.tcp` or `LIVE_NET.meta` from `LIVE_NET.tls`'s base.
            if let Some(tls_g) = globals.iter().find(|g| g.name == "LIVE_NET.tls") {
                if ea == tls_g.base {
                    for sub in ["LIVE_NET.tcp", "LIVE_NET.meta"] {
                        if let Some(sg) = globals.iter().find(|g| g.name == sub) {
                            refs.insert(sg.base);
                        }
                    }
                }
            }
        }
    };

    let record_imm = |imm: u64, refs: &mut HashSet<u64>| {
        for (base, len) in [
            (MMIO_LAPIC_BASE, MMIO_LAPIC_LEN),
            (BOOT_SEED_BASE, BOOT_SEED_LEN),
            (CORE0_CTRL_READ_BASE, CORE0_CTRL_READ_LEN),
            (CORE0_CTRL_WRITE_BASE, CORE0_CTRL_WRITE_LEN),
        ] {
            if imm >= base && imm < base + len {
                refs.insert(base);
            }
        }
        let buddy_bases = [
            (BUDDY_TX_PUB_BASE, BUDDY_TX_PUB_LEN),
            (BUDDY_TX_SEC_BASE, BUDDY_TX_SEC_LEN),
            (BUDDY_TX_CT_BASE, BUDDY_TX_CT_LEN),
            (BUDDY_RX_PUB_BASE, BUDDY_RX_PUB_LEN),
            (BUDDY_RX_SEC_BASE, BUDDY_RX_SEC_LEN),
            (BUDDY_RX_CT_BASE, BUDDY_RX_CT_LEN),
        ];
        for (base, len) in buddy_bases {
            if imm >= base && imm < base + len {
                // LLVM may derive sibling buddy slab pointers via `lea`/`add` offsets from a
                // single base immediate (e.g., `BUDDY_TX_PUB`), so include all 6 slab bases.
                for (bb, _) in buddy_bases {
                    refs.insert(bb);
                }
            }
        }
    };

    while let Some(f_rip) = func_queue.pop_front() {
        let mut visited_insts: HashSet<u64> = HashSet::new();
        let mut work: Vec<u64> = vec![f_rip];
        let mut f_calls: HashSet<u64> = HashSet::new();
        let mut f_refs: HashSet<u64> = HashSet::new();

        while let Some(mut rip) = work.pop() {
            while visited_insts.insert(rip) {
                let (inst, len) = match decode_at_rip(pe.code_base, &pe.code, rip) {
                    Ok(pair) => pair,
                    Err(e) => {
                        if is_indirect_branch_ff(pe.code_base, &pe.code, rip) {
                            indirect_branches += 1;
                            break;
                        }
                        return Err(e);
                    }
                };
                let next = rip.wrapping_add(len as u64);
                // Inspect any RIP-relative memory operand in `inst`.
                match inst {
                    X86Inst::Mov { dst, src_op, .. } | X86Inst::AluBin { dst, src_op, .. } => {
                        if let uws_x86_ct::isa::model::RegOrMem::Mem(a) = dst {
                            record_mem(a, next, &mut f_refs);
                        }
                        match src_op {
                            uws_x86_ct::isa::model::Operand::Mem(a) => {
                                record_mem(a, next, &mut f_refs);
                            }
                            uws_x86_ct::isa::model::Operand::Imm(imm) => {
                                record_imm(imm, &mut f_refs);
                            }
                            _ => {}
                        }
                    }
                    X86Inst::Lea { addr, .. } => record_mem(addr, next, &mut f_refs),
                    X86Inst::Movzx { src, .. }
                    | X86Inst::Movsx { src, .. }
                    | X86Inst::Cmovcc { src, .. }
                    | X86Inst::Div { src, .. } => {
                        if let uws_x86_ct::isa::model::RegOrMem::Mem(a) = src {
                            record_mem(a, next, &mut f_refs);
                        }
                    }
                    X86Inst::Mul { form, .. } => {
                        let src = match form {
                            MulForm::OneOp { src }
                            | MulForm::TwoOp { src, .. }
                            | MulForm::ThreeOp { src, .. } => src,
                        };
                        if let uws_x86_ct::isa::model::RegOrMem::Mem(a) = src {
                            record_mem(a, next, &mut f_refs);
                        }
                    }
                    X86Inst::AluUnary { dst, .. }
                    | X86Inst::Shift { dst, .. }
                    | X86Inst::DoubleShift { dst, .. }
                    | X86Inst::Setcc { dst, .. }
                    | X86Inst::Xadd { dst, .. }
                    | X86Inst::Cmpxchg { dst, .. } => {
                        if let uws_x86_ct::isa::model::RegOrMem::Mem(a) = dst {
                            record_mem(a, next, &mut f_refs);
                        }
                    }
                    X86Inst::Xchg { rm, .. } => {
                        if let uws_x86_ct::isa::model::RegOrMem::Mem(a) = rm {
                            record_mem(a, next, &mut f_refs);
                        }
                    }
                    X86Inst::BitTest { base, .. } => {
                        if let uws_x86_ct::isa::model::RegOrMem::Mem(a) = base {
                            record_mem(a, next, &mut f_refs);
                        }
                    }
                    _ => {}
                }

                match inst {
                    X86Inst::Jmp { target } => {
                        if target != f_rip && sym_entries.contains(&target) {
                            f_calls.insert(target);
                            if seen_funcs.insert(target) {
                                func_queue.push_back(target);
                            }
                        } else if !visited_insts.contains(&target) {
                            work.push(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if !visited_insts.contains(&target) {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Call { target } => {
                        f_calls.insert(target);
                        if seen_funcs.insert(target) {
                            func_queue.push_back(target);
                        }
                        rip = next;
                    }
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                    X86Inst::Hlt => {
                        if !visited_insts.contains(&next) {
                            work.push(next);
                        }
                        break;
                    }
                    _ => {
                        rip = next;
                    }
                }
            }
        }
        direct_calls.insert(f_rip, f_calls);
        direct_refs.insert(f_rip, f_refs);
    }

    // Fixed-point transitive closure of `direct_refs` over `direct_calls`.
    // Dead panic handlers (`core::panicking::*`, `rust_begin_unwind`, etc.) are proven
    // unreachable in every certified CFG, so they must not propagate `scrub_live_secrets`'s
    // writes to `LIVE_TLS_CFG`/`LIVE_RENEWAL`/`LIVE_NET` into non-panicking helpers!
    let mut trans_refs = direct_refs;
    loop {
        let mut changed = false;
        for (&f, callees) in &direct_calls {
            let mut add = Vec::new();
            for &c in callees {
                if is_dead_panic_symbol(symbols, c) {
                    continue;
                }
                if let Some(c_refs) = trans_refs.get(&c) {
                    let cur = trans_refs.get(&f).unwrap();
                    for &g in c_refs {
                        if !cur.contains(&g) {
                            add.push(g);
                        }
                    }
                }
            }
            if !add.is_empty() {
                let cur = trans_refs.get_mut(&f).unwrap();
                for g in add {
                    if cur.insert(g) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok((trans_refs, indirect_branches))
}

/// Build the `H-BOOT-1` `OwnedSteadyStateLayout` for `run_network(nic: &mut VirtioNet, content: &Content<'static>)`.
pub fn build_steady_state_layout(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    globals: &[StaticGlobalRegion],
    placement: SteadyStatePlacement,
) -> Result<(OwnedSteadyStateLayout, u16), String> {
    placement.validate_disjoint_with_image(pe, globals)?;
    let run_network_rip = find_symbol_vma(symbols, "11run_network")?;
    let isr_entry_rip = find_symbol_vma(symbols, "uws_irq_eoi_isr")?;
    let tok_vma = find_origin_verify_token_vma(pe, symbols)?;
    let (content_blob_vma, content_blob_len) = find_content_blob_slice(pe, symbols)?;

    let mut dag = SymDag::new(0);
    // Pre-intern `Const(0)` and `Const(1)` matching `certify_function_inner`!
    let _c0 = dag.const_u64(0);
    let _c1 = dag.const_u64(1);
    let ret_addr_node = dag.const_u64(sentinel_rip);

    let non_isr_floor = placement.non_isr_stack_floor();
    let sb_node = dag.const_u64(non_isr_floor);
    let stack_frame_len = (placement.stack_top - 8) - non_isr_floor;
    let stack_len_node = dag.const_u64(stack_frame_len);
    let ret_slot_base = dag.const_u64(placement.stack_top - 8);
    let eight_n = dag.const_u64(8);

    let mut regions: Vec<MemRegionSpec> = vec![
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
    ];

    // M2 is single-trace memory safety + static CFI (secrecy is M3), so `.rdata` is one
    // contiguous `ImageRdata` region matching `pe.rdata` byte-for-byte.
    let _ = tok_vma;
    let rdata_base = pe.rdata_base;
    if !pe.rdata.is_empty() {
        let b = dag.const_u64(rdata_base);
        let l = dag.const_u64(pe.rdata.len() as u64);
        regions.push(MemRegionSpec {
            kind: RegionKind::ImageRdata,
            base_node: b,
            len_node: l,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        });
    }

    // All static `.data`/`.bss` globals (in M2, `PubUnknown`, with DMA rings/RX marked `is_dma = true`).
    let mut rxq_ridx = None;
    let mut txq_ridx = None;
    let mut live_net_ridx = None;
    for g in globals {
        let idx = regions.len() as u8;
        if g.name == "RX_QUEUE_MEM" {
            rxq_ridx = Some(idx);
        } else if g.name == "TX_QUEUE_MEM" {
            txq_ridx = Some(idx);
        } else if g.name == "LIVE_NET.tcp" {
            live_net_ridx = Some(idx);
        }
        let b = dag.const_u64(g.base);
        let l = dag.const_u64(g.len);
        regions.push(MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: b,
            len_node: l,
            default_class: RegionDefault::PubUnknown,
            is_sink: g.is_sink,
            is_dma: g.is_dma,
        });
    }
    let rxq_ridx = rxq_ridx.ok_or("missing RX_QUEUE_MEM region")?;
    let txq_ridx = txq_ridx.ok_or("missing TX_QUEUE_MEM region")?;
    let live_net_ridx = live_net_ridx.ok_or("missing LIVE_NET.tcp region")?;

    // MMIO notify BAR region (for Modern Virtio 1.0 `notify_queue`).
    let mmio_ridx = regions.len() as u8;
    let mmio_b = dag.const_u64(placement.mmio_notify_base);
    let mmio_l = dag.const_u64(MMIO_NOTIFY_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: mmio_b,
        len_node: mmio_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    // MMIO ISR status BAR region (read-to-clear, read-only, non-sink, for Modern Virtio 1.0 `ack_isr`).
    let mmio_isr_ridx = regions.len() as u8;
    let mmio_isr_b = dag.const_u64(placement.mmio_isr_base);
    let mmio_isr_l = dag.const_u64(MMIO_ISR_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: mmio_isr_b,
        len_node: mmio_isr_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    // Fixed-VMA S1.4 regions:
    // - `MMIO_LAPIC_BASE` (4 KiB, RW- | UC | NX) -> M3 sets `is_sink = true, is_dma = true`
    // - `BOOT_SEED_BASE` (4 KiB, R-- | NX, strictly public metadata)
    // - `CORE0_CTRL_READ_BASE` (4 KiB, R-- | NX) -> M3 sets `is_dma = true`
    // - `CORE0_CTRL_WRITE_BASE` (4 KiB, RW- | NX) -> M3 sets `is_sink = true`
    let lapic_b = dag.const_u64(MMIO_LAPIC_BASE);
    let lapic_l = dag.const_u64(MMIO_LAPIC_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: lapic_b,
        len_node: lapic_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: true,
    });
    let seed_b = dag.const_u64(BOOT_SEED_BASE);
    let seed_l = dag.const_u64(BOOT_SEED_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: seed_b,
        len_node: seed_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });
    let ctrl_r_b = dag.const_u64(CORE0_CTRL_READ_BASE);
    let ctrl_r_l = dag.const_u64(CORE0_CTRL_READ_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: ctrl_r_b,
        len_node: ctrl_r_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: true,
    });
    let ctrl_w_b = dag.const_u64(CORE0_CTRL_WRITE_BASE);
    let ctrl_w_l = dag.const_u64(CORE0_CTRL_WRITE_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: ctrl_w_b,
        len_node: ctrl_w_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    // Stage 2 Buddy-Pod fixed-VMA regions (`PD[257]` TX = `RW- | NX`, `PD[258]` RX = `R-- | NX`).
    for (base, len, kind, is_dma) in [
        (
            BUDDY_TX_PUB_BASE,
            BUDDY_TX_PUB_LEN,
            RegionKind::BufferRw,
            false,
        ),
        (
            BUDDY_TX_SEC_BASE,
            BUDDY_TX_SEC_LEN,
            RegionKind::BufferRw,
            false,
        ),
        (
            BUDDY_TX_CT_BASE,
            BUDDY_TX_CT_LEN,
            RegionKind::BufferRw,
            false,
        ),
        (
            BUDDY_RX_PUB_BASE,
            BUDDY_RX_PUB_LEN,
            RegionKind::StackArgRo,
            true,
        ),
        (
            BUDDY_RX_SEC_BASE,
            BUDDY_RX_SEC_LEN,
            RegionKind::StackArgRo,
            false,
        ),
        (
            BUDDY_RX_CT_BASE,
            BUDDY_RX_CT_LEN,
            RegionKind::StackArgRo,
            true,
        ),
    ] {
        let bn = dag.const_u64(base);
        let ln = dag.const_u64(len);
        regions.push(MemRegionSpec {
            kind,
            base_node: bn,
            len_node: ln,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma,
        });
    }

    // `nic: &mut VirtioNet` (`RCX`) partitioned into immutable descriptor/pointer `StackArgRo`
    // regions (`[+0x00..+0x58)` and `[+0x60..+0x80)`) and mutable ring-index `BufferRw` regions
    // (`[+0x58..+0x60)` and `[+0x80..+0x178)`) so `PtrInRegion` invariants compose across calls.
    let nic_ro_hdr = regions.len() as u8;
    let nic_b0 = dag.const_u64(placement.nic_base);
    let nic_l0 = dag.const_u64(0x58);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: nic_b0,
        len_node: nic_l0,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });
    let nic_b1 = dag.const_u64(placement.nic_base + 0x58);
    let nic_l1 = dag.const_u64(0x08);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: nic_b1,
        len_node: nic_l1,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });
    let nic_ro_txq = regions.len() as u8;
    let nic_b2 = dag.const_u64(placement.nic_base + 0x60);
    let nic_l2 = dag.const_u64(0x20);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: nic_b2,
        len_node: nic_l2,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });
    let nic_b3 = dag.const_u64(placement.nic_base + 0x80);
    let nic_l3 = dag.const_u64(NIC_STRUCT_LEN - 0x80);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: nic_b3,
        len_node: nic_l3,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    // `content: &Content<'static>` (`RDX`), with concrete `(ptr, len)` overrides into `.rdata`.
    let content_ridx = regions.len() as u8;
    let content_b = dag.const_u64(placement.content_base);
    let content_l = dag.const_u64(CONTENT_REF_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: content_b,
        len_node: content_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    // `StackCallerHome`: 32-byte Win64 caller home/shadow space `[stack_top .. stack_top + 32)`
    // backed by `GuardedKernelStack.home_page` (`RW- | NX`, isolated from `PML4` by `top_guard`).
    let caller_home_b = dag.const_u64(placement.stack_top);
    let caller_home_l = dag.const_u64(32);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: caller_home_b,
        len_node: caller_home_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    // `RegionValInv`s on `nic: &mut VirtioNet` (matching exact compiled offsets in `BOOTX64.EFI`).
    let mmio_rem_c = dag.const_u64(MMIO_NOTIFY_LEN);
    let mmio_isr_rem_c = dag.const_u64(MMIO_ISR_LEN);
    let q_rem_c = dag.const_u64(QUEUE_MEM_BYTES);
    let mk_wr = |ridx: u8, off: u32, w: Width, lo: u64, hi: u64| RegionValInv {
        region_idx: ridx,
        start_off: off,
        end_off: off + (w.byte_len() as u32),
        stride: w.byte_len() as u32,
        field_off: 0,
        kind: RegionValInvKind::WordRange { width: w, lo, hi },
    };
    let mk_ptr =
        |ridx: u8, off: u32, target_region: u8, min_rem_len: u64, min_rem_const_node: u16| {
            RegionValInv {
                region_idx: ridx,
                start_off: off,
                end_off: off + 8,
                stride: 8,
                field_off: 0,
                kind: RegionValInvKind::PtrInRegion {
                    target_region,
                    min_rem_len,
                    min_rem_const_node,
                    target_len_bound_step: 0,
                },
            }
        };
    let region_invs = vec![
        mk_wr(nic_ro_hdr, 0x04, Width::W16, 0, 4094), // `rx_notify_off <= 4094` (page 0)
        mk_wr(nic_ro_hdr, 0x06, Width::W16, 0, 4094), // `tx_notify_off <= 4094` (page 1)
        mk_wr(nic_ro_hdr, 0x08, Width::W32, 0, 4096), // `notify_mult <= 4096`
        mk_wr(nic_ro_hdr, 0x0e, Width::W16, 0, 4095), // `isr_off < 4096`
        mk_ptr(nic_ro_hdr, 0x10, mmio_ridx, MMIO_NOTIFY_LEN, mmio_rem_c), // `notify_base`
        mk_ptr(
            nic_ro_hdr,
            0x18,
            mmio_isr_ridx,
            MMIO_ISR_LEN,
            mmio_isr_rem_c,
        ), // `isr_base`
        mk_wr(nic_ro_hdr, 0x20, Width::W64, 0, u64::MAX - BUFFERS_RX_BYTES), // `rx_dma_phys`
        mk_wr(nic_ro_hdr, 0x28, Width::W64, 0, u64::MAX - BUFFERS_TX_BYTES), // `tx_dma_phys`
        mk_wr(nic_ro_hdr, 0x30, Width::W64, 10, 12),  // `hdr_len in 10..=12`
        mk_ptr(nic_ro_hdr, 0x38, rxq_ridx, QUEUE_MEM_BYTES, q_rem_c), // `rxq.base`
        mk_wr(nic_ro_hdr, 0x40, Width::W64, 1, 4096), // `rxq.size` (64-bit)
        mk_wr(nic_ro_hdr, 0x40, Width::W32, 1, 4096), // `rxq.size` (32-bit)
        mk_wr(nic_ro_hdr, 0x48, Width::W64, 0, 65536), // `rxq.avail_off` (64-bit)
        mk_wr(nic_ro_hdr, 0x48, Width::W32, 0, 65536), // `rxq.avail_off` (32-bit)
        mk_wr(nic_ro_hdr, 0x50, Width::W64, 0, 81920), // `rxq.used_off` (64-bit)
        mk_wr(nic_ro_hdr, 0x50, Width::W32, 0, 81920), // `rxq.used_off` (32-bit)
        mk_ptr(nic_ro_txq, 0x00, txq_ridx, QUEUE_MEM_BYTES, q_rem_c), // `txq.base` (`+0x60`)
        mk_wr(nic_ro_txq, 0x08, Width::W64, 1, 4096), // `txq.size` (64-bit, `+0x68`)
        mk_wr(nic_ro_txq, 0x08, Width::W32, 1, 4096), // `txq.size` (32-bit, `+0x68`)
        mk_wr(nic_ro_txq, 0x10, Width::W64, 0, 65536), // `txq.avail_off` (64-bit, `+0x70`)
        mk_wr(nic_ro_txq, 0x10, Width::W32, 0, 65536), // `txq.avail_off` (32-bit, `+0x70`)
        mk_wr(nic_ro_txq, 0x18, Width::W64, 0, 81920), // `txq.used_off` (64-bit, `+0x78`)
        mk_wr(nic_ro_txq, 0x18, Width::W32, 0, 81920), // `txq.used_off` (32-bit, `+0x78`)
        // `LIVE_NET.tcp0` (offset `0x000` in `LIVE_NET.tcp`, size `0x4200`): `rx_len <= 16384` at `+0x4000`.
        RegionValInv {
            region_idx: live_net_ridx,
            start_off: 0x4000,
            end_off: 0x4008,
            stride: 8,
            field_off: 0,
            kind: RegionValInvKind::WordRange {
                width: Width::W64,
                lo: 0,
                hi: 16384,
            },
        },
        // `LIVE_NET.tcp1` (offset `0x4200` in `LIVE_NET.tcp`, size `0x4200`): `rx_len <= 16384` at `+0x4000`.
        RegionValInv {
            region_idx: live_net_ridx,
            start_off: 0x8200,
            end_off: 0x8208,
            stride: 8,
            field_off: 0,
            kind: RegionValInvKind::WordRange {
                width: Width::W64,
                lo: 0,
                hi: 16384,
            },
        },
    ];

    // Pre-intern `rsp_entry + 8` (`placement.stack_top`) so `certify_function_inner` won't append extra nodes!
    let _rsp_plus_8 = dag.addr_offset(ret_slot_base, 8);
    let _stack_top_c = dag.const_u64(placement.stack_top);

    // Entry registers: `RCX = nic`, `RDX = content`, `RSP = stack_top - 8`, all others unconstrained (`Secret`).
    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs,
        REG_RCX,
        Width::W64,
        true,
        abs_word_const(placement.nic_base),
    );
    write_reg_local(
        &mut regs,
        REG_RDX,
        Width::W64,
        true,
        abs_word_const(placement.content_base),
    );
    write_reg_local(
        &mut regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_const(placement.stack_top - 8),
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
        rip: run_network_rip,
    };

    // Entry overrides: concrete `(CONTENT_BLOB_VMA, CONTENT_BLOB_LEN, count)` in `content` (`BufferRw`).
    let content_blob_off = (content_blob_vma - pe.rdata_base) as usize;
    let content_count: u64 = if content_blob_off + 12 <= pe.rdata.len() {
        u32::from_le_bytes([
            pe.rdata[content_blob_off + 8],
            pe.rdata[content_blob_off + 9],
            pe.rdata[content_blob_off + 10],
            pe.rdata[content_blob_off + 11],
        ]) as u64
    } else {
        0
    };
    let mut entry_overrides = Vec::with_capacity(24);
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: content_ridx,
            off: k as u32,
            val: AbsByte::Const(((content_blob_vma >> (8 * (k as usize))) & 0xff) as u8),
        });
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: content_ridx,
            off: 8 + (k as u32),
            val: AbsByte::Const(((content_blob_len >> (8 * (k as usize))) & 0xff) as u8),
        });
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: content_ridx,
            off: 16 + (k as u32),
            val: AbsByte::Const(((content_count >> (8 * (k as usize))) & 0xff) as u8),
        });
    }

    let layout = OwnedSteadyStateLayout {
        stack_top: placement.stack_top,
        run_network_rip,
        isr_entry_rip,
        sentinel_rip,
        num_func_vars: dag.num_vars,
        func_nodes: dag.nodes,
        preconditions: Vec::new(),
        regions,
        region_invs,
        entry_core,
        entry_overrides,
    };
    Ok((layout, ret_addr_node))
}

/// Build the `H-BOOT-1` `OwnedSteadyStateLayout` rooted directly at
/// `serve_loop(nic: &mut VirtioNet, content: &Content<'static>, not_after_unix: u64) -> !`
/// for certifying both Core 0's `uws_enter_serve_loop` and APs' `uws_ap_enter_serve_loop`
/// entrypoints (`RSP == stack_top - 8`, `RCX == nic`, `RDX == content`, `R8 == Var(0)`).
pub fn build_serve_loop_safety_layout(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    globals: &[StaticGlobalRegion],
    placement: SteadyStatePlacement,
) -> Result<(OwnedSteadyStateLayout, u16), String> {
    let (mut layout, ret_addr_node) =
        build_steady_state_layout(pe, symbols, sentinel_rip, globals, placement)?;
    let serve_loop_rip = find_symbol_vma(symbols, "10serve_loop")?;
    layout.run_network_rip = serve_loop_rip;
    layout.entry_core.rip = serve_loop_rip;
    let not_after_var = layout.num_func_vars;
    layout.num_func_vars = not_after_var
        .checked_add(1)
        .ok_or_else(|| "func_vars overflow for serve_loop not_after_unix".to_string())?;
    let not_after_node = layout.func_nodes.len() as u16;
    layout.func_nodes.push(SymNode::Var(not_after_var));
    write_reg_local(
        &mut layout.entry_core.regs,
        uws_ct_dag::dag::REG_R8,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_from_node(not_after_node),
    );
    Ok((layout, ret_addr_node))
}

/// Build the Root A (`--features pod-vault`) `OwnedSteadyStateLayout` rooted at
/// `frontend_serve_loop(nic: &mut VirtioNet, content: &Content<'static>, not_after_unix: u64) -> !`.
/// `frontend_globals` MUST omit `LIVE_TLS_CFG`, proving zero instructions reachable from
/// `frontend_serve_loop` can access `LongTermKeyVault`.
pub fn build_frontend_serve_loop_safety_layout(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    frontend_globals: &[StaticGlobalRegion],
    placement: SteadyStatePlacement,
) -> Result<(OwnedSteadyStateLayout, u16), String> {
    if frontend_globals.iter().any(|g| g.name == "LIVE_TLS_CFG") {
        return Err(
            "pod-vault Root A layout error: LIVE_TLS_CFG must be omitted from frontend_globals"
                .to_string(),
        );
    }
    let (mut layout, ret_addr_node) =
        build_steady_state_layout(pe, symbols, sentinel_rip, frontend_globals, placement)?;
    let frontend_rip = find_symbol_vma(symbols, "19frontend_serve_loop")?;
    layout.run_network_rip = frontend_rip;
    layout.entry_core.rip = frontend_rip;
    let not_after_var = layout.num_func_vars;
    layout.num_func_vars = not_after_var
        .checked_add(1)
        .ok_or_else(|| "func_vars overflow for frontend_serve_loop not_after_unix".to_string())?;
    let not_after_node = layout.func_nodes.len() as u16;
    layout.func_nodes.push(SymNode::Var(not_after_var));
    write_reg_local(
        &mut layout.entry_core.regs,
        uws_ct_dag::dag::REG_R8,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_from_node(not_after_node),
    );
    // Lock `POD_VAULT_SCRUB_ROLE` read-only with constant `1` (`POD_VAULT_ROLE_FRONTEND`) so
    // `scrub_live_secrets()` statically dispatches ONLY to `scrub_frontend_secrets()` and proves
    // zero accesses to unmapped `LIVE_TLS_CFG` even on fatal RDRAND/fault paths.
    if let Some(pv_g) = frontend_globals
        .iter()
        .find(|g| g.name == "POD_VAULT_SCRUB_ROLE")
    {
        if let Some((ridx, reg)) = layout.regions.iter_mut().enumerate().find(|(_, r)| {
            layout.func_nodes.get(r.base_node as usize) == Some(&SymNode::Const(pv_g.base))
                && layout.func_nodes.get(r.len_node as usize) == Some(&SymNode::Const(pv_g.len))
        }) {
            reg.kind = RegionKind::StackArgRo;
            reg.is_sink = false;
            reg.is_dma = false;
            let bytes = 1u64.to_le_bytes();
            for (k, &bv) in bytes.iter().enumerate() {
                layout.entry_overrides.push(TrackedMemByte {
                    region_idx: ridx as u8,
                    off: k as u32,
                    val: AbsByte::Const(bv),
                });
            }
        }
    }
    Ok((layout, ret_addr_node))
}

/// Build the Root B (`--features pod-vault`) `OwnedSteadyStateLayout` rooted at
/// `pod_vault_worker_loop(content: &Content<'static>) -> !`.
/// Includes `LIVE_TLS_CFG`, `LIVE_DRBG`, `BUDDY_TX_*`, `BUDDY_RX_*`, `CORE0_CTRL_READ`,
/// `BOOT_SEED`, `MMIO_LAPIC`, `LIVE_CONTENT`, and `.rdata`, while **strictly omitting**
/// `LIVE_NIC`, `LIVE_NET.*`, `BUFFERS.*`, `{RX,TX}_QUEUE_MEM`, `SG_TX_HDRS`,
/// `MMIO_NOTIFY_BASE`, `MMIO_ISR_BASE`, and `CORE0_CTRL_WRITE_BASE`.
pub fn build_pod_vault_safety_layout(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    vault_globals: &[StaticGlobalRegion],
    placement: SteadyStatePlacement,
) -> Result<(OwnedSteadyStateLayout, u16), String> {
    for forbidden in [
        "LIVE_NET.tls",
        "LIVE_NET.tcp",
        "LIVE_NET.meta",
        "RX_QUEUE_MEM",
        "TX_QUEUE_MEM",
        "BUFFERS.rx",
        "BUFFERS.tx",
        "SG_TX_HDRS",
    ] {
        if vault_globals.iter().any(|g| g.name == forbidden) {
            return Err(format!(
                "pod-vault Root B layout error: `{forbidden}` must be omitted from vault_globals"
            ));
        }
    }
    let vault_rip = find_symbol_vma(symbols, "21pod_vault_worker_loop")?;
    let isr_entry_rip = find_symbol_vma(symbols, "uws_irq_eoi_isr")?;
    let (content_blob_vma, content_blob_len) = find_content_blob_slice(pe, symbols)?;

    let mut dag = SymDag::new(0);
    let _c0 = dag.const_u64(0);
    let _c1 = dag.const_u64(1);
    let ret_addr_node = dag.const_u64(sentinel_rip);

    let non_isr_floor = placement.non_isr_stack_floor();
    let frame_base = dag.const_u64(non_isr_floor);
    let frame_len = dag.const_u64(placement.stack_top - 8 - non_isr_floor);
    let ret_slot_base = dag.const_u64(placement.stack_top - 8);
    let ret_slot_len = dag.const_u64(8);
    let rdata_base = dag.const_u64(pe.rdata_base);
    let rdata_len = dag.const_u64(pe.rdata.len() as u64);

    let mut regions = vec![
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: frame_base,
            len_node: frame_len,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::StackRetAddr {
                ret_node: ret_addr_node,
            },
            base_node: ret_slot_base,
            len_node: ret_slot_len,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::ImageRdata,
            base_node: rdata_base,
            len_node: rdata_len,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];

    let mut pv_role_ridx: Option<u8> = None;
    for g in vault_globals {
        let b = dag.const_u64(g.base);
        let l = dag.const_u64(g.len);
        let is_role = g.name == "POD_VAULT_SCRUB_ROLE";
        if is_role {
            pv_role_ridx = Some(regions.len() as u8);
        }
        regions.push(MemRegionSpec {
            kind: if is_role {
                RegionKind::StackArgRo
            } else {
                RegionKind::BufferRw
            },
            base_node: b,
            len_node: l,
            default_class: RegionDefault::PubUnknown,
            is_sink: if is_role { false } else { g.is_sink },
            is_dma: if is_role { false } else { g.is_dma },
        });
    }

    // Fixed VMAs mapped on Vault Core `2p + 1` (NO `MMIO_NOTIFY_BASE`, NO `MMIO_ISR_BASE`,
    // NO `CORE0_CTRL_WRITE_BASE`).
    let lapic_b = dag.const_u64(MMIO_LAPIC_BASE);
    let lapic_l = dag.const_u64(MMIO_LAPIC_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: lapic_b,
        len_node: lapic_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: true,
    });
    let seed_b = dag.const_u64(BOOT_SEED_BASE);
    let seed_l = dag.const_u64(BOOT_SEED_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: seed_b,
        len_node: seed_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });
    let ctrl_r_b = dag.const_u64(CORE0_CTRL_READ_BASE);
    let ctrl_r_l = dag.const_u64(CORE0_CTRL_READ_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: ctrl_r_b,
        len_node: ctrl_r_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: true,
    });

    for (base, len, kind, is_dma) in [
        (
            BUDDY_TX_PUB_BASE,
            BUDDY_TX_PUB_LEN,
            RegionKind::BufferRw,
            false,
        ),
        (
            BUDDY_TX_SEC_BASE,
            BUDDY_TX_SEC_LEN,
            RegionKind::BufferRw,
            false,
        ),
        (
            BUDDY_TX_CT_BASE,
            BUDDY_TX_CT_LEN,
            RegionKind::BufferRw,
            false,
        ),
        (
            BUDDY_RX_PUB_BASE,
            BUDDY_RX_PUB_LEN,
            RegionKind::StackArgRo,
            true,
        ),
        (
            BUDDY_RX_SEC_BASE,
            BUDDY_RX_SEC_LEN,
            RegionKind::StackArgRo,
            false,
        ),
        (
            BUDDY_RX_CT_BASE,
            BUDDY_RX_CT_LEN,
            RegionKind::StackArgRo,
            true,
        ),
    ] {
        let bn = dag.const_u64(base);
        let ln = dag.const_u64(len);
        regions.push(MemRegionSpec {
            kind,
            base_node: bn,
            len_node: ln,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma,
        });
    }

    // `content: &Content<'static>` (`RCX`), with concrete `(ptr, len, count)` overrides.
    let content_ridx = regions.len() as u8;
    let content_b = dag.const_u64(placement.content_base);
    let content_l = dag.const_u64(CONTENT_REF_LEN);
    regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: content_b,
        len_node: content_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    // `StackCallerHome`: 32-byte Win64 caller shadow space `[stack_top .. stack_top + 32)`.
    let caller_home_b = dag.const_u64(placement.stack_top);
    let caller_home_l = dag.const_u64(32);
    regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: caller_home_b,
        len_node: caller_home_l,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    });

    let _rsp_plus_8 = dag.addr_offset(ret_slot_base, 8);
    let _stack_top_c = dag.const_u64(placement.stack_top);

    // Entry registers: `RCX = content`, `RSP = stack_top - 8`, all others unconstrained.
    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs,
        REG_RCX,
        Width::W64,
        true,
        abs_word_const(placement.content_base),
    );
    write_reg_local(
        &mut regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_const(placement.stack_top - 8),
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
        rip: vault_rip,
    };

    let content_blob_off = (content_blob_vma - pe.rdata_base) as usize;
    let content_count: u64 = if content_blob_off + 12 <= pe.rdata.len() {
        u32::from_le_bytes([
            pe.rdata[content_blob_off + 8],
            pe.rdata[content_blob_off + 9],
            pe.rdata[content_blob_off + 10],
            pe.rdata[content_blob_off + 11],
        ]) as u64
    } else {
        0
    };
    let mut entry_overrides = Vec::with_capacity(32);
    if let Some(ridx) = pv_role_ridx {
        for (k, &bv) in 2u64.to_le_bytes().iter().enumerate() {
            entry_overrides.push(TrackedMemByte {
                region_idx: ridx,
                off: k as u32,
                val: AbsByte::Const(bv),
            });
        }
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: content_ridx,
            off: k as u32,
            val: AbsByte::Const(((content_blob_vma >> (8 * (k as usize))) & 0xff) as u8),
        });
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: content_ridx,
            off: 8 + (k as u32),
            val: AbsByte::Const(((content_blob_len >> (8 * (k as usize))) & 0xff) as u8),
        });
    }
    for k in 0u8..8u8 {
        entry_overrides.push(TrackedMemByte {
            region_idx: content_ridx,
            off: 16 + (k as u32),
            val: AbsByte::Const(((content_count >> (8 * (k as usize))) & 0xff) as u8),
        });
    }

    let layout = OwnedSteadyStateLayout {
        stack_top: placement.stack_top,
        run_network_rip: vault_rip,
        isr_entry_rip,
        sentinel_rip,
        num_func_vars: dag.num_vars,
        func_nodes: dag.nodes,
        preconditions: Vec::new(),
        regions,
        region_invs: Vec::new(),
        entry_core,
        entry_overrides,
    };
    Ok((layout, ret_addr_node))
}

/// Certify `run_network` + all reachable steady-state functions + `uws_irq_eoi_isr` on `BOOTX64.EFI`
/// and validate the complete bundle through the Verus-verified `check_m2_bundle`.
#[allow(dead_code)]
pub fn verify_safety_on_pe(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    verbose: bool,
) -> Result<SafetyCertSummary, String> {
    let globals = collect_steady_state_globals(symbols)?;
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_entry_rip = isr_cert.entry_rip;

    let (mut layout, ret_addr_node) =
        build_steady_state_layout(pe, symbols, sentinel_rip, &globals, placement)?;
    let (func_static_refs, indirect_branches) =
        compute_transitive_static_refs(pe, symbols, layout.run_network_rip, &globals)?;
    if indirect_branches > 0 {
        return Err(format!(
            "M2 CFI gate failed: {indirect_branches} indirect branches in steady-state graph"
        ));
    }
    if verbose {
        eprintln!(
            "  [M2] run_network @ 0x{:x}, isr @ 0x{:x}, {} reachable static functions",
            layout.run_network_rip,
            isr_entry_rip,
            func_static_refs.len()
        );
    }

    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    builder.set_deadline_secs(SAFETY_RUN_NETWORK_DEADLINE_SECS);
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
        verbose,
        func_static_refs,
    });

    let root_dag = SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
    let root_cert = builder.certify_function_with_invs(
        "run_network".to_string(),
        layout.run_network_rip,
        root_dag,
        ret_addr_node,
        layout.preconditions.clone(),
        layout.regions.clone(),
        layout.region_invs.clone(),
        layout.entry_core,
        layout.entry_overrides.clone(),
    )?;

    // Synchronize `layout.func_nodes` and `layout.region_invs` (with proven `target_len_bound_step`)
    // against `root_cert` — note `root_cert` ONLY filled `target_len_bound_step` and interned any
    // proof-helper constants without weakening any precondition or region!
    layout.func_nodes = root_cert.func_nodes.clone();
    layout.region_invs = root_cert.region_invs.clone();

    let (funcs, irq_cert_idx) = builder.finalize_safety_bundle(root_cert);
    if !check_owned_safety_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        &layout,
        &funcs,
        irq_cert_idx,
    ) {
        let diag = diagnose_owned_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            sentinel_rip,
            &funcs,
        );
        return Err(format!(
            "check_m2_bundle rejected steady-state bundle: {diag}"
        ));
    }
    crate::verify_no_reloc_touches_analysed_bytes(pe, "M2", &funcs)?;

    let unique_funcs = funcs
        .iter()
        .map(|f| f.entry_rip)
        .collect::<std::collections::HashSet<u64>>()
        .len();
    let total_blocks: usize = funcs.iter().map(|f| f.blocks.len()).sum();
    let total_insts: usize = funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.inst_hints.len() + 1)
        .sum();
    let (max_stack_bytes, critical_stack_path) = match irq_cert_idx {
        Some(ii) => {
            super::boundaries::compute_certified_bundle_max_stack_bytes(&funcs, ii as usize)?
        }
        None => (STEADY_STATE_STACK_BYTES - 128 + 56, Vec::new()),
    };
    let stack_headroom_bytes = STEADY_STATE_STACK_BYTES.saturating_sub(max_stack_bytes);
    Ok(SafetyCertSummary {
        num_funcs: funcs.len(),
        unique_funcs,
        total_blocks,
        total_insts,
        max_stack_bytes,
        stack_headroom_bytes,
        critical_stack_path,
        run_network_rip: layout.run_network_rip,
        isr_entry_rip,
        indirect_branches,
    })
}

/// Diagnostic helper verifying standalone `uws_irq_eoi_isr` WF on `BOOTX64.EFI`.
pub fn verify_isr_standalone(pe: &PeSections, symbols: &[(u64, String)]) -> Result<(), String> {
    let isr = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let blks: Vec<_> = isr
        .blocks
        .iter()
        .map(uws_ct_explorer::explorer::OwnedBlockCert::as_ref)
        .collect();
    let fref = uws_x86_ct::symbolic::cert::FuncCert {
        entry_rip: isr.entry_rip,
        expected_irq_rip: isr.expected_irq_rip,
        isr_frame_region: isr.isr_frame_region,
        num_func_vars: isr.num_func_vars,
        num_exit_vars: isr.num_exit_vars,
        entry_func_node_len: isr.entry_func_node_len,
        ret_addr_node: isr.ret_addr_node,
        func_nodes: &isr.func_nodes,
        preconditions: &isr.preconditions,
        precond_steps: &isr.precond_steps,
        postconditions: &isr.postconditions,
        regions: &isr.regions,
        region_invs: &isr.region_invs,
        entry_core: isr.entry_core,
        entry_overrides: &isr.entry_overrides,
        exit_core: isr.exit_core,
        exit_overrides: &isr.exit_overrides,
        alt_exit: None,
        blocks: &blks,
        uses_simd: isr.uses_simd,
        block_entry_ymms: &isr.block_entry_ymms,
        exit_ymm: isr.exit_ymm,
    };
    if !check_func_wf_exec(&fref, pe.rdata_base, &pe.rdata) {
        return Err("uws_irq_eoi_isr: check_func_wf_exec failed".to_string());
    }
    if !uws_x86_ct::symbolic::block::check_symbolic_block_cert(
        &[fref],
        None,
        0,
        0,
        &[],
        &pe.code,
        pe.code_base,
        pe.rdata_base,
        &pe.rdata,
        uws_x86_ct::symbolic::cert::SymbolicPolicy::M1,
    ) {
        return Err("uws_irq_eoi_isr: check_block_cert failed".to_string());
    }
    crate::verify_no_reloc_touches_analysed_bytes(pe, "uws_irq_eoi_isr", &[isr])?;
    Ok(())
}
