//! CFG liveness, loop-scope discovery, must-pub analysis, and block-entry compaction.

use super::cert_emit::decode_at_rip;
use super::join::map_flag_pub_local;
use super::{
    BlockSlot, BundleBuilder, DEFAULT_PER_ENTRY_TIMEOUT_SECS, RegionRefinement, RipHotStats,
};
use std::collections::{HashMap, HashSet};
use uws_ct_dag::dag::{
    REG_R8, REG_R9, REG_R10, REG_R11, REG_RAX, REG_RBP, REG_RCX, REG_RDI, REG_RDX, REG_RSI,
    REG_RSP, SymDag, lookup_override_local, raw_word_node_w64,
};
use uws_ct_dag::loops::BlockEntrySnap;
use uws_x86_ct::isa::model::{
    AluOp, MemAddr, MulForm, Operand, PortOperand, RegOrMem, ShiftCount, UnaryOp, Width, X86Inst,
};
use uws_x86_ct::symbolic::cert::PubMemRange;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, SymFlags, SymNode,
    TrackedMemByte, map_byte_pub_exec, map_constraint_exec, map_flag_exec,
};
use uws_x86_ct::symbolic::step::SymCoreState;

pub(super) fn ground_gpr_signature(dag: &mut SymDag, regs: &[AbsByte; 128]) -> [Option<u64>; 16] {
    let mut sig = [None; 16];
    for r in 0u8..16u8 {
        if let Some(n) = raw_word_node_w64(dag, regs, r) {
            sig[r as usize] = dag.eval_ground_u64(n);
        }
    }
    sig
}

pub(super) fn slot_ground_gpr_signature(slot: &BlockSlot) -> [Option<u64>; 16] {
    let mut tmp = SymDag::from_nodes(slot.num_vars, (*slot.entry_nodes).clone());
    ground_gpr_signature(&mut tmp, &slot.entry_core.regs)
}

/// Statically scan up to 24 straight-line instructions from `start_rip` to identify which
/// GPR bytes (never `RSP`) and status flags are unconditionally overwritten before being read.
/// When `step_past_calls` is `true` (M2 Win64 ABI), normal non-`chkstk` calls consume
/// `(RCX, RDX, R8, R9, RSP)`, kill volatile `(RAX, RCX, RDX, R8..R11)` + status flags,
/// and scanning continues into post-call instructions so overwritten callee-saved regs
/// (e.g. `mov %rax, %rdi` after a call) are discovered cleanly.
pub fn compute_entry_killed_reg_bytes_flags(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    step_past_calls: bool,
    is_chkstk: impl Fn(u64) -> bool,
) -> ([u8; 16], bool) {
    compute_entry_killed_reg_bytes_flags_depth(
        code_base,
        code,
        start_rip,
        step_past_calls,
        &is_chkstk,
        0,
    )
}

pub fn compute_entry_killed_regs_flags(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    step_past_calls: bool,
    is_chkstk: impl Fn(u64) -> bool,
) -> ([bool; 16], bool) {
    let (kb, fk) = compute_entry_killed_reg_bytes_flags(
        code_base,
        code,
        start_rip,
        step_past_calls,
        is_chkstk,
    );
    (core::array::from_fn(|r| kb[r] == 0xFF), fk)
}

fn compute_entry_killed_reg_bytes_flags_depth(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    step_past_calls: bool,
    is_chkstk: &dyn Fn(u64) -> bool,
    depth: u8,
) -> ([u8; 16], bool) {
    let mut live_read = [0u8; 16];
    let mut killed = [0u8; 16];
    let mut flags_read = false;
    let mut flags_killed = false;

    let reg_byte_mask = |r: u8, w: Width, has_rex: bool| -> (u8, u8) {
        if matches!(w, Width::W8) && !has_rex && (4..=7).contains(&r) {
            (r - 4, 0x02)
        } else {
            let m = match w {
                Width::W8 => 0x01,
                Width::W16 => 0x03,
                Width::W32 => 0x0F,
                Width::W64 => 0xFF,
            };
            (r, m)
        }
    };
    let mark_read_mask = |r: u8, mask: u8, live_read: &mut [u8; 16], killed: &[u8; 16]| {
        if (r as usize) < 16 {
            live_read[r as usize] |= mask & !killed[r as usize];
        }
    };
    let mark_read = |r: u8, live_read: &mut [u8; 16], killed: &[u8; 16]| {
        mark_read_mask(r, 0xFF, live_read, killed);
    };
    let mark_byte_reg_read =
        |r: u8, w: Width, has_rex: bool, live_read: &mut [u8; 16], killed: &[u8; 16]| {
            let (phys, mask) = reg_byte_mask(r, w, has_rex);
            mark_read_mask(phys, mask, live_read, killed);
        };
    let mark_kill_mask = |r: u8, mask: u8, live_read: &[u8; 16], killed: &mut [u8; 16]| {
        if (r as usize) < 16 && r != REG_RSP {
            killed[r as usize] |= mask & !live_read[r as usize];
        }
    };
    let mark_kill = |r: u8, live_read: &[u8; 16], killed: &mut [u8; 16]| {
        mark_kill_mask(r, 0xFF, live_read, killed);
    };
    let mark_write_reg =
        |r: u8, w: Width, has_rex: bool, live_read: &[u8; 16], killed: &mut [u8; 16]| {
            if matches!(w, Width::W32 | Width::W64) {
                mark_kill(r, live_read, killed);
            } else {
                let (phys, mask) = reg_byte_mask(r, w, has_rex);
                mark_kill_mask(phys, mask, live_read, killed);
            }
        };
    let mark_addr = |a: MemAddr, live_read: &mut [u8; 16], killed: &[u8; 16]| {
        if !a.rip_rel {
            if let Some(b) = a.base {
                mark_read(b, live_read, killed);
            }
            if let Some((ix, _)) = a.index {
                mark_read(ix, live_read, killed);
            }
        }
    };
    let mark_rm_read =
        |rm: RegOrMem, w: Width, has_rex: bool, live_read: &mut [u8; 16], killed: &[u8; 16]| {
            match rm {
                RegOrMem::Reg(r) => mark_byte_reg_read(r, w, has_rex, live_read, killed),
                RegOrMem::Mem(a) => mark_addr(a, live_read, killed),
            }
        };
    let mark_op_read = |op: Operand,
                        w: Width,
                        has_rex: bool,
                        live_read: &mut [u8; 16],
                        killed: &[u8; 16]| {
        match op {
            Operand::Reg(r) => mark_byte_reg_read(r, w, has_rex, live_read, killed),
            Operand::Mem(a) => mark_addr(a, live_read, killed),
            Operand::Imm(_) => {}
        }
    };

    let mut cur_rip = start_rip;
    for _ in 0..24 {
        let Ok((inst, inst_len)) = decode_at_rip(code_base, code, cur_rip) else {
            break;
        };
        cur_rip = cur_rip.wrapping_add(inst_len as u64);
        match inst {
            X86Inst::Nop
            | X86Inst::Lfence
            | X86Inst::Cld
            | X86Inst::Std
            | X86Inst::Cli
            | X86Inst::Sti => {}
            X86Inst::Mov {
                width,
                has_rex,
                dst,
                src_op,
            } => {
                mark_op_read(src_op, width, has_rex, &mut live_read, &killed);
                match dst {
                    RegOrMem::Mem(a) => mark_addr(a, &mut live_read, &killed),
                    RegOrMem::Reg(r) => {
                        mark_write_reg(r, width, has_rex, &live_read, &mut killed);
                    }
                }
            }
            X86Inst::Movzx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            }
            | X86Inst::Movsx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            } => {
                mark_rm_read(src, src_width, src_has_rex, &mut live_read, &killed);
                mark_write_reg(dst_reg, dst_width, true, &live_read, &mut killed);
            }
            X86Inst::Lea {
                width,
                dst_reg,
                addr,
            } => {
                mark_addr(addr, &mut live_read, &killed);
                mark_write_reg(dst_reg, width, true, &live_read, &mut killed);
            }
            X86Inst::AluBin {
                bin_op,
                width,
                has_rex,
                dst,
                src_op,
            } => {
                if matches!(bin_op, AluOp::Adc | AluOp::Sbb) && !flags_killed {
                    flags_read = true;
                }
                let is_zero_idiom = matches!(bin_op, AluOp::Xor | AluOp::Sub)
                    && matches!((dst, src_op), (RegOrMem::Reg(r1), Operand::Reg(r2)) if r1 == r2);
                if is_zero_idiom {
                    if let RegOrMem::Reg(r1) = dst {
                        mark_write_reg(r1, width, has_rex, &live_read, &mut killed);
                    }
                } else {
                    mark_rm_read(dst, width, has_rex, &mut live_read, &killed);
                    mark_op_read(src_op, width, has_rex, &mut live_read, &killed);
                }
                if !flags_read {
                    flags_killed = true;
                }
            }
            X86Inst::AluUnary {
                un_op,
                width,
                has_rex,
                dst,
            } => {
                mark_rm_read(dst, width, has_rex, &mut live_read, &killed);
                if matches!(un_op, UnaryOp::Neg) && !flags_read {
                    flags_killed = true;
                }
            }
            X86Inst::Shift {
                width,
                has_rex,
                dst,
                count,
                ..
            } => {
                mark_rm_read(dst, width, has_rex, &mut live_read, &killed);
                if matches!(count, ShiftCount::Cl) {
                    mark_read_mask(REG_RCX, 0x01, &mut live_read, &killed);
                }
            }
            X86Inst::DoubleShift {
                width,
                dst,
                src_reg,
                count,
                ..
            } => {
                mark_rm_read(dst, width, true, &mut live_read, &killed);
                mark_byte_reg_read(src_reg, width, true, &mut live_read, &killed);
                if matches!(count, ShiftCount::Cl) {
                    mark_read_mask(REG_RCX, 0x01, &mut live_read, &killed);
                }
            }
            X86Inst::Pop { dst_reg } => {
                mark_read(REG_RSP, &mut live_read, &killed);
                mark_kill(dst_reg, &live_read, &mut killed);
            }
            X86Inst::Push { src_op } => {
                mark_read(REG_RSP, &mut live_read, &killed);
                mark_op_read(src_op, Width::W64, true, &mut live_read, &killed);
            }
            X86Inst::Setcc { has_rex, dst, .. } => {
                if !flags_killed {
                    flags_read = true;
                }
                match dst {
                    RegOrMem::Reg(r) => {
                        mark_write_reg(r, Width::W8, has_rex, &live_read, &mut killed)
                    }
                    RegOrMem::Mem(a) => mark_addr(a, &mut live_read, &killed),
                }
            }
            X86Inst::Cmovcc {
                width,
                dst_reg,
                src,
                ..
            } => {
                if !flags_killed {
                    flags_read = true;
                }
                mark_read(dst_reg, &mut live_read, &killed);
                mark_rm_read(src, width, true, &mut live_read, &killed);
            }
            X86Inst::Cdqe { .. } => {
                mark_read(REG_RAX, &mut live_read, &killed);
            }
            X86Inst::Cqo { width } => {
                mark_byte_reg_read(REG_RAX, width, true, &mut live_read, &killed);
                mark_write_reg(REG_RDX, width, true, &live_read, &mut killed);
            }
            X86Inst::Bswap { reg, .. } => {
                mark_read(reg, &mut live_read, &killed);
            }
            X86Inst::PortIn { width, port } => {
                if matches!(port, PortOperand::Dx) {
                    mark_read_mask(REG_RDX, 0x03, &mut live_read, &killed);
                }
                mark_write_reg(REG_RAX, width, true, &live_read, &mut killed);
            }
            X86Inst::PortOut { width, port } => {
                if matches!(port, PortOperand::Dx) {
                    mark_read_mask(REG_RDX, 0x03, &mut live_read, &killed);
                }
                mark_byte_reg_read(REG_RAX, width, true, &mut live_read, &killed);
            }
            X86Inst::Call { target } => {
                if !step_past_calls || is_chkstk(target) {
                    break;
                }
                for r in [REG_RCX, REG_RDX, REG_R8, REG_R9, REG_RSP] {
                    mark_read(r, &mut live_read, &killed);
                }
                for r in [REG_RAX, REG_RCX, REG_RDX, REG_R8, REG_R9, REG_R10, REG_R11] {
                    mark_kill(r, &live_read, &mut killed);
                }
                if !flags_read {
                    flags_killed = true;
                }
            }
            X86Inst::Ret => {
                if !flags_read {
                    flags_killed = true;
                }
                break;
            }
            X86Inst::Jmp { target } => {
                cur_rip = target;
            }
            X86Inst::Jcc { target, .. } => {
                if !flags_killed {
                    flags_read = true;
                }
                if depth < 3 {
                    let (k_t, fk_t) = compute_entry_killed_reg_bytes_flags_depth(
                        code_base,
                        code,
                        target,
                        step_past_calls,
                        is_chkstk,
                        depth + 1,
                    );
                    let (k_f, fk_f) = compute_entry_killed_reg_bytes_flags_depth(
                        code_base,
                        code,
                        cur_rip,
                        step_past_calls,
                        is_chkstk,
                        depth + 1,
                    );
                    for r in 0..16usize {
                        if r != (REG_RSP as usize) {
                            killed[r] |= (k_t[r] & k_f[r]) & !live_read[r];
                        }
                    }
                    if !flags_read && fk_t && fk_f {
                        flags_killed = true;
                    }
                }
                break;
            }
            _ => break,
        }
    }
    (killed, flags_killed)
}

/// Static backward register liveness over the reachable CFG starting at `start_rip`.
/// Returns `dead[r] == true` only when GPR `r` (`r != REG_RSP`) is guaranteed never to be read
/// before being completely overwritten on any reachable static path from `start_rip` (under
/// Win64 ABI for `Call`/`Ret`). Any decode failure, unknown terminator, `chkstk`, or block cap
/// overflow conservatively marks all GPRs live (`dead[r] = false`).
#[allow(dead_code)]
pub fn compute_entry_dead_regs_cfg(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    is_chkstk: impl Fn(u64) -> bool,
) -> [bool; 16] {
    // Conservatively treat all GPRs as live-out at `Ret` so special-ABI helpers
    // (e.g. `___rust_probestack`, which preserves volatile argument regs across `ret`)
    // never drop live registers; registers overwritten before `ret` (e.g. `pop`/`mov`)
    // are still killed by their explicit writes.
    compute_entry_dead_regs_cfg_with_ret_mask(code_base, code, start_rip, 0xFFFF, is_chkstk)
}

#[allow(dead_code)]
pub fn compute_entry_dead_regs_cfg_with_ret_mask(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    ret_live_out_mask: u16,
    is_chkstk: impl Fn(u64) -> bool,
) -> [bool; 16] {
    compute_entry_dead_regs_cfg_with_rp_mask(
        code_base,
        code,
        start_rip,
        ret_live_out_mask,
        is_chkstk,
        |_| 0,
    )
}

fn compute_entry_dead_regs_cfg_with_rp_mask(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    ret_live_out_mask: u16,
    is_chkstk: impl Fn(u64) -> bool,
    rp_regs_at_rip: impl Fn(u64) -> u16,
) -> [bool; 16] {
    const MAX_BLOCKS: usize = 2048;
    const MAX_INSTS_PER_BLOCK: usize = 128;
    const CALL_ARG_MASK: u16 = (1u16 << REG_RCX)
        | (1u16 << REG_RDX)
        | (1u16 << REG_R8)
        | (1u16 << REG_R9)
        | (1u16 << REG_RSP);
    const CALL_KILL_MASK: u16 = (1u16 << REG_RAX)
        | (1u16 << REG_RCX)
        | (1u16 << REG_RDX)
        | (1u16 << REG_R8)
        | (1u16 << REG_R9)
        | (1u16 << REG_R10)
        | (1u16 << REG_R11);

    struct BlockSummary {
        read: u16,
        kill: u16,
        ret_live: u16,
        succs: [Option<usize>; 2],
    }

    let mut rip_to_id: HashMap<u64, usize> = HashMap::new();
    let mut work_rips: Vec<u64> = Vec::new();
    let mut blocks: Vec<BlockSummary> = Vec::new();
    rip_to_id.insert(start_rip, 0);
    work_rips.push(start_rip);

    let mark_r = |r: u8, read: &mut u16, kill: u16| {
        if (r as usize) < 16 {
            let bit = 1u16 << r;
            if (kill & bit) == 0 {
                *read |= bit;
            }
        }
    };
    let mark_br = |r: u8, w: Width, has_rex: bool, read: &mut u16, kill: u16| {
        let phys = if matches!(w, Width::W8) && !has_rex && (4..=7).contains(&r) {
            r - 4
        } else {
            r
        };
        mark_r(phys, read, kill);
    };
    let mark_k = |r: u8, read: u16, kill: &mut u16| {
        if (r as usize) < 16 && r != REG_RSP {
            let bit = 1u16 << r;
            if (read & bit) == 0 {
                *kill |= bit;
            }
        }
    };
    let mark_a = |a: MemAddr, read: &mut u16, kill: u16| {
        if !a.rip_rel {
            if let Some(b) = a.base {
                mark_r(b, read, kill);
            }
            if let Some((ix, _)) = a.index {
                mark_r(ix, read, kill);
            }
        }
    };
    let mark_rm = |rm: RegOrMem, w: Width, has_rex: bool, read: &mut u16, kill: u16| match rm {
        RegOrMem::Reg(r) => mark_br(r, w, has_rex, read, kill),
        RegOrMem::Mem(a) => mark_a(a, read, kill),
    };
    let mark_op = |op: Operand, w: Width, has_rex: bool, read: &mut u16, kill: u16| match op {
        Operand::Reg(r) => mark_br(r, w, has_rex, read, kill),
        Operand::Mem(a) => mark_a(a, read, kill),
        Operand::Imm(_) => {}
    };

    let mut bi = 0usize;
    while bi < work_rips.len() {
        let mut cur_rip = work_rips[bi];
        let mut read = 0u16;
        let mut kill = 0u16;
        let mut ret_live = 0u16;
        let mut succ_rips: [Option<u64>; 2] = [None, None];
        let mut terminated = false;

        for _ in 0..MAX_INSTS_PER_BLOCK {
            let rp_mask = rp_regs_at_rip(cur_rip);
            if rp_mask != 0 {
                for r in 0..16u8 {
                    if (rp_mask & (1u16 << r)) != 0 {
                        mark_r(r, &mut read, kill);
                    }
                }
            }
            let Ok((inst, inst_len)) = decode_at_rip(code_base, code, cur_rip) else {
                read |= !kill;
                terminated = true;
                break;
            };
            cur_rip = cur_rip.wrapping_add(inst_len as u64);
            match inst {
                X86Inst::Nop
                | X86Inst::Lfence
                | X86Inst::Cld
                | X86Inst::Std
                | X86Inst::Cli
                | X86Inst::Sti => {}
                X86Inst::Mov {
                    width,
                    has_rex,
                    dst,
                    src_op,
                } => {
                    mark_op(src_op, width, has_rex, &mut read, kill);
                    match dst {
                        RegOrMem::Mem(a) => mark_a(a, &mut read, kill),
                        RegOrMem::Reg(r) => {
                            if matches!(width, Width::W32 | Width::W64) {
                                mark_k(r, read, &mut kill);
                            } else {
                                mark_br(r, width, has_rex, &mut read, kill);
                            }
                        }
                    }
                }
                X86Inst::Movzx {
                    dst_width,
                    src_width,
                    src_has_rex,
                    dst_reg,
                    src,
                }
                | X86Inst::Movsx {
                    dst_width,
                    src_width,
                    src_has_rex,
                    dst_reg,
                    src,
                } => {
                    mark_rm(src, src_width, src_has_rex, &mut read, kill);
                    if matches!(dst_width, Width::W32 | Width::W64) {
                        mark_k(dst_reg, read, &mut kill);
                    } else {
                        mark_r(dst_reg, &mut read, kill);
                    }
                }
                X86Inst::Lea {
                    width,
                    dst_reg,
                    addr,
                } => {
                    mark_a(addr, &mut read, kill);
                    if matches!(width, Width::W32 | Width::W64) {
                        mark_k(dst_reg, read, &mut kill);
                    } else {
                        mark_r(dst_reg, &mut read, kill);
                    }
                }
                X86Inst::AluBin {
                    bin_op,
                    width,
                    has_rex,
                    dst,
                    src_op,
                } => {
                    let is_zero = matches!(bin_op, AluOp::Xor | AluOp::Sub)
                        && matches!((dst, src_op), (RegOrMem::Reg(r1), Operand::Reg(r2)) if r1 == r2);
                    if is_zero {
                        if let RegOrMem::Reg(r1) = dst {
                            if matches!(width, Width::W32 | Width::W64) {
                                mark_k(r1, read, &mut kill);
                            } else {
                                mark_br(r1, width, has_rex, &mut read, kill);
                            }
                        }
                    } else {
                        mark_rm(dst, width, has_rex, &mut read, kill);
                        mark_op(src_op, width, has_rex, &mut read, kill);
                    }
                }
                X86Inst::AluUnary {
                    width,
                    has_rex,
                    dst,
                    ..
                } => {
                    mark_rm(dst, width, has_rex, &mut read, kill);
                }
                X86Inst::Shift {
                    width,
                    has_rex,
                    dst,
                    count,
                    ..
                } => {
                    mark_rm(dst, width, has_rex, &mut read, kill);
                    if matches!(count, ShiftCount::Cl) {
                        mark_r(REG_RCX, &mut read, kill);
                    }
                }
                X86Inst::DoubleShift {
                    width,
                    dst,
                    src_reg,
                    count,
                    ..
                } => {
                    mark_rm(dst, width, true, &mut read, kill);
                    mark_r(src_reg, &mut read, kill);
                    if matches!(count, ShiftCount::Cl) {
                        mark_r(REG_RCX, &mut read, kill);
                    }
                }
                X86Inst::BitTest {
                    width,
                    base,
                    bit_off,
                    ..
                } => {
                    mark_rm(base, width, true, &mut read, kill);
                    mark_op(bit_off, width, true, &mut read, kill);
                }
                X86Inst::Mulx {
                    width,
                    dst_hi,
                    dst_lo,
                    src,
                } => {
                    mark_r(REG_RDX, &mut read, kill);
                    mark_rm(src, width, true, &mut read, kill);
                    if matches!(width, Width::W32 | Width::W64) {
                        mark_k(dst_lo, read, &mut kill);
                        mark_k(dst_hi, read, &mut kill);
                    }
                }
                X86Inst::Adcx {
                    width,
                    dst_reg,
                    src,
                }
                | X86Inst::Adox {
                    width,
                    dst_reg,
                    src,
                } => {
                    mark_r(dst_reg, &mut read, kill);
                    mark_rm(src, width, true, &mut read, kill);
                }
                X86Inst::Simd(si) => {
                    use uws_x86_ct::isa::simd::SimdInst;
                    match si {
                        SimdInst::VmovdquLoad { src: a, .. }
                        | SimdInst::VmovdqaLoad { src: a, .. }
                        | SimdInst::Vbroadcasti128 { src: a, .. }
                        | SimdInst::VmovdquStore { dst: a, .. }
                        | SimdInst::VmovdqaStore { dst: a, .. } => mark_a(a, &mut read, kill),
                        SimdInst::Vextracti128 {
                            dst_is_mem: true,
                            dst_mem: a,
                            ..
                        }
                        | SimdInst::Vpbroadcast {
                            src_is_mem: true,
                            src_mem: a,
                            ..
                        }
                        | SimdInst::SimdBin {
                            src2_is_mem: true,
                            src2_mem: a,
                            ..
                        }
                        | SimdInst::SimdShuffleImm {
                            src_is_mem: true,
                            src_mem: a,
                            ..
                        }
                        | SimdInst::SimdBinImm {
                            src2_is_mem: true,
                            src2_mem: a,
                            ..
                        } => mark_a(a, &mut read, kill),
                        SimdInst::VmovdToXmm { src, .. } | SimdInst::VmovqToXmm { src, .. } => {
                            mark_rm(src, Width::W64, true, &mut read, kill)
                        }
                        SimdInst::VmovdFromXmm { dst, .. } | SimdInst::VmovqFromXmm { dst, .. } => {
                            match dst {
                                RegOrMem::Reg(r) => mark_k(r, read, &mut kill),
                                RegOrMem::Mem(a) => mark_a(a, &mut read, kill),
                            }
                        }
                        _ => {}
                    }
                }
                X86Inst::Mul { width, form, .. } => match form {
                    MulForm::OneOp { src } => {
                        mark_r(REG_RAX, &mut read, kill);
                        mark_rm(src, width, true, &mut read, kill);
                    }
                    MulForm::TwoOp { dst_reg, src } => {
                        mark_r(dst_reg, &mut read, kill);
                        mark_rm(src, width, true, &mut read, kill);
                    }
                    MulForm::ThreeOp { dst_reg, src, .. } => {
                        mark_rm(src, width, true, &mut read, kill);
                        if matches!(width, Width::W32 | Width::W64) {
                            mark_k(dst_reg, read, &mut kill);
                        } else {
                            mark_r(dst_reg, &mut read, kill);
                        }
                    }
                },
                X86Inst::Div { width, src, .. } => {
                    mark_r(REG_RAX, &mut read, kill);
                    if !matches!(width, Width::W8) {
                        mark_r(REG_RDX, &mut read, kill);
                    }
                    mark_rm(src, width, true, &mut read, kill);
                }
                X86Inst::Cdqe { .. } => mark_r(REG_RAX, &mut read, kill),
                X86Inst::Cqo { width } => {
                    mark_r(REG_RAX, &mut read, kill);
                    if matches!(width, Width::W32 | Width::W64) {
                        mark_k(REG_RDX, read, &mut kill);
                    } else {
                        mark_r(REG_RDX, &mut read, kill);
                    }
                }
                X86Inst::Bswap { reg, .. } => mark_r(reg, &mut read, kill),
                X86Inst::Setcc { has_rex, dst, .. } => {
                    mark_rm(dst, Width::W8, has_rex, &mut read, kill);
                }
                X86Inst::Cmovcc {
                    width,
                    dst_reg,
                    src,
                    ..
                } => {
                    mark_r(dst_reg, &mut read, kill);
                    mark_rm(src, width, true, &mut read, kill);
                }
                X86Inst::Push { src_op } => {
                    mark_r(REG_RSP, &mut read, kill);
                    mark_op(src_op, Width::W64, true, &mut read, kill);
                }
                X86Inst::Pop { dst_reg } => {
                    mark_r(REG_RSP, &mut read, kill);
                    mark_k(dst_reg, read, &mut kill);
                }
                X86Inst::Leave => {
                    mark_r(REG_RBP, &mut read, kill);
                }
                X86Inst::RepMovs { .. } => {
                    for r in [REG_RCX, REG_RSI, REG_RDI] {
                        mark_r(r, &mut read, kill);
                    }
                }
                X86Inst::RepStos { .. } => {
                    for r in [REG_RAX, REG_RCX, REG_RDI] {
                        mark_r(r, &mut read, kill);
                    }
                }
                X86Inst::PortIn { width, port } => {
                    if matches!(port, PortOperand::Dx) {
                        mark_r(REG_RDX, &mut read, kill);
                    }
                    if matches!(width, Width::W32 | Width::W64) {
                        mark_k(REG_RAX, read, &mut kill);
                    } else {
                        mark_r(REG_RAX, &mut read, kill);
                    }
                }
                X86Inst::PortOut { port, .. } => {
                    mark_r(REG_RAX, &mut read, kill);
                    if matches!(port, PortOperand::Dx) {
                        mark_r(REG_RDX, &mut read, kill);
                    }
                }
                X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
                    if matches!(width, Width::W32 | Width::W64) {
                        mark_k(dst_reg, read, &mut kill);
                    } else {
                        mark_r(dst_reg, &mut read, kill);
                    }
                }
                X86Inst::Xchg {
                    width,
                    has_rex,
                    reg,
                    rm,
                } => {
                    mark_br(reg, width, has_rex, &mut read, kill);
                    mark_rm(rm, width, has_rex, &mut read, kill);
                }
                X86Inst::Xadd {
                    width,
                    has_rex,
                    dst,
                    src_reg,
                } => {
                    mark_rm(dst, width, has_rex, &mut read, kill);
                    mark_br(src_reg, width, has_rex, &mut read, kill);
                }
                X86Inst::Cmpxchg {
                    width,
                    has_rex,
                    dst,
                    src_reg,
                } => {
                    mark_r(REG_RAX, &mut read, kill);
                    mark_rm(dst, width, has_rex, &mut read, kill);
                    mark_br(src_reg, width, has_rex, &mut read, kill);
                }
                X86Inst::Cpuid => {
                    mark_r(REG_RAX, &mut read, kill);
                    mark_r(REG_RCX, &mut read, kill);
                }
                X86Inst::Rdtsc => {
                    mark_k(REG_RAX, read, &mut kill);
                    mark_k(REG_RDX, read, &mut kill);
                }
                X86Inst::Call { target } => {
                    if is_chkstk(target) {
                        read |= !kill;
                        terminated = true;
                        break;
                    }
                    read |= CALL_ARG_MASK & !kill;
                    kill |= CALL_KILL_MASK & !read;
                }
                X86Inst::Jmp { target } => {
                    succ_rips[0] = Some(target);
                    terminated = true;
                    break;
                }
                X86Inst::Jcc { target, .. } => {
                    succ_rips[0] = Some(target);
                    succ_rips[1] = Some(cur_rip);
                    terminated = true;
                    break;
                }
                X86Inst::Ret => {
                    ret_live = ret_live_out_mask;
                    terminated = true;
                    break;
                }
                X86Inst::Ud2 => {
                    terminated = true;
                    break;
                }
                X86Inst::Hlt | X86Inst::Iretq => {
                    read |= !kill;
                    terminated = true;
                    break;
                }
            }
        }
        if !terminated {
            read |= !kill;
        }
        let mut succs = [None, None];
        for (si, sr_opt) in succ_rips.into_iter().enumerate() {
            if let Some(sr) = sr_opt {
                if let Some(&id) = rip_to_id.get(&sr) {
                    succs[si] = Some(id);
                } else if work_rips.len() < MAX_BLOCKS {
                    let id = work_rips.len();
                    rip_to_id.insert(sr, id);
                    work_rips.push(sr);
                    succs[si] = Some(id);
                } else {
                    // Block cap overflow: conservatively treat all unkilled regs as live.
                    read |= !kill;
                }
            }
        }
        blocks.push(BlockSummary {
            read,
            kill,
            ret_live,
            succs,
        });
        bi += 1;
    }

    let mut live_in: Vec<u16> = blocks
        .iter()
        .map(|b| b.read | (b.ret_live & !b.kill))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..blocks.len()).rev() {
            let mut lo = blocks[i].ret_live;
            if let Some(s0) = blocks[i].succs[0] {
                lo |= live_in[s0];
            }
            if let Some(s1) = blocks[i].succs[1] {
                lo |= live_in[s1];
            }
            let ni = blocks[i].read | (lo & !blocks[i].kill);
            if ni != live_in[i] {
                live_in[i] = ni;
                changed = true;
            }
        }
    }

    let mut dead = [false; 16];
    let entry_live = live_in[0];
    for r in 0..16usize {
        if r != (REG_RSP as usize) && (entry_live & (1u16 << r)) == 0 {
            dead[r] = true;
        }
    }
    dead
}

/// Statically scan a bounded CFG slice starting at `header_rip` for capacity-guard patterns
/// `cmp $imm, %r; je/jae/ja ...` (`1 <= imm <= 65536`, `r != RSP`), returning `(reg, imm)` pairs.
/// Catches loop-body upper-bound guards that were skipped on iteration 0 (e.g. `test %r14, %r14;
/// je skip_dup_and_cap_check` before `cmp $0x80, %r14; je bail` in `parse_client_hello_record`).
pub fn collect_loop_body_cmp_imm_guards(
    code_base: u64,
    code: &[u8],
    header_rip: u64,
) -> Vec<(u8, u64)> {
    collect_loop_body_cmp_guards(code_base, code, header_rip, &[None; 16])
}

pub fn collect_loop_body_cmp_guards(
    code_base: u64,
    code: &[u8],
    header_rip: u64,
    inv_const_regs: &[Option<u64>; 16],
) -> Vec<(u8, u64)> {
    const MAX_BLOCKS: usize = 64;
    const MAX_INSTS_PER_BLOCK: usize = 64;
    let mut visited: HashSet<u64> = HashSet::new();
    let mut work: Vec<u64> = vec![header_rip];
    visited.insert(header_rip);
    let mut guards: Vec<(u8, u64)> = Vec::new();
    let mut bi = 0usize;
    while bi < work.len() {
        let mut cur_rip = work[bi];
        bi += 1;
        let mut prev_cmp: Option<(u8, u64)> = None;
        for _ in 0..MAX_INSTS_PER_BLOCK {
            let Ok((inst, inst_len)) = decode_at_rip(code_base, code, cur_rip) else {
                break;
            };
            cur_rip = cur_rip.wrapping_add(inst_len as u64);
            match inst {
                X86Inst::AluBin {
                    bin_op: AluOp::Cmp,
                    width: Width::W64 | Width::W32,
                    dst: RegOrMem::Reg(r),
                    src_op: Operand::Imm(imm),
                    ..
                } if r != REG_RSP && imm > 0 && imm <= 65536 => {
                    prev_cmp = Some((r, imm));
                }
                X86Inst::AluBin {
                    bin_op: AluOp::Cmp,
                    width: Width::W64 | Width::W32,
                    dst: RegOrMem::Reg(r),
                    src_op: Operand::Reg(sr),
                    ..
                } if r != REG_RSP && sr != REG_RSP && r != sr => {
                    prev_cmp = inv_const_regs[sr as usize]
                        .filter(|&imm| imm > 0 && imm <= 65536)
                        .map(|imm| (r, imm));
                }
                X86Inst::Jcc { cc, target } => {
                    if let Some((r, imm)) = prev_cmp {
                        // `je` (0x4), `jae` (0x3), `ja` (0x7): equality or unsigned upper guard.
                        if matches!(cc, 0x4 | 0x3 | 0x7) && !guards.contains(&(r, imm)) {
                            guards.push((r, imm));
                        }
                    }
                    for succ in [cur_rip, target] {
                        if succ != header_rip && work.len() < MAX_BLOCKS && visited.insert(succ) {
                            work.push(succ);
                        }
                    }
                    break;
                }
                X86Inst::Cmovcc { cc, .. } => {
                    if let Some((r, imm)) = prev_cmp {
                        // Unsigned clamp (`cmovb`/`cmovae`/`cmovbe`/`cmova`): `r <= imm` capacity hint.
                        if matches!(cc, 0x2 | 0x3 | 0x6 | 0x7) && !guards.contains(&(r, imm)) {
                            guards.push((r, imm));
                        }
                    }
                    prev_cmp = None;
                }
                X86Inst::Jmp { target } => {
                    if target != header_rip && work.len() < MAX_BLOCKS && visited.insert(target) {
                        work.push(target);
                    }
                    break;
                }
                X86Inst::Mov { .. }
                | X86Inst::Movzx { .. }
                | X86Inst::Movsx { .. }
                | X86Inst::Lea { .. }
                | X86Inst::Nop => {}
                X86Inst::Ret
                | X86Inst::Call { .. }
                | X86Inst::Hlt
                | X86Inst::Iretq
                | X86Inst::Ud2 => break,
                _ => {
                    prev_cmp = None;
                }
            }
        }
    }
    guards
}

/// Returns a 16-bit mask of entry GPRs in `slot` whose 64-bit value derives from any
/// non-null region base pointer in `regions` (excluding `RSP`, which is never widened).
fn node_is_region_ptr(nodes: &[SymNode], regions: &[MemRegionSpec], node: u16, depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    let is_reg_base = regions.iter().any(|reg| {
        if reg.base_node == node
            && !matches!(nodes.get(reg.base_node as usize), Some(SymNode::Const(0)))
        {
            return true;
        }
        if let (Some(SymNode::Const(cn)), Some(SymNode::Const(rb)), Some(SymNode::Const(rl))) = (
            nodes.get(node as usize).copied(),
            nodes.get(reg.base_node as usize).copied(),
            nodes.get(reg.len_node as usize).copied(),
        ) {
            if rb != 0 && cn >= rb && (cn - rb) < rl {
                return true;
            }
        }
        false
    });
    if is_reg_base {
        return true;
    }
    match nodes.get(node as usize).copied() {
        Some(SymNode::AddrVal { base: Some(b), .. }) => {
            node_is_region_ptr(nodes, regions, b, depth - 1)
        }
        Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a,
            b,
            ..
        }) => {
            node_is_region_ptr(nodes, regions, a, depth - 1)
                || node_is_region_ptr(nodes, regions, b, depth - 1)
        }
        Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a,
            ..
        }) => node_is_region_ptr(nodes, regions, a, depth - 1),
        Some(SymNode::Ite { t_val, f_val, .. }) => {
            node_is_region_ptr(nodes, regions, t_val, depth - 1)
                || node_is_region_ptr(nodes, regions, f_val, depth - 1)
        }
        _ => false,
    }
}

pub fn core_ptr_reg_mask(core: &SymCoreState, nodes: &[SymNode], regions: &[MemRegionSpec]) -> u16 {
    let mut mask = 0u16;
    for r in 0..16usize {
        if r == (REG_RSP as usize) {
            continue;
        }
        let AbsByte::PubExpr { node, byte_idx: 0 } = core.regs[r * 8] else {
            continue;
        };
        if node_is_region_ptr(nodes, regions, node, 4) {
            mask |= 1u16 << r;
        }
    }
    mask
}

pub fn slot_ptr_reg_mask(slot: &BlockSlot, regions: &[MemRegionSpec]) -> u16 {
    core_ptr_reg_mask(&slot.entry_core, &slot.entry_nodes, regions)
}

/// Mask of entry GPRs passed as call arguments (`(ptr_combine_deps[r] & (1 << r)) != 0`)
/// whose value in `slot` is a symbolic expression constrained by a `Ule`/`Ult`/`FlagEq`
/// assumption in `slot.assumptions` (e.g. a validated slice length like `cert_len <= 6144`).
/// Protecting these registers prevents Pass 2 widening from destroying bounded scalar call
/// arguments into `AbsByte::Secret` (which would become unbounded via `single_trace_pub_rng`).
pub fn slot_bounded_call_arg_mask(slot: &BlockSlot, ptr_combine_deps: &[u16; 16]) -> u16 {
    let nodes = &slot.entry_nodes;
    let mut constrained_nodes = vec![false; nodes.len()];
    let mut any_bound = false;
    for &c in &slot.assumptions {
        match c {
            Constraint::Ule { a, b } | Constraint::Ult { a, b } => {
                if let Some(s) = constrained_nodes.get_mut(a as usize) {
                    *s = true;
                    any_bound = true;
                }
                if let Some(s) = constrained_nodes.get_mut(b as usize) {
                    *s = true;
                    any_bound = true;
                }
            }
            Constraint::FlagEq { flag_node, .. } => {
                if let Some(s) = constrained_nodes.get_mut(flag_node as usize) {
                    *s = true;
                    any_bound = true;
                }
            }
            _ => {}
        }
    }
    if !any_bound {
        return 0;
    }
    for i in (0..nodes.len()).rev() {
        if !constrained_nodes[i] {
            continue;
        }
        for_each_sym_node_child(nodes[i], |ch| {
            if let Some(s) = constrained_nodes.get_mut(ch as usize) {
                *s = true;
            }
        });
    }
    let mut mask = 0u16;
    for r in 0..16usize {
        if r == (REG_RSP as usize) || (ptr_combine_deps[r] & (1u16 << r)) == 0 {
            continue;
        }
        let base = r * 8;
        let AbsByte::PubExpr { node, byte_idx: 0 } = slot.entry_core.regs[base] else {
            continue;
        };
        if !(1..4).all(|k| {
            slot.entry_core.regs[base + k]
                == AbsByte::PubExpr {
                    node,
                    byte_idx: k as u8,
                }
        }) {
            continue;
        }
        // Walk up to 2 hops in `node` to see if `node` or a directly referenced `Var` is
        // constrained by a `Ule`/`Ult`/`FlagEq` assumption.
        let mut hit = constrained_nodes
            .get(node as usize)
            .copied()
            .unwrap_or(false);
        if !hit {
            let mut work = vec![(node, 2u8)];
            while let Some((cur, depth)) = work.pop() {
                if let Some(&nd) = nodes.get(cur as usize) {
                    if matches!(nd, SymNode::Var(_))
                        && constrained_nodes
                            .get(cur as usize)
                            .copied()
                            .unwrap_or(false)
                    {
                        hit = true;
                        break;
                    }
                    if depth > 0 {
                        for_each_sym_node_child(nd, |ch| work.push((ch, depth - 1)));
                    }
                }
            }
        }
        if hit {
            mask |= 1u16 << r;
        }
    }
    mask
}

/// If `inst` is a 64-bit register-to-register `Cmovcc` selecting between two public values where
/// at least one derives from a region pointer, and `cc` depends on exactly one `AbsFlag::Secret`
/// status flag, return that flag so single-trace M2 promotion preserves an `Ite` pointer instead
/// of poisoning the destination register to `AbsByte::Secret`.
pub fn single_trace_cmov_ptr_secret_flag(
    inst: X86Inst,
    dag: &mut SymDag,
    core: &SymCoreState,
    regions: &[MemRegionSpec],
) -> Option<FlagId> {
    let X86Inst::Cmovcc {
        cc,
        width: Width::W64,
        dst_reg,
        src: RegOrMem::Reg(src_reg),
    } = inst
    else {
        return None;
    };
    let dst_n = raw_word_node_w64(dag, &core.regs, dst_reg)?;
    let src_n = raw_word_node_w64(dag, &core.regs, src_reg)?;
    if !node_is_region_ptr(&dag.nodes, regions, dst_n, 4)
        && !node_is_region_ptr(&dag.nodes, regions, src_n, 4)
    {
        return None;
    }
    let needed: &[FlagId] = match cc {
        0x0 | 0x1 => &[FlagId::Of],
        0x2 | 0x3 => &[FlagId::Cf],
        0x4 | 0x5 => &[FlagId::Zf],
        0x6 | 0x7 => &[FlagId::Cf, FlagId::Zf],
        0x8 | 0x9 => &[FlagId::Sf],
        0xa | 0xb => &[FlagId::Pf],
        0xc | 0xd => &[FlagId::Sf, FlagId::Of],
        0xe | 0xf => &[FlagId::Zf, FlagId::Sf, FlagId::Of],
        _ => return None,
    };
    let mut secret_flag: Option<FlagId> = None;
    for &fid in needed {
        let f = match fid {
            FlagId::Cf => core.flags.cf,
            FlagId::Pf => core.flags.pf,
            FlagId::Af => core.flags.af,
            FlagId::Zf => core.flags.zf,
            FlagId::Sf => core.flags.sf,
            FlagId::Of => core.flags.of,
        };
        if matches!(f, AbsFlag::Secret) {
            if secret_flag.is_some() {
                return None;
            }
            secret_flag = Some(fid);
        }
    }
    secret_flag
}

/// Compact forward dataflow from `start_rip` identifying entry GPR bytes that MUST stay
/// public for Pass 2 join filtering (memory address bases/indices, `Jcc` branch conditions,
/// variable shift counts, `Div` operands, and preserved public return registers `RAX`/`RDX`).
/// Also returns `ptr_combine_deps[p]`, the mask of entry GPRs combined with entry GPR `p`
/// via `Add`/`Sub`/`Lea`, so pointer+offset pairs stay public whenever `p` holds a pointer.
pub fn compute_entry_must_pub_bytes(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    is_chkstk: impl Fn(u64) -> bool,
    is_panic: impl Fn(u64) -> bool,
    ret_must_pub_bytes: [u8; 2],
) -> ([u8; 16], [u16; 16]) {
    compute_entry_must_pub_bytes_ext(
        code_base,
        code,
        start_rip,
        is_chkstk,
        is_panic,
        ret_must_pub_bytes,
        false,
    )
}

pub fn compute_entry_must_pub_bytes_ext(
    code_base: u64,
    code: &[u8],
    start_rip: u64,
    is_chkstk: impl Fn(u64) -> bool,
    is_panic: impl Fn(u64) -> bool,
    ret_must_pub_bytes: [u8; 2],
    allow_back_jcc: bool,
) -> ([u8; 16], [u16; 16]) {
    let mut must_pub = [0u8; 16];
    let mut ptr_combine = [0u16; 16];
    let mut dep = [0u16; 16];
    for r in 0..16usize {
        dep[r] = 1u16 << r;
    }
    let mut flag_dep = 0u16;
    let mut flag_mask = 0u8;
    let mut stack_arg_deps = 0u16;

    let phys_reg_and_mask = |r: u8, w: Width, has_rex: bool| -> (usize, u8) {
        if matches!(w, Width::W8) && !has_rex && (4..=7).contains(&r) {
            ((r - 4) as usize, 0x02)
        } else {
            let m = match w {
                Width::W8 => 0x01,
                Width::W16 => 0x03,
                Width::W32 => 0x0F,
                Width::W64 => 0xFF,
            };
            (r as usize, m)
        }
    };
    let mark_deps = |mask: u16, bmask: u8, must_pub: &mut [u8; 16]| {
        if mask == 0 || bmask == 0 {
            return;
        }
        for k in 0..16usize {
            if (mask & (1u16 << k)) != 0 {
                must_pub[k] |= bmask;
            }
        }
    };
    let mark_addr = |a: MemAddr, dep: &[u16; 16], must_pub: &mut [u8; 16]| {
        if !a.rip_rel {
            if let Some(b) = a.base {
                mark_deps(dep[b as usize], 0xFF, must_pub);
            }
            if let Some((ix, _)) = a.index {
                mark_deps(dep[ix as usize], 0xFF, must_pub);
            }
        }
    };
    let record_combine = |a_dep: u16, b_dep: u16, ptr_combine: &mut [u16; 16]| {
        if a_dep == 0 || b_dep == 0 {
            return;
        }
        for k in 0..16usize {
            if (a_dep & (1u16 << k)) != 0 {
                ptr_combine[k] |= b_dep;
            }
            if (b_dep & (1u16 << k)) != 0 {
                ptr_combine[k] |= a_dep;
            }
        }
    };

    let mut cur_rip = start_rip;
    let mut jmp_hops = 0u32;
    let mut saw_back_jcc = false;
    let mut ptr_work: Vec<(u64, [u16; 16], u16)> = Vec::new();
    for _ in 0..64 {
        let Ok((inst, inst_len)) = decode_at_rip(code_base, code, cur_rip) else {
            break;
        };
        cur_rip = cur_rip.wrapping_add(inst_len as u64);
        match inst {
            X86Inst::Nop
            | X86Inst::Lfence
            | X86Inst::Cld
            | X86Inst::Std
            | X86Inst::Cli
            | X86Inst::Sti => {}
            X86Inst::Mov {
                width,
                has_rex,
                dst,
                src_op,
            } => {
                let src_dep = match src_op {
                    Operand::Reg(r) => dep[phys_reg_and_mask(r, width, has_rex).0],
                    Operand::Mem(a) => {
                        mark_addr(a, &dep, &mut must_pub);
                        0
                    }
                    Operand::Imm(_) => 0,
                };
                match dst {
                    RegOrMem::Mem(a) => {
                        mark_addr(a, &dep, &mut must_pub);
                        if matches!(width, Width::W64)
                            && !a.rip_rel
                            && a.base == Some(REG_RSP)
                            && a.index.is_none()
                            && (0x20..=0x80).contains(&a.disp)
                        {
                            stack_arg_deps |= src_dep;
                        }
                    }
                    RegOrMem::Reg(r) => {
                        let (pr, _) = phys_reg_and_mask(r, width, has_rex);
                        if matches!(width, Width::W32 | Width::W64) {
                            dep[pr] = src_dep;
                        } else {
                            dep[pr] |= src_dep;
                        }
                    }
                }
            }
            X86Inst::Movzx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            }
            | X86Inst::Movsx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            } => {
                let src_dep = match src {
                    RegOrMem::Reg(r) => dep[phys_reg_and_mask(r, src_width, src_has_rex).0],
                    RegOrMem::Mem(a) => {
                        mark_addr(a, &dep, &mut must_pub);
                        0
                    }
                };
                if matches!(dst_width, Width::W32 | Width::W64) {
                    dep[dst_reg as usize] = src_dep;
                } else {
                    dep[dst_reg as usize] |= src_dep;
                }
            }
            X86Inst::Lea {
                width,
                dst_reg,
                addr,
            } => {
                let bd = if addr.rip_rel {
                    0
                } else {
                    addr.base.map_or(0, |b| dep[b as usize])
                };
                let id = if addr.rip_rel {
                    0
                } else {
                    addr.index.map_or(0, |(ix, _)| dep[ix as usize])
                };
                record_combine(bd, id, &mut ptr_combine);
                let new_d = bd | id;
                if matches!(width, Width::W32 | Width::W64) {
                    dep[dst_reg as usize] = new_d;
                } else {
                    dep[dst_reg as usize] |= new_d;
                }
            }
            X86Inst::AluBin {
                bin_op,
                width,
                has_rex,
                dst,
                src_op,
            } => {
                let (dd, dm) = match dst {
                    RegOrMem::Reg(r) => {
                        let (pr, m) = phys_reg_and_mask(r, width, has_rex);
                        (dep[pr], m)
                    }
                    RegOrMem::Mem(a) => {
                        mark_addr(a, &dep, &mut must_pub);
                        (0, phys_reg_and_mask(0, width, has_rex).1)
                    }
                };
                let (sd, sm) = match src_op {
                    Operand::Reg(r) => {
                        let (pr, m) = phys_reg_and_mask(r, width, has_rex);
                        (dep[pr], m)
                    }
                    Operand::Mem(a) => {
                        mark_addr(a, &dep, &mut must_pub);
                        (0, 0)
                    }
                    Operand::Imm(_) => (0, 0),
                };
                let is_zero = matches!(bin_op, AluOp::Xor | AluOp::Sub)
                    && matches!((dst, src_op), (RegOrMem::Reg(r1), Operand::Reg(r2)) if r1 == r2);
                let is_and_zero = matches!(bin_op, AluOp::And) && matches!(src_op, Operand::Imm(0));
                if is_zero || is_and_zero {
                    flag_dep = 0;
                    flag_mask = 0;
                } else {
                    flag_dep = dd | sd;
                    flag_mask = dm | sm;
                }
                if matches!(bin_op, AluOp::Add | AluOp::Sub) && !is_zero {
                    record_combine(dd, sd, &mut ptr_combine);
                }
                if !matches!(bin_op, AluOp::Cmp | AluOp::Test) {
                    if let RegOrMem::Reg(r) = dst {
                        let (pr, _) = phys_reg_and_mask(r, width, has_rex);
                        if is_zero || is_and_zero {
                            if matches!(width, Width::W32 | Width::W64) {
                                dep[pr] = 0;
                            }
                        } else if matches!(width, Width::W32 | Width::W64) {
                            dep[pr] = dd | sd;
                        } else {
                            dep[pr] |= sd;
                        }
                    }
                }
            }
            X86Inst::AluUnary {
                un_op,
                width,
                has_rex,
                dst,
            } => {
                let (dd, dm) = match dst {
                    RegOrMem::Reg(r) => {
                        let (pr, m) = phys_reg_and_mask(r, width, has_rex);
                        (dep[pr], m)
                    }
                    RegOrMem::Mem(a) => {
                        mark_addr(a, &dep, &mut must_pub);
                        (0, phys_reg_and_mask(0, width, has_rex).1)
                    }
                };
                if matches!(un_op, UnaryOp::Inc | UnaryOp::Dec | UnaryOp::Neg) {
                    flag_dep = dd;
                    flag_mask = dm;
                }
            }
            X86Inst::Shift { dst, count, .. } => {
                if let RegOrMem::Mem(a) = dst {
                    mark_addr(a, &dep, &mut must_pub);
                }
                if matches!(count, ShiftCount::Cl) {
                    mark_deps(dep[REG_RCX as usize], 0x01, &mut must_pub);
                }
                flag_dep = 0;
                flag_mask = 0;
            }
            X86Inst::DoubleShift { dst, count, .. } => {
                if let RegOrMem::Mem(a) = dst {
                    mark_addr(a, &dep, &mut must_pub);
                }
                if matches!(count, ShiftCount::Cl) {
                    mark_deps(dep[REG_RCX as usize], 0x01, &mut must_pub);
                }
                flag_dep = 0;
                flag_mask = 0;
            }
            X86Inst::Div { width, src, .. } => {
                let m = phys_reg_and_mask(0, width, true).1;
                mark_deps(dep[REG_RAX as usize], m, &mut must_pub);
                if !matches!(width, Width::W8) {
                    mark_deps(dep[REG_RDX as usize], m, &mut must_pub);
                }
                match src {
                    RegOrMem::Reg(r) => {
                        let (pr, rm) = phys_reg_and_mask(r, width, true);
                        mark_deps(dep[pr], rm, &mut must_pub);
                    }
                    RegOrMem::Mem(a) => mark_addr(a, &dep, &mut must_pub),
                }
                dep[REG_RAX as usize] = 0;
                if !matches!(width, Width::W8) {
                    dep[REG_RDX as usize] = 0;
                }
                flag_dep = 0;
                flag_mask = 0;
            }
            X86Inst::Pop { dst_reg } => {
                dep[dst_reg as usize] = 0;
            }
            X86Inst::Push { src_op } => {
                if let Operand::Mem(a) = src_op {
                    mark_addr(a, &dep, &mut must_pub);
                }
            }
            X86Inst::Setcc { dst, has_rex, .. } => match dst {
                RegOrMem::Mem(a) => mark_addr(a, &dep, &mut must_pub),
                RegOrMem::Reg(r) => {
                    let (pr, _) = phys_reg_and_mask(r, Width::W8, has_rex);
                    dep[pr] |= flag_dep;
                }
            },
            X86Inst::Cmovcc { dst_reg, src, .. } => match src {
                RegOrMem::Reg(sr) => dep[dst_reg as usize] |= dep[sr as usize],
                RegOrMem::Mem(a) => mark_addr(a, &dep, &mut must_pub),
            },
            X86Inst::Cdqe { .. } => {}
            X86Inst::Cqo { width } => {
                if matches!(width, Width::W32 | Width::W64) {
                    dep[REG_RDX as usize] = dep[REG_RAX as usize];
                } else {
                    dep[REG_RDX as usize] |= dep[REG_RAX as usize];
                }
            }
            X86Inst::Bswap { .. } => {}
            X86Inst::Call { target } => {
                if is_chkstk(target) {
                    continue;
                }
                let call_arg_deps = stack_arg_deps
                    | dep[REG_RCX as usize]
                    | dep[REG_RDX as usize]
                    | dep[REG_R8 as usize]
                    | dep[REG_R9 as usize];
                for r in 0..16usize {
                    if (call_arg_deps & (1u16 << r)) != 0 {
                        ptr_combine[r] |= 1u16 << r;
                    }
                }
                stack_arg_deps = 0;
                for r in [REG_RAX, REG_RCX, REG_RDX, REG_R8, REG_R9, REG_R10, REG_R11] {
                    dep[r as usize] = 0;
                }
                flag_dep = 0;
                flag_mask = 0;
            }
            X86Inst::Jmp { target } => {
                if jmp_hops >= 4 || target == start_rip {
                    break;
                }
                jmp_hops += 1;
                cur_rip = target;
            }
            X86Inst::Jcc { target, .. } => {
                mark_deps(flag_dep, flag_mask, &mut must_pub);
                if is_panic(target) {
                    continue;
                }
                if target != start_rip {
                    ptr_work.push((target, dep, stack_arg_deps));
                }
                ptr_work.push((cur_rip, dep, stack_arg_deps));
                if allow_back_jcc && target < cur_rip && !saw_back_jcc {
                    saw_back_jcc = true;
                    continue;
                }
                break;
            }
            X86Inst::Ret => {
                if ret_must_pub_bytes[0] != 0 {
                    mark_deps(dep[REG_RAX as usize], ret_must_pub_bytes[0], &mut must_pub);
                }
                if ret_must_pub_bytes[1] != 0 {
                    mark_deps(dep[REG_RDX as usize], ret_must_pub_bytes[1], &mut must_pub);
                }
                break;
            }
            _ => break,
        }
    }

    // Bounded forward CFG walk for `ptr_combine` past non-panic guard branches (e.g., an early-return
    // validation check before `mov %rsi, 0x48(%rsp); call ...` in `process_rx_records`). Only updates
    // `ptr_combine` (never `must_pub`), so non-pointer widening is unaffected while live region
    // pointers used as memory addresses or call arguments across a guard branch stay protected.
    if !ptr_work.is_empty() {
        let mark_ptr_addr = |a: MemAddr, dep: &[u16; 16], ptr_combine: &mut [u16; 16]| {
            if a.rip_rel {
                return;
            }
            let bd = a.base.map_or(0, |b| dep[b as usize]);
            let id = a.index.map_or(0, |(ix, _)| dep[ix as usize]);
            let both = bd | id;
            for k in 0..16usize {
                if (both & (1u16 << k)) != 0 {
                    ptr_combine[k] |= 1u16 << k;
                }
            }
            record_combine(bd, id, ptr_combine);
        };
        let mut ptr_visited: Vec<u64> = vec![start_rip];
        while let Some((blk_rip, mut p_dep, mut p_stack_args)) = ptr_work.pop() {
            if ptr_visited.contains(&blk_rip) || ptr_visited.len() >= 10 {
                continue;
            }
            ptr_visited.push(blk_rip);
            let mut r_ip = blk_rip;
            for _ in 0..64 {
                let Ok((inst, inst_len)) = decode_at_rip(code_base, code, r_ip) else {
                    break;
                };
                r_ip = r_ip.wrapping_add(inst_len as u64);
                match inst {
                    X86Inst::Nop
                    | X86Inst::Lfence
                    | X86Inst::Cld
                    | X86Inst::Std
                    | X86Inst::Cli
                    | X86Inst::Sti
                    | X86Inst::Cdqe { .. }
                    | X86Inst::Bswap { .. } => {}
                    X86Inst::Mov {
                        width,
                        has_rex,
                        dst,
                        src_op,
                    } => {
                        let src_dep = match src_op {
                            Operand::Reg(r) => p_dep[phys_reg_and_mask(r, width, has_rex).0],
                            Operand::Mem(a) => {
                                mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                                0
                            }
                            Operand::Imm(_) => 0,
                        };
                        match dst {
                            RegOrMem::Mem(a) => {
                                mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                                if matches!(width, Width::W64)
                                    && !a.rip_rel
                                    && a.base == Some(REG_RSP)
                                    && a.index.is_none()
                                    && (0x20..=0x80).contains(&a.disp)
                                {
                                    p_stack_args |= src_dep;
                                }
                            }
                            RegOrMem::Reg(r) => {
                                let (pr, _) = phys_reg_and_mask(r, width, has_rex);
                                if matches!(width, Width::W32 | Width::W64) {
                                    p_dep[pr] = src_dep;
                                } else {
                                    p_dep[pr] |= src_dep;
                                }
                            }
                        }
                    }
                    X86Inst::Movzx {
                        dst_width,
                        src_width,
                        src_has_rex,
                        dst_reg,
                        src,
                    }
                    | X86Inst::Movsx {
                        dst_width,
                        src_width,
                        src_has_rex,
                        dst_reg,
                        src,
                    } => {
                        let src_dep = match src {
                            RegOrMem::Reg(r) => {
                                p_dep[phys_reg_and_mask(r, src_width, src_has_rex).0]
                            }
                            RegOrMem::Mem(a) => {
                                mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                                0
                            }
                        };
                        if matches!(dst_width, Width::W32 | Width::W64) {
                            p_dep[dst_reg as usize] = src_dep;
                        } else {
                            p_dep[dst_reg as usize] |= src_dep;
                        }
                    }
                    X86Inst::Lea {
                        width,
                        dst_reg,
                        addr,
                    } => {
                        let bd = if addr.rip_rel {
                            0
                        } else {
                            addr.base.map_or(0, |b| p_dep[b as usize])
                        };
                        let id = if addr.rip_rel {
                            0
                        } else {
                            addr.index.map_or(0, |(ix, _)| p_dep[ix as usize])
                        };
                        record_combine(bd, id, &mut ptr_combine);
                        let new_d = bd | id;
                        if matches!(width, Width::W32 | Width::W64) {
                            p_dep[dst_reg as usize] = new_d;
                        } else {
                            p_dep[dst_reg as usize] |= new_d;
                        }
                    }
                    X86Inst::AluBin {
                        bin_op,
                        width,
                        has_rex,
                        dst,
                        src_op,
                    } => {
                        let dd = match dst {
                            RegOrMem::Reg(r) => p_dep[phys_reg_and_mask(r, width, has_rex).0],
                            RegOrMem::Mem(a) => {
                                mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                                0
                            }
                        };
                        let sd = match src_op {
                            Operand::Reg(r) => p_dep[phys_reg_and_mask(r, width, has_rex).0],
                            Operand::Mem(a) => {
                                mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                                0
                            }
                            Operand::Imm(_) => 0,
                        };
                        let is_zero = matches!(bin_op, AluOp::Xor | AluOp::Sub)
                            && matches!((dst, src_op), (RegOrMem::Reg(r1), Operand::Reg(r2)) if r1 == r2);
                        let is_and_zero =
                            matches!(bin_op, AluOp::And) && matches!(src_op, Operand::Imm(0));
                        if matches!(bin_op, AluOp::Add | AluOp::Sub) && !is_zero {
                            record_combine(dd, sd, &mut ptr_combine);
                        }
                        if !matches!(bin_op, AluOp::Cmp | AluOp::Test) {
                            if let RegOrMem::Reg(r) = dst {
                                let (pr, _) = phys_reg_and_mask(r, width, has_rex);
                                if is_zero || is_and_zero {
                                    if matches!(width, Width::W32 | Width::W64) {
                                        p_dep[pr] = 0;
                                    }
                                } else if matches!(width, Width::W32 | Width::W64) {
                                    p_dep[pr] = dd | sd;
                                } else {
                                    p_dep[pr] |= sd;
                                }
                            }
                        }
                    }
                    X86Inst::AluUnary { dst, .. }
                    | X86Inst::Shift { dst, .. }
                    | X86Inst::DoubleShift { dst, .. }
                    | X86Inst::Setcc { dst, .. } => {
                        if let RegOrMem::Mem(a) = dst {
                            mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                        }
                    }
                    X86Inst::Div { width, src, .. } => {
                        if let RegOrMem::Mem(a) = src {
                            mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                        }
                        p_dep[REG_RAX as usize] = 0;
                        if !matches!(width, Width::W8) {
                            p_dep[REG_RDX as usize] = 0;
                        }
                    }
                    X86Inst::Pop { dst_reg } => {
                        p_dep[dst_reg as usize] = 0;
                    }
                    X86Inst::Push { src_op } => {
                        if let Operand::Mem(a) = src_op {
                            mark_ptr_addr(a, &p_dep, &mut ptr_combine);
                        }
                    }
                    X86Inst::Cmovcc { dst_reg, src, .. } => match src {
                        RegOrMem::Reg(sr) => p_dep[dst_reg as usize] |= p_dep[sr as usize],
                        RegOrMem::Mem(a) => mark_ptr_addr(a, &p_dep, &mut ptr_combine),
                    },
                    X86Inst::Cqo { width } => {
                        if matches!(width, Width::W32 | Width::W64) {
                            p_dep[REG_RDX as usize] = p_dep[REG_RAX as usize];
                        } else {
                            p_dep[REG_RDX as usize] |= p_dep[REG_RAX as usize];
                        }
                    }
                    X86Inst::Call { target } => {
                        if is_chkstk(target) {
                            continue;
                        }
                        let call_arg_deps = p_stack_args
                            | p_dep[REG_RCX as usize]
                            | p_dep[REG_RDX as usize]
                            | p_dep[REG_R8 as usize]
                            | p_dep[REG_R9 as usize];
                        for r in 0..16usize {
                            if (call_arg_deps & (1u16 << r)) != 0 {
                                ptr_combine[r] |= 1u16 << r;
                            }
                        }
                        p_stack_args = 0;
                        for r in [REG_RAX, REG_RCX, REG_RDX, REG_R8, REG_R9, REG_R10, REG_R11] {
                            p_dep[r as usize] = 0;
                        }
                    }
                    X86Inst::Jmp { target } => {
                        if !ptr_visited.contains(&target) {
                            ptr_work.push((target, p_dep, p_stack_args));
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if !is_panic(target) && !ptr_visited.contains(&target) {
                            ptr_work.push((target, p_dep, p_stack_args));
                        }
                        if !ptr_visited.contains(&r_ip) {
                            ptr_work.push((r_ip, p_dep, p_stack_args));
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
    }

    // Small acyclic CFG check for branchy epilogues (e.g. optional counter increments before
    // `ret` in `tls_handle_slot`): if EVERY path from `start_rip` within <=16 blocks reaches
    // `Ret` without writing `RAX` (resp. `RDX`), preserve its required return bytes.
    if ret_must_pub_bytes[0] != 0 || ret_must_pub_bytes[1] != 0 {
        let mut work: Vec<u64> = vec![start_rip];
        let mut visited: Vec<u64> = Vec::new();
        let mut all_reach_ret = true;
        let mut wrote_rax = false;
        let mut wrote_rdx = false;
        while let Some(blk_rip) = work.pop() {
            if visited.contains(&blk_rip) {
                continue;
            }
            if visited.len() >= 16 {
                all_reach_ret = false;
                break;
            }
            visited.push(blk_rip);
            let mut r = blk_rip;
            let mut terminated = false;
            for _ in 0..32 {
                let Ok((inst, ilen)) = decode_at_rip(code_base, code, r) else {
                    all_reach_ret = false;
                    terminated = true;
                    break;
                };
                let next = r.wrapping_add(ilen as u64);
                let mark_w = |reg: u8, w_rax: &mut bool, w_rdx: &mut bool| {
                    if reg == REG_RAX {
                        *w_rax = true;
                    } else if reg == REG_RDX {
                        *w_rdx = true;
                    }
                };
                match inst {
                    X86Inst::Mov {
                        dst: RegOrMem::Reg(rg),
                        width,
                        has_rex,
                        ..
                    } => mark_w(
                        phys_reg_and_mask(rg, width, has_rex).0 as u8,
                        &mut wrote_rax,
                        &mut wrote_rdx,
                    ),
                    X86Inst::Movzx { dst_reg, .. }
                    | X86Inst::Movsx { dst_reg, .. }
                    | X86Inst::Lea { dst_reg, .. }
                    | X86Inst::Pop { dst_reg }
                    | X86Inst::Cmovcc { dst_reg, .. } => {
                        mark_w(dst_reg, &mut wrote_rax, &mut wrote_rdx)
                    }
                    X86Inst::AluBin {
                        bin_op,
                        dst: RegOrMem::Reg(rg),
                        width,
                        has_rex,
                        ..
                    } if !matches!(bin_op, AluOp::Cmp | AluOp::Test) => mark_w(
                        phys_reg_and_mask(rg, width, has_rex).0 as u8,
                        &mut wrote_rax,
                        &mut wrote_rdx,
                    ),
                    X86Inst::AluUnary {
                        dst: RegOrMem::Reg(rg),
                        width,
                        has_rex,
                        ..
                    }
                    | X86Inst::Shift {
                        dst: RegOrMem::Reg(rg),
                        width,
                        has_rex,
                        ..
                    } => {
                        mark_w(
                            phys_reg_and_mask(rg, width, has_rex).0 as u8,
                            &mut wrote_rax,
                            &mut wrote_rdx,
                        );
                    }
                    X86Inst::Setcc {
                        dst: RegOrMem::Reg(rg),
                        has_rex,
                        ..
                    } => {
                        mark_w(
                            phys_reg_and_mask(rg, Width::W8, has_rex).0 as u8,
                            &mut wrote_rax,
                            &mut wrote_rdx,
                        );
                    }
                    X86Inst::Nop
                    | X86Inst::Lfence
                    | X86Inst::Cld
                    | X86Inst::Std
                    | X86Inst::Cli
                    | X86Inst::Sti
                    | X86Inst::Push { .. }
                    | X86Inst::Mov {
                        dst: RegOrMem::Mem(_),
                        ..
                    }
                    | X86Inst::AluBin {
                        bin_op: AluOp::Cmp | AluOp::Test,
                        ..
                    }
                    | X86Inst::AluBin {
                        dst: RegOrMem::Mem(_),
                        ..
                    }
                    | X86Inst::AluUnary {
                        dst: RegOrMem::Mem(_),
                        ..
                    }
                    | X86Inst::Shift {
                        dst: RegOrMem::Mem(_),
                        ..
                    }
                    | X86Inst::Setcc {
                        dst: RegOrMem::Mem(_),
                        ..
                    } => {}
                    X86Inst::Ret => {
                        terminated = true;
                        break;
                    }
                    X86Inst::Jmp { target } => {
                        if target <= blk_rip {
                            all_reach_ret = false;
                        } else {
                            work.push(target);
                        }
                        terminated = true;
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if target <= blk_rip {
                            all_reach_ret = false;
                        } else {
                            work.push(target);
                            work.push(next);
                        }
                        terminated = true;
                        break;
                    }
                    X86Inst::Call { .. } | X86Inst::Ud2 | X86Inst::Iretq => {
                        all_reach_ret = false;
                        terminated = true;
                        break;
                    }
                    _ => {
                        wrote_rax = true;
                        wrote_rdx = true;
                    }
                }
                r = next;
            }
            if !terminated || !all_reach_ret {
                all_reach_ret = false;
                break;
            }
        }
        if all_reach_ret {
            if !wrote_rax && ret_must_pub_bytes[0] != 0 {
                must_pub[REG_RAX as usize] |= ret_must_pub_bytes[0];
            }
            if !wrote_rdx && ret_must_pub_bytes[1] != 0 {
                must_pub[REG_RDX as usize] |= ret_must_pub_bytes[1];
            }
        }
    }

    (must_pub, ptr_combine)
}

/// Detect whether the instruction at `rip` immediately compares/tests a stack field
/// `[rsp + disp]` (`disp >= 0`) against conflicting variant values between `slot_ovs`
/// and `dest_ovs` (for example `Option::None` `Const(0)` vs `Option::Some` `PubExpr`
/// or `Const(v1)` vs `Const(v2)`), so Pass 2 never merges incompatible variants.
pub fn stack_cmp_discriminant_mismatch(
    code_base: u64,
    code: &[u8],
    rip: u64,
    rsp_off: Option<u32>,
    slot_ovs: &[TrackedMemByte],
    dest_ovs: &[TrackedMemByte],
) -> bool {
    let Some(ro) = rsp_off else {
        return false;
    };
    let Ok((inst, _)) = decode_at_rip(code_base, code, rip) else {
        return false;
    };
    let X86Inst::AluBin {
        bin_op: AluOp::Cmp | AluOp::Test,
        width,
        dst: RegOrMem::Mem(addr),
        ..
    } = inst
    else {
        return false;
    };
    if addr.rip_rel || addr.base != Some(REG_RSP) || addr.index.is_some() || addr.disp < 0 {
        return false;
    }
    let Ok(disp_u32) = u32::try_from(addr.disp) else {
        return false;
    };
    let Some(field_off) = ro.checked_add(disp_u32) else {
        return false;
    };
    let nbytes = width.byte_len() as u32;
    let inspect = |ovs: &[TrackedMemByte]| -> (Option<u64>, bool) {
        let mut all_const = nbytes > 0 && nbytes <= 8;
        let mut val = 0u64;
        let mut any_pub = false;
        for k in 0..nbytes {
            let Some(off) = field_off.checked_add(k) else {
                return (None, false);
            };
            match lookup_override_local(ovs, 0, off).unwrap_or(AbsByte::Secret) {
                AbsByte::Const(b) => {
                    any_pub = true;
                    val |= (b as u64) << (8 * (k as usize));
                }
                AbsByte::PubExpr { .. } => {
                    any_pub = true;
                    all_const = false;
                }
                AbsByte::Param(_) | AbsByte::CallerXmm(_) | AbsByte::Secret => {
                    all_const = false;
                }
            }
        }
        (if all_const { Some(val) } else { None }, any_pub)
    };
    let (slot_const, slot_any_pub) = inspect(slot_ovs);
    let (dest_const, dest_any_pub) = inspect(dest_ovs);
    (slot_const.is_some() && dest_const.is_some() && slot_const != dest_const)
        || (slot_const.is_some() && dest_const.is_none() && dest_any_pub)
        || (dest_const.is_some() && slot_const.is_none() && slot_any_pub)
}

pub fn sym_nodes_struct_eq(
    nodes1: &[SymNode],
    n1: u16,
    nodes2: &[SymNode],
    n2: u16,
    depth: u8,
) -> bool {
    if depth == 0 {
        return false;
    }
    let flag_eq = |f1: AbsFlagPub, f2: AbsFlagPub| match (f1, f2) {
        (AbsFlagPub::Const(a), AbsFlagPub::Const(b)) => a == b,
        (AbsFlagPub::Sym(a), AbsFlagPub::Sym(b)) => {
            sym_nodes_struct_eq(nodes1, a, nodes2, b, depth - 1)
        }
        _ => false,
    };
    let opt_eq = |o1: Option<u16>, o2: Option<u16>| match (o1, o2) {
        (None, None) => true,
        (Some(a), Some(b)) => sym_nodes_struct_eq(nodes1, a, nodes2, b, depth - 1),
        _ => false,
    };
    match (nodes1.get(n1 as usize), nodes2.get(n2 as usize)) {
        (Some(SymNode::Var(v1)), Some(SymNode::Var(v2))) => v1 == v2,
        (Some(SymNode::Const(c1)), Some(SymNode::Const(c2))) => c1 == c2,
        (
            Some(SymNode::AddrVal {
                base: b1,
                index: i1,
                scale: s1,
                disp: d1,
                mask: m1,
            }),
            Some(SymNode::AddrVal {
                base: b2,
                index: i2,
                scale: s2,
                disp: d2,
                mask: m2,
            }),
        ) => s1 == s2 && d1 == d2 && m1 == m2 && opt_eq(*b1, *b2) && opt_eq(*i1, *i2),
        (
            Some(SymNode::AluVal {
                bin_op: o1,
                w: w1,
                a: a1,
                b: b1,
                cf_in: c1,
            }),
            Some(SymNode::AluVal {
                bin_op: o2,
                w: w2,
                a: a2,
                b: b2,
                cf_in: c2,
            }),
        ) => {
            o1 == o2
                && w1 == w2
                && sym_nodes_struct_eq(nodes1, *a1, nodes2, *a2, depth - 1)
                && sym_nodes_struct_eq(nodes1, *b1, nodes2, *b2, depth - 1)
                && flag_eq(*c1, *c2)
        }
        (
            Some(SymNode::UnaryVal {
                un_op: o1,
                w: w1,
                a: a1,
            }),
            Some(SymNode::UnaryVal {
                un_op: o2,
                w: w2,
                a: a2,
            }),
        ) => o1 == o2 && w1 == w2 && sym_nodes_struct_eq(nodes1, *a1, nodes2, *a2, depth - 1),
        (
            Some(SymNode::SignExt {
                src_w: w1,
                dst_w: d1,
                a: a1,
            }),
            Some(SymNode::SignExt {
                src_w: w2,
                dst_w: d2,
                a: a2,
            }),
        ) => w1 == w2 && d1 == d2 && sym_nodes_struct_eq(nodes1, *a1, nodes2, *a2, depth - 1),
        (
            Some(SymNode::ShiftVal {
                sh_op: o1,
                w: w1,
                a: a1,
                cnt: m1,
            }),
            Some(SymNode::ShiftVal {
                sh_op: o2,
                w: w2,
                a: a2,
                cnt: m2,
            }),
        ) => {
            o1 == o2
                && w1 == w2
                && sym_nodes_struct_eq(nodes1, *a1, nodes2, *a2, depth - 1)
                && sym_nodes_struct_eq(nodes1, *m1, nodes2, *m2, depth - 1)
        }
        _ => false,
    }
}

/// Compact `dag.nodes` down to `0..func_nodes_len` (preserving the exact `func_nodes` prefix),
/// `SymNode::Var(v)` nodes within `keep_var_limit` (or all `Var(_)` if `None`), and all nodes
/// transitively referenced by `core`, `ovs`, and `assumptions`.
pub(super) fn compact_block_entry_vars(
    func_nodes_len: usize,
    keep_var_limit: Option<u16>,
    dag: &SymDag,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    assumptions: &[Constraint],
) -> (
    Vec<SymNode>,
    SymCoreState,
    Vec<TrackedMemByte>,
    Vec<Constraint>,
) {
    let (nodes, c_core, c_ovs, c_assumps, _) = compact_block_entry_inner(
        func_nodes_len,
        keep_var_limit,
        dag,
        core,
        ovs,
        assumptions,
        &[],
    );
    (nodes, c_core, c_ovs, c_assumps)
}

pub(super) fn compact_block_entry_vars_with_pub_ranges(
    func_nodes_len: usize,
    keep_var_limit: Option<u16>,
    dag: &SymDag,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    assumptions: &[Constraint],
    pub_ranges: &[uws_x86_ct::symbolic::cert::PubMemRange],
) -> (
    Vec<SymNode>,
    SymCoreState,
    Vec<TrackedMemByte>,
    Vec<Constraint>,
    Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
) {
    compact_block_entry_inner(
        func_nodes_len,
        keep_var_limit,
        dag,
        core,
        ovs,
        assumptions,
        pub_ranges,
    )
}

pub(super) fn compact_block_entry_with_pub_ranges(
    func_nodes_len: usize,
    dag: &SymDag,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    assumptions: &[Constraint],
    pub_ranges: &[uws_x86_ct::symbolic::cert::PubMemRange],
) -> (
    Vec<SymNode>,
    SymCoreState,
    Vec<TrackedMemByte>,
    Vec<Constraint>,
    Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
) {
    compact_block_entry_inner(
        func_nodes_len,
        None,
        dag,
        core,
        ovs,
        assumptions,
        pub_ranges,
    )
}

fn compact_block_entry_inner(
    func_nodes_len: usize,
    keep_var_limit: Option<u16>,
    dag: &SymDag,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    assumptions: &[Constraint],
    pub_ranges: &[uws_x86_ct::symbolic::cert::PubMemRange],
) -> (
    Vec<SymNode>,
    SymCoreState,
    Vec<TrackedMemByte>,
    Vec<Constraint>,
    Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
) {
    let n = dag.nodes.len();
    let mut live = vec![false; n];
    for slot in live.iter_mut().take(func_nodes_len.min(n)) {
        *slot = true;
    }
    for (i, nd) in dag.nodes.iter().enumerate() {
        if let SymNode::Var(v) = nd {
            if keep_var_limit.is_none_or(|lim| *v < lim) {
                live[i] = true;
            }
        }
    }
    let mark_byte = |b: AbsByte, live: &mut [bool]| {
        if let AbsByte::PubExpr { node, .. } = b {
            live[node as usize] = true;
        }
    };
    let mark_flag = |f: AbsFlag, live: &mut [bool]| {
        if let AbsFlag::Sym(node) = f {
            live[node as usize] = true;
        }
    };
    let mark_flag_pub = |fp: AbsFlagPub, live: &mut [bool]| {
        if let AbsFlagPub::Sym(node) = fp {
            live[node as usize] = true;
        }
    };
    let mark_byte_pub = |bp: uws_x86_ct::symbolic::domain::AbsBytePub, live: &mut [bool]| {
        if let uws_x86_ct::symbolic::domain::AbsBytePub::SymByte { node, .. } = bp {
            live[node as usize] = true;
        }
    };
    for &b in &core.regs {
        mark_byte(b, &mut live);
    }
    for f in [
        core.flags.cf,
        core.flags.pf,
        core.flags.af,
        core.flags.zf,
        core.flags.sf,
        core.flags.of,
        core.flags.df,
        core.flags.if_flag,
    ] {
        mark_flag(f, &mut live);
    }
    for ov in ovs {
        mark_byte(ov.val, &mut live);
    }
    for pr in pub_ranges {
        live[pr.off_node as usize] = true;
        live[pr.len_node as usize] = true;
    }
    for &c in assumptions {
        match c {
            Constraint::Eq { a, b }
            | Constraint::Ne { a, b }
            | Constraint::Ule { a, b }
            | Constraint::Ult { a, b }
            | Constraint::NoOverflowAdd { a, b } => {
                live[a as usize] = true;
                live[b as usize] = true;
            }
            Constraint::RegionValid { base, len } => {
                live[base as usize] = true;
                live[len as usize] = true;
            }
            Constraint::Disjoint { b1, l1, b2, l2 } => {
                live[b1 as usize] = true;
                live[l1 as usize] = true;
                live[b2 as usize] = true;
                live[l2 as usize] = true;
            }
            Constraint::FlagEq { flag_node, .. } => {
                live[flag_node as usize] = true;
            }
            Constraint::DivValid { lo, hi, div, .. } => {
                live[lo as usize] = true;
                live[hi as usize] = true;
                live[div as usize] = true;
            }
        }
    }

    for i in (0..n).rev() {
        if !live[i] {
            continue;
        }
        match dag.nodes[i] {
            SymNode::Const(_) | SymNode::Var(_) => {}
            SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                live[a as usize] = true;
                live[b as usize] = true;
                mark_flag_pub(cf_in, &mut live);
            }
            SymNode::UnaryVal { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. }
            | SymNode::LoadPub { addr: a, .. }
            | SymNode::UnaryFlag { a, .. } => {
                live[a as usize] = true;
            }
            SymNode::ShiftVal { a, cnt, .. }
            | SymNode::ShiftFlag { a, cnt, .. }
            | SymNode::BitSetVal {
                a, bit_off: cnt, ..
            }
            | SymNode::BtCf {
                a, bit_off: cnt, ..
            } => {
                live[a as usize] = true;
                live[cnt as usize] = true;
            }
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                live[dst as usize] = true;
                live[src as usize] = true;
                live[cnt as usize] = true;
            }
            SymNode::AddrVal { base, index, .. } => {
                if let Some(b) = base {
                    live[b as usize] = true;
                }
                if let Some(ix) = index {
                    live[ix as usize] = true;
                }
            }
            SymNode::MulLo { a, b, .. }
            | SymNode::MulHi { a, b, .. }
            | SymNode::MulOvf { a, b, .. } => {
                live[a as usize] = true;
                live[b as usize] = true;
            }
            SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                live[lo as usize] = true;
                live[hi as usize] = true;
                live[div as usize] = true;
            }
            SymNode::Ite { cond, t_val, f_val } => {
                mark_flag_pub(cond, &mut live);
                live[t_val as usize] = true;
                live[f_val as usize] = true;
            }
            SymNode::SetccVal { cond } => {
                mark_flag_pub(cond, &mut live);
            }
            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => {
                for bp in [b0, b1, b2, b3, b4, b5, b6, b7] {
                    mark_byte_pub(bp, &mut live);
                }
            }
            SymNode::CondCode {
                cf, pf, zf, sf, of, ..
            } => {
                for f in [cf, pf, zf, sf, of] {
                    mark_flag(f, &mut live);
                }
            }
        }
    }

    let ensure_const_before = |compact_nodes: &mut Vec<SymNode>, val: u64| {
        if !compact_nodes
            .iter()
            .any(|existing| matches!(existing, SymNode::Const(c) if *c == val))
        {
            compact_nodes.push(SymNode::Const(val));
        }
    };
    let mut old_to_new = vec![0u16; n];
    let mut compact_nodes = Vec::with_capacity(func_nodes_len + 64);
    for (i, &nd) in dag.nodes.iter().enumerate() {
        if !live[i] {
            continue;
        }
        if i >= func_nodes_len {
            if let SymNode::AddrVal {
                index, scale, disp, ..
            } = nd
            {
                if disp != 0 {
                    ensure_const_before(&mut compact_nodes, disp);
                    if disp > (1u64 << 62) {
                        ensure_const_before(&mut compact_nodes, 0u64.wrapping_sub(disp));
                    }
                }
                if index.is_some() && scale > 1 {
                    ensure_const_before(&mut compact_nodes, scale as u64);
                }
            }
        }
        let new_id = compact_nodes.len() as u16;
        old_to_new[i] = new_id;
        let mapped = match nd {
            SymNode::Const(c) => SymNode::Const(c),
            SymNode::Var(v) => SymNode::Var(v),
            SymNode::AluVal {
                bin_op,
                w,
                a,
                b,
                cf_in,
            } => SymNode::AluVal {
                bin_op,
                w,
                a: old_to_new[a as usize],
                b: old_to_new[b as usize],
                cf_in: map_flag_pub_local(cf_in, &old_to_new),
            },
            SymNode::UnaryVal { un_op, w, a } => SymNode::UnaryVal {
                un_op,
                w,
                a: old_to_new[a as usize],
            },
            SymNode::ShiftVal { sh_op, w, a, cnt } => SymNode::ShiftVal {
                sh_op,
                w,
                a: old_to_new[a as usize],
                cnt: old_to_new[cnt as usize],
            },
            SymNode::DoubleShiftVal {
                left,
                w,
                dst,
                src,
                cnt,
            } => SymNode::DoubleShiftVal {
                left,
                w,
                dst: old_to_new[dst as usize],
                src: old_to_new[src as usize],
                cnt: old_to_new[cnt as usize],
            },
            SymNode::SignExt { src_w, dst_w, a } => SymNode::SignExt {
                src_w,
                dst_w,
                a: old_to_new[a as usize],
            },
            SymNode::CqoVal { w, a } => SymNode::CqoVal {
                w,
                a: old_to_new[a as usize],
            },
            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => SymNode::AddrVal {
                base: base.map(|b| old_to_new[b as usize]),
                index: index.map(|ix| old_to_new[ix as usize]),
                scale,
                disp,
                mask,
            },
            SymNode::MulLo { signed, w, a, b } => SymNode::MulLo {
                signed,
                w,
                a: old_to_new[a as usize],
                b: old_to_new[b as usize],
            },
            SymNode::MulHi { signed, w, a, b } => SymNode::MulHi {
                signed,
                w,
                a: old_to_new[a as usize],
                b: old_to_new[b as usize],
            },
            SymNode::DivQuot {
                signed,
                w,
                lo,
                hi,
                div,
            } => SymNode::DivQuot {
                signed,
                w,
                lo: old_to_new[lo as usize],
                hi: old_to_new[hi as usize],
                div: old_to_new[div as usize],
            },
            SymNode::DivRem {
                signed,
                w,
                lo,
                hi,
                div,
            } => SymNode::DivRem {
                signed,
                w,
                lo: old_to_new[lo as usize],
                hi: old_to_new[hi as usize],
                div: old_to_new[div as usize],
            },
            SymNode::BitSetVal { w, a, bit_off } => SymNode::BitSetVal {
                w,
                a: old_to_new[a as usize],
                bit_off: old_to_new[bit_off as usize],
            },
            SymNode::Ite { cond, t_val, f_val } => SymNode::Ite {
                cond: map_flag_pub_local(cond, &old_to_new),
                t_val: old_to_new[t_val as usize],
                f_val: old_to_new[f_val as usize],
            },
            SymNode::SetccVal { cond } => SymNode::SetccVal {
                cond: map_flag_pub_local(cond, &old_to_new),
            },
            SymNode::LoadPub { addr, w } => SymNode::LoadPub {
                addr: old_to_new[addr as usize],
                w,
            },
            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => SymNode::PackBytes {
                b0: map_byte_pub_exec(b0, &old_to_new),
                b1: map_byte_pub_exec(b1, &old_to_new),
                b2: map_byte_pub_exec(b2, &old_to_new),
                b3: map_byte_pub_exec(b3, &old_to_new),
                b4: map_byte_pub_exec(b4, &old_to_new),
                b5: map_byte_pub_exec(b5, &old_to_new),
                b6: map_byte_pub_exec(b6, &old_to_new),
                b7: map_byte_pub_exec(b7, &old_to_new),
            },
            SymNode::AluFlag {
                bin_op,
                w,
                a,
                b,
                cf_in,
                which,
            } => SymNode::AluFlag {
                bin_op,
                w,
                a: old_to_new[a as usize],
                b: old_to_new[b as usize],
                cf_in: map_flag_pub_local(cf_in, &old_to_new),
                which,
            },
            SymNode::UnaryFlag { un_op, w, a, which } => SymNode::UnaryFlag {
                un_op,
                w,
                a: old_to_new[a as usize],
                which,
            },
            SymNode::ShiftFlag {
                sh_op,
                w,
                a,
                cnt,
                which,
            } => SymNode::ShiftFlag {
                sh_op,
                w,
                a: old_to_new[a as usize],
                cnt: old_to_new[cnt as usize],
                which,
            },
            SymNode::DoubleShiftFlag {
                left,
                w,
                dst,
                src,
                cnt,
                which,
            } => SymNode::DoubleShiftFlag {
                left,
                w,
                dst: old_to_new[dst as usize],
                src: old_to_new[src as usize],
                cnt: old_to_new[cnt as usize],
                which,
            },
            SymNode::MulOvf { signed, w, a, b } => SymNode::MulOvf {
                signed,
                w,
                a: old_to_new[a as usize],
                b: old_to_new[b as usize],
            },
            SymNode::BtCf { w, a, bit_off } => SymNode::BtCf {
                w,
                a: old_to_new[a as usize],
                bit_off: old_to_new[bit_off as usize],
            },
            SymNode::CondCode {
                cc,
                cf,
                pf,
                zf,
                sf,
                of,
            } => SymNode::CondCode {
                cc,
                cf: map_flag_exec(cf, &old_to_new),
                pf: map_flag_exec(pf, &old_to_new),
                zf: map_flag_exec(zf, &old_to_new),
                sf: map_flag_exec(sf, &old_to_new),
                of: map_flag_exec(of, &old_to_new),
            },
        };
        compact_nodes.push(mapped);
    }

    let map_byte = |b: AbsByte| -> AbsByte {
        match b {
            AbsByte::PubExpr { node, byte_idx } => AbsByte::PubExpr {
                node: old_to_new[node as usize],
                byte_idx,
            },
            other => other,
        }
    };
    let mut compact_regs = [AbsByte::Secret; 128];
    for (i, &b) in core.regs.iter().enumerate() {
        compact_regs[i] = map_byte(b);
    }
    let compact_core = SymCoreState {
        regs: compact_regs,
        flags: SymFlags {
            cf: map_flag_exec(core.flags.cf, &old_to_new),
            pf: map_flag_exec(core.flags.pf, &old_to_new),
            af: map_flag_exec(core.flags.af, &old_to_new),
            zf: map_flag_exec(core.flags.zf, &old_to_new),
            sf: map_flag_exec(core.flags.sf, &old_to_new),
            of: map_flag_exec(core.flags.of, &old_to_new),
            df: map_flag_exec(core.flags.df, &old_to_new),
            if_flag: map_flag_exec(core.flags.if_flag, &old_to_new),
        },
        rip: core.rip,
    };
    let compact_ovs: Vec<TrackedMemByte> = ovs
        .iter()
        .map(|ov| TrackedMemByte {
            region_idx: ov.region_idx,
            off: ov.off,
            val: map_byte(ov.val),
        })
        .collect();
    let compact_assumptions: Vec<Constraint> = assumptions
        .iter()
        .map(|&c| map_constraint_exec(c, &old_to_new))
        .collect();
    let compact_prs: Vec<uws_x86_ct::symbolic::cert::PubMemRange> = pub_ranges
        .iter()
        .map(|pr| uws_x86_ct::symbolic::cert::PubMemRange {
            region_idx: pr.region_idx,
            off_node: old_to_new[pr.off_node as usize],
            len_node: old_to_new[pr.len_node as usize],
        })
        .collect();
    (
        compact_nodes,
        compact_core,
        compact_ovs,
        compact_assumptions,
        compact_prs,
    )
}

pub(super) fn compact_block_entry(
    func_nodes_len: usize,
    dag: &SymDag,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    assumptions: &[Constraint],
) -> (
    Vec<SymNode>,
    SymCoreState,
    Vec<TrackedMemByte>,
    Vec<Constraint>,
) {
    compact_block_entry_vars(func_nodes_len, None, dag, core, ovs, assumptions)
}

pub(super) fn for_each_sym_node_child(nd: SymNode, mut f: impl FnMut(u16)) {
    match nd {
        SymNode::Const(_) | SymNode::Var(_) => {}
        SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
            f(a);
            f(b);
            if let AbsFlagPub::Sym(n) = cf_in {
                f(n);
            }
        }
        SymNode::UnaryVal { a, .. }
        | SymNode::SignExt { a, .. }
        | SymNode::CqoVal { a, .. }
        | SymNode::LoadPub { addr: a, .. }
        | SymNode::UnaryFlag { a, .. } => {
            f(a);
        }
        SymNode::ShiftVal { a, cnt, .. }
        | SymNode::ShiftFlag { a, cnt, .. }
        | SymNode::BitSetVal {
            a, bit_off: cnt, ..
        }
        | SymNode::BtCf {
            a, bit_off: cnt, ..
        } => {
            f(a);
            f(cnt);
        }
        SymNode::DoubleShiftVal { dst, src, cnt, .. }
        | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
            f(dst);
            f(src);
            f(cnt);
        }
        SymNode::AddrVal { base, index, .. } => {
            if let Some(b) = base {
                f(b);
            }
            if let Some(ix) = index {
                f(ix);
            }
        }
        SymNode::MulLo { a, b, .. }
        | SymNode::MulHi { a, b, .. }
        | SymNode::MulOvf { a, b, .. } => {
            f(a);
            f(b);
        }
        SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
            f(lo);
            f(hi);
            f(div);
        }
        SymNode::Ite { cond, t_val, f_val } => {
            if let AbsFlagPub::Sym(n) = cond {
                f(n);
            }
            f(t_val);
            f(f_val);
        }
        SymNode::SetccVal { cond } => {
            if let AbsFlagPub::Sym(n) = cond {
                f(n);
            }
        }
        SymNode::PackBytes {
            b0,
            b1,
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
        } => {
            for bp in [b0, b1, b2, b3, b4, b5, b6, b7] {
                if let uws_x86_ct::symbolic::domain::AbsBytePub::SymByte { node, .. } = bp {
                    f(node);
                }
            }
        }
        SymNode::CondCode {
            cf, pf, zf, sf, of, ..
        } => {
            for fl in [cf, pf, zf, sf, of] {
                if let AbsFlag::Sym(n) = fl {
                    f(n);
                }
            }
        }
    }
}

pub(super) fn for_each_constraint_root(c: Constraint, mut f: impl FnMut(u16)) {
    match c {
        Constraint::Eq { a, b }
        | Constraint::Ne { a, b }
        | Constraint::Ule { a, b }
        | Constraint::Ult { a, b }
        | Constraint::NoOverflowAdd { a, b } => {
            f(a);
            f(b);
        }
        Constraint::RegionValid { base, len } => {
            f(base);
            f(len);
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            f(b1);
            f(l1);
            f(b2);
            f(l2);
        }
        Constraint::FlagEq { flag_node, .. } => {
            f(flag_node);
        }
        Constraint::DivValid { lo, hi, div, .. } => {
            f(lo);
            f(hi);
            f(div);
        }
    }
}

/// Return a boolean mask of which `assumptions` are connected to function parameters
/// (`0..num_func_vars`), `core` (regs/flags), `ovs`, or `pub_ranges` (or reference 0 variables).
pub fn prune_dead_assumptions_mask_with_pub_ranges(
    num_func_vars: u16,
    nodes: &[SymNode],
    num_vars: u16,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    pub_ranges: &[PubMemRange],
    assumptions: &[Constraint],
) -> Vec<bool> {
    if assumptions.is_empty() || num_vars <= num_func_vars {
        return vec![true; assumptions.len()];
    }
    let n = nodes.len();
    let mut live_node = vec![false; n];
    for &b in &core.regs {
        if let AbsByte::PubExpr { node, .. } = b {
            if let Some(s) = live_node.get_mut(node as usize) {
                *s = true;
            }
        }
    }
    for fl in [
        core.flags.cf,
        core.flags.pf,
        core.flags.af,
        core.flags.zf,
        core.flags.sf,
        core.flags.of,
        core.flags.df,
        core.flags.if_flag,
    ] {
        if let AbsFlag::Sym(node) = fl {
            if let Some(s) = live_node.get_mut(node as usize) {
                *s = true;
            }
        }
    }
    for ov in ovs {
        if let AbsByte::PubExpr { node, .. } = ov.val {
            if let Some(s) = live_node.get_mut(node as usize) {
                *s = true;
            }
        }
    }
    for pr in pub_ranges {
        for node in [pr.off_node, pr.len_node] {
            if let Some(s) = live_node.get_mut(node as usize) {
                *s = true;
            }
        }
    }
    for i in (0..n).rev() {
        if !live_node[i] {
            continue;
        }
        for_each_sym_node_child(nodes[i], |ch| {
            if let Some(s) = live_node.get_mut(ch as usize) {
                *s = true;
            }
        });
    }
    let mut live_var = vec![false; num_vars as usize];
    for slot in live_var
        .iter_mut()
        .take((num_func_vars as usize).min(num_vars as usize))
    {
        *slot = true;
    }
    for (i, &nd) in nodes.iter().enumerate() {
        if live_node[i] {
            if let SymNode::Var(v) = nd {
                if let Some(s) = live_var.get_mut(v as usize) {
                    *s = true;
                }
            }
        }
    }

    let mut vis_stamp = vec![0u32; n];
    let mut cur_stamp = 0u32;
    let mut work: Vec<u16> = Vec::with_capacity(16);
    let mut c_vars: Vec<Vec<u16>> = Vec::with_capacity(assumptions.len());
    let mut keep = vec![false; assumptions.len()];
    for (ci, &c) in assumptions.iter().enumerate() {
        cur_stamp = cur_stamp.wrapping_add(1);
        if cur_stamp == 0 {
            vis_stamp.fill(0);
            cur_stamp = 1;
        }
        work.clear();
        for_each_constraint_root(c, |root| {
            if let Some(st) = vis_stamp.get_mut(root as usize) {
                if *st != cur_stamp {
                    *st = cur_stamp;
                    work.push(root);
                }
            }
        });
        let mut vs: Vec<u16> = Vec::new();
        while let Some(id) = work.pop() {
            if let Some(&nd) = nodes.get(id as usize) {
                if let SymNode::Var(v) = nd {
                    vs.push(v);
                } else {
                    for_each_sym_node_child(nd, |ch| {
                        if let Some(st) = vis_stamp.get_mut(ch as usize) {
                            if *st != cur_stamp {
                                *st = cur_stamp;
                                work.push(ch);
                            }
                        }
                    });
                }
            }
        }
        if vs.is_empty() {
            keep[ci] = true;
        }
        c_vars.push(vs);
    }

    loop {
        let mut changed = false;
        for (ci, vs) in c_vars.iter().enumerate() {
            if keep[ci] {
                continue;
            }
            if vs
                .iter()
                .any(|&v| live_var.get(v as usize).copied().unwrap_or(false))
            {
                keep[ci] = true;
                for &v in vs {
                    if let Some(slot) = live_var.get_mut(v as usize) {
                        if !*slot {
                            *slot = true;
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    keep
}

/// Drop assumptions whose local variables (`v >= num_func_vars`) are completely disconnected
/// from function parameters (`0..num_func_vars`), `core`, `ovs`, and `pub_ranges`.
pub fn prune_dead_assumptions_with_pub_ranges(
    num_func_vars: u16,
    dag: &SymDag,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    pub_ranges: &[PubMemRange],
    assumptions: &[Constraint],
) -> Vec<Constraint> {
    let keep = prune_dead_assumptions_mask_with_pub_ranges(
        num_func_vars,
        &dag.nodes,
        dag.num_vars,
        core,
        ovs,
        pub_ranges,
        assumptions,
    );
    assumptions
        .iter()
        .enumerate()
        .filter_map(|(ci, &c)| keep[ci].then_some(c))
        .collect()
}

/// Drop assumptions whose local variables (`v >= num_func_vars`) are completely disconnected
/// from function parameters (`0..num_func_vars`), `core` (regs/flags), and `ovs`.
pub fn prune_dead_assumptions(
    num_func_vars: u16,
    dag: &SymDag,
    core: &SymCoreState,
    ovs: &[TrackedMemByte],
    assumptions: &[Constraint],
) -> Vec<Constraint> {
    prune_dead_assumptions_with_pub_ranges(num_func_vars, dag, core, ovs, &[], assumptions)
}

impl<'a> BundleBuilder<'a> {
    pub(super) fn entry_dead_regs_cfg(&mut self, rip: u64) -> [bool; 16] {
        if let Some(&cached) = self.dead_regs_cache.get(&rip) {
            return cached;
        }
        let res = compute_entry_dead_regs_cfg_with_rp_mask(
            self.code_base,
            self.code,
            rip,
            0xFFFF,
            |t| self.is_chkstk_at(t),
            |r| self.m3.as_ref().map_or(0, |m| m.rp_regs_mask_at(r)),
        );
        self.dead_regs_cache.insert(rip, res);
        res
    }
    pub(super) fn entry_dead_regs_win64_cfg(&self, rip: u64) -> [bool; 16] {
        const VOLATILE_NON_RET: u16 = (1u16 << REG_RCX)
            | (1u16 << REG_RDX)
            | (1u16 << REG_R8)
            | (1u16 << REG_R9)
            | (1u16 << REG_R10)
            | (1u16 << REG_R11);
        const WIN64_RET_LIVE_OUT: u16 = !VOLATILE_NON_RET;
        compute_entry_dead_regs_cfg_with_rp_mask(
            self.code_base,
            self.code,
            rip,
            WIN64_RET_LIVE_OUT,
            |t| self.is_chkstk_at(t),
            |r| self.m3.as_ref().map_or(0, |m| m.rp_regs_mask_at(r)),
        )
    }
    pub(super) fn record_hot_edge(&mut self, rip: u64, f: impl FnOnce(&mut RipHotStats)) {
        if self.trace_hot {
            if let Some(map) = self.hot_stack.last_mut() {
                f(map.entry(rip).or_default());
            }
        }
    }
    /// Returns whether the flags produced at the instruction preceding `start_rip`
    /// reach a `Jcc` through at most 3 flag-preserving instructions.
    pub(super) fn flags_consumed_by_jcc(&self, start_rip: u64) -> bool {
        let mut rip = start_rip;
        for _ in 0..3 {
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                return false;
            };
            match inst {
                X86Inst::Jcc { .. } => return true,
                X86Inst::Nop
                | X86Inst::Mov { .. }
                | X86Inst::Lea { .. }
                | X86Inst::Movzx { .. }
                | X86Inst::Movsx { .. } => {
                    rip = rip.wrapping_add(len as u64);
                }
                _ => return false,
            }
        }
        false
    }
    pub(super) fn collect_loop_header_rips(
        &self,
        entry_rip: u64,
    ) -> (HashSet<u64>, HashSet<u64>, HashMap<u64, Vec<u64>>) {
        let mut state: HashMap<u64, u8> = HashMap::new(); // 1 = on_stack, 2 = done
        let mut headers: HashSet<u64> = HashSet::new();
        let mut jump_targets: HashSet<u64> = HashSet::new();
        let mut call_sites: HashMap<u64, Vec<u64>> = HashMap::new();
        let mut stack: Vec<(u64, [u64; 2], u8, u8)> = Vec::new();
        let mut visited_count = 0usize;
        let is_rep_at = |rip: u64| {
            matches!(
                decode_at_rip(self.code_base, self.code, rip),
                Ok((X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }, _))
            )
        };
        let push_node = |rip: u64,
                         state: &mut HashMap<u64, u8>,
                         headers: &mut HashSet<u64>,
                         jump_targets: &mut HashSet<u64>,
                         call_sites: &mut HashMap<u64, Vec<u64>>,
                         stack: &mut Vec<(u64, [u64; 2], u8, u8)>,
                         visited_count: &mut usize| {
            if *visited_count >= 16384 || state.contains_key(&rip) {
                return;
            }
            *visited_count += 1;
            state.insert(rip, 1);
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                stack.push((rip, [0, 0], 0, 0));
                return;
            };
            let next = rip.wrapping_add(len as u64);
            match inst {
                X86Inst::Jmp { target } => {
                    jump_targets.insert(target);
                    stack.push((rip, [target, 0], 1, 0));
                }
                X86Inst::Jcc { target, .. } => {
                    jump_targets.insert(target);
                    stack.push((rip, [target, next], 2, 0));
                }
                X86Inst::Call { target } => {
                    call_sites.entry(target).or_default().push(next);
                    stack.push((rip, [next, 0], 1, 0));
                }
                X86Inst::Hlt => {
                    headers.insert(rip);
                    stack.push((rip, [next, 0], 1, 0));
                }
                X86Inst::Ret | X86Inst::Ud2 | X86Inst::Iretq => {
                    stack.push((rip, [0, 0], 0, 0));
                }
                _ => {
                    stack.push((rip, [next, 0], 1, 0));
                }
            }
        };
        push_node(
            entry_rip,
            &mut state,
            &mut headers,
            &mut jump_targets,
            &mut call_sites,
            &mut stack,
            &mut visited_count,
        );
        while let Some((rip, succs, n_succ, idx)) = stack.last_mut() {
            if *idx >= *n_succ {
                let done_rip = *rip;
                stack.pop();
                state.insert(done_rip, 2);
                continue;
            }
            let s = succs[*idx as usize];
            *idx += 1;
            match state.get(&s).copied() {
                Some(1) => {
                    if !is_rep_at(s) {
                        headers.insert(s);
                    }
                }
                Some(_) => {}
                None => {
                    push_node(
                        s,
                        &mut state,
                        &mut headers,
                        &mut jump_targets,
                        &mut call_sites,
                        &mut stack,
                        &mut visited_count,
                    );
                }
            }
        }
        (headers, jump_targets, call_sites)
    }
    #[inline(never)]
    pub(super) fn collect_loop_written_rsp_disps_in_context<T>(
        &self,
        header_rip: u64,
        synth_active_hdr_rips: &[u64],
        ancestors: &[(Option<u16>, u64, T)],
    ) -> HashSet<i64> {
        let mut outer_headers: Vec<u64> = synth_active_hdr_rips
            .iter()
            .copied()
            .filter(|&r| r != header_rip)
            .collect();
        for &(_, rip, _) in ancestors {
            if rip != header_rip
                && self.loop_header_rips.contains(&rip)
                && !outer_headers.contains(&rip)
            {
                outer_headers.push(rip);
            }
        }
        self.collect_loop_written_rsp_disps(header_rip, &outer_headers)
    }
    /// Collect byte offsets relative to `rsp` written inside the natural loop headed at `header_rip`,
    /// stopping forward traversal at any enclosing `stop_headers` so outer-loop spills are not attributed to inner loops.
    pub(super) fn collect_loop_written_rsp_disps(
        &self,
        header_rip: u64,
        stop_headers: &[u64],
    ) -> HashSet<i64> {
        let mut fwd: HashSet<u64> = HashSet::new();
        let mut rev: HashMap<u64, Vec<u64>> = HashMap::new();
        let mut queue = std::collections::VecDeque::new();
        fwd.insert(header_rip);
        queue.push_back(header_rip);
        while let Some(rip) = queue.pop_front() {
            if fwd.len() >= 4096 {
                break;
            }
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                continue;
            };
            let next = rip.wrapping_add(len as u64);
            let succs: [Option<u64>; 2] = match inst {
                X86Inst::Jmp { target } => [Some(target), None],
                X86Inst::Jcc { target, .. } => [Some(target), Some(next)],
                X86Inst::Ret | X86Inst::Ud2 | X86Inst::Iretq => [None, None],
                _ => [Some(next), None],
            };
            for s in succs.into_iter().flatten() {
                if stop_headers.contains(&s) {
                    continue;
                }
                rev.entry(s).or_default().push(rip);
                if fwd.insert(s) {
                    queue.push_back(s);
                }
            }
        }
        let mut in_loop: HashSet<u64> = HashSet::new();
        let mut bq = std::collections::VecDeque::new();
        if let Some(preds) = rev.get(&header_rip) {
            for &p in preds {
                if fwd.contains(&p) && in_loop.insert(p) {
                    bq.push_back(p);
                }
            }
        }
        while let Some(rip) = bq.pop_front() {
            if rip == header_rip {
                continue;
            }
            if let Some(preds) = rev.get(&rip) {
                for &p in preds {
                    if fwd.contains(&p) && in_loop.insert(p) {
                        bq.push_back(p);
                    }
                }
            }
        }
        let mut disps: HashSet<i64> = HashSet::new();
        for rip in in_loop {
            let Ok((inst, _)) = decode_at_rip(self.code_base, self.code, rip) else {
                continue;
            };
            let dst_mem = match inst {
                X86Inst::Mov {
                    width,
                    dst: RegOrMem::Mem(m),
                    ..
                }
                | X86Inst::AluBin {
                    width,
                    dst: RegOrMem::Mem(m),
                    ..
                }
                | X86Inst::AluUnary {
                    width,
                    dst: RegOrMem::Mem(m),
                    ..
                } => {
                    let nb = match width {
                        Width::W8 => 1i64,
                        Width::W16 => 2,
                        Width::W32 => 4,
                        Width::W64 => 8,
                    };
                    Some((m, nb))
                }
                X86Inst::Setcc {
                    dst: RegOrMem::Mem(m),
                    ..
                } => Some((m, 1)),
                _ => None,
            };
            if let Some((m, nb)) = dst_mem {
                if !m.rip_rel && m.base == Some(REG_RSP) && m.index.is_none() {
                    for b in 0..nb {
                        disps.insert(m.disp.wrapping_add(b));
                    }
                }
            }
        }
        disps
    }
    /// Quick check whether `start_rip` leads directly (within <=16 straight-line instructions
    /// and <=2 unconditional jumps) to a `ud2` or panic/bounds-check helper call.
    pub(super) fn block_is_local_panic(&self, start_rip: u64) -> bool {
        let mut rip = start_rip;
        let mut hops = 0u32;
        for _ in 0..16 {
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                return false;
            };
            match inst {
                X86Inst::Ud2 => return true,
                X86Inst::Call { target } => {
                    let sym = self.sym_name(target);
                    return sym.contains("panic")
                        || sym.contains("slice_index")
                        || sym.contains("bounds_check")
                        || sym.contains("rust_begin_unwind");
                }
                X86Inst::Jmp { target } if hops < 2 => {
                    hops += 1;
                    rip = target;
                }
                X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Ret | X86Inst::Iretq => {
                    return false;
                }
                _ => {
                    rip = rip.wrapping_add(len as u64);
                }
            }
        }
        false
    }
    /// Static CFG reachability check: can execution starting at `start_rip` reach `goal_rip`
    /// without passing through any RIP in `blockers` (enclosing outer loop headers)?
    pub(super) fn can_reach_rip_without(
        &self,
        start_rip: u64,
        goal_rip: u64,
        blockers: &[u64],
    ) -> bool {
        let mut visited: HashSet<u64> = HashSet::new();
        let mut work: Vec<u64> = vec![start_rip];
        let mut count = 0usize;
        while let Some(mut rip) = work.pop() {
            while count < 16384 {
                if rip == goal_rip {
                    return true;
                }
                if blockers.contains(&rip) || !visited.insert(rip) {
                    break;
                }
                count += 1;
                let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                    break;
                };
                let next = rip.wrapping_add(len as u64);
                match inst {
                    X86Inst::Jmp { target } => {
                        if target == goal_rip {
                            return true;
                        }
                        if !visited.contains(&target) && !blockers.contains(&target) {
                            work.push(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if target == goal_rip {
                            return true;
                        }
                        if !visited.contains(&target) && !blockers.contains(&target) {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Hlt => {
                        rip = next;
                    }
                    X86Inst::Ret | X86Inst::Ud2 | X86Inst::Iretq => break,
                    _ => {
                        rip = next;
                    }
                }
            }
        }
        false
    }
    pub(super) fn classify_jcc_loop_scopes(
        &self,
        target: u64,
        fallthrough: u64,
        loop_scope: Option<u16>,
        ancestors: &[(Option<u16>, u64, Option<BlockEntrySnap>)],
        slots: &[BlockSlot],
    ) -> (Option<u16>, Option<u16>, bool) {
        let (taken_scope, not_taken_scope, mut explore_ft_first) = if let Some(h_idx) = loop_scope {
            let h_rip = slots[h_idx as usize].entry_core.rip;
            let p_scope = slots[h_idx as usize].parent_loop_scope;
            // Collect enclosing outer loop headers (both active scopes and
            // preheader ancestors entered before `h_rip`) as CFG blockers so
            // a `continue` edge (`target == h_rip`) inside a multi-continue
            // loop does NOT prematurely drop `loop_scope` on its fallthrough!
            let mut blockers: Vec<u64> = Vec::new();
            let mut ps = p_scope;
            while let Some(pi) = ps {
                let r = slots[pi as usize].entry_core.rip;
                if r != h_rip && !blockers.contains(&r) {
                    blockers.push(r);
                }
                ps = slots[pi as usize].parent_loop_scope;
            }
            for &(_, a_rip, _) in ancestors.iter() {
                if a_rip == h_rip {
                    break;
                }
                if self.loop_header_rips.contains(&a_rip) && !blockers.contains(&a_rip) {
                    blockers.push(a_rip);
                }
            }
            let tgt_in = target == h_rip || self.can_reach_rip_without(target, h_rip, &blockers);
            let ft_in =
                fallthrough == h_rip || self.can_reach_rip_without(fallthrough, h_rip, &blockers);
            let ts = if tgt_in { loop_scope } else { p_scope };
            let fs = if ft_in { loop_scope } else { p_scope };
            (ts, fs, ft_in && !tgt_in)
        } else {
            (loop_scope, loop_scope, false)
        };

        if !explore_ft_first {
            let pending = ancestors
                .iter()
                .enumerate()
                .rev()
                .find_map(|(pos, &(sc, a_rip, _))| {
                    let is_active_rip = loop_scope
                        .is_some_and(|h_idx| a_rip == slots[h_idx as usize].entry_core.rip);
                    if sc == loop_scope && !is_active_rip && self.loop_header_rips.contains(&a_rip)
                    {
                        Some((pos, a_rip))
                    } else {
                        None
                    }
                });
            if let Some((pos, pending_h)) = pending {
                let mut pending_blockers: Vec<u64> = Vec::new();
                let mut cs = loop_scope;
                while let Some(ci) = cs {
                    let r = slots[ci as usize].entry_core.rip;
                    if r != pending_h && !pending_blockers.contains(&r) {
                        pending_blockers.push(r);
                    }
                    cs = slots[ci as usize].parent_loop_scope;
                }
                for &(_, a_rip, _) in &ancestors[..pos] {
                    if a_rip != pending_h
                        && self.loop_header_rips.contains(&a_rip)
                        && !pending_blockers.contains(&a_rip)
                    {
                        pending_blockers.push(a_rip);
                    }
                }
                let p_tgt_in = target == pending_h
                    || self.can_reach_rip_without(target, pending_h, &pending_blockers);
                let p_ft_in = fallthrough == pending_h
                    || self.can_reach_rip_without(fallthrough, pending_h, &pending_blockers);
                if p_ft_in && !p_tgt_in {
                    explore_ft_first = true;
                }
            }
        }

        (taken_scope, not_taken_scope, explore_ft_first)
    }
    pub(super) fn record_goal_and_check_budget(
        &mut self,
        fn_name: &str,
        rip: u64,
        blocks: usize,
        goal: String,
    ) -> Result<(), String> {
        self.last_goal = goal;
        self.step_count += 1;
        if let Some(dl) = self.deadline {
            if std::time::Instant::now() > dl {
                let budget_desc = match self.deadline_secs {
                    Some(secs) => format!("budget {secs}s"),
                    None if self.m2.is_some() || self.m3.is_some() => "custom deadline".to_string(),
                    None => format!("M1 per-entry default {DEFAULT_PER_ENTRY_TIMEOUT_SECS}s"),
                };
                return Err(format!(
                    "TIMEOUT (deadline exceeded; {budget_desc}) at {fn_name} @ 0x{rip:x} (blocks={blocks}, steps={}, last_goal={})",
                    self.step_count, self.last_goal
                ));
            }
        }
        if self.step_count > self.max_total_steps {
            return Err(format!(
                "STEP_BUDGET_EXCEEDED (>{}) at {fn_name} @ 0x{rip:x} (blocks={blocks}, last_goal={})",
                self.max_total_steps, self.last_goal
            ));
        }
        Ok(())
    }
    pub(super) fn is_chkstk_at(&self, rip: u64) -> bool {
        matches!(
            decode_at_rip(self.code_base, self.code, rip),
            Ok((X86Inst::Push { src_op: Operand::Reg(REG_RBP) }, n1))
                if matches!(
                    decode_at_rip(self.code_base, self.code, rip + (n1 as u64)),
                    Ok((X86Inst::Mov { dst: RegOrMem::Reg(REG_RBP), src_op: Operand::Reg(REG_RSP), .. }, n2))
                        if matches!(
                            decode_at_rip(self.code_base, self.code, rip + ((n1 + n2) as u64)),
                            Ok((X86Inst::Mov { src_op: Operand::Reg(REG_RAX), .. }, _))
                        )
                )
        )
    }
    pub(super) fn sym_name(&self, rip: u64) -> String {
        self.symbols
            .iter()
            .find(|(a, _)| *a == rip)
            .map(|(_, s)| s.clone())
            .unwrap_or_else(|| format!("sub_{rip:x}"))
    }
    /// Inspect a certified callee (`func`) and any transitive callees in `self.postorder_callees`
    /// to determine for each region `r` in `0..func.regions.len()`:
    /// - `written`: whether any instruction or transitive call may write to `r`,
    /// - `tight_len`: `Some(max_end)` if every access to `r` uses a constant offset + width,
    ///   or `None` if any dynamic-offset access or `rep` string instruction touches `r`,
    /// - `needed_pub_offs`: byte offsets in `r` whose concrete `Const`/`PubExpr` overrides may
    ///   influence branching or addressing (empty if `r` is never read or `func` has no branches).
    pub(super) fn record_written_tight(&mut self, target: u64, urefs: &[RegionRefinement]) {
        let n_regs = urefs.len();
        for (r_idx, r) in urefs.iter().enumerate().skip(3) {
            if !r.written {
                continue;
            }
            let key = (target, n_regs, r_idx);
            match r.tight_len {
                Some(t) => match self.target_written_tight.get_mut(&key) {
                    Some(Some(prev)) => *prev = (*prev).max(t),
                    Some(None) => {}
                    None => {
                        self.target_written_tight.insert(key, Some(t));
                    }
                },
                None => {
                    self.target_written_tight.insert(key, None);
                }
            }
        }
    }
}
