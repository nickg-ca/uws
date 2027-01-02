//! P4 Trusted-Model Cross-Checks (`plan.md` §P4):
//! 1. **Image-wide Decoder & Steady-State ISA Audit (`verify_decoder_against_iced`)**:
//!    Disassembles every instruction in `uws-kernel.efi` with the authoritative `iced-x86`
//!    decoder oracle and verifies 100% agreement with `uws_x86_ct::isa::decoder::decode_x86_64`
//!    on byte length, opcode, and operands, plus zero `rdmsr`/`wrmsr` (Class 7) or unmodeled
//!    instructions reachable from `run_network`, `uws_irq_eoi_isr`, or any of the M1 entry points.
//! 2. **Emulator Differential Semantics Check (`verify_semantics_against_qemu`)**:
//!    Generates a standalone 64-bit UEFI PE32+ test image containing 3,500+ boundary and
//!    pseudo-random machine-code vectors across every modeled instruction class (including
//!    ring-0 IDT-backed `STI`, `HLT`, `IRETQ`, and `UD2`), executes them on `qemu-system-x86_64`
//!    TCG, and verifies 100% agreement on all GPRs, memory bytes, Intel-SDM-defined `RFLAGS`,
//!    and relational undefined-flag tainting (`SecBit::Secret`).
//! 3. **Randomized & Structured Decoder Differential Fuzz (`verify_decoder_fuzz_against_iced`)**:
//!    Generates 12,000+ random/structured sequences plus comprehensive structured sweeps for
//!    VEX2 (`0xC5`), VEX3 (`0xC4`), `0F 38` (`ADCX`/`ADOX`/SSSE3/SSE4.1/AVX2/AES), `0F 3A`
//!    (`VPCLMULQDQ`/`VPALIGNR`/`VPEXTRD`), `66 0F EF` (`PXOR`), and illegal/redundant prefixes
//!    (`66`/`F2`/`F3`/`LOCK`/`REX` before VEX, `0x67`, `F3 66 0F 1E FA`), verifying fail-closed
//!    agreement directly against `iced-x86` with zero external binaries.
//! 4. **Broadwell SIMD/BMI2/ADX Differential Check (`verify_simd_semantics_against_qemu`)**:
//!    Runs 2,000+ BMI2/ADX & VEX 128/256-bit vectors covering ALL 16 GPRs (`R8..R15`), ALL 16
//!    `YMM0..YMM15` (with explicit `vex_r`/`vex_x`/`vex_b`), unaligned `VMOVDQU` (`ptr_off = 1, 3,
//!    7, 15, 16`), and `#GP(0)` alignment traps on unaligned `VMOVDQA`.
//! 5. **Native `x86-64` Linux Silicon Differential Runner (`verify_semantics_on_native_x86_64`)**:
//!    Runs ring-3 scalar, atomic, `RDRAND`/`RDSEED`/`CPUID`/`RDTSC`, and feature-gated SIMD/BMI2/
//!    ADX/AES-NI/PCLMULQDQ vectors (including unaligned `VMOVDQA` -> `SIGSEGV` and `UD2` ->
//!    `SIGILL`) directly on real `x86-64` silicon via `mmap(RWX)` + `sigaltstack` + `SA_SIGINFO`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;
use std::process::Stdio;
use std::thread;
use std::time::{Duration, Instant};

use iced_x86::{
    Code, Decoder, DecoderOptions, Instruction, MemorySize, Mnemonic, OpKind, Register,
};
use uws_x86_ct::concrete::verifier::{
    ConcreteExecState, ExtStepInputExec, MemLayout, RelCpu, eval_inst_ext_exec, step_inst_ct_exec,
};
use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::isa::model::{
    AluOp, ArchFlags, MemAddr, MulForm, Operand, PortOperand, RegOrMem, RelFlags, SecBit, SecByte,
    ShiftCount, ShiftOp, UnaryOp, Width, X86Inst, width_mask,
};
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdBinImmOp, SimdElemWidth, SimdInst, SimdShiftImmOp, SimdShuffleImmOp,
};

use crate::{
    PeSections, QEMU_SUCCESS_STATUS, Result, build_dir, extract_pe32_plus_sections,
    find_crate_symbol, parse_lld_map_symbols_checked, qemu_base_command, write_gpt_fat16_disk,
};

// ============================================================================
// Part A: Authoritative `iced-x86` Decoder Oracle Cross-Check & Fuzzer
// ============================================================================

#[derive(Debug, Clone)]
pub struct DecoderCrossCheckStats {
    pub total_insns: usize,
    pub modeled_insns: usize,
    pub unmodeled_insns: usize,
    pub steady_state_reachable_insns: usize,
}

#[derive(Debug, Clone)]
pub struct DecoderFuzzStats {
    pub total_cases: usize,
    pub accepted_cases: usize,
    pub rejected_cases: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum RefInst {
    Modeled(X86Inst),
    Unmodeled(String),
}

fn iced_gpr(reg: Register) -> Option<(u8, Width, bool)> {
    let r = match reg {
        Register::AL => (0, Width::W8, true),
        Register::CL => (1, Width::W8, true),
        Register::DL => (2, Width::W8, true),
        Register::BL => (3, Width::W8, true),
        Register::AH => (4, Width::W8, false),
        Register::CH => (5, Width::W8, false),
        Register::DH => (6, Width::W8, false),
        Register::BH => (7, Width::W8, false),
        Register::SPL => (4, Width::W8, true),
        Register::BPL => (5, Width::W8, true),
        Register::SIL => (6, Width::W8, true),
        Register::DIL => (7, Width::W8, true),
        Register::R8L => (8, Width::W8, true),
        Register::R9L => (9, Width::W8, true),
        Register::R10L => (10, Width::W8, true),
        Register::R11L => (11, Width::W8, true),
        Register::R12L => (12, Width::W8, true),
        Register::R13L => (13, Width::W8, true),
        Register::R14L => (14, Width::W8, true),
        Register::R15L => (15, Width::W8, true),
        Register::AX => (0, Width::W16, true),
        Register::CX => (1, Width::W16, true),
        Register::DX => (2, Width::W16, true),
        Register::BX => (3, Width::W16, true),
        Register::SP => (4, Width::W16, true),
        Register::BP => (5, Width::W16, true),
        Register::SI => (6, Width::W16, true),
        Register::DI => (7, Width::W16, true),
        Register::R8W => (8, Width::W16, true),
        Register::R9W => (9, Width::W16, true),
        Register::R10W => (10, Width::W16, true),
        Register::R11W => (11, Width::W16, true),
        Register::R12W => (12, Width::W16, true),
        Register::R13W => (13, Width::W16, true),
        Register::R14W => (14, Width::W16, true),
        Register::R15W => (15, Width::W16, true),
        Register::EAX => (0, Width::W32, true),
        Register::ECX => (1, Width::W32, true),
        Register::EDX => (2, Width::W32, true),
        Register::EBX => (3, Width::W32, true),
        Register::ESP => (4, Width::W32, true),
        Register::EBP => (5, Width::W32, true),
        Register::ESI => (6, Width::W32, true),
        Register::EDI => (7, Width::W32, true),
        Register::R8D => (8, Width::W32, true),
        Register::R9D => (9, Width::W32, true),
        Register::R10D => (10, Width::W32, true),
        Register::R11D => (11, Width::W32, true),
        Register::R12D => (12, Width::W32, true),
        Register::R13D => (13, Width::W32, true),
        Register::R14D => (14, Width::W32, true),
        Register::R15D => (15, Width::W32, true),
        Register::RAX => (0, Width::W64, true),
        Register::RCX => (1, Width::W64, true),
        Register::RDX => (2, Width::W64, true),
        Register::RBX => (3, Width::W64, true),
        Register::RSP => (4, Width::W64, true),
        Register::RBP => (5, Width::W64, true),
        Register::RSI => (6, Width::W64, true),
        Register::RDI => (7, Width::W64, true),
        Register::R8 => (8, Width::W64, true),
        Register::R9 => (9, Width::W64, true),
        Register::R10 => (10, Width::W64, true),
        Register::R11 => (11, Width::W64, true),
        Register::R12 => (12, Width::W64, true),
        Register::R13 => (13, Width::W64, true),
        Register::R14 => (14, Width::W64, true),
        Register::R15 => (15, Width::W64, true),
        _ => return None,
    };
    Some(r)
}

fn iced_vec_reg(reg: Register) -> Option<(u8, bool)> {
    match reg {
        Register::XMM0 => Some((0, false)),
        Register::XMM1 => Some((1, false)),
        Register::XMM2 => Some((2, false)),
        Register::XMM3 => Some((3, false)),
        Register::XMM4 => Some((4, false)),
        Register::XMM5 => Some((5, false)),
        Register::XMM6 => Some((6, false)),
        Register::XMM7 => Some((7, false)),
        Register::XMM8 => Some((8, false)),
        Register::XMM9 => Some((9, false)),
        Register::XMM10 => Some((10, false)),
        Register::XMM11 => Some((11, false)),
        Register::XMM12 => Some((12, false)),
        Register::XMM13 => Some((13, false)),
        Register::XMM14 => Some((14, false)),
        Register::XMM15 => Some((15, false)),
        Register::YMM0 => Some((0, true)),
        Register::YMM1 => Some((1, true)),
        Register::YMM2 => Some((2, true)),
        Register::YMM3 => Some((3, true)),
        Register::YMM4 => Some((4, true)),
        Register::YMM5 => Some((5, true)),
        Register::YMM6 => Some((6, true)),
        Register::YMM7 => Some((7, true)),
        Register::YMM8 => Some((8, true)),
        Register::YMM9 => Some((9, true)),
        Register::YMM10 => Some((10, true)),
        Register::YMM11 => Some((11, true)),
        Register::YMM12 => Some((12, true)),
        Register::YMM13 => Some((13, true)),
        Register::YMM14 => Some((14, true)),
        Register::YMM15 => Some((15, true)),
        _ => None,
    }
}

fn raw_is_vex_encoding(raw: &[u8]) -> bool {
    raw.iter()
        .find(|&&b| {
            !matches!(
                b,
                0x2e | 0x3e | 0x66 | 0x67 | 0xf0 | 0xf2 | 0xf3 | 0x26 | 0x36 | 0x64 | 0x65 | 0x40
                    ..=0x4f
            )
        })
        .is_some_and(|&b| b == 0xc4 || b == 0xc5)
}

fn raw_is_evex_or_xop_encoding(raw: &[u8]) -> bool {
    raw.iter()
        .find(|&&b| {
            !matches!(
                b,
                0x2e | 0x3e | 0x66 | 0x67 | 0xf0 | 0xf2 | 0xf3 | 0x26 | 0x36 | 0x64 | 0x65 | 0x40
                    ..=0x4f
            )
        })
        .is_some_and(|&b| b == 0x62 || b == 0x8f)
}

fn iced_mem_width(ms: MemorySize) -> Option<Width> {
    match ms {
        MemorySize::UInt8 | MemorySize::Int8 => Some(Width::W8),
        MemorySize::UInt16 | MemorySize::Int16 => Some(Width::W16),
        MemorySize::UInt32 | MemorySize::Int32 => Some(Width::W32),
        MemorySize::UInt64 | MemorySize::Int64 => Some(Width::W64),
        _ => None,
    }
}

fn dummy_mem_addr() -> MemAddr {
    MemAddr {
        base: None,
        index: None,
        disp: 0,
        rip_rel: false,
    }
}

fn scan_legacy_prefixes(raw: &[u8]) -> (bool, bool, bool, bool, bool, bool) {
    let (mut has_66, mut has_67, mut has_f0, mut has_f2, mut has_f3, mut has_bad_seg) =
        (false, false, false, false, false, false);
    for &b in raw {
        match b {
            0x66 => has_66 = true,
            0x67 => has_67 = true,
            0xf0 => has_f0 = true,
            0xf2 => has_f2 = true,
            0xf3 => has_f3 = true,
            0x2e | 0x3e => {}
            0x26 | 0x36 | 0x64 | 0x65 => has_bad_seg = true,
            _ => break,
        }
    }
    (has_66, has_67, has_f0, has_f2, has_f3, has_bad_seg)
}

fn iced_mem_addr(inst: &Instruction) -> std::result::Result<MemAddr, &'static str> {
    if inst.segment_prefix() != Register::None
        && !matches!(inst.segment_prefix(), Register::CS | Register::DS)
    {
        return Err("seg_override");
    }
    if inst.is_ip_rel_memory_operand() {
        if inst.memory_base() == Register::EIP {
            return Err("eip_rel");
        }
        let rel = inst.ip_rel_memory_address().wrapping_sub(inst.next_ip()) as i64;
        let disp = i32::try_from(rel).map_err(|_| "rip_rel_oob")?;
        return Ok(MemAddr {
            base: None,
            index: None,
            disp: i64::from(disp),
            rip_rel: true,
        });
    }
    let base = match inst.memory_base() {
        Register::None => None,
        reg => {
            let (r, w, _) = iced_gpr(reg).ok_or("mem_base")?;
            if w != Width::W64 {
                return Err("addr32_base");
            }
            Some(r)
        }
    };
    let index = match inst.memory_index() {
        Register::None => None,
        reg => {
            let (r, w, _) = iced_gpr(reg).ok_or("mem_index")?;
            if w != Width::W64 {
                return Err("addr32_index");
            }
            let scale = inst.memory_index_scale();
            if !matches!(scale, 1 | 2 | 4 | 8) {
                return Err("mem_scale");
            }
            Some((r, scale as u8))
        }
    };
    let disp = i32::try_from(inst.memory_displacement64() as i64).map_err(|_| "mem_disp_oob")?;
    Ok(MemAddr {
        base,
        index,
        disp: i64::from(disp),
        rip_rel: false,
    })
}

fn iced_rm(
    inst: &Instruction,
    idx: u32,
) -> std::result::Result<(Option<Width>, bool, RegOrMem), &'static str> {
    match inst.op_kind(idx) {
        OpKind::Register => {
            let (r, w, hr) = iced_gpr(inst.op_register(idx)).ok_or("non_gpr")?;
            Ok((Some(w), hr, RegOrMem::Reg(r)))
        }
        OpKind::Memory => Ok((
            iced_mem_width(inst.memory_size()),
            true,
            RegOrMem::Mem(iced_mem_addr(inst)?),
        )),
        _ => Err("not_rm"),
    }
}

fn iced_vec_rm(
    inst: &Instruction,
    idx: u32,
) -> std::result::Result<(bool, bool, u8, MemAddr), &'static str> {
    match inst.op_kind(idx) {
        OpKind::Register => {
            let (r, is_256) = iced_vec_reg(inst.op_register(idx)).ok_or("non_vec")?;
            Ok((is_256, false, r, dummy_mem_addr()))
        }
        OpKind::Memory => Ok((false, true, 0, iced_mem_addr(inst)?)),
        _ => Err("not_vec_rm"),
    }
}

fn iced_imm(inst: &Instruction, idx: u32) -> std::result::Result<u64, &'static str> {
    Ok(match inst.op_kind(idx) {
        OpKind::Immediate8 => inst.immediate8() as u64,
        OpKind::Immediate8_2nd => inst.immediate8_2nd() as u64,
        OpKind::Immediate8to16 => (inst.immediate8to16() as i64) as u64,
        OpKind::Immediate8to32 => (inst.immediate8to32() as i64) as u64,
        OpKind::Immediate8to64 => inst.immediate8to64() as u64,
        OpKind::Immediate16 => inst.immediate16() as u64,
        OpKind::Immediate32 => inst.immediate32() as u64,
        OpKind::Immediate32to64 => inst.immediate32to64() as u64,
        OpKind::Immediate64 => inst.immediate64(),
        _ => return Err("not_imm"),
    })
}

fn iced_cc(mnemonic: Mnemonic) -> Option<u8> {
    match mnemonic {
        Mnemonic::Jo | Mnemonic::Cmovo | Mnemonic::Seto => Some(0x0),
        Mnemonic::Jno | Mnemonic::Cmovno | Mnemonic::Setno => Some(0x1),
        Mnemonic::Jb | Mnemonic::Cmovb | Mnemonic::Setb => Some(0x2),
        Mnemonic::Jae | Mnemonic::Cmovae | Mnemonic::Setae => Some(0x3),
        Mnemonic::Je | Mnemonic::Cmove | Mnemonic::Sete => Some(0x4),
        Mnemonic::Jne | Mnemonic::Cmovne | Mnemonic::Setne => Some(0x5),
        Mnemonic::Jbe | Mnemonic::Cmovbe | Mnemonic::Setbe => Some(0x6),
        Mnemonic::Ja | Mnemonic::Cmova | Mnemonic::Seta => Some(0x7),
        Mnemonic::Js | Mnemonic::Cmovs | Mnemonic::Sets => Some(0x8),
        Mnemonic::Jns | Mnemonic::Cmovns | Mnemonic::Setns => Some(0x9),
        Mnemonic::Jp | Mnemonic::Cmovp | Mnemonic::Setp => Some(0xa),
        Mnemonic::Jnp | Mnemonic::Cmovnp | Mnemonic::Setnp => Some(0xb),
        Mnemonic::Jl | Mnemonic::Cmovl | Mnemonic::Setl => Some(0xc),
        Mnemonic::Jge | Mnemonic::Cmovge | Mnemonic::Setge => Some(0xd),
        Mnemonic::Jle | Mnemonic::Cmovle | Mnemonic::Setle => Some(0xe),
        Mnemonic::Jg | Mnemonic::Cmovg | Mnemonic::Setg => Some(0xf),
        _ => None,
    }
}

fn inst_allows_lock_ref(inst: X86Inst) -> bool {
    matches!(
        inst,
        X86Inst::AluBin {
            bin_op: AluOp::Add
                | AluOp::Or
                | AluOp::Adc
                | AluOp::Sbb
                | AluOp::And
                | AluOp::Sub
                | AluOp::Xor,
            dst: RegOrMem::Mem(_),
            ..
        } | X86Inst::AluUnary {
            un_op: UnaryOp::Inc | UnaryOp::Dec | UnaryOp::Not | UnaryOp::Neg,
            dst: RegOrMem::Mem(_),
            ..
        } | X86Inst::BitTest {
            set_bit: true,
            base: RegOrMem::Mem(_),
            ..
        } | X86Inst::Xchg {
            rm: RegOrMem::Mem(_),
            ..
        } | X86Inst::Xadd {
            dst: RegOrMem::Mem(_),
            ..
        } | X86Inst::Cmpxchg {
            dst: RegOrMem::Mem(_),
            ..
        }
    )
}

fn translate_iced_simd(inst: &Instruction, raw_bytes: &[u8]) -> Result<RefInst> {
    let (has_66, has_67, has_f0, has_f2, has_f3, has_bad_seg) = scan_legacy_prefixes(raw_bytes);
    let unmod = |s: &str| Ok(RefInst::Unmodeled(s.to_string()));
    let mode = |si: SimdInst| Ok(RefInst::Modeled(X86Inst::Simd(si)));
    if raw_is_vex_encoding(raw_bytes) {
        if has_66 || has_67 || has_f0 || has_f2 || has_f3 || has_bad_seg {
            return unmod("vex_with_legacy_prefix");
        }
        if let Some(&first) = raw_bytes.iter().find(|&&b| !matches!(b, 0x2e | 0x3e))
            && (0x40..=0x4f).contains(&first)
        {
            return unmod("rex_before_vex");
        }
        if inst.is_broadcast() {
            return unmod("vex_broadcast");
        }
    }
    let code = inst.code();
    match code {
        Code::VEX_Vzeroupper => return mode(SimdInst::Vzeroupper),
        Code::VEX_Vzeroall => return mode(SimdInst::Vzeroall),
        Code::Pxor_xmm_xmmm128 => {
            if !has_66 || has_67 || has_f0 || has_f2 || has_f3 || has_bad_seg {
                return unmod("pxor_prefix");
            }
            if inst.op_kind(0) != OpKind::Register || inst.op_kind(1) != OpKind::Register {
                return unmod("pxor_mem");
            }
            let (Some((dst, false)), Some((src, false))) = (
                iced_vec_reg(inst.op_register(0)),
                iced_vec_reg(inst.op_register(1)),
            ) else {
                return unmod("pxor_reg");
            };
            return mode(SimdInst::PxorSse { dst, src });
        }
        Code::VEX_Vmovdqa_xmm_xmmm128
        | Code::VEX_Vmovdqa_ymm_ymmm256
        | Code::VEX_Vmovdqu_xmm_xmmm128
        | Code::VEX_Vmovdqu_ymm_ymmm256 => {
            let is_256 = matches!(
                code,
                Code::VEX_Vmovdqa_ymm_ymmm256 | Code::VEX_Vmovdqu_ymm_ymmm256
            );
            let aligned = matches!(
                code,
                Code::VEX_Vmovdqa_xmm_xmmm128 | Code::VEX_Vmovdqa_ymm_ymmm256
            );
            let Some((dst, d256)) = iced_vec_reg(inst.op_register(0)) else {
                return unmod("vmov_dst");
            };
            if d256 != is_256 {
                return unmod("vmov_dst_w");
            }
            let Ok((_, is_mem, src_r, src_m)) = iced_vec_rm(inst, 1) else {
                return unmod("vmov_src");
            };
            return match (aligned, is_mem) {
                (true, true) => mode(SimdInst::VmovdqaLoad {
                    is_256,
                    dst,
                    src: src_m,
                }),
                (true, false) => mode(SimdInst::VmovdqaReg {
                    is_256,
                    dst,
                    src: src_r,
                }),
                (false, true) => mode(SimdInst::VmovdquLoad {
                    is_256,
                    dst,
                    src: src_m,
                }),
                (false, false) => mode(SimdInst::VmovdquReg {
                    is_256,
                    dst,
                    src: src_r,
                }),
            };
        }
        Code::VEX_Vmovdqa_xmmm128_xmm
        | Code::VEX_Vmovdqa_ymmm256_ymm
        | Code::VEX_Vmovdqu_xmmm128_xmm
        | Code::VEX_Vmovdqu_ymmm256_ymm => {
            let is_256 = matches!(
                code,
                Code::VEX_Vmovdqa_ymmm256_ymm | Code::VEX_Vmovdqu_ymmm256_ymm
            );
            let aligned = matches!(
                code,
                Code::VEX_Vmovdqa_xmmm128_xmm | Code::VEX_Vmovdqa_ymmm256_ymm
            );
            let Ok((_, is_mem, dst_r, dst_m)) = iced_vec_rm(inst, 0) else {
                return unmod("vmovst_dst");
            };
            let Some((src, s256)) = iced_vec_reg(inst.op_register(1)) else {
                return unmod("vmovst_src");
            };
            if s256 != is_256 {
                return unmod("vmovst_src_w");
            }
            return match (aligned, is_mem) {
                (true, true) => mode(SimdInst::VmovdqaStore {
                    is_256,
                    dst: dst_m,
                    src,
                }),
                (true, false) => mode(SimdInst::VmovdqaReg {
                    is_256,
                    dst: dst_r,
                    src,
                }),
                (false, true) => mode(SimdInst::VmovdquStore {
                    is_256,
                    dst: dst_m,
                    src,
                }),
                (false, false) => mode(SimdInst::VmovdquReg {
                    is_256,
                    dst: dst_r,
                    src,
                }),
            };
        }
        Code::VEX_Vmovd_xmm_rm32 | Code::VEX_Vmovq_xmm_rm64 => {
            let Some((dst, false)) = iced_vec_reg(inst.op_register(0)) else {
                return unmod("vmovdq_to_dst");
            };
            let Ok((_, _, src)) = iced_rm(inst, 1) else {
                return unmod("vmovdq_to_src");
            };
            return mode(if code == Code::VEX_Vmovq_xmm_rm64 {
                SimdInst::VmovqToXmm { dst, src }
            } else {
                SimdInst::VmovdToXmm { dst, src }
            });
        }
        Code::VEX_Vmovq_xmm_xmmm64 => {
            if inst.op_kind(1) != OpKind::Memory {
                return unmod("vmovq_f3_reg");
            }
            let Some((dst, false)) = iced_vec_reg(inst.op_register(0)) else {
                return unmod("vmovq_f3_dst");
            };
            let Ok(m) = iced_mem_addr(inst) else {
                return unmod("vmovq_f3_mem");
            };
            return mode(SimdInst::VmovqToXmm {
                dst,
                src: RegOrMem::Mem(m),
            });
        }
        Code::VEX_Vmovd_rm32_xmm | Code::VEX_Vmovq_rm64_xmm => {
            let Ok((_, _, dst)) = iced_rm(inst, 0) else {
                return unmod("vmovdq_from_dst");
            };
            let Some((src, false)) = iced_vec_reg(inst.op_register(1)) else {
                return unmod("vmovdq_from_src");
            };
            return mode(if code == Code::VEX_Vmovq_rm64_xmm {
                SimdInst::VmovqFromXmm { dst, src }
            } else {
                SimdInst::VmovdFromXmm { dst, src }
            });
        }
        Code::VEX_Vmovq_xmmm64_xmm => {
            if inst.op_kind(0) != OpKind::Memory {
                return unmod("vmovq_d6_reg");
            }
            let Ok(m) = iced_mem_addr(inst) else {
                return unmod("vmovq_d6_mem");
            };
            let Some((src, false)) = iced_vec_reg(inst.op_register(1)) else {
                return unmod("vmovq_d6_src");
            };
            return mode(SimdInst::VmovqFromXmm {
                dst: RegOrMem::Mem(m),
                src,
            });
        }
        Code::VEX_Vpbroadcastb_xmm_xmmm8
        | Code::VEX_Vpbroadcastb_ymm_xmmm8
        | Code::VEX_Vpbroadcastw_xmm_xmmm16
        | Code::VEX_Vpbroadcastw_ymm_xmmm16
        | Code::VEX_Vpbroadcastd_xmm_xmmm32
        | Code::VEX_Vpbroadcastd_ymm_xmmm32
        | Code::VEX_Vpbroadcastq_xmm_xmmm64
        | Code::VEX_Vpbroadcastq_ymm_xmmm64 => {
            let (is_256, elem) = match code {
                Code::VEX_Vpbroadcastb_xmm_xmmm8 => (false, SimdElemWidth::B8),
                Code::VEX_Vpbroadcastb_ymm_xmmm8 => (true, SimdElemWidth::B8),
                Code::VEX_Vpbroadcastw_xmm_xmmm16 => (false, SimdElemWidth::W16),
                Code::VEX_Vpbroadcastw_ymm_xmmm16 => (true, SimdElemWidth::W16),
                Code::VEX_Vpbroadcastd_xmm_xmmm32 => (false, SimdElemWidth::D32),
                Code::VEX_Vpbroadcastd_ymm_xmmm32 => (true, SimdElemWidth::D32),
                Code::VEX_Vpbroadcastq_xmm_xmmm64 => (false, SimdElemWidth::Q64),
                _ => (true, SimdElemWidth::Q64),
            };
            let Some((dst, _)) = iced_vec_reg(inst.op_register(0)) else {
                return unmod("vpbroadcast_dst");
            };
            let Ok((_, src_is_mem, src_reg, src_mem)) = iced_vec_rm(inst, 1) else {
                return unmod("vpbroadcast_src");
            };
            return mode(SimdInst::Vpbroadcast {
                is_256,
                elem,
                dst,
                src_is_mem,
                src_reg,
                src_mem,
            });
        }
        Code::VEX_Vbroadcasti128_ymm_m128 => {
            let Some((dst, true)) = iced_vec_reg(inst.op_register(0)) else {
                return unmod("vbroadcasti128_dst");
            };
            let Ok(src) = iced_mem_addr(inst) else {
                return unmod("vbroadcasti128_src");
            };
            return mode(SimdInst::Vbroadcasti128 { dst, src });
        }
        Code::VEX_Vextracti128_xmmm128_ymm_imm8 => {
            let Ok((_, dst_is_mem, dst_reg, dst_mem)) = iced_vec_rm(inst, 0) else {
                return unmod("vextracti128_dst");
            };
            let Some((src, true)) = iced_vec_reg(inst.op_register(1)) else {
                return unmod("vextracti128_src");
            };
            let Ok(imm) = iced_imm(inst, 2) else {
                return unmod("vextracti128_imm");
            };
            return mode(SimdInst::Vextracti128 {
                dst_is_mem,
                dst_reg,
                dst_mem,
                src,
                imm: imm as u8,
            });
        }
        _ => {}
    }

    let alu_opt = match code {
        Code::VEX_Vpxor_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpxor, false)),
        Code::VEX_Vpxor_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpxor, true)),
        Code::VEX_Vpand_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpand, false)),
        Code::VEX_Vpand_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpand, true)),
        Code::VEX_Vpandn_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpandn, false)),
        Code::VEX_Vpandn_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpandn, true)),
        Code::VEX_Vpor_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpor, false)),
        Code::VEX_Vpor_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpor, true)),
        Code::VEX_Vpaddb_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpaddb, false)),
        Code::VEX_Vpaddb_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpaddb, true)),
        Code::VEX_Vpaddw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpaddw, false)),
        Code::VEX_Vpaddw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpaddw, true)),
        Code::VEX_Vpaddd_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpaddd, false)),
        Code::VEX_Vpaddd_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpaddd, true)),
        Code::VEX_Vpaddq_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpaddq, false)),
        Code::VEX_Vpaddq_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpaddq, true)),
        Code::VEX_Vpsubb_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpsubb, false)),
        Code::VEX_Vpsubb_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpsubb, true)),
        Code::VEX_Vpsubw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpsubw, false)),
        Code::VEX_Vpsubw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpsubw, true)),
        Code::VEX_Vpsubd_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpsubd, false)),
        Code::VEX_Vpsubd_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpsubd, true)),
        Code::VEX_Vpsubq_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpsubq, false)),
        Code::VEX_Vpsubq_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpsubq, true)),
        Code::VEX_Vpmullw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpmullw, false)),
        Code::VEX_Vpmullw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpmullw, true)),
        Code::VEX_Vpmulhw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpmulhw, false)),
        Code::VEX_Vpmulhw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpmulhw, true)),
        Code::VEX_Vpmulhuw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpmulhuw, false)),
        Code::VEX_Vpmulhuw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpmulhuw, true)),
        Code::VEX_Vpmuludq_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpmuludq, false)),
        Code::VEX_Vpmuludq_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpmuludq, true)),
        Code::VEX_Vpcmpgtw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpcmpgtw, false)),
        Code::VEX_Vpcmpgtw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpcmpgtw, true)),
        Code::VEX_Vpcmpeqb_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpcmpeqb, false)),
        Code::VEX_Vpcmpeqb_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpcmpeqb, true)),
        Code::VEX_Vpcmpeqw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpcmpeqw, false)),
        Code::VEX_Vpcmpeqw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpcmpeqw, true)),
        Code::VEX_Vpcmpeqd_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpcmpeqd, false)),
        Code::VEX_Vpcmpeqd_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpcmpeqd, true)),
        Code::VEX_Vpshufb_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpshufb, false)),
        Code::VEX_Vpshufb_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpshufb, true)),
        Code::VEX_Vpunpcklbw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpcklbw, false)),
        Code::VEX_Vpunpcklbw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpcklbw, true)),
        Code::VEX_Vpunpcklwd_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpcklwd, false)),
        Code::VEX_Vpunpcklwd_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpcklwd, true)),
        Code::VEX_Vpunpckldq_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpckldq, false)),
        Code::VEX_Vpunpckldq_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpckldq, true)),
        Code::VEX_Vpunpcklqdq_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpcklqdq, false)),
        Code::VEX_Vpunpcklqdq_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpcklqdq, true)),
        Code::VEX_Vpunpckhbw_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpckhbw, false)),
        Code::VEX_Vpunpckhbw_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpckhbw, true)),
        Code::VEX_Vpunpckhwd_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpckhwd, false)),
        Code::VEX_Vpunpckhwd_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpckhwd, true)),
        Code::VEX_Vpunpckhdq_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpckhdq, false)),
        Code::VEX_Vpunpckhdq_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpckhdq, true)),
        Code::VEX_Vpunpckhqdq_xmm_xmm_xmmm128 => Some((SimdAluOp::Vpunpckhqdq, false)),
        Code::VEX_Vpunpckhqdq_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpunpckhqdq, true)),
        Code::VEX_Vpermd_ymm_ymm_ymmm256 => Some((SimdAluOp::Vpermd, true)),
        Code::VEX_Vaesenc_xmm_xmm_xmmm128 => Some((SimdAluOp::Vaesenc, false)),
        Code::VEX_Vaesenclast_xmm_xmm_xmmm128 => Some((SimdAluOp::Vaesenclast, false)),
        _ => None,
    };
    if let Some((op, is_256)) = alu_opt {
        let (Some((dst, _)), Some((src1, _))) = (
            iced_vec_reg(inst.op_register(0)),
            iced_vec_reg(inst.op_register(1)),
        ) else {
            return unmod("simd_bin_reg");
        };
        let Ok((_, src2_is_mem, src2_reg, src2_mem)) = iced_vec_rm(inst, 2) else {
            return unmod("simd_bin_src2");
        };
        return mode(SimdInst::SimdBin {
            op,
            is_256,
            dst,
            src1,
            src2_is_mem,
            src2_reg,
            src2_mem,
        });
    }

    let shift_opt = match code {
        Code::VEX_Vpsllw_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsllw, false)),
        Code::VEX_Vpsllw_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsllw, true)),
        Code::VEX_Vpslld_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpslld, false)),
        Code::VEX_Vpslld_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpslld, true)),
        Code::VEX_Vpsllq_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsllq, false)),
        Code::VEX_Vpsllq_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsllq, true)),
        Code::VEX_Vpsrlw_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsrlw, false)),
        Code::VEX_Vpsrlw_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsrlw, true)),
        Code::VEX_Vpsrld_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsrld, false)),
        Code::VEX_Vpsrld_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsrld, true)),
        Code::VEX_Vpsrlq_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsrlq, false)),
        Code::VEX_Vpsrlq_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsrlq, true)),
        Code::VEX_Vpsraw_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsraw, false)),
        Code::VEX_Vpsraw_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsraw, true)),
        Code::VEX_Vpsrad_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsrad, false)),
        Code::VEX_Vpsrad_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsrad, true)),
        Code::VEX_Vpslldq_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpslldq, false)),
        Code::VEX_Vpslldq_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpslldq, true)),
        Code::VEX_Vpsrldq_xmm_xmm_imm8 => Some((SimdShiftImmOp::Vpsrldq, false)),
        Code::VEX_Vpsrldq_ymm_ymm_imm8 => Some((SimdShiftImmOp::Vpsrldq, true)),
        _ => None,
    };
    if let Some((op, is_256)) = shift_opt {
        let (Some((dst, _)), Some((src, _))) = (
            iced_vec_reg(inst.op_register(0)),
            iced_vec_reg(inst.op_register(1)),
        ) else {
            return unmod("simd_shift_reg");
        };
        let Ok(imm) = iced_imm(inst, 2) else {
            return unmod("simd_shift_imm");
        };
        return mode(SimdInst::SimdShiftImm {
            op,
            is_256,
            dst,
            src,
            imm: imm as u8,
        });
    }

    let shuf_opt = match code {
        Code::VEX_Vpshufd_xmm_xmmm128_imm8 => Some((SimdShuffleImmOp::Vpshufd, false)),
        Code::VEX_Vpshufd_ymm_ymmm256_imm8 => Some((SimdShuffleImmOp::Vpshufd, true)),
        Code::VEX_Vpshuflw_xmm_xmmm128_imm8 => Some((SimdShuffleImmOp::Vpshuflw, false)),
        Code::VEX_Vpshuflw_ymm_ymmm256_imm8 => Some((SimdShuffleImmOp::Vpshuflw, true)),
        Code::VEX_Vpshufhw_xmm_xmmm128_imm8 => Some((SimdShuffleImmOp::Vpshufhw, false)),
        Code::VEX_Vpshufhw_ymm_ymmm256_imm8 => Some((SimdShuffleImmOp::Vpshufhw, true)),
        Code::VEX_Vpermq_ymm_ymmm256_imm8 => Some((SimdShuffleImmOp::Vpermq, true)),
        Code::VEX_Vaeskeygenassist_xmm_xmmm128_imm8 => {
            Some((SimdShuffleImmOp::Vaeskeygenassist, false))
        }
        _ => None,
    };
    if let Some((op, is_256)) = shuf_opt {
        let Some((dst, _)) = iced_vec_reg(inst.op_register(0)) else {
            return unmod("simd_shuf_dst");
        };
        let Ok((_, src_is_mem, src_reg, src_mem)) = iced_vec_rm(inst, 1) else {
            return unmod("simd_shuf_src");
        };
        let Ok(imm) = iced_imm(inst, 2) else {
            return unmod("simd_shuf_imm");
        };
        return mode(SimdInst::SimdShuffleImm {
            op,
            is_256,
            dst,
            src_is_mem,
            src_reg,
            src_mem,
            imm: imm as u8,
        });
    }

    let bin_imm_opt = match code {
        Code::VEX_Vpalignr_xmm_xmm_xmmm128_imm8 => Some((SimdBinImmOp::Vpalignr, false)),
        Code::VEX_Vpalignr_ymm_ymm_ymmm256_imm8 => Some((SimdBinImmOp::Vpalignr, true)),
        Code::VEX_Vperm2i128_ymm_ymm_ymmm256_imm8 => Some((SimdBinImmOp::Vperm2i128, true)),
        Code::VEX_Vinserti128_ymm_ymm_xmmm128_imm8 => Some((SimdBinImmOp::Vinserti128, true)),
        Code::VEX_Vpblendd_xmm_xmm_xmmm128_imm8 => Some((SimdBinImmOp::Vpblendd, false)),
        Code::VEX_Vpblendd_ymm_ymm_ymmm256_imm8 => Some((SimdBinImmOp::Vpblendd, true)),
        Code::VEX_Vpblendw_xmm_xmm_xmmm128_imm8 => Some((SimdBinImmOp::Vpblendw, false)),
        Code::VEX_Vpblendw_ymm_ymm_ymmm256_imm8 => Some((SimdBinImmOp::Vpblendw, true)),
        Code::VEX_Vpclmulqdq_xmm_xmm_xmmm128_imm8 => Some((SimdBinImmOp::Vpclmulqdq, false)),
        _ => None,
    };
    if let Some((op, is_256)) = bin_imm_opt {
        let (Some((dst, _)), Some((src1, _))) = (
            iced_vec_reg(inst.op_register(0)),
            iced_vec_reg(inst.op_register(1)),
        ) else {
            return unmod("simd_binimm_reg");
        };
        let Ok((_, src2_is_mem, src2_reg, src2_mem)) = iced_vec_rm(inst, 2) else {
            return unmod("simd_binimm_src2");
        };
        let Ok(imm) = iced_imm(inst, 3) else {
            return unmod("simd_binimm_imm");
        };
        return mode(SimdInst::SimdBinImm {
            op,
            is_256,
            dst,
            src1,
            src2_is_mem,
            src2_reg,
            src2_mem,
            imm: imm as u8,
        });
    }
    unmod(&format!("{:?}", inst.mnemonic()))
}

fn translate_iced_inst(inst: &Instruction, raw_bytes: &[u8]) -> Result<RefInst> {
    let unmod = |s: &str| Ok(RefInst::Unmodeled(s.to_string()));
    if inst.is_invalid() {
        return unmod("invalid");
    }
    if raw_bytes.len() > 15 {
        return unmod("len>15");
    }

    let (has_66, has_67, has_f0, has_f2, has_f3, has_bad_seg) = scan_legacy_prefixes(raw_bytes);
    if has_67 || has_f2 || has_bad_seg || (has_f0 && has_f3) {
        return unmod("bad_prefix");
    }
    if inst.has_xacquire_prefix() || inst.has_xrelease_prefix() {
        return unmod("hle_prefix");
    }

    let code = inst.code();
    let is_vex = raw_is_vex_encoding(raw_bytes);
    if is_vex && code != Code::VEX_Mulx_r32_r32_rm32 && code != Code::VEX_Mulx_r64_r64_rm64
        || code == Code::Pxor_xmm_xmmm128
    {
        if has_f0 {
            return unmod("lock_on_simd");
        }
        return translate_iced_simd(inst, raw_bytes);
    }
    if raw_is_evex_or_xop_encoding(raw_bytes) {
        return unmod("evex_or_xop_encoding");
    }
    if is_vex && (has_66 || has_67 || has_f0 || has_f2 || has_f3 || has_bad_seg) {
        return unmod("vex_with_legacy_prefix");
    }
    if is_vex
        && raw_bytes
            .iter()
            .find(|&&b| !matches!(b, 0x2e | 0x3e))
            .is_some_and(|&b| (0x40..=0x4f).contains(&b))
    {
        return unmod("rex_before_vex");
    }

    let mut saw_rex = false;
    let mut rex_count = 0usize;
    for &b in raw_bytes {
        if (0x40..=0x4f).contains(&b) {
            saw_rex = true;
            rex_count += 1;
        } else if matches!(
            b,
            0x66 | 0x67 | 0xf0 | 0xf2 | 0xf3 | 0x2e | 0x3e | 0x26 | 0x36 | 0x64 | 0x65
        ) {
            if saw_rex {
                return unmod("legacy_prefix_after_rex");
            }
        } else {
            break;
        }
    }
    if rex_count > 1 {
        return unmod("multi_rex");
    }

    let mode = |xi: X86Inst| -> Result<RefInst> {
        if has_f0 && !inst_allows_lock_ref(xi) {
            return Ok(RefInst::Unmodeled("invalid_lock_prefix".into()));
        }
        Ok(RefInst::Modeled(xi))
    };

    match code {
        Code::Endbr64 => {
            if !has_f3 || has_66 || has_f0 {
                return unmod("endbr64_prefix");
            }
            return mode(X86Inst::Nop);
        }
        Code::Pause => {
            if has_66 || has_f0 {
                return unmod("pause_prefix");
            }
            if raw_bytes
                .iter()
                .take_while(|&&b| {
                    matches!(b, 0x66 | 0xf0 | 0xf2 | 0xf3 | 0x2e | 0x3e | 0x40..=0x4f)
                })
                .any(|&b| (0x40..=0x4f).contains(&b) && (b & 1) != 0)
            {
                return unmod("pause_rexb");
            }
            return mode(X86Inst::Nop);
        }
        Code::Nopd | Code::Nopq | Code::Nop_rm16 | Code::Nop_rm32 | Code::Nop_rm64 => {
            return if has_f3 || has_f0 {
                unmod("nop_prefix")
            } else {
                mode(X86Inst::Nop)
            };
        }
        Code::Nopw => {
            return if has_f3 || has_f0 {
                unmod("nopw_prefix")
            } else {
                mode(X86Inst::Nop)
            };
        }
        Code::Lfence
        | Code::Lfence_E9
        | Code::Lfence_EA
        | Code::Lfence_EB
        | Code::Lfence_EC
        | Code::Lfence_ED
        | Code::Lfence_EE
        | Code::Lfence_EF => {
            return if has_66 || has_f3 || has_f0 {
                unmod("lfence_prefix")
            } else {
                mode(X86Inst::Lfence)
            };
        }
        Code::Cld => {
            return if has_f3 || has_f0 {
                unmod("cld_prefix")
            } else {
                mode(X86Inst::Cld)
            };
        }
        Code::Std => {
            return if has_f3 || has_f0 {
                unmod("std_prefix")
            } else {
                mode(X86Inst::Std)
            };
        }
        Code::Cli => {
            return if has_f3 || has_f0 {
                unmod("cli_prefix")
            } else {
                mode(X86Inst::Cli)
            };
        }
        Code::Sti => {
            return if has_f3 || has_f0 {
                unmod("sti_prefix")
            } else {
                mode(X86Inst::Sti)
            };
        }
        Code::Hlt => {
            return if has_f3 || has_f0 {
                unmod("hlt_prefix")
            } else {
                mode(X86Inst::Hlt)
            };
        }
        Code::Ud2 => {
            return if has_f3 || has_f0 {
                unmod("ud2_prefix")
            } else {
                mode(X86Inst::Ud2)
            };
        }
        Code::Cpuid => {
            return if has_f3 || has_f0 {
                unmod("cpuid_prefix")
            } else {
                mode(X86Inst::Cpuid)
            };
        }
        Code::Rdtsc => {
            return if has_f3 || has_f0 {
                unmod("rdtsc_prefix")
            } else {
                mode(X86Inst::Rdtsc)
            };
        }
        Code::Retnq => {
            return if has_f3 || has_f0 {
                unmod("ret_prefix")
            } else {
                mode(X86Inst::Ret)
            };
        }
        Code::Leaveq => {
            return if has_f3 || has_f0 {
                unmod("leave_prefix")
            } else {
                mode(X86Inst::Leave)
            };
        }
        Code::Iretq => {
            return if has_f3 || has_f0 {
                unmod("iretq_prefix")
            } else {
                mode(X86Inst::Iretq)
            };
        }
        Code::Retnw | Code::Leavew => return unmod("w16_ret_leave"),
        Code::Cdqe => {
            return if has_f3 {
                unmod("cdqe_f3")
            } else {
                mode(X86Inst::Cdqe { width: Width::W64 })
            };
        }
        Code::Cwde => {
            return if has_f3 {
                unmod("cwde_f3")
            } else {
                mode(X86Inst::Cdqe { width: Width::W32 })
            };
        }
        Code::Cbw => {
            return if has_f3 {
                unmod("cbw_f3")
            } else {
                mode(X86Inst::Cdqe { width: Width::W16 })
            };
        }
        Code::Cqo => {
            return if has_f3 {
                unmod("cqo_f3")
            } else {
                mode(X86Inst::Cqo { width: Width::W64 })
            };
        }
        Code::Cdq => {
            return if has_f3 {
                unmod("cdq_f3")
            } else {
                mode(X86Inst::Cqo { width: Width::W32 })
            };
        }
        Code::Cwd => {
            return if has_f3 {
                unmod("cwd_f3")
            } else {
                mode(X86Inst::Cqo { width: Width::W16 })
            };
        }
        Code::Movsb_m8_m8 | Code::Movsw_m16_m16 | Code::Movsd_m32_m32 | Code::Movsq_m64_m64 => {
            if !has_f3 || has_f0 {
                return unmod("movs_no_rep");
            }
            let width = match code {
                Code::Movsb_m8_m8 => Width::W8,
                Code::Movsw_m16_m16 => Width::W16,
                Code::Movsd_m32_m32 => Width::W32,
                _ => Width::W64,
            };
            return mode(X86Inst::RepMovs { width });
        }
        Code::Stosb_m8_AL | Code::Stosw_m16_AX | Code::Stosd_m32_EAX | Code::Stosq_m64_RAX => {
            if !has_f3 || has_f0 {
                return unmod("stos_no_rep");
            }
            let width = match code {
                Code::Stosb_m8_AL => Width::W8,
                Code::Stosw_m16_AX => Width::W16,
                Code::Stosd_m32_EAX => Width::W32,
                _ => Width::W64,
            };
            return mode(X86Inst::RepStos { width });
        }
        Code::Adcx_r32_rm32 | Code::Adcx_r64_rm64 => {
            if !has_66 || has_f3 || has_f0 {
                return unmod("adcx_prefix");
            }
            let width = if code == Code::Adcx_r64_rm64 {
                Width::W64
            } else {
                Width::W32
            };
            let Some((dst_reg, _, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("adcx_dst");
            };
            let Ok((_, _, src)) = iced_rm(inst, 1) else {
                return unmod("adcx_src");
            };
            return mode(X86Inst::Adcx {
                width,
                dst_reg,
                src,
            });
        }
        Code::Adox_r32_rm32 | Code::Adox_r64_rm64 => {
            if !has_f3 || has_66 || has_f0 {
                return unmod("adox_prefix");
            }
            let width = if code == Code::Adox_r64_rm64 {
                Width::W64
            } else {
                Width::W32
            };
            let Some((dst_reg, _, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("adox_dst");
            };
            let Ok((_, _, src)) = iced_rm(inst, 1) else {
                return unmod("adox_src");
            };
            return mode(X86Inst::Adox {
                width,
                dst_reg,
                src,
            });
        }
        Code::Rdrand_r16 | Code::Rdrand_r32 | Code::Rdrand_r64 => {
            if has_f3 || has_f0 {
                return unmod("rdrand_prefix");
            }
            let Some((dst_reg, width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("rdrand_reg");
            };
            return mode(X86Inst::Rdrand { width, dst_reg });
        }
        Code::Rdseed_r16 | Code::Rdseed_r32 | Code::Rdseed_r64 => {
            if has_f3 || has_f0 {
                return unmod("rdseed_prefix");
            }
            let Some((dst_reg, width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("rdseed_reg");
            };
            return mode(X86Inst::Rdseed { width, dst_reg });
        }
        Code::Bswap_r32 | Code::Bswap_r64 => {
            if has_f3 || has_f0 {
                return unmod("bswap_prefix");
            }
            let Some((reg, width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("bswap_reg");
            };
            return mode(X86Inst::Bswap { width, reg });
        }
        Code::Bswap_r16 => return unmod("bswap_w16"),
        _ => {}
    }

    if has_f3 {
        return unmod("unexpected_f3");
    }

    match inst.mnemonic() {
        Mnemonic::Mov => {
            let Ok((dw, dhr, dst)) = iced_rm(inst, 0) else {
                return unmod("mov_dst");
            };
            let (sw, shr, src_op) = match inst.op_kind(1) {
                OpKind::Register => {
                    let Some((r, w, hr)) = iced_gpr(inst.op_register(1)) else {
                        return unmod("mov_src_reg");
                    };
                    (Some(w), hr, Operand::Reg(r))
                }
                OpKind::Memory => {
                    let Ok(addr) = iced_mem_addr(inst) else {
                        return unmod("mov_src_mem");
                    };
                    (iced_mem_width(inst.memory_size()), true, Operand::Mem(addr))
                }
                _ => {
                    let Ok(imm) = iced_imm(inst, 1) else {
                        return unmod("mov_src_imm");
                    };
                    (
                        dw,
                        true,
                        Operand::Imm(dw.map_or(imm, |w| imm & width_mask(w))),
                    )
                }
            };
            let Some(width) = dw.or(sw) else {
                return unmod("mov_width");
            };
            let has_rex = if w8_touches_high_byte_reg_rm(width, dst) {
                dhr
            } else if w8_touches_high_byte_reg_op(width, src_op) {
                shr
            } else {
                true
            };
            mode(X86Inst::Mov {
                width,
                has_rex,
                dst,
                src_op,
            })
        }
        Mnemonic::Movzx | Mnemonic::Movsx | Mnemonic::Movsxd => {
            let Some((dst_reg, dst_width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("movx_dst");
            };
            let Ok((Some(src_width), src_has_rex, src)) = iced_rm(inst, 1) else {
                return unmod("movx_src");
            };
            if inst.mnemonic() == Mnemonic::Movzx {
                if dst_width == Width::W16 && src_width == Width::W16 {
                    return unmod("movzx_w16_w16");
                }
                mode(X86Inst::Movzx {
                    dst_width,
                    src_width,
                    src_has_rex,
                    dst_reg,
                    src,
                })
            } else {
                if dst_width == Width::W16 && src_width == Width::W16 {
                    return unmod("movsx_w16_w16");
                }
                if inst.mnemonic() == Mnemonic::Movsxd
                    && (dst_width != Width::W64 || src_width != Width::W32)
                {
                    return unmod("movsxd_non64");
                }
                mode(X86Inst::Movsx {
                    dst_width,
                    src_width,
                    src_has_rex,
                    dst_reg,
                    src,
                })
            }
        }
        Mnemonic::Lea => {
            let Some((dst_reg, width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("lea_dst");
            };
            if !matches!(width, Width::W32 | Width::W64) || inst.op_kind(1) != OpKind::Memory {
                return unmod("lea_form");
            }
            let Ok(addr) = iced_mem_addr(inst) else {
                return unmod("lea_addr");
            };
            mode(X86Inst::Lea {
                width,
                dst_reg,
                addr,
            })
        }
        Mnemonic::Add
        | Mnemonic::Or
        | Mnemonic::Adc
        | Mnemonic::Sbb
        | Mnemonic::And
        | Mnemonic::Sub
        | Mnemonic::Xor
        | Mnemonic::Cmp
        | Mnemonic::Test => {
            let bin_op = match inst.mnemonic() {
                Mnemonic::Add => AluOp::Add,
                Mnemonic::Or => AluOp::Or,
                Mnemonic::Adc => AluOp::Adc,
                Mnemonic::Sbb => AluOp::Sbb,
                Mnemonic::And => AluOp::And,
                Mnemonic::Sub => AluOp::Sub,
                Mnemonic::Xor => AluOp::Xor,
                Mnemonic::Cmp => AluOp::Cmp,
                _ => AluOp::Test,
            };
            let Ok((dw, dhr, dst)) = iced_rm(inst, 0) else {
                return unmod("alu_dst");
            };
            let (sw, shr, src_op) = match inst.op_kind(1) {
                OpKind::Register => {
                    let Some((r, w, hr)) = iced_gpr(inst.op_register(1)) else {
                        return unmod("alu_src_reg");
                    };
                    (Some(w), hr, Operand::Reg(r))
                }
                OpKind::Memory => {
                    let Ok(addr) = iced_mem_addr(inst) else {
                        return unmod("alu_src_mem");
                    };
                    (iced_mem_width(inst.memory_size()), true, Operand::Mem(addr))
                }
                _ => {
                    let Ok(imm) = iced_imm(inst, 1) else {
                        return unmod("alu_src_imm");
                    };
                    (
                        dw,
                        true,
                        Operand::Imm(dw.map_or(imm, |w| imm & width_mask(w))),
                    )
                }
            };
            let Some(width) = dw.or(sw) else {
                return unmod("alu_width");
            };
            let has_rex = if w8_touches_high_byte_reg_rm(width, dst) {
                dhr
            } else if w8_touches_high_byte_reg_op(width, src_op) {
                shr
            } else {
                true
            };
            mode(X86Inst::AluBin {
                bin_op,
                width,
                has_rex,
                dst,
                src_op,
            })
        }
        Mnemonic::Inc | Mnemonic::Dec | Mnemonic::Not | Mnemonic::Neg => {
            let un_op = match inst.mnemonic() {
                Mnemonic::Inc => UnaryOp::Inc,
                Mnemonic::Dec => UnaryOp::Dec,
                Mnemonic::Not => UnaryOp::Not,
                _ => UnaryOp::Neg,
            };
            let Ok((Some(width), has_rex, dst)) = iced_rm(inst, 0) else {
                return unmod("unary_dst");
            };
            mode(X86Inst::AluUnary {
                un_op,
                width,
                has_rex,
                dst,
            })
        }
        Mnemonic::Rol
        | Mnemonic::Ror
        | Mnemonic::Shl
        | Mnemonic::Sal
        | Mnemonic::Shr
        | Mnemonic::Sar => {
            let sh_op = match inst.mnemonic() {
                Mnemonic::Rol => ShiftOp::Rol,
                Mnemonic::Ror => ShiftOp::Ror,
                Mnemonic::Shl | Mnemonic::Sal => ShiftOp::Shl,
                Mnemonic::Shr => ShiftOp::Shr,
                _ => ShiftOp::Sar,
            };
            let Ok((Some(width), has_rex, dst)) = iced_rm(inst, 0) else {
                return unmod("shift_dst");
            };
            let count =
                if inst.op_kind(1) == OpKind::Register && inst.op_register(1) == Register::CL {
                    ShiftCount::Cl
                } else {
                    let Ok(imm) = iced_imm(inst, 1) else {
                        return unmod("shift_cnt");
                    };
                    ShiftCount::Imm(imm as u8)
                };
            mode(X86Inst::Shift {
                sh_op,
                width,
                has_rex,
                dst,
                count,
            })
        }
        Mnemonic::Shld | Mnemonic::Shrd => {
            let Ok((Some(width), _, dst)) = iced_rm(inst, 0) else {
                return unmod("dshift_dst");
            };
            let Some((src_reg, _, _)) = iced_gpr(inst.op_register(1)) else {
                return unmod("dshift_src");
            };
            let count =
                if inst.op_kind(2) == OpKind::Register && inst.op_register(2) == Register::CL {
                    ShiftCount::Cl
                } else {
                    let Ok(imm) = iced_imm(inst, 2) else {
                        return unmod("dshift_cnt");
                    };
                    ShiftCount::Imm(imm as u8)
                };
            mode(X86Inst::DoubleShift {
                left: inst.mnemonic() == Mnemonic::Shld,
                width,
                dst,
                src_reg,
                count,
            })
        }
        Mnemonic::Bt | Mnemonic::Bts => {
            let Ok((Some(width), _, base)) = iced_rm(inst, 0) else {
                return unmod("bt_base");
            };
            let bit_off = match inst.op_kind(1) {
                OpKind::Register => {
                    let Some((r, _, _)) = iced_gpr(inst.op_register(1)) else {
                        return unmod("bt_reg");
                    };
                    Operand::Reg(r)
                }
                _ => {
                    let Ok(imm) = iced_imm(inst, 1) else {
                        return unmod("bt_imm");
                    };
                    Operand::Imm(imm)
                }
            };
            mode(X86Inst::BitTest {
                set_bit: inst.mnemonic() == Mnemonic::Bts,
                width,
                base,
                bit_off,
            })
        }
        Mnemonic::Mul | Mnemonic::Imul => {
            let signed = inst.mnemonic() == Mnemonic::Imul;
            match inst.op_count() {
                1 => {
                    let Ok((Some(width), has_rex, src)) = iced_rm(inst, 0) else {
                        return unmod("mul1_src");
                    };
                    if w8_touches_high_byte_reg_rm(width, src) && !has_rex {
                        return unmod("mul1_ah");
                    }
                    mode(X86Inst::Mul {
                        signed,
                        width,
                        form: MulForm::OneOp { src },
                    })
                }
                2 if signed => {
                    let Some((dst_reg, width, _)) = iced_gpr(inst.op_register(0)) else {
                        return unmod("imul2_dst");
                    };
                    let Ok((_, _, src)) = iced_rm(inst, 1) else {
                        return unmod("imul2_src");
                    };
                    mode(X86Inst::Mul {
                        signed: true,
                        width,
                        form: MulForm::TwoOp { dst_reg, src },
                    })
                }
                3 if signed => {
                    let Some((dst_reg, width, _)) = iced_gpr(inst.op_register(0)) else {
                        return unmod("imul3_dst");
                    };
                    let Ok((_, _, src)) = iced_rm(inst, 1) else {
                        return unmod("imul3_src");
                    };
                    let Ok(imm) = iced_imm(inst, 2) else {
                        return unmod("imul3_imm");
                    };
                    mode(X86Inst::Mul {
                        signed: true,
                        width,
                        form: MulForm::ThreeOp {
                            dst_reg,
                            src,
                            imm: imm & width_mask(width),
                        },
                    })
                }
                _ => unmod("mul_arity"),
            }
        }
        Mnemonic::Mulx => {
            let Some((dst_hi, width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("mulx_hi");
            };
            let Some((dst_lo, _, _)) = iced_gpr(inst.op_register(1)) else {
                return unmod("mulx_lo");
            };
            let Ok((_, _, src)) = iced_rm(inst, 2) else {
                return unmod("mulx_src");
            };
            mode(X86Inst::Mulx {
                width,
                dst_hi,
                dst_lo,
                src,
            })
        }
        Mnemonic::Div | Mnemonic::Idiv => {
            let Ok((Some(width), has_rex, src)) = iced_rm(inst, 0) else {
                return unmod("div_src");
            };
            if w8_touches_high_byte_reg_rm(width, src) && !has_rex {
                return unmod("div_ah");
            }
            mode(X86Inst::Div {
                signed: inst.mnemonic() == Mnemonic::Idiv,
                width,
                src,
            })
        }
        Mnemonic::Seto
        | Mnemonic::Setno
        | Mnemonic::Setb
        | Mnemonic::Setae
        | Mnemonic::Sete
        | Mnemonic::Setne
        | Mnemonic::Setbe
        | Mnemonic::Seta
        | Mnemonic::Sets
        | Mnemonic::Setns
        | Mnemonic::Setp
        | Mnemonic::Setnp
        | Mnemonic::Setl
        | Mnemonic::Setge
        | Mnemonic::Setle
        | Mnemonic::Setg => {
            let cc = iced_cc(inst.mnemonic()).unwrap();
            let Ok((_, has_rex, dst)) = iced_rm(inst, 0) else {
                return unmod("setcc_dst");
            };
            mode(X86Inst::Setcc { cc, has_rex, dst })
        }
        Mnemonic::Cmovo
        | Mnemonic::Cmovno
        | Mnemonic::Cmovb
        | Mnemonic::Cmovae
        | Mnemonic::Cmove
        | Mnemonic::Cmovne
        | Mnemonic::Cmovbe
        | Mnemonic::Cmova
        | Mnemonic::Cmovs
        | Mnemonic::Cmovns
        | Mnemonic::Cmovp
        | Mnemonic::Cmovnp
        | Mnemonic::Cmovl
        | Mnemonic::Cmovge
        | Mnemonic::Cmovle
        | Mnemonic::Cmovg => {
            let cc = iced_cc(inst.mnemonic()).unwrap();
            let Some((dst_reg, width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("cmov_dst");
            };
            let Ok((_, _, src)) = iced_rm(inst, 1) else {
                return unmod("cmov_src");
            };
            mode(X86Inst::Cmovcc {
                cc,
                width,
                dst_reg,
                src,
            })
        }
        Mnemonic::Push => match inst.op_kind(0) {
            OpKind::Register => {
                let Some((r, Width::W64, _)) = iced_gpr(inst.op_register(0)) else {
                    return unmod("push_reg");
                };
                mode(X86Inst::Push {
                    src_op: Operand::Reg(r),
                })
            }
            OpKind::Memory => {
                if iced_mem_width(inst.memory_size()) != Some(Width::W64) {
                    return unmod("push_mem_non64");
                }
                let Ok(addr) = iced_mem_addr(inst) else {
                    return unmod("push_mem");
                };
                mode(X86Inst::Push {
                    src_op: Operand::Mem(addr),
                })
            }
            _ => {
                if has_66 {
                    return unmod("push_66_imm");
                }
                let Ok(imm) = iced_imm(inst, 0) else {
                    return unmod("push_imm");
                };
                mode(X86Inst::Push {
                    src_op: Operand::Imm(imm),
                })
            }
        },
        Mnemonic::Pop => {
            if inst.op_kind(0) != OpKind::Register {
                return unmod("pop_nonreg");
            }
            let Some((dst_reg, Width::W64, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("pop_reg");
            };
            mode(X86Inst::Pop { dst_reg })
        }
        Mnemonic::Jmp => {
            if !matches!(
                inst.op_kind(0),
                OpKind::NearBranch64 | OpKind::NearBranch32 | OpKind::NearBranch16
            ) || has_66
            {
                return unmod("jmp_form");
            }
            mode(X86Inst::Jmp {
                target: inst.near_branch64(),
            })
        }
        Mnemonic::Call => {
            if !matches!(
                inst.op_kind(0),
                OpKind::NearBranch64 | OpKind::NearBranch32 | OpKind::NearBranch16
            ) || has_66
            {
                return unmod("call_form");
            }
            mode(X86Inst::Call {
                target: inst.near_branch64(),
            })
        }
        m if iced_cc(m).is_some() => {
            if has_66 {
                return unmod("jcc_66");
            }
            mode(X86Inst::Jcc {
                cc: iced_cc(m).unwrap(),
                target: inst.near_branch64(),
            })
        }
        Mnemonic::In => {
            let Some((_, width, _)) = iced_gpr(inst.op_register(0)) else {
                return unmod("in_dst");
            };
            if width != Width::W8
                && has_66
                && raw_bytes
                    .iter()
                    .take_while(|&&b| {
                        matches!(b, 0x66 | 0xf0 | 0xf2 | 0xf3 | 0x2e | 0x3e | 0x40..=0x4f)
                    })
                    .any(|&b| (0x48..=0x4f).contains(&b))
            {
                return unmod("in_66_rexw");
            }
            let port = if inst.op_kind(1) == OpKind::Register && inst.op_register(1) == Register::DX
            {
                PortOperand::Dx
            } else {
                let Ok(imm) = iced_imm(inst, 1) else {
                    return unmod("in_port");
                };
                PortOperand::Imm(imm as u8)
            };
            mode(X86Inst::PortIn { width, port })
        }
        Mnemonic::Out => {
            let Some((_, width, _)) = iced_gpr(inst.op_register(1)) else {
                return unmod("out_src");
            };
            if width != Width::W8
                && has_66
                && raw_bytes
                    .iter()
                    .take_while(|&&b| {
                        matches!(b, 0x66 | 0xf0 | 0xf2 | 0xf3 | 0x2e | 0x3e | 0x40..=0x4f)
                    })
                    .any(|&b| (0x48..=0x4f).contains(&b))
            {
                return unmod("out_66_rexw");
            }
            let port = if inst.op_kind(0) == OpKind::Register && inst.op_register(0) == Register::DX
            {
                PortOperand::Dx
            } else {
                let Ok(imm) = iced_imm(inst, 0) else {
                    return unmod("out_port");
                };
                PortOperand::Imm(imm as u8)
            };
            mode(X86Inst::PortOut { width, port })
        }
        Mnemonic::Xchg => {
            let Ok((Some(w0), hr0, rm0)) = iced_rm(inst, 0) else {
                return unmod("xchg_op0");
            };
            let Ok((Some(_), hr1, rm1)) = iced_rm(inst, 1) else {
                return unmod("xchg_op1");
            };
            let (reg, rm, has_rex) = match (rm0, rm1) {
                (RegOrMem::Mem(_), RegOrMem::Reg(r)) => (r, rm0, hr1),
                (RegOrMem::Reg(r), _) => (
                    r,
                    rm1,
                    if w8_touches_high_byte_reg_rm(w0, rm0) {
                        hr0
                    } else {
                        hr1
                    },
                ),
                _ => return unmod("xchg_mem_mem"),
            };
            mode(X86Inst::Xchg {
                width: w0,
                has_rex,
                reg,
                rm,
            })
        }
        Mnemonic::Xadd => {
            let Ok((Some(width), dhr, dst)) = iced_rm(inst, 0) else {
                return unmod("xadd_dst");
            };
            let Some((src_reg, _, shr)) = iced_gpr(inst.op_register(1)) else {
                return unmod("xadd_src");
            };
            let has_rex = if w8_touches_high_byte_reg_rm(width, dst) {
                dhr
            } else if width == Width::W8 && (4..8).contains(&src_reg) {
                shr
            } else {
                true
            };
            mode(X86Inst::Xadd {
                width,
                has_rex,
                dst,
                src_reg,
            })
        }
        Mnemonic::Cmpxchg => {
            let Ok((Some(width), dhr, dst)) = iced_rm(inst, 0) else {
                return unmod("cmpxchg_dst");
            };
            let Some((src_reg, _, shr)) = iced_gpr(inst.op_register(1)) else {
                return unmod("cmpxchg_src");
            };
            let has_rex = if w8_touches_high_byte_reg_rm(width, dst) {
                dhr
            } else if width == Width::W8 && (4..8).contains(&src_reg) {
                shr
            } else {
                true
            };
            mode(X86Inst::Cmpxchg {
                width,
                has_rex,
                dst,
                src_reg,
            })
        }
        other => unmod(&format!("{other:?}")),
    }
}

fn w8_touches_high_byte_reg_rm(w: Width, rm: RegOrMem) -> bool {
    w == Width::W8 && matches!(rm, RegOrMem::Reg(r) if (4..8).contains(&r))
}

fn w8_touches_high_byte_reg_op(w: Width, op: Operand) -> bool {
    w == Width::W8 && matches!(op, Operand::Reg(r) if (4..8).contains(&r))
}

fn normalize_inst_for_compare(inst: X86Inst) -> X86Inst {
    match inst {
        X86Inst::Mov {
            width,
            has_rex,
            dst,
            src_op,
        } => {
            let hr = if w8_touches_high_byte_reg_rm(width, dst)
                || w8_touches_high_byte_reg_op(width, src_op)
            {
                has_rex
            } else {
                true
            };
            X86Inst::Mov {
                width,
                has_rex: hr,
                dst,
                src_op,
            }
        }
        X86Inst::Movzx {
            dst_width,
            src_width,
            src_has_rex,
            dst_reg,
            src,
        } => {
            let hr = if w8_touches_high_byte_reg_rm(src_width, src) {
                src_has_rex
            } else {
                true
            };
            X86Inst::Movzx {
                dst_width,
                src_width,
                src_has_rex: hr,
                dst_reg,
                src,
            }
        }
        X86Inst::Movsx {
            dst_width,
            src_width,
            src_has_rex,
            dst_reg,
            src,
        } => {
            let hr = if w8_touches_high_byte_reg_rm(src_width, src) {
                src_has_rex
            } else {
                true
            };
            X86Inst::Movsx {
                dst_width,
                src_width,
                src_has_rex: hr,
                dst_reg,
                src,
            }
        }
        X86Inst::AluBin {
            bin_op,
            width,
            has_rex,
            dst,
            src_op,
        } => {
            let hr = if w8_touches_high_byte_reg_rm(width, dst)
                || w8_touches_high_byte_reg_op(width, src_op)
            {
                has_rex
            } else {
                true
            };
            X86Inst::AluBin {
                bin_op,
                width,
                has_rex: hr,
                dst,
                src_op,
            }
        }
        X86Inst::AluUnary {
            un_op,
            width,
            has_rex,
            dst,
        } => {
            let hr = if w8_touches_high_byte_reg_rm(width, dst) {
                has_rex
            } else {
                true
            };
            X86Inst::AluUnary {
                un_op,
                width,
                has_rex: hr,
                dst,
            }
        }
        X86Inst::Shift {
            sh_op,
            width,
            has_rex,
            dst,
            count,
        } => {
            let hr = if w8_touches_high_byte_reg_rm(width, dst) {
                has_rex
            } else {
                true
            };
            X86Inst::Shift {
                sh_op,
                width,
                has_rex: hr,
                dst,
                count,
            }
        }
        X86Inst::Setcc { cc, has_rex, dst } => {
            let hr = if w8_touches_high_byte_reg_rm(Width::W8, dst) {
                has_rex
            } else {
                true
            };
            X86Inst::Setcc {
                cc,
                has_rex: hr,
                dst,
            }
        }
        X86Inst::Xchg {
            width,
            has_rex,
            reg,
            rm,
        } => {
            let hr = if (width == Width::W8 && (4..8).contains(&reg))
                || w8_touches_high_byte_reg_rm(width, rm)
            {
                has_rex
            } else {
                true
            };
            // `xchg r1, r2` is symmetric when both operands are registers (`0x90+r` vs `0x86/87`).
            let (c_reg, c_rm) = match rm {
                RegOrMem::Reg(r2) if r2 < reg => (r2, RegOrMem::Reg(reg)),
                _ => (reg, rm),
            };
            X86Inst::Xchg {
                width,
                has_rex: hr,
                reg: c_reg,
                rm: c_rm,
            }
        }
        X86Inst::Xadd {
            width,
            has_rex,
            dst,
            src_reg,
        } => {
            let hr = if (width == Width::W8 && (4..8).contains(&src_reg))
                || w8_touches_high_byte_reg_rm(width, dst)
            {
                has_rex
            } else {
                true
            };
            X86Inst::Xadd {
                width,
                has_rex: hr,
                dst,
                src_reg,
            }
        }
        X86Inst::Cmpxchg {
            width,
            has_rex,
            dst,
            src_reg,
        } => {
            let hr = if (width == Width::W8 && (4..8).contains(&src_reg))
                || w8_touches_high_byte_reg_rm(width, dst)
            {
                has_rex
            } else {
                true
            };
            X86Inst::Cmpxchg {
                width,
                has_rex: hr,
                dst,
                src_reg,
            }
        }
        other => other,
    }
}

fn compare_decoded_entry(
    vma: u64,
    raw_len: usize,
    asm: &str,
    ref_inst: &RefInst,
    decoded: Option<(X86Inst, usize)>,
) -> Result<()> {
    match (ref_inst, decoded) {
        (RefInst::Modeled(exp), Some((got, got_len))) => {
            if got_len != raw_len {
                return Err(format!(
                    "decoder length mismatch at {vma:#x} (`{asm}`): decoder returned {got_len} B, iced-x86 has {raw_len} B"
                ));
            }
            let norm_got = normalize_inst_for_compare(got);
            let norm_exp = normalize_inst_for_compare(*exp);
            if norm_got != norm_exp {
                return Err(format!(
                    "decoder AST/operand mismatch at {vma:#x} (`{asm}`):\n  decoder  = {norm_got:?}\n  iced-x86 = {norm_exp:?}"
                ));
            }
            Ok(())
        }
        (RefInst::Modeled(exp), None) => Err(format!(
            "decoder returned None on modeled instruction at {vma:#x} (`{asm}`, expected {exp:?})"
        )),
        (RefInst::Unmodeled(kind), Some((got, got_len))) => Err(format!(
            "decoder unexpectedly accepted unmodeled `{kind}` at {vma:#x} (`{asm}`) as {got:?} ({got_len} B)"
        )),
        (RefInst::Unmodeled(_), None) => Ok(()),
    }
}

pub fn verify_decoder_against_iced(
    efi_path: &Path,
    map_path: &Path,
) -> Result<DecoderCrossCheckStats> {
    let pe_bytes = fs::read(efi_path).map_err(|e| format!("read {}: {e}", efi_path.display()))?;
    let map_text =
        fs::read_to_string(map_path).map_err(|e| format!("read {}: {e}", map_path.display()))?;
    let pe: PeSections = extract_pe32_plus_sections(&pe_bytes)?;
    let symbols = parse_lld_map_symbols_checked(&map_text, &pe)?;

    let mut decoder = Decoder::with_ip(64, &pe.code, pe.code_base, DecoderOptions::NONE);
    let mut inst = Instruction::default();
    let mut insn_map: BTreeMap<u64, (usize, RefInst, String)> = BTreeMap::new();
    let mut total_insns = 0usize;
    let mut modeled_insns = 0usize;
    let mut unmodeled_insns = 0usize;

    while decoder.can_decode() {
        decoder.decode_out(&mut inst);
        let vma = inst.ip();
        let len = inst.len();
        let off = (vma - pe.code_base) as usize;
        if off + len > pe.code.len() {
            return Err(format!("iced-x86 instruction at {vma:#x} exceeds .text"));
        }
        let raw = &pe.code[off..off + len];
        let desc = format!("{:?} {:02x?}", inst.code(), raw);
        let ref_inst = translate_iced_inst(&inst, raw)?;
        let decoded = decode_x86_64(&pe.code, off, vma);
        compare_decoded_entry(vma, len, &desc, &ref_inst, decoded)?;
        match ref_inst {
            RefInst::Modeled(_) => modeled_insns += 1,
            RefInst::Unmodeled(_) => unmodeled_insns += 1,
        }
        insn_map.insert(vma, (len, ref_inst, desc));
        total_insns += 1;
    }

    let mut roots: Vec<(String, u64)> =
        uws_ct_contracts::leaf_ct::leaf_ct_entry_rips(&pe, &symbols)?;
    let run_net_vma = find_crate_symbol(&symbols, "uws_kernel", "", "run_network")?;
    roots.push(("uws_kernel::run_network".into(), run_net_vma));
    let isr_vma = symbols
        .iter()
        .find(|(_, name)| name == "uws_irq_eoi_isr")
        .map(|(vma, _)| *vma)
        .ok_or("missing `uws_irq_eoi_isr` symbol in build/uws-kernel.map")?;
    roots.push(("uws_irq_eoi_isr".into(), isr_vma));

    let mut visited: BTreeSet<u64> = BTreeSet::new();
    let mut queue: VecDeque<(String, u64)> = VecDeque::new();
    for (label, rip) in roots {
        if visited.insert(rip) {
            queue.push_back((label, rip));
        }
    }

    while let Some((origin, rip)) = queue.pop_front() {
        let Some((len, ref_inst, desc)) = insn_map.get(&rip) else {
            return Err(format!(
                "steady-state control flow from `{origin}` reached non-instruction boundary {rip:#x}"
            ));
        };
        let ft = rip + (*len as u64);
        match ref_inst {
            RefInst::Unmodeled(kind) => {
                return Err(format!(
                    "steady-state reachable code from `{origin}` hit unmodeled instruction `{kind}` at {rip:#x} (`{desc}`)"
                ));
            }
            RefInst::Modeled(mi) => match *mi {
                X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => {}
                X86Inst::Jmp { target } => {
                    if visited.insert(target) {
                        queue.push_back((origin, target));
                    }
                }
                X86Inst::Jcc { target, .. } => {
                    if visited.insert(ft) {
                        queue.push_back((origin.clone(), ft));
                    }
                    if visited.insert(target) {
                        queue.push_back((origin, target));
                    }
                }
                X86Inst::Call { target } => {
                    let sym_at_target = crate::format_rip_symbol(&symbols, target);
                    let diverges = sym_at_target.contains("panicking")
                        || sym_at_target.contains("slice_index_fail")
                        || sym_at_target.contains("unwrap_failed")
                        || sym_at_target.contains("rust_begin_unwind")
                        || sym_at_target.contains("fatal_reboot_or_halt");
                    if !diverges {
                        if visited.insert(target) {
                            queue.push_back((origin.clone(), target));
                        }
                        if visited.insert(ft) {
                            queue.push_back((origin, ft));
                        }
                    }
                }
                _ => {
                    if visited.insert(ft) {
                        queue.push_back((origin, ft));
                    }
                }
            },
        }
    }

    let stats = DecoderCrossCheckStats {
        total_insns,
        modeled_insns,
        unmodeled_insns,
        steady_state_reachable_insns: visited.len(),
    };
    eprintln!(
        "xtask: PASS: decoder cross-check against `iced-x86` verified {} instructions ({} modeled, {} boot/padding unmodeled, {} steady-state reachable with 0 Class-7 MSR or unmodeled ops)",
        stats.total_insns,
        stats.modeled_insns,
        stats.unmodeled_insns,
        stats.steady_state_reachable_insns,
    );
    Ok(stats)
}

fn build_decoder_fuzz_cases(num_random: usize, seed: u64) -> Vec<(String, Vec<u8>)> {
    let mut rng = SplitMix64(seed);
    let mut cases: Vec<(String, Vec<u8>)> = Vec::new();

    let prefix_corners: &[(&str, &[u8])] = &[
        ("movzx_w16_w16_66", &[0x66, 0x0f, 0xb7, 0xc1]),
        ("movzx_w16_w16_66_mem", &[0x66, 0x0f, 0xb7, 0x01]),
        ("movzx_w16_w64_66_rexw", &[0x66, 0x48, 0x0f, 0xb7, 0xc1]),
        ("movsx_w16_w16_66", &[0x66, 0x0f, 0xbf, 0xc1]),
        ("movsx_w16_w16_66_mem", &[0x66, 0x0f, 0xbf, 0x01]),
        ("movsx_w16_w64_66_rexw", &[0x66, 0x48, 0x0f, 0xbf, 0xc1]),
        ("bswap_w16_66", &[0x66, 0x0f, 0xc8]),
        ("bswap_w16_66_r15w", &[0x66, 0x41, 0x0f, 0xcf]),
        ("bswap_w64_66_rexw", &[0x66, 0x48, 0x0f, 0xc8]),
        ("jcc_near_66", &[0x66, 0x0f, 0x84, 0, 0, 0, 0]),
        ("jcc_near_66_jne", &[0x66, 0x0f, 0x85, 2, 0, 0, 0]),
        ("jmp_short_66", &[0x66, 0xeb, 0]),
        ("jcc_short_66", &[0x66, 0x74, 0]),
        ("ret_66_retw", &[0x66, 0xc3]),
        ("ret_48", &[0x48, 0xc3]),
        ("call_66_rel32", &[0x66, 0xe8, 0, 0, 0, 0]),
        ("jmp_66_rel32", &[0x66, 0xe9, 0, 0, 0, 0]),
        ("leave_66", &[0x66, 0xc9]),
        ("iret_66", &[0x66, 0xcf]),
        ("iret_no_rexw", &[0xcf]),
        ("hlt_66", &[0x66, 0xf4]),
        ("cli_66", &[0x66, 0xfa]),
        ("sti_66", &[0x66, 0xfb]),
        ("push_66_rax", &[0x66, 0x50]),
        ("pop_66_rax", &[0x66, 0x58]),
        ("push_66_imm8", &[0x66, 0x6a, 0x7f]),
        ("push_66_imm32", &[0x66, 0x68, 1, 2, 3, 4]),
        ("movsxd_no_rexw", &[0x63, 0xc1]),
        ("movsxd_66_no_rexw", &[0x66, 0x63, 0xc1]),
        ("movsxd_66_rexw", &[0x66, 0x48, 0x63, 0xc1]),
        ("rex_before_66_mov", &[0x48, 0x66, 0x89, 0xd0]),
        ("66_before_rex_mov", &[0x66, 0x48, 0x89, 0xd0]),
        ("rex_before_f3_movs", &[0x48, 0xf3, 0xa5]),
        ("f3_before_rex_movs", &[0xf3, 0x48, 0xa5]),
        ("66_f3_rexw_movs", &[0x66, 0xf3, 0x48, 0xa5]),
        ("f3_66_rexw_movs", &[0xf3, 0x66, 0x48, 0xa5]),
        ("f3_66_movsw", &[0xf3, 0x66, 0xa5]),
        ("f3_41_90_pause_rexb", &[0xf3, 0x41, 0x90]),
        ("f3_48_90_pause_rexw", &[0xf3, 0x48, 0x90]),
        ("f3_66_90_pause_66", &[0xf3, 0x66, 0x90]),
        ("f3_endbr64", &[0xf3, 0x0f, 0x1e, 0xfa]),
        ("f3_66_endbr64", &[0xf3, 0x66, 0x0f, 0x1e, 0xfa]),
        ("66_endbr64", &[0x66, 0x0f, 0x1e, 0xfa]),
        ("f3_48_endbr64", &[0xf3, 0x48, 0x0f, 0x1e, 0xfa]),
        ("f3_41_endbr64", &[0xf3, 0x41, 0x0f, 0x1e, 0xfa]),
        ("rex_lfence", &[0x40, 0x0f, 0xae, 0xe8]),
        ("f3_lfence", &[0xf3, 0x0f, 0xae, 0xe8]),
        ("66_lfence", &[0x66, 0x0f, 0xae, 0xe8]),
        ("f3_bsf_tzcnt", &[0xf3, 0x0f, 0xbc, 0xc1]),
        ("f3_bsr_lzcnt", &[0xf3, 0x0f, 0xbd, 0xc1]),
        ("bsf", &[0x0f, 0xbc, 0xc1]),
        ("bsr", &[0x0f, 0xbd, 0xc1]),
        ("66_rdtsc", &[0x66, 0x0f, 0x31]),
        ("66_cpuid", &[0x66, 0x0f, 0xa2]),
        ("66_rdrand", &[0x66, 0x0f, 0xc7, 0xf0]),
        ("66_rdseed", &[0x66, 0x0f, 0xc7, 0xf8]),
        ("f3_rdrand", &[0xf3, 0x0f, 0xc7, 0xf0]),
        ("66_xchg_ax_ax", &[0x66, 0x90]),
        ("66_48_xchg_rax_rax", &[0x66, 0x48, 0x90]),
        ("48_xchg_rax_rax", &[0x48, 0x90]),
        ("mul_w8_ah_fail", &[0xf6, 0xe4]),
        ("imul_w8_ah_fail", &[0xf6, 0xec]),
        ("div_w8_ah_fail", &[0xf6, 0xf4]),
        ("idiv_w8_ah_fail", &[0xf6, 0xfc]),
        ("mul_w8_spl_ok", &[0x40, 0xf6, 0xe4]),
        ("div_w8_spl_ok", &[0x40, 0xf6, 0xf4]),
        ("66_48_in_eax_dx_fail", &[0x66, 0x48, 0xed]),
        ("66_48_out_dx_eax_fail", &[0x66, 0x48, 0xef]),
        ("66_48_out_80_eax_fail", &[0x66, 0x48, 0xe7, 0x80]),
        ("41_xchg_r8d_eax", &[0x41, 0x90]),
        ("49_xchg_r8_rax", &[0x49, 0x90]),
        ("66_41_xchg_r8w_ax", &[0x66, 0x41, 0x90]),
        ("66_48_in_eax_80", &[0x66, 0x48, 0xe5, 0x80]),
        ("66_in_ax_80", &[0x66, 0xe5, 0x80]),
        ("48_in_eax_80", &[0x48, 0xe5, 0x80]),
        ("66_48_cdqe", &[0x66, 0x48, 0x98]),
        ("66_48_cqo", &[0x66, 0x48, 0x99]),
        (
            "sib_disp32_no_base",
            &[0x8b, 0x04, 0x25, 0x10, 0x20, 0x30, 0x40],
        ),
        (
            "sib_disp32_idx2",
            &[0x8b, 0x04, 0x45, 0x10, 0x20, 0x30, 0x40],
        ),
        (
            "sib_disp32_rexb_r13",
            &[0x41, 0x8b, 0x04, 0x25, 0x10, 0x20, 0x30, 0x40],
        ),
        ("sib_idx_r12_rexx", &[0x42, 0x8b, 0x04, 0x60]),
        ("sib_idx_rsp_none", &[0x8b, 0x04, 0x60]),
        ("rip_rel_load", &[0x8b, 0x05, 0xf0, 0xff, 0xff, 0xff]),
        ("rip_rel_rexb_still_rip", &[0x41, 0x8b, 0x05, 4, 0, 0, 0]),
        ("lock_bt_mem_should_fail", &[0xf0, 0x0f, 0xba, 0x21, 0x01]),
        ("lock_bts_mem", &[0xf0, 0x0f, 0xba, 0x29, 0x01]),
        ("lock_add_reg_should_fail", &[0xf0, 0x01, 0xc8]),
        ("lock_cmp_mem_should_fail", &[0xf0, 0x39, 0x01]),
        ("lock_neg_mem", &[0xf0, 0x48, 0xf7, 0x19]),
        ("lock_xchg_reg_should_fail", &[0xf0, 0x87, 0xc1]),
        ("lock_xchg_mem", &[0xf0, 0x87, 0x01]),
        ("66_86_xchg_w8", &[0x66, 0x86, 0xc4]),
        ("66_88_mov_w8", &[0x66, 0x88, 0xc4]),
        ("66_0f_b6_movzx_w16_w8_ah", &[0x66, 0x0f, 0xb6, 0xc4]),
        (
            "66_40_0f_b6_movzx_w16_w8_spl",
            &[0x66, 0x40, 0x0f, 0xb6, 0xc4],
        ),
        ("66_0f_be_movsx_w16_w8_dh", &[0x66, 0x0f, 0xbe, 0xc6]),
        (
            "66_40_0f_be_movsx_w16_w8_sil",
            &[0x66, 0x40, 0x0f, 0xbe, 0xc6],
        ),
        ("mov_r8_imm8_no_rex_ah", &[0xb4, 0x42]),
        ("mov_r8_imm8_rex_spl", &[0x40, 0xb4, 0x42]),
        ("mov_r8_imm8_rexb_r12b", &[0x41, 0xb4, 0x42]),
        (
            "mov_r64_imm64_abs",
            &[0x48, 0xb8, 1, 2, 3, 4, 5, 6, 7, 0x80],
        ),
        ("alu_83_sext_neg1", &[0x48, 0x83, 0xc0, 0xff]),
        ("alu_83_sext_neg128", &[0x48, 0x83, 0xe8, 0x80]),
        ("imul_6b_sext_neg1", &[0x48, 0x6b, 0xc1, 0xff]),
        ("imul_6b_sext_neg128_w16", &[0x66, 0x6b, 0xc1, 0x80]),
        (
            "prefix_limit_14_plus_nop",
            &[
                0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
                0x90,
            ],
        ),
        ("prefix_limit_15_plus_nop", &[0x66; 15]),
        (
            "cs_ds_es_ss_66_rexw_mov",
            &[0x2e, 0x3e, 0x66, 0x48, 0x89, 0xd0],
        ),
        ("multi_rex_40_48_mov", &[0x40, 0x48, 0x89, 0xd0]),
        ("ud2_66", &[0x66, 0x0f, 0x0b]),
        ("ud2_48", &[0x48, 0x0f, 0x0b]),
        ("sal_undoc_d0_ext6", &[0xd0, 0xf0]),
        ("rcl_d0_ext2", &[0xd0, 0xd0]),
        ("rcr_d0_ext3", &[0xd0, 0xd8]),
        ("test_f6_ext1", &[0xf6, 0xc8, 0x55]),
        ("test_f7_ext1_w64", &[0x48, 0xf7, 0xc8, 1, 0, 0, 0x80]),
        ("lea_w16_should_fail", &[0x66, 0x8d, 0x01]),
        ("lea_reg_should_fail", &[0x48, 0x8d, 0xc1]),
        ("66_48_lea_w64", &[0x66, 0x48, 0x8d, 0x44, 0x85, 0]),
        ("66_40_setcc_spl", &[0x66, 0x40, 0x0f, 0x94, 0xc4]),
        ("setcc_ah", &[0x0f, 0x94, 0xc4]),
        ("nop_0f_1f_sib_disp32", &[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]),
        ("nop_66_0f_1f_sib_disp8", &[0x66, 0x0f, 0x1f, 0x44, 0, 0]),
        ("nop_0f_1f_ext1_fail", &[0x0f, 0x1f, 0x08]),
        ("addr32_mov_mem_fail", &[0x67, 0x8b, 0x00]),
        ("addr32_rip_rel_fail", &[0x67, 0x8b, 0x05, 0, 0, 0, 0]),
        ("addr32_lea_fail", &[0x67, 0x48, 0x8d, 0x04, 0x48]),
        ("addr32_vmovdqu_fail", &[0x67, 0xc5, 0xfe, 0x6f, 0x00]),
        ("addr32_rep_movsb_fail", &[0x67, 0xf3, 0xa4]),
        ("addr32_endbr64_fail", &[0x67, 0xf3, 0x0f, 0x1e, 0xfa]),
        ("mulx_64_rr", &[0xc4, 0xe2, 0xf3, 0xf6, 0xc1]),
        ("mulx_32_rr", &[0xc4, 0xe2, 0x73, 0xf6, 0xc1]),
        ("mulx_64_mem", &[0xc4, 0xe2, 0xf3, 0xf6, 0x01]),
        ("mulx_r8_r15_r12", &[0xc4, 0x42, 0x83, 0xf6, 0xc4]),
        ("mulx_l1_fail", &[0xc4, 0xe2, 0xf7, 0xf6, 0xc1]),
        ("adcx_32", &[0x66, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adcx_64", &[0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adcx_64_r15_r12", &[0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xfc]),
        ("adox_32", &[0xf3, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adox_64", &[0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adox_64_r14_r13", &[0xf3, 0x4d, 0x0f, 0x38, 0xf6, 0xf5]),
        (
            "adx_both_66_f3_fail",
            &[0x66, 0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc1],
        ),
        ("adx_no_prefix_fail", &[0x48, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adx_f2_fail", &[0xf2, 0x48, 0x0f, 0x38, 0xf6, 0xc1]),
        ("0f38_pshufb_nonvex_fail", &[0x66, 0x0f, 0x38, 0x00, 0xc1]),
        ("0f38_aesenc_nonvex_fail", &[0x66, 0x0f, 0x38, 0xdc, 0xc1]),
        ("0f38_pmulld_nonvex_fail", &[0x66, 0x0f, 0x38, 0x40, 0xc1]),
        (
            "0f3a_pclmulqdq_nonvex_fail",
            &[0x66, 0x0f, 0x3a, 0x44, 0xc1, 0x00],
        ),
        (
            "0f3a_palignr_nonvex_fail",
            &[0x66, 0x0f, 0x3a, 0x0f, 0xc1, 0x04],
        ),
        (
            "0f3a_pextrd_nonvex_fail",
            &[0x66, 0x0f, 0x3a, 0x16, 0xc8, 0x01],
        ),
        (
            "0f3a_aeskeygen_nonvex_fail",
            &[0x66, 0x0f, 0x3a, 0xdf, 0xc1, 0x01],
        ),
        ("pxor_sse_rr", &[0x66, 0x0f, 0xef, 0xc1]),
        ("pxor_sse_r15_r8", &[0x66, 0x45, 0x0f, 0xef, 0xf8]),
        ("pxor_sse_mem_fail", &[0x66, 0x0f, 0xef, 0x01]),
        ("pxor_mmx_no66_fail", &[0x0f, 0xef, 0xc1]),
        ("pxor_f3_fail", &[0xf3, 0x0f, 0xef, 0xc1]),
        ("pxor_f2_fail", &[0xf2, 0x0f, 0xef, 0xc1]),
        ("vzeroupper", &[0xc5, 0xf8, 0x77]),
        ("vzeroall", &[0xc5, 0xfc, 0x77]),
        ("vpxor_128_c5", &[0xc5, 0xf9, 0xef, 0xc1]),
        ("vpxor_256_c5", &[0xc5, 0xfd, 0xef, 0xc1]),
        ("vpxor_256_c4_r15", &[0xc4, 0x41, 0x05, 0xef, 0xff]),
        ("vmovdqa_128_ld", &[0xc5, 0xf9, 0x6f, 0x00]),
        ("vmovdqa_256_st", &[0xc5, 0xfd, 0x7f, 0x00]),
        ("vmovdqu_128_ld", &[0xc5, 0xfa, 0x6f, 0x00]),
        ("vmovdqu_256_st", &[0xc5, 0xfe, 0x7f, 0x00]),
        ("vmovd_to_xmm", &[0xc5, 0xf9, 0x6e, 0xc1]),
        ("vmovq_to_xmm_w1", &[0xc4, 0xe1, 0xf9, 0x6e, 0xc1]),
        ("vmovq_from_xmm_d6", &[0xc5, 0xf9, 0xd6, 0x00]),
        ("vmovq_to_xmm_f3_7e", &[0xc5, 0xfa, 0x7e, 0x00]),
        ("vpshufd_256", &[0xc5, 0xfd, 0x70, 0xc1, 0x1b]),
        ("vpshuflw_128", &[0xc5, 0xfb, 0x70, 0xc1, 0x4e]),
        ("vpshufhw_256", &[0xc5, 0xfe, 0x70, 0xc1, 0xb1]),
        ("vpslld_imm_256", &[0xc5, 0xf5, 0x72, 0xf1, 0x07]),
        ("vpsrldq_imm_128", &[0xc5, 0xf1, 0x73, 0xd9, 0x04]),
        ("vpslldq_imm_256", &[0xc5, 0xf5, 0x73, 0xf9, 0x03]),
        ("vpshufb_256", &[0xc4, 0xe2, 0x75, 0x00, 0xc2]),
        ("vpermd_256", &[0xc4, 0xe2, 0x75, 0x36, 0xc2]),
        ("vpermd_128_fail", &[0xc4, 0xe2, 0x71, 0x36, 0xc2]),
        ("vpbroadcastb_256", &[0xc4, 0xe2, 0x7d, 0x78, 0xc1]),
        ("vpbroadcastq_128", &[0xc4, 0xe2, 0x79, 0x59, 0xc1]),
        ("vbroadcasti128", &[0xc4, 0xe2, 0x7d, 0x5a, 0x00]),
        ("vaesenc_128", &[0xc4, 0xe2, 0x71, 0xdc, 0xc2]),
        ("vaesenclast_128", &[0xc4, 0xe2, 0x71, 0xdd, 0xc2]),
        ("vaeskeygenassist", &[0xc4, 0xe3, 0x79, 0xdf, 0xc1, 0x01]),
        ("vpclmulqdq_00", &[0xc4, 0xe3, 0x71, 0x44, 0xc2, 0x00]),
        ("vpclmulqdq_11", &[0xc4, 0xe3, 0x71, 0x44, 0xc2, 0x11]),
        ("vpalignr_256", &[0xc4, 0xe3, 0x75, 0x0f, 0xc2, 0x04]),
        ("vinserti128_1", &[0xc4, 0xe3, 0x75, 0x38, 0xc2, 0x01]),
        ("vextracti128_1", &[0xc4, 0xe3, 0x7d, 0x39, 0xc1, 0x01]),
        ("vperm2i128", &[0xc4, 0xe3, 0x75, 0x46, 0xc2, 0x31]),
        ("vpermq", &[0xc4, 0xe3, 0xfd, 0x00, 0xc1, 0xe4]),
        ("vpblendd_256", &[0xc4, 0xe3, 0x75, 0x02, 0xc2, 0x55]),
        ("vpblendw_128", &[0xc4, 0xe3, 0x71, 0x0e, 0xc2, 0xaa]),
        ("vex2_with_66_fail", &[0x66, 0xc5, 0xfd, 0xef, 0xc1]),
        ("vex2_with_f2_fail", &[0xf2, 0xc5, 0xfd, 0xef, 0xc1]),
        ("vex2_with_f3_fail", &[0xf3, 0xc5, 0xfd, 0xef, 0xc1]),
        ("vex2_with_lock_fail", &[0xf0, 0xc5, 0xfd, 0xef, 0xc1]),
        ("vex2_with_rex_fail", &[0x48, 0xc5, 0xfd, 0xef, 0xc1]),
        ("vex3_with_66_fail", &[0x66, 0xc4, 0xe2, 0x75, 0x00, 0xc2]),
        ("vex3_with_f2_fail", &[0xf2, 0xc4, 0xe2, 0x75, 0x00, 0xc2]),
        ("vex3_with_f3_fail", &[0xf3, 0xc4, 0xe2, 0x75, 0x00, 0xc2]),
        ("vex3_with_lock_fail", &[0xf0, 0xc4, 0xe2, 0x75, 0x00, 0xc2]),
        ("vex3_with_rex_fail", &[0x48, 0xc4, 0xe2, 0x75, 0x00, 0xc2]),
        ("vex3_bad_map0_fail", &[0xc4, 0xe0, 0x75, 0xef, 0xc2]),
        ("vex3_bad_map4_fail", &[0xc4, 0xe4, 0x75, 0xef, 0xc2]),
    ];
    for &(name, bs) in prefix_corners {
        cases.push((name.to_string(), bs.to_vec()));
    }

    let vex_map1_ops: &[u8] = &[
        0x60, 0x61, 0x62, 0x65, 0x68, 0x69, 0x6a, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73,
        0x74, 0x75, 0x76, 0x77, 0x7e, 0x7f, 0xd4, 0xd5, 0xd6, 0xdb, 0xdf, 0xe4, 0xe5, 0xeb, 0xef,
        0xf4, 0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe,
    ];
    let vex_map2_ops: &[u8] = &[0x00, 0x36, 0x58, 0x59, 0x5a, 0x78, 0x79, 0xdc, 0xdd, 0xf6];
    let vex_map3_ops: &[u8] = &[0x00, 0x02, 0x0e, 0x0f, 0x16, 0x38, 0x39, 0x44, 0x46, 0xdf];
    let edge_modrms: &[u8] = &[
        0x00, 0x04, 0x05, 0x07, 0x24, 0x25, 0x44, 0x45, 0xc0, 0xc1, 0xc2, 0xc4, 0xc5, 0xd1, 0xd9,
        0xe1, 0xf1, 0xf8, 0xf9, 0xff,
    ];
    let edge_sibs: &[u8] = &[
        0x00, 0x20, 0x24, 0x25, 0x45, 0x60, 0x65, 0x85, 0xc5, 0xe4, 0xfd,
    ];
    let illegal_vex_pfxs: &[u8] = &[0x66, 0xf2, 0xf3, 0xf0, 0x48, 0x67];

    for (i, &op) in vex_map1_ops.iter().enumerate() {
        for l in [0u8, 1u8] {
            for pp in [0u8, 1, 2, 3] {
                let r = (i as u8) & 1;
                let vvvv = ((i as u8) * 3 + l + pp) & 0x0f;
                let b1 = ((!r & 1) << 7) | ((!vvvv & 0x0f) << 3) | ((l & 1) << 2) | pp;
                let modrm = edge_modrms[(i + pp as usize + l as usize) % edge_modrms.len()];
                let mut bs = vec![0xc5, b1, op, modrm];
                if (modrm & 0xc0) != 0xc0 && (modrm & 7) == 4 {
                    bs.push(edge_sibs[i % edge_sibs.len()]);
                }
                bs.extend_from_slice(&[0x04, 0, 0, 0, 0]);
                bs.truncate(15);
                cases.push((format!("vex2_op{op:02x}_l{l}_p{pp}"), bs));
            }
        }
    }
    for (map, ops) in [
        (1u8, vex_map1_ops),
        (2u8, vex_map2_ops),
        (3u8, vex_map3_ops),
    ] {
        for (i, &op) in ops.iter().enumerate() {
            for w in [0u8, 1u8] {
                for l in [0u8, 1u8] {
                    let r = (i as u8) & 1;
                    let x = ((i as u8) >> 1) & 1;
                    let b = ((i as u8) >> 2) & 1;
                    let pp = if op == 0xf6 && map == 2 { 3 } else { 1 };
                    let vvvv = if op == 0xdf || op == 0x39 || (op == 0x00 && map == 3) {
                        0
                    } else {
                        ((i as u8) + w + l) & 0x0f
                    };
                    let b1 = ((!r & 1) << 7) | ((!x & 1) << 6) | ((!b & 1) << 5) | map;
                    let b2 = (w << 7) | ((!vvvv & 0x0f) << 3) | (l << 2) | pp;
                    let modrm = edge_modrms[(i * 3 + w as usize + l as usize) % edge_modrms.len()];
                    let mut bs = vec![0xc4, b1, b2, op, modrm];
                    if (modrm & 0xc0) != 0xc0 && (modrm & 7) == 4 {
                        bs.push(edge_sibs[(i + w as usize) % edge_sibs.len()]);
                    }
                    bs.extend_from_slice(&[0x11, 0, 0, 0, 0]);
                    bs.truncate(15);
                    cases.push((format!("vex3_m{map}_op{op:02x}_w{w}_l{l}"), bs));
                }
            }
        }
    }
    for &p in illegal_vex_pfxs {
        cases.push((
            format!("pfx_{p:02x}_vex2_vpxor"),
            vec![p, 0xc5, 0xfd, 0xef, 0xc1],
        ));
        cases.push((
            format!("pfx_{p:02x}_vex3_mulx"),
            vec![p, 0xc4, 0xe2, 0xf3, 0xf6, 0xc1],
        ));
        cases.push((
            format!("pfx_{p:02x}_vex3_vpshufb"),
            vec![p, 0xc4, 0xe2, 0x75, 0x00, 0xc2],
        ));
        cases.push((
            format!("pfx_{p:02x}_vex3_vpclmul"),
            vec![p, 0xc4, 0xe3, 0x71, 0x44, 0xc2, 0x00],
        ));
    }
    for &op in &[0x00u8, 0x17, 0x28, 0x29, 0x38, 0x39, 0x40, 0xdc, 0xdd, 0xf6] {
        for (pn, pfx) in [
            ("none", &[][..]),
            ("66", &[0x66][..]),
            ("f3", &[0xf3][..]),
            ("f2", &[0xf2][..]),
            ("66f3", &[0x66, 0xf3][..]),
            ("66rexw", &[0x66, 0x48][..]),
            ("f3rexw", &[0xf3, 0x48][..]),
            ("66rexrxb", &[0x66, 0x4f][..]),
        ] {
            let mut bs = pfx.to_vec();
            bs.extend_from_slice(&[0x0f, 0x38, op, 0xc1]);
            cases.push((format!("0f38_{pn}_{op:02x}"), bs));
        }
    }
    for &op in &[0x08u8, 0x0e, 0x0f, 0x14, 0x15, 0x16, 0x20, 0x22, 0x44, 0xdf] {
        for (pn, pfx) in [
            ("none", &[][..]),
            ("66", &[0x66][..]),
            ("66rexw", &[0x66, 0x48][..]),
        ] {
            let mut bs = pfx.to_vec();
            bs.extend_from_slice(&[0x0f, 0x3a, op, 0xc1, 0x01]);
            cases.push((format!("0f3a_{pn}_{op:02x}"), bs));
        }
    }
    for rex in [
        None,
        Some(0x40u8),
        Some(0x41),
        Some(0x44),
        Some(0x45),
        Some(0x48),
    ] {
        for modrm in [0xc0u8, 0xc1, 0xf8, 0xff, 0x00, 0x07] {
            let mut bs = vec![0x66];
            if let Some(r) = rex {
                bs.push(r);
            }
            bs.extend_from_slice(&[0x0f, 0xef, modrm]);
            cases.push((format!("pxor_rex{rex:?}_{modrm:02x}"), bs));
        }
    }

    let one_byte_ops: &[u8] = &[
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x10, 0x11, 0x12,
        0x13, 0x14, 0x15, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25,
        0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x38, 0x39, 0x3a,
        0x3b, 0x3c, 0x3d, 0x50, 0x54, 0x57, 0x58, 0x5c, 0x5f, 0x63, 0x68, 0x69, 0x6a, 0x6b, 0x70,
        0x74, 0x7f, 0x80, 0x81, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8d, 0x90,
        0x91, 0x97, 0x98, 0x99, 0xa4, 0xa5, 0xa8, 0xa9, 0xaa, 0xab, 0xb0, 0xb4, 0xb7, 0xb8, 0xbc,
        0xbf, 0xc0, 0xc1, 0xc3, 0xc6, 0xc7, 0xc9, 0xcf, 0xd0, 0xd1, 0xd2, 0xd3, 0xe4, 0xe5, 0xe6,
        0xe7, 0xe8, 0xe9, 0xeb, 0xec, 0xed, 0xee, 0xef, 0xf4, 0xf6, 0xf7, 0xfa, 0xfb, 0xfc, 0xfd,
        0xfe, 0xff,
    ];
    let two_byte_ops: &[u8] = &[
        0x0b, 0x1e, 0x1f, 0x31, 0x38, 0x3a, 0x40, 0x44, 0x4f, 0x80, 0x84, 0x8f, 0x90, 0x94, 0x9f,
        0xa2, 0xa3, 0xa4, 0xa5, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0, 0xb1, 0xb6, 0xb7, 0xba, 0xbc,
        0xbd, 0xbe, 0xbf, 0xc0, 0xc1, 0xc7, 0xc8, 0xcc, 0xcf, 0xef,
    ];
    let prefixes: &[u8] = &[0x66, 0x67, 0xf0, 0xf2, 0xf3, 0x2e, 0x3e];
    let structured_count = (num_random * 3) / 4;
    for i in 0..structured_count {
        let mut bs = Vec::with_capacity(15);
        if i % 5 == 0 {
            if (rng.next_u64() & 3) == 0 {
                bs.push(prefixes[(rng.next_u64() as usize) % prefixes.len()]);
            }
            if (rng.next_u64() & 1) == 0 {
                bs.push(0xc5);
                bs.push(rng.next_u64() as u8);
                bs.push(vex_map1_ops[(rng.next_u64() as usize) % vex_map1_ops.len()]);
            } else {
                let map = (rng.next_u64() % 4) as u8;
                let rxb = (rng.next_u64() as u8 & 0x07) << 5;
                bs.push(0xc4);
                bs.push(rxb | map);
                bs.push(rng.next_u64() as u8);
                let op = match map {
                    1 => vex_map1_ops[(rng.next_u64() as usize) % vex_map1_ops.len()],
                    2 => vex_map2_ops[(rng.next_u64() as usize) % vex_map2_ops.len()],
                    _ => vex_map3_ops[(rng.next_u64() as usize) % vex_map3_ops.len()],
                };
                bs.push(op);
            }
        } else {
            let np = (rng.next_u64() % 4) as usize;
            if (rng.next_u64() & 7) == 0 && np > 0 {
                bs.push(0x40 | (rng.next_u64() as u8 & 0x0f));
            }
            for _ in 0..np {
                bs.push(prefixes[(rng.next_u64() as usize) % prefixes.len()]);
            }
            if (rng.next_u64() & 1) == 0 && bs.len() < 14 {
                bs.push(0x40 | (rng.next_u64() as u8 & 0x0f));
            }
            if (rng.next_u64() & 1) == 0 {
                bs.push(0x0f);
                bs.push(two_byte_ops[(rng.next_u64() as usize) % two_byte_ops.len()]);
            } else {
                bs.push(one_byte_ops[(rng.next_u64() as usize) % one_byte_ops.len()]);
            }
        }
        if (rng.next_u64() & 1) == 0 {
            bs.push(edge_modrms[(rng.next_u64() as usize) % edge_modrms.len()]);
        } else {
            bs.push(rng.next_u64() as u8);
        }
        if (rng.next_u64() & 1) == 0 {
            bs.push(edge_sibs[(rng.next_u64() as usize) % edge_sibs.len()]);
        }
        while bs.len() < 15 {
            bs.push(rng.next_u64() as u8);
        }
        bs.truncate(15);
        cases.push((format!("struct_{i}"), bs));
    }

    for i in 0..(num_random - structured_count) {
        let mut bs = vec![0u8; 15];
        for chunk in bs.chunks_mut(8) {
            let w = rng.next_u64().to_le_bytes();
            let n = chunk.len();
            chunk.copy_from_slice(&w[..n]);
        }
        cases.push((format!("noise_{i}"), bs));
    }
    cases
}

pub fn verify_decoder_fuzz_against_iced(num_random: usize, seed: u64) -> Result<DecoderFuzzStats> {
    let cases = build_decoder_fuzz_cases(num_random, seed);
    let mut accepted_cases = 0usize;
    let mut rejected_cases = 0usize;
    let mut failures: Vec<String> = Vec::new();
    let mut seen_kinds: BTreeSet<String> = BTreeSet::new();

    for (idx, (name, bs)) in cases.iter().enumerate() {
        let rip = 0x1000u64 + (idx as u64) * 32;
        let decoded = decode_x86_64(bs, 0, rip);
        match decoded {
            None => rejected_cases += 1,
            Some((inst, dec_len)) => {
                accepted_cases += 1;
                if dec_len == 0 || dec_len > 15 || dec_len > bs.len() {
                    failures.push(format!("{name}: invalid length {dec_len} for {bs:02x?}"));
                    continue;
                }
                if decode_x86_64(&bs[..dec_len], 0, rip) != Some((inst, dec_len)) {
                    failures.push(format!(
                        "{name}: exact-slice re-decode mismatch for {:02x?} (len={dec_len})",
                        &bs[..dec_len]
                    ));
                    continue;
                }
                let mut d = Decoder::with_ip(64, bs, rip, DecoderOptions::NONE);
                let ref_inst_obj = d.decode();
                let raw_ref = &bs[..ref_inst_obj.len().min(bs.len())];
                let desc = format!("{:?}", ref_inst_obj.code());
                let cmp = match translate_iced_inst(&ref_inst_obj, raw_ref) {
                    Ok(ref_inst) => {
                        compare_decoded_entry(rip, ref_inst_obj.len(), &desc, &ref_inst, decoded)
                    }
                    Err(e) => Err(format!(
                        "translate_iced_inst failed on `{desc}` ({:02x?}): {e}",
                        &bs[..dec_len]
                    )),
                };
                if let Err(err) = cmp {
                    let key = format!("{desc}|{}", err.split(':').nth(1).unwrap_or(""));
                    if seen_kinds.insert(key) || failures.len() < 40 {
                        failures.push(format!(
                            "{name} bytes={:02x?} iced=`{desc}`: {err}",
                            &bs[..dec_len]
                        ));
                    }
                }
            }
        }
    }

    if !failures.is_empty() {
        let mut msg = format!(
            "decoder differential fuzz against iced-x86 found {} discrepancy(ies) across {} cases ({accepted_cases} accepted, {rejected_cases} rejected):\n",
            failures.len(),
            cases.len()
        );
        for f in failures.iter().take(40) {
            msg.push_str("  - ");
            msg.push_str(f);
            msg.push('\n');
        }
        return Err(msg);
    }

    let stats = DecoderFuzzStats {
        total_cases: cases.len(),
        accepted_cases,
        rejected_cases,
    };
    eprintln!(
        "xtask: PASS: decoder differential fuzz against `iced-x86` verified {} cases ({} accepted, {} rejected, 0 silent mis-decodes)",
        stats.total_cases, stats.accepted_cases, stats.rejected_cases,
    );
    Ok(stats)
}

#[derive(Clone, Copy, Debug)]
enum RegInit {
    Val(u64),
    ScratchPtr(u64),
}

#[derive(Clone, Debug)]
struct SemTestCase {
    name: String,
    inst_bytes: Vec<u8>,
    regs: [RegInit; 16],
    flags: ArchFlags,
    scratch: [u8; 64],
}

#[derive(Clone, Debug)]
struct ConcreteSnap {
    regs: [u64; 16],
    flags: ArchFlags,
    scratch: [u8; 64],
}

fn pack_arch_flags(f: ArchFlags) -> u64 {
    let mut r = 0x2u64;
    if f.cf {
        r |= 1 << 0;
    }
    if f.pf {
        r |= 1 << 2;
    }
    if f.af {
        r |= 1 << 4;
    }
    if f.zf {
        r |= 1 << 6;
    }
    if f.sf {
        r |= 1 << 7;
    }
    if f.df {
        r |= 1 << 10;
    }
    if f.of {
        r |= 1 << 11;
    }
    r
}

fn unpack_arch_flags(rflags: u64) -> ArchFlags {
    ArchFlags {
        cf: (rflags & (1 << 0)) != 0,
        pf: (rflags & (1 << 2)) != 0,
        af: (rflags & (1 << 4)) != 0,
        zf: (rflags & (1 << 6)) != 0,
        sf: (rflags & (1 << 7)) != 0,
        of: (rflags & (1 << 11)) != 0,
        df: (rflags & (1 << 10)) != 0,
    }
}

fn step_inst_ct_supports(inst: X86Inst) -> bool {
    !matches!(
        inst,
        X86Inst::Xchg { .. }
            | X86Inst::Xadd { .. }
            | X86Inst::Cmpxchg { .. }
            | X86Inst::PortIn { .. }
            | X86Inst::PortOut { .. }
            | X86Inst::Rdrand { .. }
            | X86Inst::Rdseed { .. }
            | X86Inst::Cpuid
            | X86Inst::Rdtsc
            | X86Inst::Cli
            | X86Inst::Sti
            | X86Inst::Hlt
            | X86Inst::Iretq
            | X86Inst::Ud2
    )
}

/// Returns the Intel-SDM-defined flag mask for `inst` given pre-state `pre`:
/// `true` means the flag is architecturally defined (MUST be `SecBit::Public` in the model
/// and match hardware exactly); `false` means the flag is Intel-SDM-UNDEFINED and may differ.
fn sdm_defined_flag_mask(inst: X86Inst, pre: &ConcreteSnap) -> ArchFlags {
    let all = ArchFlags {
        cf: true,
        pf: true,
        af: true,
        zf: true,
        sf: true,
        of: true,
        df: true,
    };
    let width_bits = |w: Width| -> u8 {
        match w {
            Width::W8 => 8,
            Width::W16 => 16,
            Width::W32 => 32,
            Width::W64 => 64,
        }
    };
    match inst {
        X86Inst::AluBin {
            bin_op: AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test,
            ..
        } => ArchFlags { af: false, ..all },
        X86Inst::Shift {
            sh_op,
            width,
            count,
            ..
        } => {
            let raw_c = match count {
                ShiftCount::Imm(c) => c,
                ShiftCount::Cl => (pre.regs[1] & 0xff) as u8,
            };
            let cnt = raw_c & if width == Width::W64 { 63 } else { 31 };
            if cnt == 0 {
                all
            } else {
                let is_logical_shift = matches!(sh_op, ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar);
                ArchFlags {
                    cf: !is_logical_shift || cnt <= width_bits(width),
                    af: !is_logical_shift, // Intel SDM Vol. 2B: ROL/ROR leave AF unaffected.
                    of: cnt == 1,
                    ..all
                }
            }
        }
        X86Inst::DoubleShift { width, count, .. } => {
            let raw_c = match count {
                ShiftCount::Imm(c) => c,
                ShiftCount::Cl => (pre.regs[1] & 0xff) as u8,
            };
            let cnt = raw_c & if width == Width::W64 { 63 } else { 31 };
            if cnt == 0 {
                all
            } else if width == Width::W16 && cnt > 16 {
                ArchFlags {
                    cf: false,
                    pf: false,
                    af: false,
                    zf: false,
                    sf: false,
                    of: false,
                    df: true,
                }
            } else {
                ArchFlags {
                    af: false,
                    of: cnt == 1,
                    ..all
                }
            }
        }
        X86Inst::BitTest { .. } => ArchFlags {
            cf: true,
            pf: false,
            af: false,
            zf: true, // Intel SDM Vol. 2A: BT/BTS leave ZF unaffected.
            sf: false,
            of: false,
            df: true,
        },
        X86Inst::Mul { .. } => ArchFlags {
            cf: true,
            pf: false,
            af: false,
            zf: false,
            sf: false,
            of: true,
            df: true,
        },
        X86Inst::Div { .. } => ArchFlags {
            cf: false,
            pf: false,
            af: false,
            zf: false,
            sf: false,
            of: false,
            df: true,
        },
        _ => all,
    }
}

/// Delegates the 10 system/atomic/I/O opcodes + ring-0 control/trap opcodes directly to
/// the Verus-verified `uws_x86_ct::concrete::verifier::eval_inst_ext_exec` (proved equivalent
/// to `eval_inst_ext_spec`).
fn eval_system_atomic_inst(
    inst: X86Inst,
    inst_len: usize,
    inst_rip: u64,
    scratch_base: u64,
    pre: &ConcreteSnap,
    hw_ext_opt: Option<&ConcreteSnap>,
    is_qemu: bool,
) -> Result<(ConcreteSnap, RelFlags, u64, [u64; 16])> {
    let pub_flags = |f: ArchFlags| RelFlags {
        cf: SecBit::Public(f.cf),
        pf: SecBit::Public(f.pf),
        af: SecBit::Public(f.af),
        zf: SecBit::Public(f.zf),
        sf: SecBit::Public(f.sf),
        of: SecBit::Public(f.of),
        df: SecBit::Public(f.df),
    };
    let mut ext = ExtStepInputExec::default_exec();
    let mut rng_buf = [0u64; 1];
    let rng_tape: &[u64] = match inst {
        X86Inst::PortIn { .. } => {
            let q = hw_ext_opt.ok_or("missing hardware oracle for PortIn")?;
            ext.port_in_val = q.regs[0] as u32;
            &[]
        }
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
            let q = hw_ext_opt.ok_or("missing hardware oracle for Rdrand/Rdseed")?;
            ext.rng_ok = q.flags.cf;
            if ext.rng_ok {
                rng_buf[0] = q.regs[dst_reg as usize] & width_mask(width);
            }
            &rng_buf
        }
        X86Inst::Cpuid => {
            let q = hw_ext_opt.ok_or("missing hardware oracle for Cpuid")?;
            // `cpuid_out` is `(eax, ebx, ecx, edx)` = `(r0, r3, r1, r2)`.
            ext.cpuid_out = (
                q.regs[0] as u32,
                q.regs[3] as u32,
                q.regs[1] as u32,
                q.regs[2] as u32,
            );
            &[]
        }
        X86Inst::Rdtsc => {
            let q = hw_ext_opt.ok_or("missing hardware oracle for Rdtsc")?;
            ext.rdtsc_val = (q.regs[0] & 0xffff_ffff) | ((q.regs[2] & 0xffff_ffff) << 32);
            &[]
        }
        _ => &[],
    };

    let mut regs_bytes = [0u8; 128];
    for (r, &val) in pre.regs.iter().enumerate() {
        regs_bytes[r * 8..r * 8 + 8].copy_from_slice(&val.to_le_bytes());
    }
    let mut mem = pre.scratch;
    let mem_perm = [3u8; 64];
    let mut state = ConcreteExecState {
        regs: regs_bytes,
        ymm: [0u8; 512],
        flags: pre.flags,
        if_flag: false,
        rip: inst_rip,
        irq_handler_rip: 0,
        mem_base: scratch_base,
        mem: &mut mem,
        mem_perm: &mem_perm,
        rng_tape,
        rng_pos: 0,
    };
    if !state.check_wf() {
        return Err(format!("ConcreteExecState::check_wf failed on {inst:?}"));
    }
    let Some(_obs) = eval_inst_ext_exec(inst, inst_len as u64, ext, &mut state) else {
        return Err(format!(
            "eval_inst_ext_exec trapped/returned None on {inst:?}"
        ));
    };

    let mut out_regs = [0u64; 16];
    for (r, slot) in out_regs.iter_mut().enumerate() {
        *slot = u64::from_le_bytes(state.regs[r * 8..r * 8 + 8].try_into().unwrap());
    }
    let reg_pub_mask = [u64::MAX; 16];
    let _ = is_qemu;

    let out_flags = state.flags;
    let out_rip = state.rip;
    Ok((
        ConcreteSnap {
            regs: out_regs,
            flags: out_flags,
            scratch: mem,
        },
        pub_flags(out_flags),
        out_rip,
        reg_pub_mask,
    ))
}

fn eval_model_on_snap(
    inst: X86Inst,
    inst_len: usize,
    inst_rip: u64,
    scratch_base: u64,
    pre: &ConcreteSnap,
    qemu_ext_opt: Option<&ConcreteSnap>,
) -> Result<(ConcreteSnap, RelFlags, u64, [u64; 16])> {
    eval_model_on_snap_mode(
        inst,
        inst_len,
        inst_rip,
        scratch_base,
        pre,
        qemu_ext_opt,
        true,
    )
}

fn eval_model_on_snap_mode(
    inst: X86Inst,
    inst_len: usize,
    inst_rip: u64,
    scratch_base: u64,
    pre: &ConcreteSnap,
    hw_ext_opt: Option<&ConcreteSnap>,
    is_qemu: bool,
) -> Result<(ConcreteSnap, RelFlags, u64, [u64; 16])> {
    let pub_flags = |f: ArchFlags| RelFlags {
        cf: SecBit::Public(f.cf),
        pf: SecBit::Public(f.pf),
        af: SecBit::Public(f.af),
        zf: SecBit::Public(f.zf),
        sf: SecBit::Public(f.sf),
        of: SecBit::Public(f.of),
        df: SecBit::Public(f.df),
    };
    if step_inst_ct_supports(inst) {
        let mut flat_regs = [SecByte::Public(0); 128];
        for r in 0..16 {
            for b in 0..8 {
                flat_regs[r * 8 + b] = SecByte::Public(((pre.regs[r] >> (b * 8)) & 0xff) as u8);
            }
        }
        let mut cpu = RelCpu {
            regs: flat_regs,
            ymm: uws_x86_ct::concrete::verifier::init_ms_x64_ymm(),
            flags: pub_flags(pre.flags),
            rip: inst_rip,
        };
        let mut stack_sec: Vec<SecByte> = pre.scratch.iter().map(|&b| SecByte::Public(b)).collect();
        let stack_perm = [3u8; 64];
        let mut arena_sec = [SecByte::Public(0); 8];
        let arena_perm = [0u8; 8];
        let cfg = MemLayout {
            rdata: &[],
            rdata_base: 0x1000,
            extra_pub: &[],
            extra_pub_base: 0,
            stack_base: scratch_base,
            stack_perm: &stack_perm,
            arena_base: scratch_base.wrapping_add(0x10000),
            arena_perm: &arena_perm,
        };
        if matches!(inst, X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }) {
            let mut steps = 0usize;
            while cpu.rip == inst_rip && steps < 64 {
                step_inst_ct_exec(
                    &mut cpu,
                    &cfg,
                    &mut stack_sec,
                    &mut arena_sec,
                    inst,
                    inst_len,
                )
                .map_err(|e| format!("step_inst_ct_exec failed on {inst:?}: {e:?}"))?;
                steps += 1;
            }
            if cpu.rip == inst_rip {
                return Err(format!(
                    "step_inst_ct_exec did not terminate within 64 steps on {inst:?}"
                ));
            }
        } else {
            step_inst_ct_exec(
                &mut cpu,
                &cfg,
                &mut stack_sec,
                &mut arena_sec,
                inst,
                inst_len,
            )
            .map_err(|e| format!("step_inst_ct_exec failed on {inst:?}: {e:?}"))?;
        }
        let mut out_regs = [0u64; 16];
        let mut reg_pub_mask = [u64::MAX; 16];
        for (r, slot) in out_regs.iter_mut().enumerate() {
            let mut val = 0u64;
            for b in 0..8 {
                match cpu.regs[r * 8 + b] {
                    SecByte::Public(byte) => val |= (byte as u64) << (b * 8),
                    SecByte::Secret => {
                        let dshift_oob = match inst {
                            X86Inst::DoubleShift {
                                width: Width::W16,
                                count,
                                ..
                            } => {
                                let raw_c = match count {
                                    ShiftCount::Imm(c) => c,
                                    ShiftCount::Cl => (pre.regs[1] & 0xff) as u8,
                                };
                                (raw_c & 31) > 16
                            }
                            _ => false,
                        };
                        if dshift_oob && b < 2 {
                            reg_pub_mask[r] &= !(0xffu64 << (b * 8));
                        } else {
                            return Err(format!(
                                "step_inst_ct_exec produced unexpected Secret reg byte on {inst:?} r{r}[{b}]"
                            ));
                        }
                    }
                    other => {
                        return Err(format!(
                            "step_inst_ct_exec produced non-public reg byte on {inst:?} r{r}[{b}]: {other:?}"
                        ));
                    }
                }
            }
            *slot = val;
        }
        let mut out_scratch = [0u8; 64];
        for (i, &sb) in stack_sec.iter().enumerate() {
            match sb {
                SecByte::Public(byte) => out_scratch[i] = byte,
                other => {
                    return Err(format!(
                        "step_inst_ct_exec produced non-public stack byte on {inst:?} scratch[{i}]: {other:?}"
                    ));
                }
            }
        }
        let bit_or_false = |sb: SecBit| match sb {
            SecBit::Public(b) => b,
            SecBit::Secret => false,
        };
        return Ok((
            ConcreteSnap {
                regs: out_regs,
                flags: ArchFlags {
                    cf: bit_or_false(cpu.flags.cf),
                    pf: bit_or_false(cpu.flags.pf),
                    af: bit_or_false(cpu.flags.af),
                    zf: bit_or_false(cpu.flags.zf),
                    sf: bit_or_false(cpu.flags.sf),
                    of: bit_or_false(cpu.flags.of),
                    df: bit_or_false(cpu.flags.df),
                },
                scratch: out_scratch,
            },
            cpu.flags,
            cpu.rip,
            reg_pub_mask,
        ));
    }
    eval_system_atomic_inst(
        inst,
        inst_len,
        inst_rip,
        scratch_base,
        pre,
        hw_ext_opt,
        is_qemu,
    )
}

#[cfg(test)]
fn compare_snap_against_qemu(
    tc_name: &str,
    model_snap: &ConcreteSnap,
    rel_flags: RelFlags,
    model_rip: u64,
    expected_rip: u64,
    qemu_snap: &ConcreteSnap,
) -> Result<()> {
    let all_def = ArchFlags {
        cf: true,
        pf: true,
        af: true,
        zf: true,
        sf: true,
        of: true,
        df: true,
    };
    compare_snap_with_sdm_mask(
        tc_name,
        model_snap,
        rel_flags,
        all_def,
        false,
        model_rip,
        expected_rip,
        qemu_snap,
    )
}

#[allow(clippy::too_many_arguments)]
fn compare_snap_with_sdm_mask(
    tc_name: &str,
    model_snap: &ConcreteSnap,
    rel_flags: RelFlags,
    sdm_defined: ArchFlags,
    strict_sdm_public: bool,
    model_rip: u64,
    expected_rip: u64,
    hw_snap: &ConcreteSnap,
) -> Result<()> {
    if model_rip != expected_rip {
        return Err(format!(
            "differential RIP mismatch on `{tc_name}`: model={model_rip:#018x}, expected={expected_rip:#018x}"
        ));
    }
    for r in 0..16 {
        if model_snap.regs[r] != hw_snap.regs[r] {
            return Err(format!(
                "differential mismatch on `{tc_name}` reg r{r}: model={:#018x}, hw={:#018x}",
                model_snap.regs[r], hw_snap.regs[r]
            ));
        }
    }
    if model_snap.scratch != hw_snap.scratch {
        return Err(format!(
            "differential scratch memory mismatch on `{tc_name}`:\n  model={:02x?}\n  hw   ={:02x?}",
            model_snap.scratch, hw_snap.scratch
        ));
    }
    for &(fname, rel_b, is_sdm_def, model_b, hw_b) in &[
        (
            "CF",
            rel_flags.cf,
            sdm_defined.cf,
            model_snap.flags.cf,
            hw_snap.flags.cf,
        ),
        (
            "PF",
            rel_flags.pf,
            sdm_defined.pf,
            model_snap.flags.pf,
            hw_snap.flags.pf,
        ),
        (
            "AF",
            rel_flags.af,
            sdm_defined.af,
            model_snap.flags.af,
            hw_snap.flags.af,
        ),
        (
            "ZF",
            rel_flags.zf,
            sdm_defined.zf,
            model_snap.flags.zf,
            hw_snap.flags.zf,
        ),
        (
            "SF",
            rel_flags.sf,
            sdm_defined.sf,
            model_snap.flags.sf,
            hw_snap.flags.sf,
        ),
        (
            "OF",
            rel_flags.of,
            sdm_defined.of,
            model_snap.flags.of,
            hw_snap.flags.of,
        ),
        (
            "DF",
            rel_flags.df,
            sdm_defined.df,
            model_snap.flags.df,
            hw_snap.flags.df,
        ),
    ] {
        if !is_sdm_def {
            continue;
        }
        match rel_b {
            SecBit::Public(pub_b) if pub_b != model_b || model_b != hw_b => {
                return Err(format!(
                    "differential defined-flag mismatch on `{tc_name}` flag {fname}: rel={pub_b}, model={model_b}, hw={hw_b}"
                ));
            }
            SecBit::Secret if strict_sdm_public => {
                return Err(format!(
                    "differential model over-tainted Intel-SDM-defined flag {fname} as Secret on `{tc_name}`"
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn build_differential_test_cases() -> Vec<SemTestCase> {
    let mut rng = SplitMix64(0x5557_535f_5034_5f36);
    let mut cases: Vec<SemTestCase> = Vec::new();

    let rand_case = |rng: &mut SplitMix64, name: String, inst_bytes: Vec<u8>| -> SemTestCase {
        let mut regs = [RegInit::Val(0); 16];
        for slot in &mut regs {
            *slot = RegInit::Val(rng.next_u64());
        }
        // Default RSP to scratch + 48 so stack remains valid.
        regs[4] = RegInit::ScratchPtr(48);
        let f_bits = rng.next_u64();
        let flags = ArchFlags {
            cf: (f_bits & 1) != 0,
            pf: (f_bits & 2) != 0,
            af: (f_bits & 4) != 0,
            zf: (f_bits & 8) != 0,
            sf: (f_bits & 16) != 0,
            of: (f_bits & 32) != 0,
            df: false,
        };
        let mut scratch = [0u8; 64];
        for chunk in scratch.as_chunks_mut::<8>().0 {
            *chunk = rng.next_u64().to_le_bytes();
        }
        SemTestCase {
            name,
            inst_bytes,
            regs,
            flags,
            scratch,
        }
    };

    // 1. Mov / Movabs / High-byte AH..BH vs SPL..DIL / Memory load & store / W32 zero-extend
    for (name, bytes, ptr_r) in [
        ("mov_w64_reg", vec![0x48, 0x89, 0xd0], None), // mov rax, rdx
        ("mov_w32_zext", vec![0x89, 0xd0], None),      // mov eax, edx
        ("mov_w16_preserve", vec![0x66, 0x89, 0xd0], None), // mov ax, dx
        ("mov_w8_ah_bl", vec![0x88, 0xdc], None),      // mov ah, bl
        ("mov_w8_spl_dil", vec![0x40, 0x88, 0xfc], None), // mov spl, dil
        ("mov_w8_r9b_al", vec![0x41, 0x88, 0xc1], None), // mov r9b, al
        (
            "movabs_r11",
            vec![0x49, 0xbb, 0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01],
            None,
        ),
        ("mov_load_qword", vec![0x48, 0x8b, 0x41, 0x08], Some(1usize)), // mov rax, [rcx+8]
        ("mov_store_dword", vec![0x89, 0x51, 0x10], Some(1usize)),      // mov [rcx+16], edx
    ] {
        for rep in 0..3 {
            let mut tc = rand_case(&mut rng, format!("{name}_{rep}"), bytes.clone());
            if let Some(r) = ptr_r {
                tc.regs[r] = RegInit::ScratchPtr(8);
            }
            cases.push(tc);
        }
    }

    // 2. Movzx / Movsx / Movsxd / Cdqe / Cqo / Lea / Bswap / Cld / Std
    for (name, bytes, ptr_r) in [
        ("movzx_w8_w32_ah", vec![0x0f, 0xb6, 0xc4], None), // movzx eax, ah
        ("movzx_w8_w64_spl", vec![0x48, 0x0f, 0xb6, 0xc4], None), // movzx rax, spl
        (
            "movzx_w16_w64_mem",
            vec![0x48, 0x0f, 0xb7, 0x41, 0x04],
            Some(1usize),
        ),
        ("movsx_w8_w64_dl", vec![0x48, 0x0f, 0xbe, 0xc2], None),
        ("movsx_w16_w32_dx", vec![0x0f, 0xbf, 0xc2], None),
        ("movsxd_w32_w64", vec![0x48, 0x63, 0xc2], None),
        ("cbw_w16", vec![0x66, 0x98], None),
        ("cwde_w32", vec![0x98], None),
        ("cdqe_w64", vec![0x48, 0x98], None),
        ("cwd_w16", vec![0x66, 0x99], None),
        ("cdq_w32", vec![0x99], None),
        ("cqo_w64", vec![0x48, 0x99], None),
        ("lea_w64_sib", vec![0x4a, 0x8d, 0x44, 0x81, 0xf0], None), // lea rax, [rcx + r8*4 - 16]
        ("lea_w32_sib", vec![0x8d, 0x44, 0x51, 0x20], None),       // lea eax, [rcx + rdx*2 + 32]
        ("bswap_w32", vec![0x0f, 0xc8], None),                     // bswap eax
        ("bswap_w64", vec![0x49, 0x0f, 0xcb], None),               // bswap r11
        ("cld", vec![0xfc], None),
        ("std", vec![0xfd], None),
    ] {
        for rep in 0..4 {
            let mut tc = rand_case(&mut rng, format!("{name}_{rep}"), bytes.clone());
            if rep == 0 {
                tc.regs[0] = RegInit::Val(0xffff_ffff_8000_ff80);
                tc.regs[2] = RegInit::Val(0x0000_0000_ffff_8080);
            }
            if let Some(r) = ptr_r {
                tc.regs[r] = RegInit::ScratchPtr(8);
            }
            cases.push(tc);
        }
    }

    // 3. AluBin: all 9 ops (`add, or, adc, sbb, and, sub, xor, cmp, test`) x widths x boundary & random
    let alu_reg_opcodes: &[(&str, u8)] = &[
        ("add", 0x01),
        ("or", 0x09),
        ("adc", 0x11),
        ("sbb", 0x19),
        ("and", 0x21),
        ("sub", 0x29),
        ("xor", 0x31),
        ("cmp", 0x39),
        ("test", 0x85),
    ];
    let boundary_pairs: &[(u64, u64)] = &[
        (0, 0),
        (0x7fff_ffff_ffff_ffff, 1),
        (0x8000_0000_0000_0000, 1),
        (0xffff_ffff_ffff_ffff, 1),
        (0x0000_0000_8000_0000, 0x0000_0000_8000_0000),
    ];
    for &(oname, op) in alu_reg_opcodes {
        // W64 (`48 op d0` -> op rax, rdx), W32 (`op d0`), W16 (`66 op d0`), W8 (`op-1 d0`)
        for (wname, bytes) in [
            ("w64", vec![0x48, op, 0xd0]),
            ("w32", vec![op, 0xd0]),
            ("w16", vec![0x66, op, 0xd0]),
            ("w8", vec![op - 1, 0xd0]),
        ] {
            for (bi, &(va, vb)) in boundary_pairs.iter().enumerate() {
                let mut tc = rand_case(&mut rng, format!("{oname}_{wname}_bnd{bi}"), bytes.clone());
                tc.regs[0] = RegInit::Val(va);
                tc.regs[2] = RegInit::Val(vb);
                tc.flags.cf = (bi & 1) != 0;
                cases.push(tc);
            }
            for rep in 0..2 {
                cases.push(rand_case(
                    &mut rng,
                    format!("{oname}_{wname}_rnd{rep}"),
                    bytes.clone(),
                ));
            }
        }
    }
    // Self-clear `xor eax, eax`, `sub rax, rax`, `cmp ecx, ecx` + `lock add QWORD PTR [rcx], rdx` + `lock or DWORD PTR [rsp], 0`
    for (name, bytes, ptr_r) in [
        ("self_xor_w32", vec![0x31, 0xc0], None),
        ("self_sub_w64", vec![0x48, 0x29, 0xc0], None),
        ("self_cmp_w32", vec![0x39, 0xc9], None),
        (
            "lock_add_mem_w64",
            vec![0xf0, 0x48, 0x01, 0x11],
            Some(1usize),
        ),
        ("lock_or_rsp_0", vec![0xf0, 0x83, 0x0c, 0x24, 0x00], None),
    ] {
        let mut tc = rand_case(&mut rng, name.into(), bytes);
        if let Some(r) = ptr_r {
            tc.regs[r] = RegInit::ScratchPtr(16);
        }
        cases.push(tc);
    }

    // 4. AluUnary (`inc, dec` via `fe/ff /0..1`, and `not, neg` via `f6/f7 /2..3`)
    for (uname, op8, opv, ext) in [
        ("inc", 0xfeu8, 0xffu8, 0u8),
        ("dec", 0xfe, 0xff, 1),
        ("not", 0xf6, 0xf7, 2),
        ("neg", 0xf6, 0xf7, 3),
    ] {
        let modrm = 0xc0 | (ext << 3); // rax / eax / ax / al
        for (wname, bytes) in [
            ("w64", vec![0x48, opv, modrm]),
            ("w32", vec![opv, modrm]),
            ("w16", vec![0x66, opv, modrm]),
            ("w8", vec![op8, modrm]),
        ] {
            for val in [0u64, 0x7f, 0x80, 0x7fff_ffff, 0x8000_0000, u64::MAX] {
                let mut tc =
                    rand_case(&mut rng, format!("{uname}_{wname}_{val:#x}"), bytes.clone());
                tc.regs[0] = RegInit::Val(val);
                cases.push(tc);
            }
        }
    }

    // 5. Shift (`rol, ror, shl, shr, sar` x Imm(0), Imm(1), Imm(7), Cl)
    for (sname, ext) in [("rol", 0u8), ("ror", 1), ("shl", 4), ("shr", 5), ("sar", 7)] {
        let modrm = 0xc0 | (ext << 3);
        for &imm in &[0u8, 1, 7, 13] {
            cases.push(rand_case(
                &mut rng,
                format!("{sname}_w64_imm{imm}"),
                vec![0x48, 0xc1, modrm, imm],
            ));
            cases.push(rand_case(
                &mut rng,
                format!("{sname}_w8_imm{imm}"),
                vec![0xc0, modrm, imm],
            ));
        }
        for cl in [0u64, 1, 5, 31, 63, 64] {
            let mut tc = rand_case(
                &mut rng,
                format!("{sname}_w64_cl{cl}"),
                vec![0x48, 0xd3, modrm],
            );
            tc.regs[1] = RegInit::Val(cl);
            cases.push(tc);
        }
    }

    // 6. DoubleShift (`shld`, `shrd` x W16, W32, W64 x Imm & Cl, cnt <= bits)
    for (dname, op2) in [("shld", 0xa4u8), ("shrd", 0xac)] {
        for &imm in &[0u8, 1, 13] {
            cases.push(rand_case(
                &mut rng,
                format!("{dname}_w64_imm{imm}"),
                vec![0x48, 0x0f, op2, 0xd0, imm], // shld/shrd rax, rdx, imm
            ));
            cases.push(rand_case(
                &mut rng,
                format!("{dname}_w32_imm{imm}"),
                vec![0x0f, op2, 0xd0, imm],
            ));
            cases.push(rand_case(
                &mut rng,
                format!("{dname}_w16_imm{imm}"),
                vec![0x66, 0x0f, op2, 0xd0, imm],
            ));
        }
        for cl in [0u64, 1, 19] {
            let mut tc = rand_case(
                &mut rng,
                format!("{dname}_w64_cl{cl}"),
                vec![0x48, 0x0f, op2 + 1, 0xd0],
            );
            tc.regs[1] = RegInit::Val(cl);
            cases.push(tc);
        }
    }

    // 7. BitTest (`bt`, `bts`)
    for (bname, op2_reg, ext_imm) in [("bt", 0xa3u8, 4u8), ("bts", 0xab, 5)] {
        for rep in 0..4 {
            cases.push(rand_case(
                &mut rng,
                format!("{bname}_w64_reg_{rep}"),
                vec![0x48, 0x0f, op2_reg, 0xd0], // bt/bts rax, rdx
            ));
            cases.push(rand_case(
                &mut rng,
                format!("{bname}_w32_imm_{rep}"),
                vec![0x0f, 0xba, 0xc0 | (ext_imm << 3), (rep * 9 + 3) as u8],
            ));
        }
    }

    // 8. Mul (`mul` 1-op, `imul` 1-op, `imul` 2-op, `imul` 3-op)
    for rep in 0..4 {
        cases.push(rand_case(
            &mut rng,
            format!("mul_w8_{rep}"),
            vec![0xf6, 0xe2],
        )); // mul dl
        cases.push(rand_case(
            &mut rng,
            format!("imul1_w8_{rep}"),
            vec![0xf6, 0xea],
        )); // imul dl
        cases.push(rand_case(
            &mut rng,
            format!("mul_w64_{rep}"),
            vec![0x48, 0xf7, 0xe1],
        )); // mul rcx
        cases.push(rand_case(
            &mut rng,
            format!("imul1_w64_{rep}"),
            vec![0x48, 0xf7, 0xe9],
        )); // imul rcx
        cases.push(rand_case(
            &mut rng,
            format!("imul2_w64_{rep}"),
            vec![0x48, 0x0f, 0xaf, 0xc1], // imul rax, rcx
        ));
        cases.push(rand_case(
            &mut rng,
            format!("imul3_w32_{rep}"),
            vec![0x69, 0xc1, 0xe8, 0x03, 0x00, 0x00], // imul eax, ecx, 1000
        ));
    }

    // 9. Div (`div` across W8, W16, W32, W64 with safe non-overflowing dividends;
    // `idiv` is intentionally fail-closed `None` in `spec_compute_div` and verified in negative tests)
    for rep in 0..4 {
        // W8 unsigned `div cl` (`f6 f1`)
        let mut tc_u8 = rand_case(&mut rng, format!("div_w8_{rep}"), vec![0xf6, 0xf1]);
        let d8 = (rng.next_u64() % 200) + 2;
        let q8 = rng.next_u64() % 200;
        let r8 = rng.next_u64() % d8;
        tc_u8.regs[0] = RegInit::Val(q8 * d8 + r8);
        tc_u8.regs[1] = RegInit::Val(d8);
        cases.push(tc_u8);

        // W16 unsigned `div cx` (`66 f7 f1`)
        let mut tc_u16 = rand_case(&mut rng, format!("div_w16_{rep}"), vec![0x66, 0xf7, 0xf1]);
        let d16 = (rng.next_u64() % 50_000) + 3;
        let q16 = rng.next_u64() % 50_000;
        let r16 = rng.next_u64() % d16;
        let num16 = q16 * d16 + r16;
        tc_u16.regs[0] = RegInit::Val(num16 & 0xffff);
        tc_u16.regs[2] = RegInit::Val((num16 >> 16) & 0xffff);
        tc_u16.regs[1] = RegInit::Val(d16);
        cases.push(tc_u16);

        // W32 unsigned `div ecx` (`f7 f1`)
        let mut tc_u32 = rand_case(&mut rng, format!("div_w32_{rep}"), vec![0xf7, 0xf1]);
        let d32 = (rng.next_u64() % 0x7fff_0000) + 0x1000;
        let r32 = rng.next_u64() % d32;
        tc_u32.regs[2] = RegInit::Val(r32);
        tc_u32.regs[0] = RegInit::Val(rng.next_u64() & 0xffff_ffff);
        tc_u32.regs[1] = RegInit::Val(d32);
        cases.push(tc_u32);

        // W64 unsigned `div rcx` (`48 f7 f1`)
        let mut tc_u64 = rand_case(&mut rng, format!("div_w64_{rep}"), vec![0x48, 0xf7, 0xf1]);
        let div64 = (rng.next_u64() >> 1) | (1u64 << 32);
        tc_u64.regs[2] = RegInit::Val(rng.next_u64() % div64);
        tc_u64.regs[0] = RegInit::Val(rng.next_u64());
        tc_u64.regs[1] = RegInit::Val(div64);
        cases.push(tc_u64);
    }

    // 10. Setcc & Cmovcc across ALL 16 condition codes (including W32 false-branch zero-extension!)
    for cc in 0u8..16 {
        cases.push(rand_case(
            &mut rng,
            format!("setcc_{cc:x}"),
            vec![0x0f, 0x90 + cc, 0xc0], // setcc al
        ));
        let mut tc_cmov32_false = rand_case(
            &mut rng,
            format!("cmovcc_w32_{cc:x}"),
            vec![0x0f, 0x40 + cc, 0xc1], // cmovcc eax, ecx
        );
        tc_cmov32_false.regs[0] = RegInit::Val(0xdead_beef_1234_5678);
        cases.push(tc_cmov32_false);
        cases.push(rand_case(
            &mut rng,
            format!("cmovcc_w64_{cc:x}"),
            vec![0x48, 0x0f, 0x40 + cc, 0xc1], // cmovcc rax, rcx
        ));
    }

    // 11. Xchg, Xadd, Cmpxchg (hit & miss, reg & lock mem)
    for (name, bytes, ptr_r, force_hit) in [
        ("xchg_reg_w64", vec![0x48, 0x87, 0xd0], None, false),
        ("xchg_mem_w64", vec![0x48, 0x87, 0x11], Some(1usize), false),
        (
            "lock_xadd_mem_w64",
            vec![0xf0, 0x48, 0x0f, 0xc1, 0x11],
            Some(1usize),
            false,
        ),
        (
            "lock_cmpxchg_hit",
            vec![0xf0, 0x48, 0x0f, 0xb1, 0x11],
            Some(1usize),
            true,
        ),
        (
            "lock_cmpxchg_miss",
            vec![0xf0, 0x48, 0x0f, 0xb1, 0x11],
            Some(1usize),
            false,
        ),
    ] {
        let mut tc = rand_case(&mut rng, name.into(), bytes);
        if let Some(r) = ptr_r {
            tc.regs[r] = RegInit::ScratchPtr(16);
        }
        if force_hit {
            let slot_val = u64::from_le_bytes(tc.scratch[16..24].try_into().unwrap());
            tc.regs[0] = RegInit::Val(slot_val);
        }
        cases.push(tc);
    }

    // 12. Push, Pop, Leave, RepMovs (`DF=0` & `DF=1`), RepStos (`DF=0` & `DF=1`)
    {
        let mut tc_push = rand_case(&mut rng, "push_r8".into(), vec![0x41, 0x50]);
        tc_push.regs[4] = RegInit::ScratchPtr(40);
        cases.push(tc_push);

        let mut tc_pop = rand_case(&mut rng, "pop_r9".into(), vec![0x41, 0x59]);
        tc_pop.regs[4] = RegInit::ScratchPtr(24);
        cases.push(tc_pop);

        let mut tc_leave = rand_case(&mut rng, "leave".into(), vec![0xc9]);
        tc_leave.regs[5] = RegInit::ScratchPtr(32);
        cases.push(tc_leave);

        let mut tc_movs_fwd = rand_case(&mut rng, "rep_movsq_fwd".into(), vec![0xf3, 0x48, 0xa5]);
        tc_movs_fwd.regs[6] = RegInit::ScratchPtr(0);
        tc_movs_fwd.regs[7] = RegInit::ScratchPtr(32);
        tc_movs_fwd.regs[1] = RegInit::Val(3);
        tc_movs_fwd.flags.df = false;
        cases.push(tc_movs_fwd);

        let mut tc_movs_bwd = rand_case(&mut rng, "rep_movsb_bwd".into(), vec![0xf3, 0xa4]);
        tc_movs_bwd.regs[6] = RegInit::ScratchPtr(15);
        tc_movs_bwd.regs[7] = RegInit::ScratchPtr(47);
        tc_movs_bwd.regs[1] = RegInit::Val(7);
        tc_movs_bwd.flags.df = true;
        cases.push(tc_movs_bwd);

        let mut tc_stos_fwd = rand_case(&mut rng, "rep_stosq_fwd".into(), vec![0xf3, 0x48, 0xab]);
        tc_stos_fwd.regs[7] = RegInit::ScratchPtr(8);
        tc_stos_fwd.regs[1] = RegInit::Val(4);
        tc_stos_fwd.flags.df = false;
        cases.push(tc_stos_fwd);
    }

    // 13. P4.1–P4.5 + Control/Fence classes (`nop`, `pause`, `lfence`, `cli`, `in`/`out`,
    //     `rdrand`/`rdseed`, `cpuid`, `rdtsc`, `jmp`, `jcc` x 16, `call`)
    {
        cases.push(rand_case(&mut rng, "nop_1b".into(), vec![0x90]));
        cases.push(rand_case(&mut rng, "nop_xchg_ax".into(), vec![0x66, 0x90]));
        cases.push(rand_case(&mut rng, "pause".into(), vec![0xf3, 0x90]));
        cases.push(rand_case(&mut rng, "lfence".into(), vec![0x0f, 0xae, 0xe8]));
        cases.push(rand_case(&mut rng, "cli".into(), vec![0xfa]));

        // Port I/O (`0x80` POST diagnostic port + `0x3fd` COM1 LSR)
        cases.push(rand_case(&mut rng, "out_imm8_w8".into(), vec![0xe6, 0x80]));
        let mut tc_out_dx = rand_case(&mut rng, "out_dx_w32".into(), vec![0xef]);
        tc_out_dx.regs[2] = RegInit::Val(0x80);
        cases.push(tc_out_dx);

        let mut tc_in_w8 = rand_case(&mut rng, "in_dx_w8".into(), vec![0xec]);
        tc_in_w8.regs[0] = RegInit::Val(0xdead_beef_cafe_ba00);
        tc_in_w8.regs[2] = RegInit::Val(0x3fd);
        cases.push(tc_in_w8);

        let mut tc_in_w32 = rand_case(&mut rng, "in_dx_w32_zext".into(), vec![0xed]);
        tc_in_w32.regs[0] = RegInit::Val(0xdead_beef_cafe_babe);
        tc_in_w32.regs[2] = RegInit::Val(0x80);
        cases.push(tc_in_w32);

        // Rdrand & Rdseed (`W16` upper-48 preserve, `W32` upper-32 zero-extend, `W64`, cleared status flags)
        let mut tc_rdr16 = rand_case(&mut rng, "rdrand_w16".into(), vec![0x66, 0x0f, 0xc7, 0xf0]);
        tc_rdr16.regs[0] = RegInit::Val(0x1122_3344_5566_7788);
        cases.push(tc_rdr16);

        let mut tc_rdr32 = rand_case(&mut rng, "rdrand_w32_zext".into(), vec![0x0f, 0xc7, 0xf0]);
        tc_rdr32.regs[0] = RegInit::Val(0xffff_ffff_1234_5678);
        cases.push(tc_rdr32);

        cases.push(rand_case(
            &mut rng,
            "rdrand_w64".into(),
            vec![0x48, 0x0f, 0xc7, 0xf3],
        ));
        cases.push(rand_case(
            &mut rng,
            "rdseed_w64".into(),
            vec![0x48, 0x0f, 0xc7, 0xfb],
        ));

        // Cpuid & Rdtsc (verify upper-32 zero-extension & flag preservation!)
        let mut tc_cpuid = rand_case(&mut rng, "cpuid_leaf0".into(), vec![0x0f, 0xa2]);
        tc_cpuid.regs[0] = RegInit::Val(0xaaaa_bbbb_0000_0000); // EAX = 0, high32 non-zero
        tc_cpuid.regs[1] = RegInit::Val(0xcccc_dddd_1111_2222);
        tc_cpuid.regs[2] = RegInit::Val(0xeeee_ffff_0000_0000); // ECX = 0, high32 non-zero
        tc_cpuid.regs[3] = RegInit::Val(0x9999_8888_3333_4444);
        cases.push(tc_cpuid);

        let mut tc_rdtsc = rand_case(&mut rng, "rdtsc_zext".into(), vec![0x0f, 0x31]);
        tc_rdtsc.regs[0] = RegInit::Val(0xfedc_ba98_7654_3210);
        tc_rdtsc.regs[2] = RegInit::Val(0x0123_4567_89ab_cdef);
        cases.push(tc_rdtsc);

        // Control-flow (`jmp +0`, `jcc +0` x 16, `call +0` return-address push)
        cases.push(rand_case(&mut rng, "jmp_rel0".into(), vec![0xeb, 0x00]));
        for cc in 0u8..16 {
            cases.push(rand_case(
                &mut rng,
                format!("jcc_rel0_{cc:x}"),
                vec![0x70 + cc, 0x00],
            ));
        }
        let mut tc_call = rand_case(&mut rng, "call_rel0".into(), vec![0xe8, 0, 0, 0, 0]);
        tc_call.regs[4] = RegInit::ScratchPtr(48);
        cases.push(tc_call);
    }

    // 14. Expanded Phase 6 Exhaustive Corner-Case & Adversarial Fuzz Suite (3,000+ extra vectors)
    let all_zero_flags = ArchFlags {
        cf: false,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    };
    let all_one_flags = ArchFlags {
        cf: true,
        pf: true,
        af: true,
        zf: true,
        sf: true,
        of: true,
        df: false,
    };
    let edge_vals: &[u64] = &[
        0,
        1,
        0x0f,
        0x10,
        0x55,
        0x7f,
        0x80,
        0xff,
        0x7fff,
        0x8000,
        0xffff,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        0xaaaa_aaaa_5555_5555,
        u64::MAX,
    ];

    // 14A. Partial register writes & REX vs non-REX 8-bit encoding (AH/CH/DH/BH vs SPL/BPL/SIL/DIL)
    for (name, bytes) in [
        ("p6_mov_ah_ch", vec![0x88, 0xec]),         // mov ah, ch (no REX)
        ("p6_mov_dh_bh", vec![0x88, 0xfe]),         // mov dh, bh (no REX)
        ("p6_mov_bh_al", vec![0x88, 0xc7]),         // mov bh, al (no REX)
        ("p6_mov_spl_bpl", vec![0x40, 0x88, 0xec]), // mov spl, bpl (REX)
        ("p6_mov_sil_dil", vec![0x40, 0x88, 0xfe]), // mov sil, dil (REX)
        ("p6_mov_dil_al", vec![0x40, 0x88, 0xc7]),  // mov dil, al (REX)
        ("p6_mov_r12b_r15b", vec![0x45, 0x88, 0xfc]),
        ("p6_mov_ah_imm", vec![0xb4, 0xa5]), // mov ah, 0xa5
        ("p6_mov_spl_imm", vec![0x40, 0xb4, 0xa5]), // mov spl, 0xa5
        ("p6_mov_ch_imm", vec![0xb5, 0x5a]), // mov ch, 0x5a
        ("p6_mov_bpl_imm", vec![0x40, 0xb5, 0x5a]), // mov bpl, 0x5a
        ("p6_mov_dh_imm", vec![0xb6, 0x80]), // mov dh, 0x80
        ("p6_mov_sil_imm", vec![0x40, 0xb6, 0x80]), // mov sil, 0x80
        ("p6_mov_bh_imm", vec![0xb7, 0x7f]), // mov bh, 0x7f
        ("p6_mov_dil_imm", vec![0x40, 0xb7, 0x7f]), // mov dil, 0x7f
        ("p6_movzx_r32_bh", vec![0x0f, 0xb6, 0xc7]),
        ("p6_movzx_r64_dil", vec![0x48, 0x0f, 0xb6, 0xc7]),
        ("p6_movzx_r16_ah", vec![0x66, 0x0f, 0xb6, 0xc4]),
        ("p6_movzx_r16_spl", vec![0x66, 0x40, 0x0f, 0xb6, 0xc4]),
        ("p6_movsx_r16_ah", vec![0x66, 0x0f, 0xbe, 0xc4]),
        ("p6_movsx_r16_spl", vec![0x66, 0x40, 0x0f, 0xbe, 0xc4]),
        ("p6_movzx_r32_ch", vec![0x0f, 0xb6, 0xc5]),
        ("p6_movzx_r32_bpl", vec![0x40, 0x0f, 0xb6, 0xc5]),
        ("p6_movsx_r64_ah", vec![0x48, 0x0f, 0xbe, 0xc4]),
        ("p6_movsx_r32_dh", vec![0x0f, 0xbe, 0xc6]),
        ("p6_movsx_r32_sil", vec![0x40, 0x0f, 0xbe, 0xc6]),
        ("p6_mov_w16_ax_bx", vec![0x66, 0x89, 0xd8]),
        ("p6_mov_w32_eax_ebx", vec![0x89, 0xd8]),
        (
            "p6_mov_w64_rax_imm32_neg",
            vec![0x48, 0xc7, 0xc0, 0x00, 0x00, 0x00, 0x80],
        ),
        (
            "p6_mov_w64_r15_imm32_neg1",
            vec![0x49, 0xc7, 0xc7, 0xff, 0xff, 0xff, 0xff],
        ),
        (
            "p6_movabs_rax_min",
            vec![0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0x80],
        ),
        ("p6_xchg_r8d_eax_4190", vec![0x41, 0x90]),
        ("p6_xchg_rax_rax_4890", vec![0x48, 0x90]),
        ("p6_xchg_ah_al", vec![0x86, 0xc4]),
        ("p6_xchg_spl_al", vec![0x40, 0x86, 0xc4]),
        ("p6_xchg_r12w_ax", vec![0x66, 0x41, 0x94]),
    ] {
        let mut tc = rand_case(&mut rng, name.into(), bytes);
        tc.regs[0] = RegInit::Val(0x1122_3344_5566_7788);
        tc.regs[1] = RegInit::Val(0x99aa_bbcc_ddee_ff00);
        tc.regs[2] = RegInit::Val(0xdead_beef_cafe_babe);
        tc.regs[3] = RegInit::Val(0x0123_4567_89ab_cdef);
        tc.regs[4] = RegInit::Val(0xfedc_ba98_7654_3210);
        tc.regs[5] = RegInit::Val(0x55aa_55aa_55aa_55aa);
        tc.regs[6] = RegInit::Val(0xaa55_aa55_aa55_aa55);
        tc.regs[7] = RegInit::Val(0x807f_00ff_7fff_8000);
        cases.push(tc);
    }
    // `66 0F B7` (movzx r16, r/m16), `66 0F BF` (movsx r16, r/m16), and `66 0F C8` (bswap r16)
    // are fail-closed rejected by `decode_x86_64` and asserted in `test_decoder_fuzz_against_objdump`.

    // 14B. SIB `mod=00, rm=100, base=101` (`[disp32 + scaled_index]`, NOT RIP-rel!) and `[rip + disp32]`
    {
        // `mov rax, [rdx*2 + disp32]` via `48 8b 04 55 <disp32>` (use ScratchPtr trick via negative disp?
        // Actually base=rdx*2 where rdx holds `scratch_base` and index scale=1, disp=16!)
        let mut tc_sib = rand_case(
            &mut rng,
            "p6_sib_no_base_idx1_disp16".into(),
            vec![0x48, 0x8b, 0x04, 0x15, 0x10, 0x00, 0x00, 0x00],
        );
        tc_sib.regs[2] = RegInit::ScratchPtr(0); // [rdx*1 + 16] == scratch[16..24]
        cases.push(tc_sib);

        let mut tc_sib_r13 = rand_case(
            &mut rng,
            "p6_sib_no_base_rexb_r13_disp8".into(),
            vec![0x49, 0x8b, 0x04, 0x15, 0x08, 0x00, 0x00, 0x00],
        );
        tc_sib_r13.regs[2] = RegInit::ScratchPtr(0);
        cases.push(tc_sib_r13);

        // RIP-relative addressing: `lea rax, [rip + disp32]`, `lea eax, [rip + disp32]`,
        // and `REX.B=1` (`41 8d 05 ...`) which MUST remain RIP-relative (not `[r13]`).
        cases.push(rand_case(
            &mut rng,
            "p6_lea_w64_rip_rel_pos".into(),
            vec![0x48, 0x8d, 0x05, 0x34, 0x12, 0x00, 0x00],
        ));
        cases.push(rand_case(
            &mut rng,
            "p6_lea_w32_rip_rel_neg".into(),
            vec![0x8d, 0x05, 0xf0, 0xff, 0xff, 0xff],
        ));
        let mut tc_rip_rexb = rand_case(
            &mut rng,
            "p6_lea_w32_rip_rel_rexb".into(),
            vec![0x41, 0x8d, 0x05, 0x20, 0x00, 0x00, 0x00],
        );
        tc_rip_rexb.regs[13] = RegInit::Val(0xdead_beef_0000_0000);
        cases.push(tc_rip_rexb);

        // W8 `mul spl` / `div spl` (with explicit REX 0x40), and W16 `in ax, dx` (upper-48 preserve).
        let mut tc_mul_spl = rand_case(&mut rng, "p6_mul_w8_spl".into(), vec![0x40, 0xf6, 0xe4]);
        tc_mul_spl.regs[0] = RegInit::Val(0x1122_3344_5566_0007);
        tc_mul_spl.regs[4] = RegInit::Val(0x99aa_bbcc_ddee_090b); // SPL=0x0b, AH=0x00
        cases.push(tc_mul_spl);

        let mut tc_div_spl = rand_case(&mut rng, "p6_div_w8_spl".into(), vec![0x40, 0xf6, 0xf4]);
        tc_div_spl.regs[0] = RegInit::Val(0x1122_3344_5566_002a); // AX = 42
        tc_div_spl.regs[4] = RegInit::Val(0x99aa_bbcc_ddee_0305); // SPL = 5
        cases.push(tc_div_spl);

        let mut tc_in_w16 = rand_case(&mut rng, "p6_in_dx_w16_preserve".into(), vec![0x66, 0xed]);
        tc_in_w16.regs[0] = RegInit::Val(0xdead_beef_cafe_babe);
        tc_in_w16.regs[2] = RegInit::Val(0x80);
        cases.push(tc_in_w16);
    }

    // 14C. Exhaustive `adc` / `sbb` carry/borrow overflow matrix across ALL 4 widths (W8/W16/W32/W64)
    struct AdcSbbWidthCases {
        width: Width,
        adc_bytes: Vec<u8>,
        sbb_bytes: Vec<u8>,
        pairs: &'static [(u64, u64)],
    }
    let adc_sbb_pairs_per_width = [
        AdcSbbWidthCases {
            width: Width::W8,
            adc_bytes: vec![0x10, 0xd0],
            sbb_bytes: vec![0x18, 0xd0],
            pairs: &[
                (0, 0),
                (0, 0x7f),
                (0, 0x80),
                (0, 0xff),
                (0x7f, 0),
                (0x7f, 1),
                (0x7f, 0x7f),
                (0x80, 0x00),
                (0x80, 0x01),
                (0x80, 0x7f),
                (0x80, 0x80),
                (0xff, 0),
                (0xff, 1),
                (0xff, 0xff),
                (0x0f, 0x00),
                (0x10, 0x00),
                (0x00, 0x0f),
                (0x01, 0x80),
                (0x7f, 0x80),
                (0xfe, 0x7f),
            ],
        },
        AdcSbbWidthCases {
            width: Width::W16,
            adc_bytes: vec![0x66, 0x11, 0xd0],
            sbb_bytes: vec![0x66, 0x19, 0xd0],
            pairs: &[
                (0, 0),
                (0, 0x7fff),
                (0, 0x8000),
                (0, 0xffff),
                (0x7fff, 0),
                (0x7fff, 0x7fff),
                (0x8000, 0),
                (0x8000, 1),
                (0x8000, 0x7fff),
                (0x8000, 0x8000),
                (0xffff, 0),
                (0xffff, 0xffff),
                (0x0f, 0x00),
                (0x10, 0x00),
                (0x0000, 0x8001),
                (0x7fff, 0x8000),
            ],
        },
        AdcSbbWidthCases {
            width: Width::W32,
            adc_bytes: vec![0x11, 0xd0],
            sbb_bytes: vec![0x19, 0xd0],
            pairs: &[
                (0, 0),
                (0, 0x7fff_ffff),
                (0, 0x8000_0000),
                (0, 0xffff_ffff),
                (0x7fff_ffff, 0),
                (0x7fff_ffff, 0x7fff_ffff),
                (0x8000_0000, 0),
                (0x8000_0000, 1),
                (0x8000_0000, 0x7fff_ffff),
                (0x8000_0000, 0x8000_0000),
                (0xffff_ffff, 0),
                (0xffff_ffff, 0xffff_ffff),
                (0x0f, 0x00),
                (0x10, 0x00),
                (0x0000_0000, 0x8000_0001),
                (0x7fff_ffff, 0x8000_0000),
            ],
        },
        AdcSbbWidthCases {
            width: Width::W64,
            adc_bytes: vec![0x48, 0x11, 0xd0],
            sbb_bytes: vec![0x48, 0x19, 0xd0],
            pairs: &[
                (0, 0),
                (0, 0x7fff_ffff_ffff_ffff),
                (0, 0x8000_0000_0000_0000),
                (0, u64::MAX),
                (0x7fff_ffff_ffff_ffff, 0),
                (0x7fff_ffff_ffff_ffff, 0x7fff_ffff_ffff_ffff),
                (0x8000_0000_0000_0000, 0),
                (0x8000_0000_0000_0000, 1),
                (0x8000_0000_0000_0000, 0x7fff_ffff_ffff_ffff),
                (0x8000_0000_0000_0000, 0x8000_0000_0000_0000),
                (u64::MAX, 0),
                (u64::MAX, u64::MAX),
                (0x0f, 0x00),
                (0x10, 0x00),
                (0, 0x8000_0000_0000_0001),
                (0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000),
            ],
        },
    ];
    for case in &adc_sbb_pairs_per_width {
        let w = case.width;
        for &(va, vb) in case.pairs {
            for &cf in &[false, true] {
                let mut tc_a = rand_case(
                    &mut rng,
                    format!("p6_adc_{w:?}_{va:#x}_{vb:#x}_cf{}", cf as u8),
                    case.adc_bytes.clone(),
                );
                tc_a.regs[0] = RegInit::Val(va | 0xdead_0000_0000_0000);
                tc_a.regs[2] = RegInit::Val(vb | 0xbeef_0000_0000_0000);
                tc_a.flags = if cf { all_one_flags } else { all_zero_flags };
                cases.push(tc_a);

                let mut tc_s = rand_case(
                    &mut rng,
                    format!("p6_sbb_{w:?}_{va:#x}_{vb:#x}_cf{}", cf as u8),
                    case.sbb_bytes.clone(),
                );
                tc_s.regs[0] = RegInit::Val(va | 0xdead_0000_0000_0000);
                tc_s.regs[2] = RegInit::Val(vb | 0xbeef_0000_0000_0000);
                tc_s.flags = if cf { all_one_flags } else { all_zero_flags };
                cases.push(tc_s);
            }
        }
    }

    // 14D. `inc` / `dec` / `neg` / `not` exhaustive width x boundary x `CF in {0, 1}` matrix
    for (uname, op8, opv, ext) in [
        ("p6_inc", 0xfeu8, 0xffu8, 0u8),
        ("p6_dec", 0xfe, 0xff, 1),
        ("p6_not", 0xf6, 0xf7, 2),
        ("p6_neg", 0xf6, 0xf7, 3),
    ] {
        let modrm = 0xc0 | (ext << 3);
        let modrm_ah = 0xc4 | (ext << 3);
        for (wname, bytes) in [
            ("w64", vec![0x48, opv, modrm]),
            ("w32", vec![opv, modrm]),
            ("w16", vec![0x66, opv, modrm]),
            ("w8", vec![op8, modrm]),
            ("w8_ah", vec![op8, modrm_ah]),
            ("w8_spl", vec![0x40, op8, modrm_ah]),
        ] {
            for &val in edge_vals {
                for &cf in &[false, true] {
                    let mut tc = rand_case(
                        &mut rng,
                        format!("{uname}_{wname}_{val:#x}_cf{}", cf as u8),
                        bytes.clone(),
                    );
                    tc.regs[0] = RegInit::Val(val);
                    tc.regs[4] = RegInit::Val(val);
                    tc.flags = if cf { all_one_flags } else { all_zero_flags };
                    cases.push(tc);
                }
            }
        }
    }

    // 14E. Comprehensive Shift & Rotate (`rol, ror, shl, shr, sar`) across ALL 4 widths x count masking!
    let shift_counts: &[u8] = &[
        0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 255,
    ];
    for (sname, ext) in [
        ("p6_rol", 0u8),
        ("p6_ror", 1),
        ("p6_shl", 4),
        ("p6_shr", 5),
        ("p6_sar", 7),
    ] {
        let modrm = 0xc0 | (ext << 3);
        for (wname, imm_pfx, cl_pfx) in [
            ("w8", vec![0xc0, modrm], vec![0xd2, modrm]),
            ("w16", vec![0x66, 0xc1, modrm], vec![0x66, 0xd3, modrm]),
            ("w32", vec![0xc1, modrm], vec![0xd3, modrm]),
            ("w64", vec![0x48, 0xc1, modrm], vec![0x48, 0xd3, modrm]),
        ] {
            for &cnt in shift_counts {
                for &fset in &[false, true] {
                    let mut bytes = imm_pfx.clone();
                    bytes.push(cnt);
                    let mut tc_i = rand_case(
                        &mut rng,
                        format!("{sname}_{wname}_imm{cnt}_f{}", fset as u8),
                        bytes,
                    );
                    tc_i.regs[0] = RegInit::Val(0x80a5_5a01_8000_ff81);
                    tc_i.flags = if fset { all_one_flags } else { all_zero_flags };
                    cases.push(tc_i);
                }
                let mut tc_c =
                    rand_case(&mut rng, format!("{sname}_{wname}_cl{cnt}"), cl_pfx.clone());
                tc_c.regs[0] = RegInit::Val(0xc381_7fff_8000_007f);
                tc_c.regs[1] = RegInit::Val((cnt as u64) | 0xdead_0000_0000_0000);
                tc_c.flags = if (cnt & 1) != 0 {
                    all_one_flags
                } else {
                    all_zero_flags
                };
                cases.push(tc_c);
            }
        }
    }

    // 14F. Comprehensive DoubleShift (`shld`, `shrd`) across W16/W32/W64 x count masking!
    let dshift_counts: &[u8] = &[0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 255];
    for (dname, op2) in [("p6_shld", 0xa4u8), ("p6_shrd", 0xac)] {
        for (wname, imm_pfx, cl_pfx) in [
            (
                "w16",
                vec![0x66, 0x0f, op2, 0xd0],
                vec![0x66, 0x0f, op2 + 1, 0xd0],
            ),
            ("w32", vec![0x0f, op2, 0xd0], vec![0x0f, op2 + 1, 0xd0]),
            (
                "w64",
                vec![0x48, 0x0f, op2, 0xd0],
                vec![0x48, 0x0f, op2 + 1, 0xd0],
            ),
        ] {
            for &cnt in dshift_counts {
                let mut b = imm_pfx.clone();
                b.push(cnt);
                let mut tc_i = rand_case(&mut rng, format!("{dname}_{wname}_imm{cnt}"), b);
                tc_i.regs[0] = RegInit::Val(0x8123_4567_89ab_cdef);
                tc_i.regs[2] = RegInit::Val(0xfedc_ba98_7654_3210);
                tc_i.flags = if (cnt & 1) != 0 {
                    all_one_flags
                } else {
                    all_zero_flags
                };
                cases.push(tc_i);

                let mut tc_c =
                    rand_case(&mut rng, format!("{dname}_{wname}_cl{cnt}"), cl_pfx.clone());
                tc_c.regs[0] = RegInit::Val(0xaaaa_5555_8001_7ffe);
                tc_c.regs[2] = RegInit::Val(0x5555_aaaa_7ffe_8001);
                tc_c.regs[1] = RegInit::Val(cnt as u64);
                tc_c.flags = if (cnt & 1) == 0 {
                    all_one_flags
                } else {
                    all_zero_flags
                };
                cases.push(tc_c);
            }
        }
    }

    // 14G. BitTest (`bt`, `bts`) across W16/W32/W64, reg-reg AND memory-imm8 (including imm8 >= width!)
    for (bname, op2_reg, ext_imm) in [("p6_bt", 0xa3u8, 4u8), ("p6_bts", 0xab, 5)] {
        for (wname, r_bytes, m_imm_pfx) in [
            (
                "w16",
                vec![0x66, 0x0f, op2_reg, 0xd0],
                vec![0x66, 0x0f, 0xba, 0x01 | (ext_imm << 3)],
            ),
            (
                "w32",
                vec![0x0f, op2_reg, 0xd0],
                vec![0x0f, 0xba, 0x01 | (ext_imm << 3)],
            ),
            (
                "w64",
                vec![0x48, 0x0f, op2_reg, 0xd0],
                vec![0x48, 0x0f, 0xba, 0x01 | (ext_imm << 3)],
            ),
        ] {
            for &bit in &[0u64, 1, 15, 16, 31, 32, 35, 63, 64, 127, 255] {
                for &zf in &[false, true] {
                    let mut tc_r = rand_case(
                        &mut rng,
                        format!("{bname}_{wname}_reg_b{bit}_zf{}", zf as u8),
                        r_bytes.clone(),
                    );
                    tc_r.regs[0] = RegInit::Val(0x8000_0008_8000_8003);
                    tc_r.regs[2] = RegInit::Val(bit);
                    tc_r.flags = if zf { all_one_flags } else { all_zero_flags };
                    cases.push(tc_r);
                }
                let mut b = m_imm_pfx.clone();
                b.push(bit as u8);
                let mut tc_m = rand_case(&mut rng, format!("{bname}_{wname}_mem_imm{bit}"), b);
                tc_m.regs[1] = RegInit::ScratchPtr(16);
                tc_m.flags = if (bit & 1) != 0 {
                    all_one_flags
                } else {
                    all_zero_flags
                };
                cases.push(tc_m);
            }
        }
    }

    // 14H. Mul / Imul (1-op, 2-op, 3-op imm32 & imm8) across ALL 4 widths x overflow boundaries!
    let mul_pairs: &[(u64, u64)] = &[
        (0, 0),
        (0, u64::MAX),
        (1, 1),
        (1, 0x80),
        (1, 0x8000),
        (1, 0x8000_0000),
        (1, 0x8000_0000_0000_0000),
        (u64::MAX, u64::MAX),
        (0x7f, 2),
        (0x80, 0x80),
        (0xff, 0xff),
        (0x7fff, 2),
        (0x8000, 0x8000),
        (0xffff, 0xffff),
        (0x7fff_ffff, 2),
        (0x8000_0000, 0x8000_0000),
        (0x7fff_ffff_ffff_ffff, 2),
        (0x8000_0000_0000_0000, 2),
        (0x8000_0000_0000_0000, 0x8000_0000_0000_0000),
    ];
    for &(va, vb) in mul_pairs {
        for (name, bytes) in [
            ("p6_mul1_w8", vec![0xf6, 0xe1]),
            ("p6_imul1_w8", vec![0xf6, 0xe9]),
            ("p6_mul1_w16", vec![0x66, 0xf7, 0xe1]),
            ("p6_imul1_w16", vec![0x66, 0xf7, 0xe9]),
            ("p6_mul1_w32", vec![0xf7, 0xe1]),
            ("p6_imul1_w32", vec![0xf7, 0xe9]),
            ("p6_mul1_w64", vec![0x48, 0xf7, 0xe1]),
            ("p6_imul1_w64", vec![0x48, 0xf7, 0xe9]),
            ("p6_imul2_w16", vec![0x66, 0x0f, 0xaf, 0xc1]),
            ("p6_imul2_w32", vec![0x0f, 0xaf, 0xc1]),
            ("p6_imul2_w64", vec![0x48, 0x0f, 0xaf, 0xc1]),
        ] {
            let mut tc = rand_case(&mut rng, format!("{name}_{va:#x}_{vb:#x}"), bytes);
            tc.regs[0] = RegInit::Val(va);
            tc.regs[1] = RegInit::Val(vb);
            cases.push(tc);
        }
    }
    for &imm8 in &[0x00u8, 0x01, 0x7f, 0x80, 0xff] {
        for (wname, pfx) in [
            ("w16", vec![0x66, 0x6b, 0xc1]),
            ("w32", vec![0x6b, 0xc1]),
            ("w64", vec![0x48, 0x6b, 0xc1]),
        ] {
            let mut b = pfx;
            b.push(imm8);
            let mut tc = rand_case(&mut rng, format!("p6_imul3_imm8_{wname}_{imm8:#x}"), b);
            tc.regs[1] = RegInit::Val(0x8000_0000_0000_0000);
            cases.push(tc);
        }
    }

    // 14I. `cmpxchg` & `xadd` & `xchg` across ALL 4 widths (equal & unequal, reg & lock mem, AH/SPL)
    for (wname, cx_bytes, xa_bytes, xg_bytes, mask) in [
        (
            "w8",
            vec![0x0f, 0xb0, 0xd1],
            vec![0x0f, 0xc0, 0xd1],
            vec![0x86, 0xd1],
            0xffu64,
        ),
        (
            "w8_ah",
            vec![0x0f, 0xb0, 0xe4],
            vec![0x0f, 0xc0, 0xe4],
            vec![0x86, 0xe4],
            0xffu64,
        ),
        (
            "w8_spl",
            vec![0x40, 0x0f, 0xb0, 0xe4],
            vec![0x40, 0x0f, 0xc0, 0xe4],
            vec![0x40, 0x86, 0xe4],
            0xffu64,
        ),
        (
            "w16",
            vec![0x66, 0x0f, 0xb1, 0xd1],
            vec![0x66, 0x0f, 0xc1, 0xd1],
            vec![0x66, 0x87, 0xd1],
            0xffffu64,
        ),
        (
            "w32",
            vec![0x0f, 0xb1, 0xd1],
            vec![0x0f, 0xc1, 0xd1],
            vec![0x87, 0xd1],
            0xffff_ffffu64,
        ),
        (
            "w64",
            vec![0x48, 0x0f, 0xb1, 0xd1],
            vec![0x48, 0x0f, 0xc1, 0xd1],
            vec![0x48, 0x87, 0xd1],
            u64::MAX,
        ),
    ] {
        for &eq in &[false, true] {
            let mut tc_cx = rand_case(
                &mut rng,
                format!("p6_cmpxchg_reg_{wname}_eq{}", eq as u8),
                cx_bytes.clone(),
            );
            if eq {
                if wname.starts_with("w8_") {
                    let d_val = 0x5au64;
                    if wname == "w8_ah" {
                        tc_cx.regs[0] = RegInit::Val(0xaaaa_bbbb_cccc_5a5a); // AL == AH == 0x5a
                    } else {
                        tc_cx.regs[4] = RegInit::Val(0x1122_3344_5566_005a); // SPL == 0x5a
                        tc_cx.regs[0] = RegInit::Val(0xaaaa_bbbb_cccc_dd5a); // AL == 0x5a
                    }
                    let _ = d_val;
                } else {
                    let d_val = match tc_cx.regs[1] {
                        RegInit::Val(v) => v & mask,
                        _ => 0,
                    };
                    tc_cx.regs[0] = RegInit::Val(0xaaaa_bbbb_0000_0000 | d_val);
                }
            }
            tc_cx.flags = if eq { all_zero_flags } else { all_one_flags };
            cases.push(tc_cx);
        }
        cases.push(rand_case(
            &mut rng,
            format!("p6_xadd_reg_{wname}"),
            xa_bytes,
        ));
        cases.push(rand_case(
            &mut rng,
            format!("p6_xchg_reg_{wname}"),
            xg_bytes,
        ));
    }
    for (wname, cx_mem, xa_mem, mask) in [
        (
            "w8",
            vec![0xf0, 0x0f, 0xb0, 0x11],
            vec![0xf0, 0x0f, 0xc0, 0x11],
            0xffu64,
        ),
        (
            "w16",
            vec![0xf0, 0x66, 0x0f, 0xb1, 0x11],
            vec![0xf0, 0x66, 0x0f, 0xc1, 0x11],
            0xffffu64,
        ),
        (
            "w32",
            vec![0xf0, 0x0f, 0xb1, 0x11],
            vec![0xf0, 0x0f, 0xc1, 0x11],
            0xffff_ffffu64,
        ),
        (
            "w64",
            vec![0xf0, 0x48, 0x0f, 0xb1, 0x11],
            vec![0xf0, 0x48, 0x0f, 0xc1, 0x11],
            u64::MAX,
        ),
    ] {
        for &eq in &[false, true] {
            let mut tc_m = rand_case(
                &mut rng,
                format!("p6_cmpxchg_mem_{wname}_eq{}", eq as u8),
                cx_mem.clone(),
            );
            tc_m.regs[1] = RegInit::ScratchPtr(16);
            if eq {
                let mem_v = u64::from_le_bytes(tc_m.scratch[16..24].try_into().unwrap()) & mask;
                tc_m.regs[0] = RegInit::Val(0xfeed_face_0000_0000 | mem_v);
            }
            cases.push(tc_m);
        }
        let mut tc_xa = rand_case(&mut rng, format!("p6_xadd_mem_{wname}"), xa_mem);
        tc_xa.regs[1] = RegInit::ScratchPtr(16);
        cases.push(tc_xa);
    }

    // 14J. `rep movs*` & `rep stos*` with `rcx == 0` (must NOT touch memory or flags!) AND `rcx > 0`
    for (name, bytes, rcx, df) in [
        ("p6_rep_movsb_rcx0_df0", vec![0xf3, 0xa4], 0u64, false),
        ("p6_rep_movsb_rcx0_df1", vec![0xf3, 0xa4], 0, true),
        ("p6_rep_movsw_rcx0", vec![0xf3, 0x66, 0xa5], 0, false),
        ("p6_rep_movsd_rcx0", vec![0xf3, 0xa5], 0, false),
        ("p6_rep_movsq_rcx0", vec![0xf3, 0x48, 0xa5], 0, false),
        ("p6_rep_stosb_rcx0_df0", vec![0xf3, 0xaa], 0, false),
        ("p6_rep_stosb_rcx0_df1", vec![0xf3, 0xaa], 0, true),
        ("p6_rep_stosw_rcx0", vec![0xf3, 0x66, 0xab], 0, false),
        ("p6_rep_stosd_rcx0", vec![0xf3, 0xab], 0, false),
        ("p6_rep_stosq_rcx0", vec![0xf3, 0x48, 0xab], 0, false),
        ("p6_rep_movsw_fwd", vec![0xf3, 0x66, 0xa5], 5, false),
        ("p6_rep_movsd_bwd", vec![0xf3, 0xa5], 4, true),
        ("p6_rep_stosb_fwd", vec![0xf3, 0xaa], 9, false),
        ("p6_rep_stosw_bwd", vec![0xf3, 0x66, 0xab], 5, true),
        ("p6_rep_stosd_fwd", vec![0xf3, 0xab], 4, false),
    ] {
        let mut tc = rand_case(&mut rng, name.into(), bytes);
        if rcx == 0 {
            tc.regs[6] = RegInit::Val(0); // null RSI — proves 0 mem reads!
            tc.regs[7] = RegInit::Val(0); // null RDI — proves 0 mem writes!
            tc.flags = ArchFlags {
                df,
                ..all_one_flags
            };
        } else {
            tc.regs[6] = RegInit::ScratchPtr(if df { 24 } else { 0 });
            tc.regs[7] = RegInit::ScratchPtr(if df { 56 } else { 32 });
            tc.flags = ArchFlags {
                df,
                ..all_zero_flags
            };
        }
        tc.regs[1] = RegInit::Val(rcx);
        cases.push(tc);
    }

    // 14K. Sign-extended `imm8` in 64-bit ALU (`0x83`) and `push imm8/imm32` (`0x6A`/`0x68`)
    for &imm8 in &[0x00u8, 0x01, 0x7f, 0x80, 0xff] {
        for (ext, oname) in [
            (0u8, "add"),
            (1, "or"),
            (2, "adc"),
            (3, "sbb"),
            (4, "and"),
            (5, "sub"),
            (6, "xor"),
            (7, "cmp"),
        ] {
            for &cf in &[false, true] {
                let mut tc = rand_case(
                    &mut rng,
                    format!("p6_alu83_{oname}_w64_{imm8:#x}_cf{}", cf as u8),
                    vec![0x48, 0x83, 0xc0 | (ext << 3), imm8],
                );
                tc.flags = if cf { all_one_flags } else { all_zero_flags };
                cases.push(tc);
            }
        }
        let mut tc_p = rand_case(
            &mut rng,
            format!("p6_push_imm8_{imm8:#x}"),
            vec![0x6a, imm8],
        );
        tc_p.regs[4] = RegInit::ScratchPtr(48);
        cases.push(tc_p);
    }
    for &imm32 in &[0x0000_0000u32, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff] {
        let mut b = vec![0x68];
        b.extend_from_slice(&imm32.to_le_bytes());
        let mut tc = rand_case(&mut rng, format!("p6_push_imm32_{imm32:#x}"), b);
        tc.regs[4] = RegInit::ScratchPtr(48);
        cases.push(tc);
    }

    // 14L. Deterministic pseudo-random fuzz sweep (~1,000 extra random vectors across ALU/shift/dshift/mul/cmov/setcc)
    for i in 0..1000usize {
        let kind = i % 10;
        let bytes = match kind {
            0 => {
                // Random AluBin W8/W16/W32/W64
                let (_, op) = alu_reg_opcodes[(rng.next_u64() as usize) % alu_reg_opcodes.len()];
                match (rng.next_u64() % 4) as u8 {
                    0 => vec![op - 1, 0xc0 | ((rng.next_u64() as u8) & 0x3f)],
                    1 => vec![0x66, op, 0xc0 | ((rng.next_u64() as u8) & 0x3f)],
                    2 => vec![op, 0xc0 | ((rng.next_u64() as u8) & 0x3f)],
                    _ => vec![
                        0x48 | ((rng.next_u64() as u8) & 0x05),
                        op,
                        0xc0 | ((rng.next_u64() as u8) & 0x3f),
                    ],
                }
            }
            1 => {
                // Random Shift imm8
                const EXTS: [u8; 5] = [0, 1, 4, 5, 7];
                let ext = EXTS[(rng.next_u64() as usize) % EXTS.len()];
                let imm = rng.next_u64() as u8;
                let reg = (rng.next_u64() as u8) & 7;
                match (rng.next_u64() % 4) as u8 {
                    0 => vec![0xc0, 0xc0 | (ext << 3) | reg, imm],
                    1 => vec![0x66, 0xc1, 0xc0 | (ext << 3) | reg, imm],
                    2 => vec![0xc1, 0xc0 | (ext << 3) | reg, imm],
                    _ => vec![0x48, 0xc1, 0xc0 | (ext << 3) | reg, imm],
                }
            }
            2 => {
                // Random AluBin imm8 (0x83)
                let ext = (rng.next_u64() as u8) & 7;
                let imm = rng.next_u64() as u8;
                vec![
                    0x48,
                    0x83,
                    0xc0 | (ext << 3) | ((rng.next_u64() as u8) & 7),
                    imm,
                ]
            }
            3 => {
                // Random DoubleShift imm8
                let op2 = if (rng.next_u64() & 1) == 0 {
                    0xa4
                } else {
                    0xac
                };
                let imm = rng.next_u64() as u8;
                match (rng.next_u64() % 3) as u8 {
                    0 => vec![0x66, 0x0f, op2, 0xd0, imm],
                    1 => vec![0x0f, op2, 0xd0, imm],
                    _ => vec![0x48, 0x0f, op2, 0xd0, imm],
                }
            }
            4 => {
                // Random AluUnary
                let (op8, opv, ext) = match rng.next_u64() % 4 {
                    0 => (0xfeu8, 0xffu8, 0u8),
                    1 => (0xfe, 0xff, 1),
                    2 => (0xf6, 0xf7, 2),
                    _ => (0xf6, 0xf7, 3),
                };
                let modrm = 0xc0 | (ext << 3) | ((rng.next_u64() as u8) & 7);
                match rng.next_u64() % 4 {
                    0 => vec![op8, modrm],
                    1 => vec![0x66, opv, modrm],
                    2 => vec![opv, modrm],
                    _ => vec![0x48, opv, modrm],
                }
            }
            5 => {
                // Random Mul/Imul 2-op/3-op
                let imm = rng.next_u64() as u8;
                match rng.next_u64() % 3 {
                    0 => vec![0x48, 0x0f, 0xaf, 0xc0 | ((rng.next_u64() as u8) & 0x3f)],
                    1 => vec![0x48, 0x6b, 0xc0 | ((rng.next_u64() as u8) & 0x3f), imm],
                    _ => vec![0x66, 0x0f, 0xaf, 0xc0 | ((rng.next_u64() as u8) & 0x3f)],
                }
            }
            6 => {
                // Random Cmovcc
                let cc = (rng.next_u64() as u8) & 0xf;
                match rng.next_u64() % 3 {
                    0 => vec![
                        0x66,
                        0x0f,
                        0x40 + cc,
                        0xc0 | ((rng.next_u64() as u8) & 0x3f),
                    ],
                    1 => vec![0x0f, 0x40 + cc, 0xc0 | ((rng.next_u64() as u8) & 0x3f)],
                    _ => vec![
                        0x48,
                        0x0f,
                        0x40 + cc,
                        0xc0 | ((rng.next_u64() as u8) & 0x3f),
                    ],
                }
            }
            7 => {
                // Random Setcc (including AH/SPL via REX)
                let cc = (rng.next_u64() as u8) & 0xf;
                let reg = (rng.next_u64() as u8) & 7;
                if (rng.next_u64() & 1) == 0 {
                    vec![0x0f, 0x90 + cc, 0xc0 | reg]
                } else {
                    vec![0x40, 0x0f, 0x90 + cc, 0xc0 | reg]
                }
            }
            8 => {
                // Random Lea SIB
                let scale = ((rng.next_u64() as u8) & 3) << 6;
                let idx = (rng.next_u64() as u8) & 7;
                let base = (rng.next_u64() as u8) & 7;
                let disp = rng.next_u64() as u8;
                // Avoid mod=00 base=5 disp32 mismatch; use mod=01 (disp8)
                vec![0x48, 0x8d, 0x44, scale | (idx << 3) | base, disp]
            }
            _ => {
                // Random Movzx/Movsx (safe W8->W16/32/64 and W16->W32/64, never 66 0F B7/BF!)
                let is_sx = (rng.next_u64() & 1) != 0;
                let op2 = if is_sx { 0xbe } else { 0xb6 };
                let reg = (rng.next_u64() as u8) & 0x3f;
                match rng.next_u64() % 4 {
                    0 => vec![0x0f, op2, 0xc0 | reg],
                    1 => vec![0x40, 0x0f, op2, 0xc0 | reg],
                    2 => vec![0x48, 0x0f, op2, 0xc0 | reg],
                    _ => vec![0x48, 0x0f, op2 + 1, 0xc0 | reg],
                }
            }
        };
        let mut tc = rand_case(&mut rng, format!("p6_rnd_{i}"), bytes);
        if kind == 1 || kind == 3 {
            // Keep RSP valid even if random modrm picks reg 4 (spl/sp/esp/rsp)
            tc.regs[4] = RegInit::ScratchPtr(48);
        }
        cases.push(tc);
    }

    cases
}

fn emit_movabs(code: &mut Vec<u8>, reg: u8, val: u64) {
    let rex = 0x48 | if reg >= 8 { 0x01 } else { 0 };
    code.push(rex);
    code.push(0xb8 + (reg & 7));
    code.extend_from_slice(&val.to_le_bytes());
}

fn emit_lea_rip(code: &mut Vec<u8>, text_rva: u32, reg: u8, target_rva: u32) {
    let rex = 0x48 | if reg >= 8 { 0x04 } else { 0 };
    let modrm = ((reg & 7) << 3) | 0x05;
    let next_rva = text_rva + (code.len() as u32) + 7;
    let disp = (target_rva as i64 - next_rva as i64) as i32;
    code.push(rex);
    code.push(0x8d);
    code.push(modrm);
    code.extend_from_slice(&disp.to_le_bytes());
}

fn emit_mov_to_rip_mem(code: &mut Vec<u8>, text_rva: u32, reg: u8, target_rva: u32) {
    let rex = 0x48 | if reg >= 8 { 0x04 } else { 0 };
    let modrm = ((reg & 7) << 3) | 0x05;
    let next_rva = text_rva + (code.len() as u32) + 7;
    let disp = (target_rva as i64 - next_rva as i64) as i32;
    code.push(rex);
    code.push(0x89);
    code.push(modrm);
    code.extend_from_slice(&disp.to_le_bytes());
}

fn emit_mov_from_rip_mem(code: &mut Vec<u8>, text_rva: u32, reg: u8, target_rva: u32) {
    let rex = 0x48 | if reg >= 8 { 0x04 } else { 0 };
    let modrm = ((reg & 7) << 3) | 0x05;
    let next_rva = text_rva + (code.len() as u32) + 7;
    let disp = (target_rva as i64 - next_rva as i64) as i32;
    code.push(rex);
    code.push(0x8b);
    code.push(modrm);
    code.extend_from_slice(&disp.to_le_bytes());
}

fn emit_call_rel32(code: &mut Vec<u8>, text_rva: u32, target_rva: u32) {
    let next_rva = text_rva + (code.len() as u32) + 5;
    let disp = (target_rva as i64 - next_rva as i64) as i32;
    code.push(0xe8);
    code.extend_from_slice(&disp.to_le_bytes());
}

/// Builds a 16-byte 64-bit IDT interrupt/trap gate descriptor (`type_attr = 0x8E`).
fn emit_set_idt_gate(
    text: &mut Vec<u8>,
    text_rva: u32,
    idt_rva: u32,
    vec_num: u8,
    handler_rva: u32,
) {
    let gate_rva = idt_rva + (vec_num as u32) * 16;
    emit_lea_rip(text, text_rva, 0, handler_rva);
    emit_lea_rip(text, text_rva, 2, gate_rva);
    text.extend_from_slice(&[0x66, 0x89, 0x02]); // mov word [rdx], ax
    text.extend_from_slice(&[0x8c, 0xc9]); // mov ecx, cs
    text.extend_from_slice(&[0x66, 0x89, 0x4a, 0x02]); // mov word [rdx+2], cx
    text.extend_from_slice(&[0x66, 0xc7, 0x42, 0x04, 0x00, 0x8e]); // mov word [rdx+4], 0x8e00
    text.extend_from_slice(&[0x48, 0xc1, 0xe8, 0x10]); // shr rax, 16
    text.extend_from_slice(&[0x66, 0x89, 0x42, 0x06]); // mov word [rdx+6], ax
    text.extend_from_slice(&[0x48, 0xc1, 0xe8, 0x10]); // shr rax, 16
    text.extend_from_slice(&[0x89, 0x42, 0x08]); // mov dword [rdx+8], eax
    text.extend_from_slice(&[0xc7, 0x42, 0x0c, 0x00, 0x00, 0x00, 0x00]); // mov dword [rdx+12], 0
}

/// Emits a zero-GPR-clobber 64-bit exception/IRQ handler stub for `vec_num`.
#[allow(clippy::too_many_arguments)]
fn emit_exc_handler(
    text: &mut Vec<u8>,
    text_rva: u32,
    vec_num: u64,
    has_err: bool,
    vec_rva: u32,
    err_rva: u32,
    rip_rva: u32,
    resume_rva_opt: Option<u32>,
    send_apic_eoi: bool,
) -> u32 {
    let handler_rva = text_rva + (text.len() as u32);
    text.push(0x50); // push rax
    emit_movabs(text, 0, vec_num);
    emit_mov_to_rip_mem(text, text_rva, 0, vec_rva);
    if has_err {
        text.extend_from_slice(&[0x48, 0x8b, 0x44, 0x24, 0x08]); // mov rax, [rsp+8]
    } else {
        text.extend_from_slice(&[0x31, 0xc0]); // xor eax, eax
    }
    emit_mov_to_rip_mem(text, text_rva, 0, err_rva);
    let rip_off = if has_err { 0x10u8 } else { 0x08u8 };
    text.extend_from_slice(&[0x48, 0x8b, 0x44, 0x24, rip_off]); // mov rax, [rsp+rip_off]
    emit_mov_to_rip_mem(text, text_rva, 0, rip_rva);
    if let Some(resume_rva) = resume_rva_opt {
        emit_lea_rip(text, text_rva, 0, resume_rva);
        text.extend_from_slice(&[0x48, 0x89, 0x44, 0x24, rip_off]); // mov [rsp+rip_off], rax
    }
    if send_apic_eoi {
        emit_movabs(text, 0, 0xfee0_00b0);
        text.extend_from_slice(&[0xc7, 0x00, 0x00, 0x00, 0x00, 0x00]); // mov dword [rax], 0
    }
    text.push(0x58); // pop rax
    if has_err {
        text.extend_from_slice(&[0x48, 0x83, 0xc4, 0x08]); // add rsp, 8
    }
    text.push(0x48);
    text.push(0xcf); // iretq
    handler_rva
}

/// Builds a minimal standalone 64-bit UEFI PE32+ image (`BOOTX64.EFI`) executing `cases`
/// sequentially with interrupts disabled (`cli`), plus ring-0 IDT-verified `STI`, `HLT`,
/// `IRETQ`, and `UD2` tests, printing results over `COM1` (`0x3f8`), then exiting QEMU
/// cleanly via `isa-debug-exit` (`0xf4`, status `33`).
fn build_qemu_harness_efi(cases: &[SemTestCase]) -> (Vec<u8>, Vec<i64>) {
    const TEXT_RVA: u32 = 0x1000;
    let text_max: usize = ((cases.len().saturating_mul(600) + 0x4000) + 0xfff) & !0xfff;
    let data_rva: u32 = TEXT_RVA + (text_max as u32);
    const DATA_SIZE: usize = 0x2000;
    let reloc_rva: u32 = data_rva + (DATA_SIZE as u32);
    const RELOC_SIZE: usize = 0x1000;
    let image_size: u32 = reloc_rva + (RELOC_SIZE as u32);

    let scratch_rva: u32 = data_rva;
    let rec_rva: u32 = data_rva + 0x080;
    let rflags_rva: u32 = data_rva + 0x100;
    let out_scratch_rva: u32 = data_rva + 0x108;
    let saved_rsp_rva: u32 = data_rva + 0x180;
    let caught_vec_rva: u32 = data_rva + 0x190;
    let caught_err_rva: u32 = data_rva + 0x198;
    let caught_rip_rva: u32 = data_rva + 0x1a0;
    let idtr_rva: u32 = data_rva + 0x1b0;
    let ctrl_out_rva: u32 = data_rva + 0x1c0;
    let idt_rva: u32 = data_rva + 0x1000;

    let mut text: Vec<u8> = Vec::with_capacity(65536);
    text.extend_from_slice(&[0xe9, 0, 0, 0, 0]);

    let putc_rva = TEXT_RVA + (text.len() as u32);
    text.extend_from_slice(&[
        0x88, 0xc4, 0xba, 0xfd, 0x03, 0x00, 0x00, 0xec, 0xa8, 0x20, 0x74, 0xfb, 0x88, 0xe0, 0xba,
        0xf8, 0x03, 0x00, 0x00, 0xee, 0xc3,
    ]);

    let dump_hex_rva = TEXT_RVA + (text.len() as u32);
    let loop_top = text.len();
    text.extend_from_slice(&[0x48, 0x85, 0xc9]);
    let jz_nl_pos = text.len();
    text.extend_from_slice(&[0x74, 0x00]);
    text.extend_from_slice(&[
        0x0f, 0xb6, 0x1e, 0x89, 0xd8, 0xc0, 0xe8, 0x04, 0x3c, 0x0a, 0x72, 0x02, 0x04, 0x27, 0x04,
        0x30,
    ]);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.extend_from_slice(&[
        0x89, 0xd8, 0x24, 0x0f, 0x3c, 0x0a, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30,
    ]);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.extend_from_slice(&[0x48, 0xff, 0xc6, 0x48, 0xff, 0xc9]);
    let jmp_back_disp = (loop_top as isize - (text.len() as isize + 2)) as i8;
    text.extend_from_slice(&[0xeb, jmp_back_disp as u8]);
    let nl_pos = text.len();
    text[jz_nl_pos + 1] = (nl_pos - (jz_nl_pos + 2)) as u8;
    text.extend_from_slice(&[0xb0, b'\n']);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.push(0xc3);

    // `ud_resume_rva`: target of `#UD`/`#DF`/`#GP` handlers.
    let ud_resume_rva = TEXT_RVA + (text.len() as u32);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, rec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 3, rec_rva + 24);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 1, rec_rva + 8);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    text.extend_from_slice(&[0x9c, 0x58, 0xfc]);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, rflags_rva);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, caught_vec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, caught_err_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 8);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, caught_rip_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 16);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, rflags_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 24);
    for &ch in b"CTRL_UD " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 6, ctrl_out_rva);
    emit_movabs(&mut text, 1, 32);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);
    let jmp_after_ud_pos = text.len();
    text.extend_from_slice(&[0xe9, 0, 0, 0, 0]);

    let isr_ud_rva = emit_exc_handler(
        &mut text,
        TEXT_RVA,
        6,
        false,
        caught_vec_rva,
        caught_err_rva,
        caught_rip_rva,
        Some(ud_resume_rva),
        false,
    );
    let isr_df_rva = emit_exc_handler(
        &mut text,
        TEXT_RVA,
        8,
        true,
        caught_vec_rva,
        caught_err_rva,
        caught_rip_rva,
        Some(ud_resume_rva),
        false,
    );
    let isr_gp_rva = emit_exc_handler(
        &mut text,
        TEXT_RVA,
        13,
        true,
        caught_vec_rva,
        caught_err_rva,
        caught_rip_rva,
        Some(ud_resume_rva),
        false,
    );
    let isr_irq40_rva = emit_exc_handler(
        &mut text,
        TEXT_RVA,
        0x40,
        false,
        caught_vec_rva,
        caught_err_rva,
        caught_rip_rva,
        None,
        true,
    );
    let isr_spurious_rva = {
        let h = TEXT_RVA + (text.len() as u32);
        text.push(0x50); // push rax
        emit_movabs(&mut text, 0, 0xfee0_00b0);
        text.extend_from_slice(&[0xc7, 0x00, 0x00, 0x00, 0x00, 0x00]); // APIC EOI
        text.push(0x58); // pop rax
        text.extend_from_slice(&[0x48, 0xcf]); // iretq
        h
    };

    let entry_off = text.len();
    text[1..5].copy_from_slice(&((entry_off as i32) - 5).to_le_bytes());

    text.push(0xfa);
    text.push(0xfc);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    text.extend_from_slice(&[0xb0, 0xff, 0xe6, 0x21, 0xe6, 0xa1]);

    for v in 0x20u8..=0xffu8 {
        emit_set_idt_gate(&mut text, TEXT_RVA, idt_rva, v, isr_spurious_rva);
    }
    emit_set_idt_gate(&mut text, TEXT_RVA, idt_rva, 6, isr_ud_rva);
    emit_set_idt_gate(&mut text, TEXT_RVA, idt_rva, 8, isr_df_rva);
    emit_set_idt_gate(&mut text, TEXT_RVA, idt_rva, 13, isr_gp_rva);
    emit_set_idt_gate(&mut text, TEXT_RVA, idt_rva, 0x40, isr_irq40_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 0, idtr_rva);
    text.extend_from_slice(&[0x66, 0xc7, 0x00, 0xff, 0x0f]);
    emit_lea_rip(&mut text, TEXT_RVA, 1, idt_rva);
    text.extend_from_slice(&[0x48, 0x89, 0x48, 0x02]);
    text.extend_from_slice(&[0x0f, 0x01, 0x18]);

    for &ch in b"BASE " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 0, scratch_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, rec_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 6, rec_rva);
    emit_movabs(&mut text, 1, 8);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    let mut inst_rel_offsets: Vec<i64> = Vec::with_capacity(cases.len());

    for tc in cases {
        text.push(0xfc);
        emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
        emit_lea_rip(&mut text, TEXT_RVA, 7, scratch_rva);
        for q in 0..8 {
            let word = u64::from_le_bytes(tc.scratch[q * 8..q * 8 + 8].try_into().unwrap());
            emit_movabs(&mut text, 0, word);
            text.extend_from_slice(&[0x48, 0x89, 0x47, (q * 8) as u8]);
        }
        let init_rf = pack_arch_flags(tc.flags);
        emit_movabs(&mut text, 0, init_rf);
        text.push(0x50);
        text.push(0x9d);
        for r in 0u8..16 {
            match tc.regs[r as usize] {
                RegInit::Val(v) => emit_movabs(&mut text, r, v),
                RegInit::ScratchPtr(off) => {
                    emit_lea_rip(&mut text, TEXT_RVA, r, scratch_rva + (off as u32))
                }
            }
        }
        let inst_rva = TEXT_RVA + (text.len() as u32);
        inst_rel_offsets.push((inst_rva as i64) - (scratch_rva as i64));
        text.extend_from_slice(&tc.inst_bytes);
        for r in 0u8..16 {
            emit_mov_to_rip_mem(&mut text, TEXT_RVA, r, rec_rva + (r as u32) * 8);
        }
        emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
        text.extend_from_slice(&[0x9c, 0x58, 0xfc]);
        emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, rflags_rva);
        emit_lea_rip(&mut text, TEXT_RVA, 6, scratch_rva);
        emit_lea_rip(&mut text, TEXT_RVA, 7, out_scratch_rva);
        emit_movabs(&mut text, 1, 8);
        text.extend_from_slice(&[0xf3, 0x48, 0xa5]);
        for &ch in b"TC " {
            text.extend_from_slice(&[0xb0, ch]);
            emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
        }
        emit_lea_rip(&mut text, TEXT_RVA, 6, rec_rva);
        emit_movabs(&mut text, 1, 200);
        emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);
    }

    // 1. `STI`
    text.extend_from_slice(&[0xfa, 0xfb, 0x9c, 0xfa, 0x58]);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva);
    for &ch in b"CTRL_STI " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 6, ctrl_out_rva);
    emit_movabs(&mut text, 1, 8);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    // 2. `HLT` via Local APIC timer one-shot on vector 0x40 (`sti; hlt; cli`).
    emit_movabs(&mut text, 0, 0);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, caught_vec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, caught_err_rva);
    emit_movabs(&mut text, 0, 0xfee0_00f0);
    text.extend_from_slice(&[0xc7, 0x00, 0xff, 0x01, 0x00, 0x00]);
    emit_movabs(&mut text, 0, 0xfee0_03e0);
    text.extend_from_slice(&[0xc7, 0x00, 0x0b, 0x00, 0x00, 0x00]);
    emit_movabs(&mut text, 0, 0xfee0_0320);
    text.extend_from_slice(&[0xc7, 0x00, 0x40, 0x00, 0x00, 0x00]);
    emit_movabs(&mut text, 0, 0xfee0_0380);
    text.extend_from_slice(&[0xc7, 0x00, 0x50, 0xc3, 0x00, 0x00]);
    // Wait for our APIC timer vector 0x40 (bounded loop ignores any pending OVMF timer IRQ 0x20).
    emit_movabs(&mut text, 1, 16);
    let hlt_loop_off = text.len();
    text.extend_from_slice(&[0xfb, 0xf4, 0xfa]); // sti; hlt; cli
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, caught_vec_rva);
    text.extend_from_slice(&[0x48, 0x83, 0xf8, 0x40]); // cmp rax, 0x40
    let je_hlt_done = text.len();
    text.extend_from_slice(&[0x74, 0x00]); // je .hlt_done
    text.extend_from_slice(&[0x48, 0xff, 0xc9]); // dec rcx
    let jnz_back = (hlt_loop_off as isize - (text.len() as isize + 2)) as i8;
    text.extend_from_slice(&[0x75, jnz_back as u8]); // jnz .hlt_loop
    let hlt_done_off = text.len();
    text[je_hlt_done + 1] = (hlt_done_off - (je_hlt_done + 2)) as u8;
    emit_movabs(&mut text, 0, 0xfee0_0320);
    text.extend_from_slice(&[0xc7, 0x00, 0x00, 0x00, 0x01, 0x00]);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, caught_vec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva);
    for &ch in b"CTRL_HLT " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 6, ctrl_out_rva);
    emit_movabs(&mut text, 1, 8);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    // 3. `IRETQ` (IF=1 and IF=0)
    for (label, rf_val) in [
        (&b"CTRL_IRETQ1 "[..], 0x0000_0000_0000_0a43u64),
        (&b"CTRL_IRETQ0 "[..], 0x0000_0000_0000_0883u64),
    ] {
        emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
        text.extend_from_slice(&[0x48, 0x89, 0xe3]);
        text.extend_from_slice(&[0x8c, 0xd0, 0x48, 0x0f, 0xb7, 0xc0, 0x50, 0x53]);
        emit_movabs(&mut text, 0, rf_val);
        text.push(0x50);
        text.extend_from_slice(&[0x8c, 0xc8, 0x48, 0x0f, 0xb7, 0xc0, 0x50]);
        let lea_rip_pos = text.len();
        text.extend_from_slice(&[0x48, 0x8d, 0x05, 0, 0, 0, 0, 0x50]);
        emit_movabs(&mut text, 1, 0xdead_beef_1234_5678);
        text.extend_from_slice(&[0x48, 0xcf]);
        let after_iretq_off = text.len();
        let disp = (after_iretq_off as i32) - ((lea_rip_pos + 7) as i32);
        text[lea_rip_pos + 3..lea_rip_pos + 7].copy_from_slice(&disp.to_le_bytes());
        text.extend_from_slice(&[0x9c, 0xfa, 0x58]);
        emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva);
        emit_mov_to_rip_mem(&mut text, TEXT_RVA, 1, ctrl_out_rva + 8);
        emit_mov_to_rip_mem(&mut text, TEXT_RVA, 4, ctrl_out_rva + 16);
        for &ch in label {
            text.extend_from_slice(&[0xb0, ch]);
            emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
        }
        emit_lea_rip(&mut text, TEXT_RVA, 6, ctrl_out_rva);
        emit_movabs(&mut text, 1, 24);
        emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);
    }

    // 4. `UD2` -> `#UD` (vec 6, err 0, exact RIP, GPRs & RFLAGS preserved)
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    emit_movabs(&mut text, 0, 0);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, caught_vec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, caught_err_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, caught_rip_rva);
    let ud2_store_lea_pos = text.len();
    text.extend_from_slice(&[0x48, 0x8d, 0x05, 0, 0, 0, 0]);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 32);
    emit_movabs(&mut text, 0, 0x0000_0000_0000_0843);
    text.extend_from_slice(&[0x50, 0x9d]);
    emit_movabs(&mut text, 0, 0x1122_3344_5566_7788);
    emit_movabs(&mut text, 3, 0xaabb_ccdd_eeff_0011);
    emit_movabs(&mut text, 1, 0x0102_0304_0506_0708);
    let ud2_inst_off = text.len();
    let ud2_disp = (ud2_inst_off as i32) - ((ud2_store_lea_pos + 7) as i32);
    text[ud2_store_lea_pos + 3..ud2_store_lea_pos + 7].copy_from_slice(&ud2_disp.to_le_bytes());
    text.extend_from_slice(&[0x0f, 0x0b]);

    let after_ud_off = text.len();
    let after_ud_disp = (after_ud_off as i32) - ((jmp_after_ud_pos + 5) as i32);
    text[jmp_after_ud_pos + 1..jmp_after_ud_pos + 5].copy_from_slice(&after_ud_disp.to_le_bytes());

    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 32);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, rec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 8);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, rec_rva + 24);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 16);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, rec_rva + 8);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, ctrl_out_rva + 24);
    for &ch in b"CTRL_UD_EXP " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 6, ctrl_out_rva);
    emit_movabs(&mut text, 1, 32);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    for &ch in b"DONE\n" {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    text.extend_from_slice(&[0xb0, 0x10, 0xe6, 0xf4, 0xf4]);
    assert!(
        text.len() <= text_max,
        "generated QEMU test .text ({}) exceeded {text_max}",
        text.len()
    );

    let hdr_size = 0x400usize;
    let total_file_size = hdr_size + text_max + DATA_SIZE + RELOC_SIZE;
    let mut pe = vec![0u8; total_file_size];
    pe[0..2].copy_from_slice(b"MZ");
    pe[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
    let coff = 0x84usize;
    pe[0x80..0x84].copy_from_slice(b"PE\0\0");
    pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes());
    pe[coff + 2..coff + 4].copy_from_slice(&3u16.to_le_bytes());
    pe[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes());
    pe[coff + 18..coff + 20].copy_from_slice(&0x0022u16.to_le_bytes());
    let opt = coff + 20;
    pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes());
    pe[opt + 4..opt + 8].copy_from_slice(&(text_max as u32).to_le_bytes());
    pe[opt + 8..opt + 12].copy_from_slice(&((DATA_SIZE + RELOC_SIZE) as u32).to_le_bytes());
    pe[opt + 16..opt + 20].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[opt + 20..opt + 24].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[opt + 24..opt + 32].copy_from_slice(&0x0000_0001_4000_0000u64.to_le_bytes());
    pe[opt + 32..opt + 36].copy_from_slice(&0x1000u32.to_le_bytes());
    pe[opt + 36..opt + 40].copy_from_slice(&0x200u32.to_le_bytes());
    pe[opt + 56..opt + 60].copy_from_slice(&image_size.to_le_bytes());
    pe[opt + 60..opt + 64].copy_from_slice(&(hdr_size as u32).to_le_bytes());
    pe[opt + 68..opt + 70].copy_from_slice(&10u16.to_le_bytes());
    pe[opt + 72..opt + 80].copy_from_slice(&0x100000u64.to_le_bytes());
    pe[opt + 80..opt + 88].copy_from_slice(&0x10000u64.to_le_bytes());
    pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());
    let reloc_dd = opt + 112 + 5 * 8;
    pe[reloc_dd..reloc_dd + 4].copy_from_slice(&reloc_rva.to_le_bytes());
    pe[reloc_dd + 4..reloc_dd + 8].copy_from_slice(&8u32.to_le_bytes());

    let write_sec = |buf: &mut [u8],
                     idx: usize,
                     name: &[u8; 8],
                     vsize: u32,
                     vaddr: u32,
                     rsize: u32,
                     rptr: u32,
                     chars: u32| {
        let sh = opt + 240 + idx * 40;
        buf[sh..sh + 8].copy_from_slice(name);
        buf[sh + 8..sh + 12].copy_from_slice(&vsize.to_le_bytes());
        buf[sh + 12..sh + 16].copy_from_slice(&vaddr.to_le_bytes());
        buf[sh + 16..sh + 20].copy_from_slice(&rsize.to_le_bytes());
        buf[sh + 20..sh + 24].copy_from_slice(&rptr.to_le_bytes());
        buf[sh + 36..sh + 40].copy_from_slice(&chars.to_le_bytes());
    };
    let text_fo = hdr_size;
    let data_fo = text_fo + text_max;
    let reloc_fo = data_fo + DATA_SIZE;
    write_sec(
        &mut pe,
        0,
        b".text\0\0\0",
        text_max as u32,
        TEXT_RVA,
        text_max as u32,
        text_fo as u32,
        0x6000_0020,
    );
    write_sec(
        &mut pe,
        1,
        b".data\0\0\0",
        DATA_SIZE as u32,
        data_rva,
        DATA_SIZE as u32,
        data_fo as u32,
        0xc000_0040,
    );
    write_sec(
        &mut pe,
        2,
        b".reloc\0\0",
        RELOC_SIZE as u32,
        reloc_rva,
        RELOC_SIZE as u32,
        reloc_fo as u32,
        0x4200_0040,
    );
    pe[text_fo..text_fo + text.len()].copy_from_slice(&text);
    pe[reloc_fo..reloc_fo + 4].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[reloc_fo + 4..reloc_fo + 8].copy_from_slice(&8u32.to_le_bytes());
    (pe, inst_rel_offsets)
}

fn decode_hex_exact(hex: &str, expected_bytes: usize) -> Result<Vec<u8>> {
    let h = hex.trim();
    if h.len() != expected_bytes * 2 {
        return Err(format!(
            "expected {} hex chars, got {} (`{h}`)",
            expected_bytes * 2,
            h.len()
        ));
    }
    let mut out = Vec::with_capacity(expected_bytes);
    for i in 0..expected_bytes {
        out.push(
            u8::from_str_radix(&h[i * 2..i * 2 + 2], 16)
                .map_err(|e| format!("bad hex byte in `{h}`: {e}"))?,
        );
    }
    Ok(out)
}

pub fn verify_semantics_against_qemu() -> Result<usize> {
    let cases = build_differential_test_cases();
    for tc in &cases {
        let (_, dec_len) = decode_x86_64(&tc.inst_bytes, 0, 0x1000).ok_or_else(|| {
            format!(
                "pre-flight decode_x86_64 rejected differential test case `{}` ({:02x?})",
                tc.name, tc.inst_bytes
            )
        })?;
        if dec_len != tc.inst_bytes.len() {
            return Err(format!(
                "pre-flight decode_x86_64 length mismatch on `{}`: got {dec_len}, expected {}",
                tc.name,
                tc.inst_bytes.len()
            ));
        }
    }
    let (efi_bytes, inst_rel_offsets) = build_qemu_harness_efi(&cases);
    let work_dir = build_dir().join("p4-sem-check");
    fs::create_dir_all(&work_dir).map_err(|e| e.to_string())?;
    let disk_raw = work_dir.join("sem-disk.raw");
    let log_path = work_dir.join("sem-qemu.log");
    write_gpt_fat16_disk(&disk_raw, &efi_bytes)?;

    let mut cmd = qemu_base_command(&disk_raw, "user,id=n0")?;
    let log_file = fs::File::create(&log_path).map_err(|e| e.to_string())?;
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(log_file.try_clone().map_err(|e| e.to_string())?)
        .stderr(log_file)
        .spawn()
        .map_err(|e| format!("spawn qemu for semantics check: {e}"))?;

    let deadline = Instant::now() + Duration::from_secs(120);
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(s);
        }
        if Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        thread::sleep(Duration::from_millis(50));
    };
    let output = fs::read_to_string(&log_path).unwrap_or_default();
    match status {
        Some(s) if s.code() == Some(QEMU_SUCCESS_STATUS) => {}
        other => {
            let lines: Vec<&str> = output.lines().collect();
            let tail = lines[lines.len().saturating_sub(25)..].join("\n");
            return Err(format!(
                "QEMU differential semantics harness failed ({other:?}); log at {}\n--- tail ---\n{tail}",
                log_path.display()
            ));
        }
    }

    let mut scratch_base_opt: Option<u64> = None;
    let mut qemu_records: Vec<ConcreteSnap> = Vec::with_capacity(cases.len());
    let (
        mut ctrl_sti,
        mut ctrl_hlt,
        mut ctrl_iretq1,
        mut ctrl_iretq0,
        mut ctrl_ud,
        mut ctrl_ud_exp,
    ) = (None, None, None, None, None, None);
    let mut saw_done = false;
    for raw_line in output.lines() {
        let line = raw_line.trim_end_matches('\r').trim();
        if let Some(rest) = line.strip_prefix("BASE ") {
            scratch_base_opt = Some(u64::from_le_bytes(
                decode_hex_exact(rest, 8)?.try_into().unwrap(),
            ));
        } else if let Some(rest) = line.strip_prefix("TC ") {
            let raw = decode_hex_exact(rest, 200)?;
            let mut regs = [0u64; 16];
            for r in 0..16 {
                regs[r] = u64::from_le_bytes(raw[r * 8..r * 8 + 8].try_into().unwrap());
            }
            let rflags = u64::from_le_bytes(raw[128..136].try_into().unwrap());
            let mut scratch = [0u8; 64];
            scratch.copy_from_slice(&raw[136..200]);
            qemu_records.push(ConcreteSnap {
                regs,
                flags: unpack_arch_flags(rflags),
                scratch,
            });
        } else if let Some(rest) = line.strip_prefix("CTRL_STI ") {
            ctrl_sti = Some(u64::from_le_bytes(
                decode_hex_exact(rest, 8)?.try_into().unwrap(),
            ));
        } else if let Some(rest) = line.strip_prefix("CTRL_HLT ") {
            ctrl_hlt = Some(u64::from_le_bytes(
                decode_hex_exact(rest, 8)?.try_into().unwrap(),
            ));
        } else if let Some(rest) = line.strip_prefix("CTRL_IRETQ1 ") {
            let r = decode_hex_exact(rest, 24)?;
            ctrl_iretq1 = Some([
                u64::from_le_bytes(r[0..8].try_into().unwrap()),
                u64::from_le_bytes(r[8..16].try_into().unwrap()),
                u64::from_le_bytes(r[16..24].try_into().unwrap()),
            ]);
        } else if let Some(rest) = line.strip_prefix("CTRL_IRETQ0 ") {
            let r = decode_hex_exact(rest, 24)?;
            ctrl_iretq0 = Some([
                u64::from_le_bytes(r[0..8].try_into().unwrap()),
                u64::from_le_bytes(r[8..16].try_into().unwrap()),
                u64::from_le_bytes(r[16..24].try_into().unwrap()),
            ]);
        } else if let Some(rest) = line.strip_prefix("CTRL_UD ") {
            let r = decode_hex_exact(rest, 32)?;
            ctrl_ud = Some([
                u64::from_le_bytes(r[0..8].try_into().unwrap()),
                u64::from_le_bytes(r[8..16].try_into().unwrap()),
                u64::from_le_bytes(r[16..24].try_into().unwrap()),
                u64::from_le_bytes(r[24..32].try_into().unwrap()),
            ]);
        } else if let Some(rest) = line.strip_prefix("CTRL_UD_EXP ") {
            let r = decode_hex_exact(rest, 32)?;
            ctrl_ud_exp = Some([
                u64::from_le_bytes(r[0..8].try_into().unwrap()),
                u64::from_le_bytes(r[8..16].try_into().unwrap()),
                u64::from_le_bytes(r[16..24].try_into().unwrap()),
                u64::from_le_bytes(r[24..32].try_into().unwrap()),
            ]);
        } else if line == "DONE" {
            saw_done = true;
        }
    }

    let scratch_base = scratch_base_opt.ok_or("missing `BASE` line from QEMU semantics harness")?;
    if !saw_done || qemu_records.len() != cases.len() {
        return Err(format!(
            "incomplete QEMU semantics output: saw_done={saw_done}, got {} records for {}",
            qemu_records.len(),
            cases.len()
        ));
    }
    if (ctrl_sti.ok_or("missing CTRL_STI")? & (1 << 9)) == 0 {
        return Err("QEMU ring-0 STI failed to set IF=1".into());
    }
    if ctrl_hlt.ok_or("missing CTRL_HLT")? != 0x40 {
        return Err("QEMU ring-0 HLT did not wake on APIC timer vec 0x40".into());
    }
    let [iq1_rf, iq1_rcx, _] = ctrl_iretq1.ok_or("missing CTRL_IRETQ1")?;
    if (iq1_rf & 0x0ed5) != (0x0a43 & 0x0ed5) || iq1_rcx != 0xdead_beef_1234_5678 {
        return Err(format!(
            "QEMU ring-0 IRETQ(IF=1) mismatch: rflags={iq1_rf:#x}, rcx={iq1_rcx:#x}"
        ));
    }
    let [iq0_rf, iq0_rcx, _] = ctrl_iretq0.ok_or("missing CTRL_IRETQ0")?;
    if (iq0_rf & 0x0ed5) != (0x0883 & 0x0ed5) || iq0_rcx != 0xdead_beef_1234_5678 {
        return Err(format!(
            "QEMU ring-0 IRETQ(IF=0) mismatch: rflags={iq0_rf:#x}, rcx={iq0_rcx:#x}"
        ));
    }
    let [ud_vec, ud_err, ud_rip, ud_rf] = ctrl_ud.ok_or("missing CTRL_UD")?;
    let [ud_exp_rip, ud_rax, ud_rbx, ud_rcx] = ctrl_ud_exp.ok_or("missing CTRL_UD_EXP")?;
    if ud_vec != 6
        || ud_err != 0
        || ud_rip != ud_exp_rip
        || (ud_rf & 0x0cd5) != (0x0843 & 0x0cd5)
        || ud_rax != 0x1122_3344_5566_7788
        || ud_rbx != 0xaabb_ccdd_eeff_0011
        || ud_rcx != 0x0102_0304_0506_0708
    {
        return Err(format!(
            "QEMU ring-0 UD2 mismatch: vec={ud_vec} err={ud_err} rip={ud_rip:#x} exp={ud_exp_rip:#x} rf={ud_rf:#x}"
        ));
    }

    let (mut stepper_checked, mut fallback_checked) = (0usize, 0usize);
    for (idx, (tc, qemu_snap)) in cases.iter().zip(qemu_records.iter()).enumerate() {
        let inst_rip = (scratch_base as i64 + inst_rel_offsets[idx]) as u64;
        let (inst, dec_len) = decode_x86_64(&tc.inst_bytes, 0, inst_rip).ok_or_else(|| {
            format!(
                "decoder failed on differential test case `{}` ({:02x?})",
                tc.name, tc.inst_bytes
            )
        })?;
        let mut pre_regs = [0u64; 16];
        for (dst_r, init_r) in pre_regs.iter_mut().zip(tc.regs.iter()) {
            *dst_r = match *init_r {
                RegInit::Val(v) => v,
                RegInit::ScratchPtr(off) => scratch_base.wrapping_add(off),
            };
        }
        let pre = ConcreteSnap {
            regs: pre_regs,
            flags: tc.flags,
            scratch: tc.scratch,
        };
        let sdm_def = sdm_defined_flag_mask(inst, &pre);
        let (model_snap, rel_flags, model_rip, reg_pub_mask) =
            eval_model_on_snap(inst, dec_len, inst_rip, scratch_base, &pre, Some(qemu_snap))?;
        let mut masked_qemu = qemu_snap.clone();
        for (r, &mask) in reg_pub_mask.iter().enumerate() {
            if mask != u64::MAX {
                masked_qemu.regs[r] &= mask;
            }
        }
        let strict_pub = !matches!(
            inst,
            X86Inst::Shift { width, count, .. } | X86Inst::DoubleShift { width, count, .. } if {
                let raw_c = match count { ShiftCount::Imm(c) => c, ShiftCount::Cl => (pre.regs[1] & 0xff) as u8 };
                let cnt = raw_c & if width == Width::W64 { 63 } else { 31 };
                let bits = match width { Width::W8 => 8, Width::W16 => 16, Width::W32 => 32, Width::W64 => 64 };
                cnt >= bits
            }
        );
        compare_snap_with_sdm_mask(
            &tc.name,
            &model_snap,
            rel_flags,
            sdm_def,
            strict_pub,
            model_rip,
            inst_rip.wrapping_add(dec_len as u64),
            &masked_qemu,
        )?;
        if step_inst_ct_supports(inst) {
            stepper_checked += 1;
        } else {
            fallback_checked += 1;
        }
    }

    eprintln!(
        "xtask: PASS: QEMU TCG differential semantics check verified {} instruction vectors + 5 ring-0 control/trap checks (STI, HLT, IRETQ IF=1/0, UD2) ({} via step_inst_ct_exec, {} via eval_system_atomic_inst)",
        cases.len(),
        stepper_checked,
        fallback_checked,
    );
    Ok(cases.len() + 5)
}

// ============================================================================
// Part C: Broadwell TCG Differential Semantics Check for BMI2/ADX & VEX SIMD
//         (Full R8..R15, YMM0..YMM15, wired `ptr_off`, unaligned VMOVDQA #GP)
// ============================================================================

#[derive(Clone)]
struct SimdSemCase {
    name: String,
    inst_bytes: Vec<u8>,
    gprs: [u64; 16],
    ptr_reg: Option<(u8, usize)>,
    expect_gp: bool,
    flags: ArchFlags,
    scratch: [u8; 64],
    ymm: [[u8; 32]; 16],
}

fn enc_vex2_rxb(r: u8, vvvv: u8, l: u8, pp: u8, op: u8, tail: &[u8]) -> Vec<u8> {
    let mut v = vec![
        0xc5,
        ((!r & 1) << 7) | ((!vvvv & 0x0f) << 3) | ((l & 1) << 2) | (pp & 3),
        op,
    ];
    v.extend_from_slice(tail);
    v
}

fn enc_vex2(vvvv: u8, l: u8, pp: u8, op: u8, tail: &[u8]) -> Vec<u8> {
    enc_vex2_rxb(0, vvvv, l, pp, op, tail)
}

#[allow(clippy::too_many_arguments)]
fn enc_vex3_rxb(
    r: u8,
    x: u8,
    b: u8,
    map: u8,
    w: u8,
    vvvv: u8,
    l: u8,
    pp: u8,
    op: u8,
    tail: &[u8],
) -> Vec<u8> {
    let mut v = vec![
        0xc4,
        ((!r & 1) << 7) | ((!x & 1) << 6) | ((!b & 1) << 5) | (map & 0x1f),
        ((w & 1) << 7) | ((!vvvv & 0x0f) << 3) | ((l & 1) << 2) | (pp & 3),
        op,
    ];
    v.extend_from_slice(tail);
    v
}

fn enc_vex3(map: u8, w: u8, vvvv: u8, l: u8, pp: u8, op: u8, tail: &[u8]) -> Vec<u8> {
    enc_vex3_rxb(0, 0, 0, map, w, vvvv, l, pp, op, tail)
}

fn build_simd_qemu_test_cases() -> Vec<SimdSemCase> {
    let mut rng = SplitMix64(0x5349_4d44_4354_0002);
    let mut cases: Vec<SimdSemCase> = Vec::new();
    let rand_bytes = |r: &mut SplitMix64, out: &mut [u8]| {
        for chunk in out.chunks_mut(8) {
            let w = r.next_u64().to_le_bytes();
            let n = chunk.len();
            chunk.copy_from_slice(&w[..n]);
        }
    };
    let mut make_case =
        |name: String, inst_bytes: Vec<u8>, ptr_reg: Option<(u8, usize)>, flags: ArchFlags| {
            let mut gprs = [0u64; 16];
            for g in &mut gprs {
                *g = rng.next_u64();
            }
            let mut scratch = [0u8; 64];
            rand_bytes(&mut rng, &mut scratch);
            let mut ymm = [[0u8; 32]; 16];
            for y in &mut ymm {
                rand_bytes(&mut rng, y);
            }
            SimdSemCase {
                name,
                inst_bytes,
                gprs,
                ptr_reg,
                expect_gp: false,
                flags,
                scratch,
                ymm,
            }
        };

    let f_zero = ArchFlags {
        cf: false,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    };
    let f_cf = ArchFlags { cf: true, ..f_zero };
    let f_of = ArchFlags { of: true, ..f_zero };
    let f_all = ArchFlags {
        cf: true,
        pf: true,
        af: true,
        zf: true,
        sf: true,
        of: true,
        df: false,
    };
    let flags_set = [f_zero, f_cf, f_of, f_all];

    // 1. BMI2 `MULX` (32/64-bit, reg & mem, `dst_hi == dst_lo`, high regs `R8..R15`)
    let mulx_edges: &[(u64, u64)] = &[
        (0, 0),
        (1, 1),
        (u64::MAX, u64::MAX),
        (0x8000_0000_0000_0000, 2),
        (0xffff_ffff, 0xffff_ffff),
        (0x1234_5678_9abc_def0, 0xfedc_ba98_7654_3211),
        (0x0000_0001_0000_0000, 0x0000_0001_0000_0000),
        (0x7fff_ffff_ffff_ffff, 0x7fff_ffff_ffff_ffff),
    ];
    for &(rdx_v, src_v) in mulx_edges {
        for &fl in &flags_set {
            for w in [0u8, 1u8] {
                let mut c = make_case(
                    format!("mulx_w{w}_rr_{rdx_v:#x}_{src_v:#x}"),
                    enc_vex3(2, w, 3, 0, 3, 0xf6, &[0xc1]),
                    None,
                    fl,
                );
                c.gprs[1] = src_v;
                c.gprs[2] = rdx_v;
                cases.push(c);
            }
            let mut cs = make_case(
                format!("mulx_same_dst_{rdx_v:#x}_{src_v:#x}"),
                enc_vex3(2, 1, 0, 0, 3, 0xf6, &[0xc1]),
                None,
                fl,
            );
            cs.gprs[1] = src_v;
            cs.gprs[2] = rdx_v;
            cases.push(cs);
            let mut cm = make_case(
                format!("mulx_mem_{rdx_v:#x}"),
                enc_vex3(2, 1, 3, 0, 3, 0xf6, &[0x07]),
                Some((7, 0)),
                fl,
            );
            cm.gprs[2] = rdx_v;
            cm.scratch[0..8].copy_from_slice(&src_v.to_le_bytes());
            cases.push(cm);
        }
    }
    for &(rdx_v, src_v) in &mulx_edges[..4] {
        let mut ch = make_case(
            format!("mulx_r8_r9_r10_{rdx_v:#x}"),
            enc_vex3_rxb(1, 0, 1, 2, 1, 9, 0, 3, 0xf6, &[0xc2]),
            None,
            f_cf,
        );
        ch.gprs[2] = rdx_v;
        ch.gprs[10] = src_v;
        cases.push(ch);
        let mut cmh = make_case(
            format!("mulx_r15_r14_r12mem_{rdx_v:#x}"),
            enc_vex3_rxb(1, 0, 1, 2, 1, 14, 0, 3, 0xf6, &[0x3c, 0x24]),
            Some((12, 8)),
            f_of,
        );
        cmh.gprs[2] = rdx_v;
        cmh.scratch[8..16].copy_from_slice(&src_v.to_le_bytes());
        cases.push(cmh);
    }

    // 2. ADX `ADCX` & `ADOX` (32/64-bit, reg & mem, high regs `R8..R15`)
    let adx_edges: &[(u64, u64)] = &[
        (0, 0),
        (u64::MAX, 0),
        (u64::MAX, 1),
        (u64::MAX, u64::MAX),
        (0xffff_ffff, 1),
        (0xffff_ffff, 0xffff_ffff),
        (0x7fff_ffff_ffff_ffff, 1),
        (0x8000_0000_0000_0000, 0x8000_0000_0000_0000),
    ];
    for &(a_v, b_v) in adx_edges {
        for &fl in &flags_set {
            for (name, pfx) in [("adcx", 0x66u8), ("adox", 0xf3u8)] {
                for is_64 in [false, true] {
                    let bytes = if is_64 {
                        vec![pfx, 0x48, 0x0f, 0x38, 0xf6, 0xc3]
                    } else {
                        vec![pfx, 0x0f, 0x38, 0xf6, 0xc3]
                    };
                    let mut c = make_case(
                        format!("{name}_64_{is_64}_{a_v:#x}_{b_v:#x}"),
                        bytes,
                        None,
                        fl,
                    );
                    c.gprs[0] = a_v;
                    c.gprs[3] = b_v;
                    cases.push(c);
                }
                let mut cm = make_case(
                    format!("{name}_mem_{a_v:#x}"),
                    vec![pfx, 0x48, 0x0f, 0x38, 0xf6, 0x07],
                    Some((7, 0)),
                    fl,
                );
                cm.gprs[0] = a_v;
                cm.scratch[0..8].copy_from_slice(&b_v.to_le_bytes());
                cases.push(cm);
            }
        }
    }
    for (name, pfx) in [("adcx", 0x66u8), ("adox", 0xf3u8)] {
        let mut c1 = make_case(
            format!("{name}_r15_r14"),
            vec![pfx, 0x4d, 0x0f, 0x38, 0xf6, 0xfe],
            None,
            f_all,
        );
        c1.gprs[15] = u64::MAX;
        c1.gprs[14] = 1;
        cases.push(c1);
        let mut c2 = make_case(
            format!("{name}_r12_r13mem_unalign3"),
            vec![pfx, 0x4d, 0x0f, 0x38, 0xf6, 0x65, 0x00],
            Some((13, 3)),
            f_cf,
        );
        c2.gprs[12] = 0x1234_5678_9abc_def0;
        cases.push(c2);
    }

    // 3. `PXOR` (low & high XMM), `VZEROUPPER`, `VZEROALL`
    for i in 0..8usize {
        cases.push(make_case(
            format!("pxor_xmm0_xmm1_{i}"),
            vec![0x66, 0x0f, 0xef, 0xc1],
            None,
            f_all,
        ));
        cases.push(make_case(
            format!("pxor_xmm8_xmm15_{i}"),
            vec![0x66, 0x45, 0x0f, 0xef, 0xc7],
            None,
            f_cf,
        ));
        cases.push(make_case(
            format!("vzeroupper_{i}"),
            enc_vex2(0, 0, 0, 0x77, &[]),
            None,
            f_of,
        ));
        cases.push(make_case(
            format!("vzeroall_{i}"),
            enc_vex2(0, 1, 0, 0x77, &[]),
            None,
            f_all,
        ));
    }

    // 4. Explicit unaligned `VMOVDQU` (`ptr_off = 1, 3, 7, 15, 16`) & `#GP(0)` on unaligned `VMOVDQA`
    for &off in &[1usize, 3, 7, 15, 16] {
        for l in [0u8, 1u8] {
            let aligned_ok = if l == 1 {
                off.is_multiple_of(32)
            } else {
                off.is_multiple_of(16)
            };
            cases.push(make_case(
                format!("vmovdqu_unalign_ld_l{l}_off{off}"),
                enc_vex2(0, l, 2, 0x6f, &[0x07]),
                Some((7, off)),
                f_zero,
            ));
            cases.push(make_case(
                format!("vmovdqu_unalign_st_l{l}_off{off}"),
                enc_vex2(0, l, 2, 0x7f, &[0x07]),
                Some((7, off)),
                f_cf,
            ));
            cases.push(make_case(
                format!("vmovdqu_ymm11_r13_l{l}_off{off}"),
                enc_vex3_rxb(1, 0, 1, 1, 0, 0, l, 2, 0x6f, &[0x5d, 0x00]),
                Some((13, off)),
                f_of,
            ));
            let mut c_ld = make_case(
                format!("vmovdqa_align_ld_l{l}_off{off}"),
                enc_vex2(0, l, 1, 0x6f, &[0x07]),
                Some((7, off)),
                f_all,
            );
            c_ld.expect_gp = !aligned_ok;
            cases.push(c_ld);
            let mut c_st = make_case(
                format!("vmovdqa_align_st_l{l}_off{off}"),
                enc_vex2(0, l, 1, 0x7f, &[0x07]),
                Some((7, off)),
                f_zero,
            );
            c_st.expect_gp = !aligned_ok;
            cases.push(c_st);
        }
    }

    // 5. Explicit `VEX.R`, `VEX.X`, `VEX.B` high-register coverage (`YMM8..YMM15`, `R8..R15`, SIB)
    cases.push(make_case(
        "vpxor_ymm13_ymm14_ymm15".into(),
        enc_vex3_rxb(1, 0, 1, 1, 0, 14, 1, 1, 0xef, &[0xef]),
        None,
        f_zero,
    ));
    {
        let mut csib = make_case(
            "vmovdqu_ymm12_sib_r12_r13x2".into(),
            enc_vex3_rxb(1, 1, 1, 1, 0, 0, 1, 2, 0x6f, &[0x24, 0x6c]),
            Some((12, 5)),
            f_cf,
        );
        csib.gprs[13] = 4;
        cases.push(csib);
    }
    cases.push(make_case(
        "vmovd_xmm14_r11d".into(),
        enc_vex3_rxb(1, 0, 1, 1, 0, 0, 0, 1, 0x6e, &[0xf3]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vmovq_xmm15_r12".into(),
        enc_vex3_rxb(1, 0, 1, 1, 1, 0, 0, 1, 0x6e, &[0xfc]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vmovd_r9d_xmm10".into(),
        enc_vex3_rxb(1, 0, 1, 1, 0, 0, 0, 1, 0x7e, &[0xd1]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vmovq_r8_xmm13".into(),
        enc_vex3_rxb(1, 0, 1, 1, 1, 0, 0, 1, 0x7e, &[0xe8]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vpshufb_ymm9_ymm10_ymm11".into(),
        enc_vex3_rxb(1, 0, 1, 2, 0, 10, 1, 1, 0x00, &[0xcb]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vpermd_ymm12_ymm13_ymm14".into(),
        enc_vex3_rxb(1, 0, 1, 2, 0, 13, 1, 1, 0x36, &[0xe6]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vpermq_ymm15_ymm8".into(),
        enc_vex3_rxb(1, 0, 1, 3, 1, 0, 1, 1, 0x00, &[0xf8, 0xb1]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vaesenc_xmm11_xmm12_xmm13".into(),
        enc_vex3_rxb(1, 0, 1, 2, 0, 12, 0, 1, 0xdc, &[0xdd]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vpclmulqdq_xmm14_xmm15_xmm8".into(),
        enc_vex3_rxb(1, 0, 1, 3, 0, 15, 0, 1, 0x44, &[0xf0, 0x11]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vpalignr_ymm8_ymm9_ymm10".into(),
        enc_vex3_rxb(1, 0, 1, 3, 0, 9, 1, 1, 0x0f, &[0xc2, 0x05]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vinserti128_ymm10_ymm11_xmm12".into(),
        enc_vex3_rxb(1, 0, 1, 3, 0, 11, 1, 1, 0x38, &[0xd4, 0x01]),
        None,
        f_zero,
    ));
    cases.push(make_case(
        "vextracti128_xmm13_ymm14".into(),
        enc_vex3_rxb(1, 0, 1, 3, 0, 0, 1, 1, 0x39, &[0xf5, 0x01]),
        None,
        f_zero,
    ));

    // 6. Standard Moves & Broadcasts
    for l in [0u8, 1u8] {
        for i in 0..8usize {
            cases.push(make_case(
                format!("vmovdqa_reg_l{l}_{i}"),
                enc_vex2(0, l, 1, 0x6f, &[0xc1]),
                None,
                f_zero,
            ));
            cases.push(make_case(
                format!("vmovdqu_reg_l{l}_{i}"),
                enc_vex2(0, l, 2, 0x6f, &[0xc1]),
                None,
                f_zero,
            ));
            cases.push(make_case(
                format!("vmovdqa_ld_l{l}_{i}"),
                enc_vex2(0, l, 1, 0x6f, &[0x07]),
                Some((7, 0)),
                f_cf,
            ));
            cases.push(make_case(
                format!("vmovdqu_ld_l{l}_{i}"),
                enc_vex2(0, l, 2, 0x6f, &[0x07]),
                Some((7, 0)),
                f_of,
            ));
            cases.push(make_case(
                format!("vmovdqa_st_l{l}_{i}"),
                enc_vex2(0, l, 1, 0x7f, &[0x07]),
                Some((7, 0)),
                f_all,
            ));
            cases.push(make_case(
                format!("vmovdqu_st_l{l}_{i}"),
                enc_vex2(0, l, 2, 0x7f, &[0x07]),
                Some((7, 0)),
                f_zero,
            ));
            for (bn, bop) in [("b", 0x78u8), ("w", 0x79), ("d", 0x58), ("q", 0x59)] {
                cases.push(make_case(
                    format!("vpbroadcast{bn}_reg_l{l}_{i}"),
                    enc_vex3(2, 0, 0, l, 1, bop, &[0xc1]),
                    None,
                    f_zero,
                ));
                cases.push(make_case(
                    format!("vpbroadcast{bn}_mem_l{l}_{i}"),
                    enc_vex3(2, 0, 0, l, 1, bop, &[0x07]),
                    Some((7, i % 7)),
                    f_zero,
                ));
            }
        }
    }
    for i in 0..8usize {
        cases.push(make_case(
            format!("vmovd_to_r_{i}"),
            enc_vex2(0, 0, 1, 0x6e, &[0xc0]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovd_to_m_{i}"),
            enc_vex2(0, 0, 1, 0x6e, &[0x07]),
            Some((7, i % 5)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovd_from_r_{i}"),
            enc_vex2(0, 0, 1, 0x7e, &[0xc0]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovd_from_m_{i}"),
            enc_vex2(0, 0, 1, 0x7e, &[0x07]),
            Some((7, i % 5)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovq_to_r_{i}"),
            enc_vex3(1, 1, 0, 0, 1, 0x6e, &[0xc0]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovq_to_m_f3_{i}"),
            enc_vex2(0, 0, 2, 0x7e, &[0x07]),
            Some((7, i % 7)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovq_from_r_{i}"),
            enc_vex3(1, 1, 0, 0, 1, 0x7e, &[0xc0]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovq_from_m_d6_{i}"),
            enc_vex2(0, 0, 1, 0xd6, &[0x07]),
            Some((7, i % 7)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vbroadcasti128_{i}"),
            enc_vex3(2, 0, 0, 1, 1, 0x5a, &[0x07]),
            Some((7, i % 16)),
            f_zero,
        ));
    }

    // 7. Map1 66 ALU ops
    let map1_alu: &[(&str, u8)] = &[
        ("vpunpcklbw", 0x60),
        ("vpunpcklwd", 0x61),
        ("vpunpckldq", 0x62),
        ("vpcmpgtw", 0x65),
        ("vpunpckhbw", 0x68),
        ("vpunpckhwd", 0x69),
        ("vpunpckhdq", 0x6a),
        ("vpunpcklqdq", 0x6c),
        ("vpunpckhqdq", 0x6d),
        ("vpcmpeqb", 0x74),
        ("vpcmpeqw", 0x75),
        ("vpcmpeqd", 0x76),
        ("vpaddq", 0xd4),
        ("vpmullw", 0xd5),
        ("vpand", 0xdb),
        ("vpandn", 0xdf),
        ("vpmulhuw", 0xe4),
        ("vpmulhw", 0xe5),
        ("vpor", 0xeb),
        ("vpxor", 0xef),
        ("vpmuludq", 0xf4),
        ("vpsubb", 0xf8),
        ("vpsubw", 0xf9),
        ("vpsubd", 0xfa),
        ("vpsubq", 0xfb),
        ("vpaddb", 0xfc),
        ("vpaddw", 0xfd),
        ("vpaddd", 0xfe),
    ];
    for &(name, op) in map1_alu {
        for l in [0u8, 1u8] {
            for i in 0..4usize {
                cases.push(make_case(
                    format!("{name}_l{l}_rr_{i}"),
                    enc_vex2(1, l, 1, op, &[0xc2]),
                    None,
                    f_cf,
                ));
                if i == 0 {
                    cases.push(make_case(
                        format!("{name}_l{l}_mem_{i}"),
                        enc_vex2(1, l, 1, op, &[0x07]),
                        Some((7, 0)),
                        f_of,
                    ));
                    cases.push(make_case(
                        format!("{name}_l{l}_self"),
                        enc_vex2(1, l, 1, op, &[0xc1]),
                        None,
                        f_all,
                    ));
                }
            }
        }
    }

    // 8. Map2 66: `VPSHUFB`, `VPERMD`, `VAESENC`/`VAESENCLAST`
    for l in [0u8, 1u8] {
        for i in 0..16usize {
            let mut c = make_case(
                format!("vpshufb_l{l}_{i}"),
                enc_vex3(2, 0, 1, l, 1, 0x00, &[0xc2]),
                None,
                f_zero,
            );
            if i == 0 {
                for b in (0..32).step_by(2) {
                    c.ymm[2][b] |= 0x80;
                }
            }
            cases.push(c);
        }
    }
    for i in 0..16usize {
        cases.push(make_case(
            format!("vpermd_{i}"),
            enc_vex3(2, 0, 1, 1, 1, 0x36, &[0xc2]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vaesenc_rr_{i}"),
            enc_vex3(2, 0, 1, 0, 1, 0xdc, &[0xc2]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vaesenclast_rr_{i}"),
            enc_vex3(2, 0, 1, 0, 1, 0xdd, &[0xc2]),
            None,
            f_zero,
        ));
    }
    for i in 0..4usize {
        cases.push(make_case(
            format!("vaesenc_mem_{i}"),
            enc_vex3(2, 0, 1, 0, 1, 0xdc, &[0x07]),
            Some((7, i * 3)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vaesenclast_mem_{i}"),
            enc_vex3(2, 0, 1, 0, 1, 0xdd, &[0x07]),
            Some((7, i * 3)),
            f_zero,
        ));
    }

    // 9. Immediate shifts
    let shifts: &[(&str, u8, u8, &[u8])] = &[
        ("vpsrlw", 0x71, 2, &[0, 1, 7, 15, 16, 255]),
        ("vpsraw", 0x71, 4, &[0, 1, 7, 15, 16, 255]),
        ("vpsllw", 0x71, 6, &[0, 1, 7, 15, 16, 255]),
        ("vpsrld", 0x72, 2, &[0, 1, 13, 31, 32, 255]),
        ("vpsrad", 0x72, 4, &[0, 1, 13, 31, 32, 255]),
        ("vpslld", 0x72, 6, &[0, 1, 13, 31, 32, 255]),
        ("vpsrlq", 0x73, 2, &[0, 1, 19, 63, 64, 255]),
        ("vpsllq", 0x73, 6, &[0, 1, 19, 63, 64, 255]),
        ("vpsrldq", 0x73, 3, &[0, 1, 8, 15, 16, 255]),
        ("vpslldq", 0x73, 7, &[0, 1, 8, 15, 16, 255]),
    ];
    for &(name, op, ext, imms) in shifts {
        for l in [0u8, 1u8] {
            for &imm in imms {
                let mut c = make_case(
                    format!("{name}_l{l}_imm{imm}"),
                    enc_vex2(0, l, 1, op, &[0xc0 | (ext << 3) | 1, imm]),
                    None,
                    f_zero,
                );
                if name.starts_with("vpsra") {
                    c.ymm[1][3] |= 0x80;
                    c.ymm[1][19] |= 0x80;
                }
                cases.push(c);
            }
        }
    }

    // 10. Immediate shuffles / permutes / AES keygen assist
    for l in [0u8, 1u8] {
        for &imm in &[0x00u8, 0x1b, 0x39, 0x4e, 0x93, 0xb1, 0xd8, 0xe4, 0xff] {
            cases.push(make_case(
                format!("vpshufd_l{l}_{imm:#x}"),
                enc_vex2(0, l, 1, 0x70, &[0xc1, imm]),
                None,
                f_zero,
            ));
            cases.push(make_case(
                format!("vpshuflw_l{l}_{imm:#x}"),
                enc_vex2(0, l, 3, 0x70, &[0xc1, imm]),
                None,
                f_zero,
            ));
            cases.push(make_case(
                format!("vpshufhw_l{l}_{imm:#x}"),
                enc_vex2(0, l, 2, 0x70, &[0xc1, imm]),
                None,
                f_zero,
            ));
        }
    }
    for &imm in &[0x00u8, 0x1b, 0x39, 0x4e, 0x93, 0xb1, 0xd8, 0xe4, 0xff] {
        cases.push(make_case(
            format!("vpermq_{imm:#x}"),
            enc_vex3(3, 1, 0, 1, 1, 0x00, &[0xc1, imm]),
            None,
            f_zero,
        ));
    }
    for imm in [
        0x01u8, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36, 0x6c, 0xd8,
    ] {
        cases.push(make_case(
            format!("vaeskeygenassist_r_{imm:#x}"),
            enc_vex3(3, 0, 0, 0, 1, 0xdf, &[0xc1, imm]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vaeskeygenassist_m_{imm:#x}"),
            enc_vex3(3, 0, 0, 0, 1, 0xdf, &[0x07, imm]),
            Some((7, 0)),
            f_zero,
        ));
    }

    // 11. `SimdBinImmOp` & `VEXTRACTI128`
    for &imm in &[0x00u8, 0x01, 0x10, 0x11] {
        for i in 0..6usize {
            cases.push(make_case(
                format!("vpclmulqdq_r_{imm:#x}_{i}"),
                enc_vex3(3, 0, 1, 0, 1, 0x44, &[0xc2, imm]),
                None,
                f_zero,
            ));
            if i < 2 {
                cases.push(make_case(
                    format!("vpclmulqdq_m_{imm:#x}_{i}"),
                    enc_vex3(3, 0, 1, 0, 1, 0x44, &[0x07, imm]),
                    Some((7, i * 5)),
                    f_zero,
                ));
            }
        }
    }
    for l in [0u8, 1u8] {
        for &imm in &[0u8, 1, 4, 8, 15, 16, 20, 31, 32, 255] {
            cases.push(make_case(
                format!("vpalignr_l{l}_{imm}"),
                enc_vex3(3, 0, 1, l, 1, 0x0f, &[0xc2, imm]),
                None,
                f_zero,
            ));
        }
        for &imm in &[0x00u8, 0x55, 0xaa, 0x0f, 0xf0, 0x3c, 0xc3, 0xff] {
            cases.push(make_case(
                format!("vpblendd_l{l}_{imm:#x}"),
                enc_vex3(3, 0, 1, l, 1, 0x02, &[0xc2, imm]),
                None,
                f_zero,
            ));
            cases.push(make_case(
                format!("vpblendw_l{l}_{imm:#x}"),
                enc_vex3(3, 0, 1, l, 1, 0x0e, &[0xc2, imm]),
                None,
                f_zero,
            ));
        }
    }
    for &imm in &[
        0x00u8, 0x01, 0x02, 0x03, 0x12, 0x20, 0x21, 0x30, 0x31, 0x08, 0x80, 0x88, 0x3f,
    ] {
        cases.push(make_case(
            format!("vperm2i128_{imm:#x}"),
            enc_vex3(3, 0, 1, 1, 1, 0x46, &[0xc2, imm]),
            None,
            f_zero,
        ));
    }
    for &imm in &[0u8, 1, 2, 3, 0xfe, 0xff] {
        cases.push(make_case(
            format!("vinserti128_r_{imm:#x}"),
            enc_vex3(3, 0, 1, 1, 1, 0x38, &[0xc2, imm]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vinserti128_m_{imm:#x}"),
            enc_vex3(3, 0, 1, 1, 1, 0x38, &[0x07, imm]),
            Some((7, 3)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vextracti128_r_{imm:#x}"),
            enc_vex3(3, 0, 0, 1, 1, 0x39, &[0xc1, imm]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vextracti128_m_{imm:#x}"),
            enc_vex3(3, 0, 0, 1, 1, 0x39, &[0x07, imm]),
            Some((7, 3)),
            f_zero,
        ));
    }

    // 11b. Targeted corner cases closing 5 SIMD differential-test blind spots.
    // (1) `vpmuludq` (L=1, 256-bit): unsigned 0xFFFF_FFFF^2, dirty odd dwords [63:32],
    //     and high-register YMM8..15 with unaligned [r13 + 3] memory operand.
    {
        let pack_u32x8 = |v: [u32; 8]| -> [u8; 32] {
            let mut out = [0u8; 32];
            for (i, &w) in v.iter().enumerate() {
                out[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
            }
            out
        };
        let a_bytes = pack_u32x8([
            0xffff_ffff,
            0xdead_beef,
            0xffff_ffff,
            0xffff_ffff,
            0x8000_0000,
            0xdead_beef,
            0x7fff_ffff,
            0xffff_ffff,
        ]);
        let b_bytes = pack_u32x8([
            0xffff_ffff,
            0xffff_ffff,
            0x8000_0001,
            0xdead_beef,
            0xffff_ffff,
            0xffff_ffff,
            0x8000_0000,
            0xdead_beef,
        ]);
        let mut cr = make_case(
            "vpmuludq_l1_unsigned_dirty_odd_hi_rr".into(),
            enc_vex3_rxb(1, 0, 1, 1, 0, 12, 1, 1, 0xf4, &[0xdd]),
            None,
            f_zero,
        );
        cr.ymm[12] = a_bytes;
        cr.ymm[13] = b_bytes;
        cases.push(cr);

        let mut cm_off = make_case(
            "vpmuludq_l1_unsigned_dirty_odd_ymm10_r13_off3".into(),
            enc_vex3_rxb(1, 0, 1, 1, 0, 14, 1, 1, 0xf4, &[0x55, 0x00]),
            Some((13, 3)),
            f_cf,
        );
        cm_off.ymm[14] = a_bytes;
        cm_off.scratch[3..35].copy_from_slice(&b_bytes);
        cases.push(cm_off);

        let mut cm_disp = make_case(
            "vpmuludq_l1_unsigned_dirty_odd_ymm15_r13_disp3".into(),
            enc_vex3_rxb(1, 0, 1, 1, 0, 9, 1, 1, 0xf4, &[0x7d, 0x03]),
            Some((13, 0)),
            f_of,
        );
        cm_disp.ymm[9] = b_bytes;
        cm_disp.scratch[3..35].copy_from_slice(&a_bytes);
        cases.push(cm_disp);
    }

    // (2) `vpaddq` (L=1, 256-bit): u64::MAX + 1 -> 0 and u64::MAX + u64::MAX verifying
    //     zero carry bleed across qword (63->64) and 128-bit (127->128) lane boundaries.
    {
        let pack_u64x4 = |v: [u64; 4]| -> [u8; 32] {
            let mut out = [0u8; 32];
            for (i, &w) in v.iter().enumerate() {
                out[i * 8..i * 8 + 8].copy_from_slice(&w.to_le_bytes());
            }
            out
        };
        let vpaddq_vectors: &[(&str, [u64; 4], [u64; 4])] = &[
            (
                "carry_bleed_zero_adj",
                [u64::MAX, 0, u64::MAX, 0],
                [1, 0, 1, 0],
            ),
            (
                "max_plus_max_and_one",
                [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
                [1, u64::MAX, u64::MAX, 1],
            ),
            (
                "all_max_plus_max",
                [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
                [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
            ),
        ];
        for &(tag, a, b) in vpaddq_vectors {
            let mut c = make_case(
                format!("vpaddq_l1_{tag}_hi_rr"),
                enc_vex3_rxb(1, 0, 1, 1, 0, 10, 1, 1, 0xd4, &[0xcb]),
                None,
                f_all,
            );
            c.ymm[10] = pack_u64x4(a);
            c.ymm[11] = pack_u64x4(b);
            cases.push(c);

            let mut cm = make_case(
                format!("vpaddq_l1_{tag}_r13_off3"),
                enc_vex3_rxb(1, 0, 1, 1, 0, 13, 1, 1, 0xd4, &[0x65, 0x00]),
                Some((13, 3)),
                f_zero,
            );
            cm.ymm[13] = pack_u64x4(a);
            cm.scratch[3..35].copy_from_slice(&pack_u64x4(b));
            cases.push(cm);
        }
    }

    // (3) `vpbroadcastd` / `vpbroadcastq` (L=1, 256-bit): high dst YMM8..15 (VEX.R=0)
    //     from high base [r12/r13 + disp] (VEX.B=0, SIB and disp8) at unaligned offsets 1..=7.
    for &(bn, bop) in &[("d", 0x58u8), ("q", 0x59u8)] {
        for off in 1u8..=7 {
            let dst = 8u8 + off; // YMM9..YMM15
            cases.push(make_case(
                format!("vpbroadcast{bn}_l1_ymm{dst}_r13_disp{off}"),
                enc_vex3_rxb(1, 0, 1, 2, 0, 0, 1, 1, bop, &[0x45 | ((dst & 7) << 3), off]),
                Some((13, 0)),
                f_zero,
            ));
            let dst_sib = 8u8 + (7 - off); // YMM8..YMM14
            cases.push(make_case(
                format!("vpbroadcast{bn}_l1_ymm{dst_sib}_r12_sib_disp{off}"),
                enc_vex3_rxb(
                    1,
                    0,
                    1,
                    2,
                    0,
                    0,
                    1,
                    1,
                    bop,
                    &[0x44 | ((dst_sib & 7) << 3), 0x24, off],
                ),
                Some((12, 0)),
                f_cf,
            ));
        }
    }

    // (4) `vpsrlq` / `vpsllq` (L=1, 256-bit): high dst = vvvv in 8..=15 AND high src = rm in 8..=15
    //     (VEX3, VEX.B=0) at exact Poly1305 shift counts {2, 12, 14, 26, 40, 52}.
    {
        let poly_shifts: &[u8] = &[2, 12, 14, 26, 40, 52];
        let pat: [u8; 32] = [
            0xff, 0xff, 0xff, 0x0f, 0xfc, 0xff, 0xff, 0x8f, 0x55, 0xaa, 0x33, 0xcc, 0x0f, 0xf0,
            0xaa, 0x55, 0xff, 0x00, 0xff, 0x00, 0x81, 0x42, 0x24, 0x18, 0x01, 0x02, 0x04, 0x08,
            0x10, 0x20, 0x40, 0x80,
        ];
        for &(name, ext) in &[("vpsrlq", 2u8), ("vpsllq", 6u8)] {
            for (idx, &imm) in poly_shifts.iter().enumerate() {
                let dst = 8u8 + (idx as u8); // 8..=13
                let src = 15u8 - (idx as u8); // 15..=10
                let modrm = 0xc0 | (ext << 3) | (src & 7);
                let mut c = make_case(
                    format!("{name}_l1_ymm{dst}_ymm{src}_imm{imm}"),
                    enc_vex3_rxb(0, 0, 1, 1, 0, dst, 1, 1, 0x73, &[modrm, imm]),
                    None,
                    f_zero,
                );
                c.ymm[src as usize] = pat;
                cases.push(c);
            }
            // Also exercise vvvv = 14, 15 and rm = 8, 9
            for &(dst, src, imm) in &[(14u8, 8u8, 26u8), (15u8, 9u8, 40u8)] {
                let modrm = 0xc0 | (ext << 3) | (src & 7);
                let mut c = make_case(
                    format!("{name}_l1_ymm{dst}_ymm{src}_imm{imm}"),
                    enc_vex3_rxb(0, 0, 1, 1, 0, dst, 1, 1, 0x73, &[modrm, imm]),
                    None,
                    f_of,
                );
                c.ymm[src as usize] = [0xffu8; 32];
                cases.push(c);
            }
        }
    }

    // (5) `vpclmulqdq` (L=0, 128-bit): all 4 selectors {0x00, 0x01, 0x10, 0x11} + non-canonical
    //     ignored immediate bits {0x02, 0x21, 0xee} on XMM8..15 with MSB bit 63 = 1 operands.
    {
        let pack_u64x2 = |lo: u64, hi: u64| -> [u8; 16] {
            let mut out = [0u8; 16];
            out[0..8].copy_from_slice(&lo.to_le_bytes());
            out[8..16].copy_from_slice(&hi.to_le_bytes());
            out
        };
        let a128 = pack_u64x2(0x8000_0000_0000_0001, 0xffff_ffff_ffff_ffff);
        let b128 = pack_u64x2(0x8000_0000_0000_0000, 0xc000_0000_0000_0003);
        let imms: &[u8] = &[0x00, 0x01, 0x10, 0x11, 0x02, 0x21, 0xee];
        for (idx, &imm) in imms.iter().enumerate() {
            let dst = 8u8 + ((idx as u8) & 7);
            let src1 = 8u8 + (((idx as u8) + 3) & 7);
            let src2 = 8u8 + (((idx as u8) + 5) & 7);
            let modrm_rr = 0xc0 | ((dst & 7) << 3) | (src2 & 7);
            let mut cr = make_case(
                format!("vpclmulqdq_hi_msb_rr_imm{imm:#x}"),
                enc_vex3_rxb(1, 0, 1, 3, 0, src1, 0, 1, 0x44, &[modrm_rr, imm]),
                None,
                f_zero,
            );
            cr.ymm[src1 as usize][..16].copy_from_slice(&a128);
            cr.ymm[src2 as usize][..16].copy_from_slice(&b128);
            cases.push(cr);

            let modrm_m = 0x45 | ((dst & 7) << 3);
            let mut cm = make_case(
                format!("vpclmulqdq_hi_msb_r13_off3_imm{imm:#x}"),
                enc_vex3_rxb(1, 0, 1, 3, 0, src1, 0, 1, 0x44, &[modrm_m, 0x00, imm]),
                Some((13, 3)),
                f_cf,
            );
            cm.ymm[src1 as usize][..16].copy_from_slice(&a128);
            cm.scratch[3..19].copy_from_slice(&b128);
            cases.push(cm);
        }
    }

    // 12. Deterministic fuzz sweep across ALL registers (`0..16`)
    let mut fuzz_rng = SplitMix64(0x5349_4d44_4655_5a5a);
    let extra_ops: &[u8] = &[
        0xef, 0xdb, 0xdf, 0xeb, 0xfc, 0xfd, 0xfe, 0xd4, 0xf8, 0xf9, 0xfa, 0xfb, 0xd5, 0xe4, 0xe5,
        0xf4, 0x65, 0x74, 0x75, 0x76,
    ];
    for i in 0..600usize {
        let l = (i as u8) & 1;
        let dst = (fuzz_rng.next_u64() as u8) & 15;
        let src1 = (fuzz_rng.next_u64() as u8) & 15;
        let src2 = (fuzz_rng.next_u64() as u8) & 15;
        let (r, b) = (dst >> 3, src2 >> 3);
        let modrm = 0xc0 | ((dst & 7) << 3) | (src2 & 7);
        let c = match i % 6 {
            0 => make_case(
                format!("fuzz_alu_{i}"),
                enc_vex3_rxb(
                    r,
                    0,
                    b,
                    1,
                    0,
                    src1,
                    l,
                    1,
                    extra_ops[(fuzz_rng.next_u64() as usize) % extra_ops.len()],
                    &[modrm],
                ),
                None,
                flags_set[i % 4],
            ),
            1 => make_case(
                format!("fuzz_vpshufb_{i}"),
                enc_vex3_rxb(r, 0, b, 2, 0, src1, l, 1, 0x00, &[modrm]),
                None,
                f_zero,
            ),
            2 => make_case(
                format!("fuzz_vaesenc_{i}"),
                enc_vex3_rxb(r, 0, b, 2, 0, src1, 0, 1, 0xdc, &[modrm]),
                None,
                f_zero,
            ),
            3 => make_case(
                format!("fuzz_vpclmul_{i}"),
                enc_vex3_rxb(
                    r,
                    0,
                    b,
                    3,
                    0,
                    src1,
                    0,
                    1,
                    0x44,
                    &[modrm, fuzz_rng.next_u64() as u8 & 0x11],
                ),
                None,
                f_zero,
            ),
            4 => make_case(
                format!("fuzz_vpalignr_{i}"),
                enc_vex3_rxb(
                    r,
                    0,
                    b,
                    3,
                    0,
                    src1,
                    l,
                    1,
                    0x0f,
                    &[modrm, fuzz_rng.next_u64() as u8 & 0x3f],
                ),
                None,
                f_zero,
            ),
            _ => make_case(
                format!("fuzz_vpshufd_{i}"),
                enc_vex3_rxb(
                    r,
                    0,
                    b,
                    1,
                    0,
                    0,
                    l,
                    1,
                    0x70,
                    &[modrm, fuzz_rng.next_u64() as u8],
                ),
                None,
                f_zero,
            ),
        };
        cases.push(c);
    }
    cases
}

fn emit_vmovdqu_store_rdi(text: &mut Vec<u8>, r: u8, disp32: u32) {
    if r < 8 {
        text.extend_from_slice(&[0xc5, 0xfe, 0x7f, 0x87 | (r << 3)]);
    } else {
        text.extend_from_slice(&[0xc4, 0x61, 0x7e, 0x7f, 0x87 | ((r & 7) << 3)]);
    }
    text.extend_from_slice(&disp32.to_le_bytes());
}

fn emit_vmovdqu_load_r14(text: &mut Vec<u8>, r: u8, disp32: u32) {
    let r_inv = if r >= 8 { 0u8 } else { 1u8 };
    let b1 = (r_inv << 7) | (1 << 6) | 1;
    text.extend_from_slice(&[0xc4, b1, 0x7e, 0x6f, 0x86 | ((r & 7) << 3)]);
    text.extend_from_slice(&disp32.to_le_bytes());
}

fn build_simd_qemu_harness_efi(cases: &[SimdSemCase]) -> Vec<u8> {
    const TEXT_RVA: u32 = 0x1000;
    const TEXT_SIZE: usize = 0x10000;
    let data_rva: u32 = TEXT_RVA + (TEXT_SIZE as u32);
    const REC_IN_SIZE: usize = 720;
    const REC_OUT_SIZE: usize = 728;
    let table_size_aligned = ((cases.len() * REC_IN_SIZE) + 0xfff) & !0xfff;
    let data_size: usize = 0x2000 + table_size_aligned;
    let reloc_rva: u32 = data_rva + (data_size as u32);
    const RELOC_SIZE: usize = 0x1000;
    let image_size: u32 = reloc_rva + (RELOC_SIZE as u32);

    let scratch_rva = data_rva;
    let out_rva = data_rva + 0x080;
    let stage_gprs_rva = data_rva + 0x400;
    let stage_rf_rva = data_rva + 0x480;
    let saved_rsp_rva = data_rva + 0x500;
    let saved_idx_rva = data_rva + 0x508;
    let saved_ptr_rva = data_rva + 0x510;
    let cur_stub_rva = data_rva + 0x518;
    let mxcsr_rva = data_rva + 0x520;
    let caught_vec_rva = data_rva + 0x528;
    let caught_err_rva = data_rva + 0x530;
    let caught_rip_rva = data_rva + 0x538;
    let idtr_rva = data_rva + 0x540;
    let idt_rva = data_rva + 0x1000;
    let stubs_base_rva = TEXT_RVA + 0x1000;
    let table_rva = data_rva + 0x2000;

    let mut stub_map: BTreeMap<Vec<u8>, u32> = BTreeMap::new();
    let mut stubs_buf: Vec<u8> = Vec::new();
    let mut case_stub_offs: Vec<u32> = Vec::with_capacity(cases.len());
    for tc in cases {
        let off = *stub_map.entry(tc.inst_bytes.clone()).or_insert_with(|| {
            let o = stubs_buf.len() as u32;
            stubs_buf.extend_from_slice(&tc.inst_bytes);
            stubs_buf.push(0xc3);
            o
        });
        case_stub_offs.push(off);
    }
    assert!(
        0x1000 + stubs_buf.len() <= TEXT_SIZE,
        "SIMD stubs overflow TEXT_SIZE"
    );

    let mut text: Vec<u8> = Vec::with_capacity(TEXT_SIZE);
    text.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
    let putc_rva = TEXT_RVA + (text.len() as u32);
    text.extend_from_slice(&[
        0x88, 0xc4, 0xba, 0xfd, 0x03, 0x00, 0x00, 0xec, 0xa8, 0x20, 0x74, 0xfb, 0x88, 0xe0, 0xba,
        0xf8, 0x03, 0x00, 0x00, 0xee, 0xc3,
    ]);
    let dump_hex_rva = TEXT_RVA + (text.len() as u32);
    let loop_top = text.len();
    text.extend_from_slice(&[0x48, 0x85, 0xc9]);
    let jz_nl = text.len();
    text.extend_from_slice(&[0x74, 0x00]);
    text.extend_from_slice(&[
        0x0f, 0xb6, 0x1e, 0x89, 0xd8, 0xc0, 0xe8, 0x04, 0x3c, 0x0a, 0x72, 0x02, 0x04, 0x27, 0x04,
        0x30,
    ]);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.extend_from_slice(&[
        0x89, 0xd8, 0x24, 0x0f, 0x3c, 0x0a, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30,
    ]);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.extend_from_slice(&[0x48, 0xff, 0xc6, 0x48, 0xff, 0xc9]);
    let jb_disp = (loop_top as isize - (text.len() as isize + 2)) as i8;
    text.extend_from_slice(&[0xeb, jb_disp as u8]);
    let nl = text.len();
    text[jz_nl + 1] = (nl - (jz_nl + 2)) as u8;
    text.extend_from_slice(&[0xb0, b'\n']);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.push(0xc3);

    let jmp_resume_pos = text.len();
    let trap_resume_rva = TEXT_RVA + (jmp_resume_pos as u32);
    text.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
    let isr_gp_rva = emit_exc_handler(
        &mut text,
        TEXT_RVA,
        13,
        true,
        caught_vec_rva,
        caught_err_rva,
        caught_rip_rva,
        Some(trap_resume_rva),
        false,
    );
    let isr_ud_rva = emit_exc_handler(
        &mut text,
        TEXT_RVA,
        6,
        false,
        caught_vec_rva,
        caught_err_rva,
        caught_rip_rva,
        Some(trap_resume_rva),
        false,
    );

    let entry_off = text.len();
    text[1..5].copy_from_slice(&((entry_off as i32) - 5).to_le_bytes());
    text.extend_from_slice(&[0xfa, 0xfc]);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    emit_set_idt_gate(&mut text, TEXT_RVA, idt_rva, 6, isr_ud_rva);
    emit_set_idt_gate(&mut text, TEXT_RVA, idt_rva, 13, isr_gp_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 0, idtr_rva);
    text.extend_from_slice(&[0x66, 0xc7, 0x00, 0xff, 0x0f]);
    emit_lea_rip(&mut text, TEXT_RVA, 1, idt_rva);
    text.extend_from_slice(&[0x48, 0x89, 0x48, 0x02, 0x0f, 0x01, 0x18]);
    text.extend_from_slice(&[
        0x0f, 0x20, 0xc0, 0x48, 0x83, 0xe0, 0xfb, 0x48, 0x83, 0xc8, 0x02, 0x0f, 0x22, 0xc0, 0x0f,
        0x20, 0xe0, 0x48, 0x0d, 0x00, 0x06, 0x04, 0x00, 0x0f, 0x22, 0xe0,
    ]);
    let ldmx_disp = (mxcsr_rva as i32) - ((TEXT_RVA as i32) + (text.len() as i32) + 7);
    text.extend_from_slice(&[0x0f, 0xae, 0x15]);
    text.extend_from_slice(&ldmx_disp.to_le_bytes());
    text.extend_from_slice(&[
        0x31, 0xc9, 0x0f, 0x01, 0xd0, 0x83, 0xc8, 0x06, 0x0f, 0x01, 0xd1,
    ]);

    for &ch in b"BASE " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 0, scratch_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, out_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 6, out_rva);
    emit_movabs(&mut text, 1, 8);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    emit_movabs(&mut text, 0, 0);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, saved_idx_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 0, table_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, saved_ptr_rva);

    let main_loop_rva = TEXT_RVA + (text.len() as u32);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, saved_idx_rva);
    emit_movabs(&mut text, 1, cases.len() as u64);
    text.extend_from_slice(&[0x48, 0x39, 0xc8]);
    let jge_done_pos = text.len();
    text.extend_from_slice(&[0x0f, 0x8d, 0, 0, 0, 0]);

    emit_movabs(&mut text, 0, 0);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, caught_vec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, caught_err_rva);

    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 14, saved_ptr_rva);
    text.extend_from_slice(&[0x41, 0x8b, 0x06]);
    emit_lea_rip(&mut text, TEXT_RVA, 1, stubs_base_rva);
    text.extend_from_slice(&[0x48, 0x01, 0xc8]);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, cur_stub_rva);

    text.extend_from_slice(&[0x49, 0x8d, 0xb6]);
    text.extend_from_slice(&0x90u32.to_le_bytes());
    emit_lea_rip(&mut text, TEXT_RVA, 7, scratch_rva);
    emit_movabs(&mut text, 1, 8);
    text.extend_from_slice(&[0xfc, 0xf3, 0x48, 0xa5]);

    text.extend_from_slice(&[0x49, 0x8d, 0x76, 0x08]);
    emit_lea_rip(&mut text, TEXT_RVA, 7, stage_gprs_rva);
    emit_movabs(&mut text, 1, 16);
    text.extend_from_slice(&[0xfc, 0xf3, 0x48, 0xa5]);

    // Wire `ptr_reg` (`byte [r14+4]`) AND `ptr_off` (`byte [r14+5]`) for ANY GPR 0..15!
    text.extend_from_slice(&[0x45, 0x0f, 0xb6, 0x7e, 0x04, 0x41, 0x83, 0xff, 0x10]);
    let jae_no_ptr_pos = text.len();
    text.extend_from_slice(&[0x73, 0x00]);
    emit_lea_rip(&mut text, TEXT_RVA, 0, scratch_rva);
    text.extend_from_slice(&[0x41, 0x0f, 0xb6, 0x4e, 0x05, 0x48, 0x01, 0xc8]);
    emit_lea_rip(&mut text, TEXT_RVA, 7, stage_gprs_rva);
    text.extend_from_slice(&[0x4a, 0x89, 0x04, 0xff]);
    let no_ptr_pos = text.len();
    text[jae_no_ptr_pos + 1] = (no_ptr_pos - (jae_no_ptr_pos + 2)) as u8;

    text.extend_from_slice(&[0x49, 0x8b, 0x86]);
    text.extend_from_slice(&0x88u32.to_le_bytes());
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, stage_rf_rva);

    for r in 0u8..16 {
        emit_vmovdqu_load_r14(&mut text, r, 0xd0 + (r as u32) * 32);
    }

    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, stage_rf_rva);
    text.extend_from_slice(&[0x50, 0x9d]);
    for r in 0u8..16 {
        if r != 4 {
            emit_mov_from_rip_mem(&mut text, TEXT_RVA, r, stage_gprs_rva + (r as u32) * 8);
        }
    }

    let call_disp = (cur_stub_rva as i32) - ((TEXT_RVA as i32) + (text.len() as i32) + 6);
    text.extend_from_slice(&[0xff, 0x15]);
    text.extend_from_slice(&call_disp.to_le_bytes());

    let capture_off = text.len();
    let resume_disp = (capture_off as i32) - ((jmp_resume_pos + 5) as i32);
    text[jmp_resume_pos + 1..jmp_resume_pos + 5].copy_from_slice(&resume_disp.to_le_bytes());

    for r in 0u8..16 {
        emit_mov_to_rip_mem(&mut text, TEXT_RVA, r, out_rva + (r as u32) * 8);
    }
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    text.extend_from_slice(&[0x9c, 0x58, 0xfc]);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, out_rva + 128);

    emit_lea_rip(&mut text, TEXT_RVA, 6, scratch_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 7, out_rva + 136);
    emit_movabs(&mut text, 1, 8);
    text.extend_from_slice(&[0xf3, 0x48, 0xa5]);

    emit_lea_rip(&mut text, TEXT_RVA, 7, out_rva + 200);
    for r in 0u8..16 {
        emit_vmovdqu_store_rdi(&mut text, r, (r as u32) * 32);
    }

    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, caught_vec_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, out_rva + 712);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, caught_err_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, out_rva + 720);

    for &ch in b"TC " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 6, out_rva);
    emit_movabs(&mut text, 1, REC_OUT_SIZE as u64);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, saved_idx_rva);
    text.extend_from_slice(&[0x48, 0xff, 0xc0]);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, saved_idx_rva);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, saved_ptr_rva);
    text.extend_from_slice(&[0x48, 0x05]);
    text.extend_from_slice(&(REC_IN_SIZE as u32).to_le_bytes());
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, saved_ptr_rva);
    let back_disp = (main_loop_rva as i32) - ((TEXT_RVA as i32) + (text.len() as i32) + 5);
    text.push(0xe9);
    text.extend_from_slice(&back_disp.to_le_bytes());

    let done_pos = text.len();
    let jge_disp = (done_pos as i32) - ((jge_done_pos + 6) as i32);
    text[jge_done_pos + 2..jge_done_pos + 6].copy_from_slice(&jge_disp.to_le_bytes());

    for &ch in b"DONE\n" {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    text.extend_from_slice(&[0xb0, 0x10, 0xe6, 0xf4, 0xf4]);
    assert!(
        text.len() <= 0x1000,
        "SIMD harness loop ({}) exceeded 0x1000",
        text.len()
    );

    let hdr_size = 0x400usize;
    let total_file_size = hdr_size + TEXT_SIZE + data_size + RELOC_SIZE;
    let mut pe = vec![0u8; total_file_size];
    pe[0..2].copy_from_slice(b"MZ");
    pe[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
    let coff = 0x84usize;
    pe[0x80..0x84].copy_from_slice(b"PE\0\0");
    pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes());
    pe[coff + 2..coff + 4].copy_from_slice(&3u16.to_le_bytes());
    pe[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes());
    pe[coff + 18..coff + 20].copy_from_slice(&0x0022u16.to_le_bytes());
    let opt = coff + 20;
    pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes());
    pe[opt + 4..opt + 8].copy_from_slice(&(TEXT_SIZE as u32).to_le_bytes());
    pe[opt + 8..opt + 12].copy_from_slice(&((data_size + RELOC_SIZE) as u32).to_le_bytes());
    pe[opt + 16..opt + 20].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[opt + 20..opt + 24].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[opt + 24..opt + 32].copy_from_slice(&0x0000_0001_4000_0000u64.to_le_bytes());
    pe[opt + 32..opt + 36].copy_from_slice(&0x1000u32.to_le_bytes());
    pe[opt + 36..opt + 40].copy_from_slice(&0x200u32.to_le_bytes());
    pe[opt + 56..opt + 60].copy_from_slice(&image_size.to_le_bytes());
    pe[opt + 60..opt + 64].copy_from_slice(&(hdr_size as u32).to_le_bytes());
    pe[opt + 68..opt + 70].copy_from_slice(&10u16.to_le_bytes());
    pe[opt + 72..opt + 80].copy_from_slice(&0x100000u64.to_le_bytes());
    pe[opt + 80..opt + 88].copy_from_slice(&0x10000u64.to_le_bytes());
    pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());
    let reloc_dd = opt + 112 + 5 * 8;
    pe[reloc_dd..reloc_dd + 4].copy_from_slice(&reloc_rva.to_le_bytes());
    pe[reloc_dd + 4..reloc_dd + 8].copy_from_slice(&8u32.to_le_bytes());
    let write_sec = |buf: &mut [u8],
                     idx: usize,
                     name: &[u8; 8],
                     vsize: u32,
                     vaddr: u32,
                     rsize: u32,
                     rptr: u32,
                     chars: u32| {
        let sh = opt + 240 + idx * 40;
        buf[sh..sh + 8].copy_from_slice(name);
        buf[sh + 8..sh + 12].copy_from_slice(&vsize.to_le_bytes());
        buf[sh + 12..sh + 16].copy_from_slice(&vaddr.to_le_bytes());
        buf[sh + 16..sh + 20].copy_from_slice(&rsize.to_le_bytes());
        buf[sh + 20..sh + 24].copy_from_slice(&rptr.to_le_bytes());
        buf[sh + 36..sh + 40].copy_from_slice(&chars.to_le_bytes());
    };
    let text_fo = hdr_size;
    let data_fo = text_fo + TEXT_SIZE;
    let reloc_fo = data_fo + data_size;
    write_sec(
        &mut pe,
        0,
        b".text\0\0\0",
        TEXT_SIZE as u32,
        TEXT_RVA,
        TEXT_SIZE as u32,
        text_fo as u32,
        0x6000_0020,
    );
    write_sec(
        &mut pe,
        1,
        b".data\0\0\0",
        data_size as u32,
        data_rva,
        data_size as u32,
        data_fo as u32,
        0xc000_0040,
    );
    write_sec(
        &mut pe,
        2,
        b".reloc\0\0",
        RELOC_SIZE as u32,
        reloc_rva,
        RELOC_SIZE as u32,
        reloc_fo as u32,
        0x4200_0040,
    );
    pe[text_fo..text_fo + text.len()].copy_from_slice(&text);
    pe[text_fo + 0x1000..text_fo + 0x1000 + stubs_buf.len()].copy_from_slice(&stubs_buf);
    pe[data_fo + 0x520..data_fo + 0x524].copy_from_slice(&0x1f80u32.to_le_bytes());
    for (idx, tc) in cases.iter().enumerate() {
        let base = data_fo + 0x2000 + idx * REC_IN_SIZE;
        pe[base..base + 4].copy_from_slice(&case_stub_offs[idx].to_le_bytes());
        let (pr, po) = match tc.ptr_reg {
            Some((r, o)) => (r, o as u8),
            None => (0xff, 0),
        };
        pe[base + 4] = pr;
        pe[base + 5] = po;
        pe[base + 6] = u8::from(tc.expect_gp);
        for g in 0..16 {
            pe[base + 8 + g * 8..base + 16 + g * 8].copy_from_slice(&tc.gprs[g].to_le_bytes());
        }
        pe[base + 0x88..base + 0x90].copy_from_slice(&pack_arch_flags(tc.flags).to_le_bytes());
        pe[base + 0x90..base + 0xd0].copy_from_slice(&tc.scratch);
        for y in 0..16 {
            pe[base + 0xd0 + y * 32..base + 0xf0 + y * 32].copy_from_slice(&tc.ymm[y]);
        }
    }
    pe[reloc_fo..reloc_fo + 4].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[reloc_fo + 4..reloc_fo + 8].copy_from_slice(&8u32.to_le_bytes());
    pe
}

fn compare_simd_case_against_model(
    tc: &SimdSemCase,
    scratch_base: u64,
    hw_gprs: &[u64; 16],
    hw_rflags: u64,
    hw_scratch: &[u8; 64],
    hw_ymm: &[[u8; 32]; 16],
    caught_trap: Option<(u64, u64)>,
) -> Result<()> {
    let (inst, dec_len) = decode_x86_64(&tc.inst_bytes, 0, 0x1000)
        .ok_or_else(|| format!("decode_x86_64 rejected SIMD case `{}`", tc.name))?;
    let mut regs = [SecByte::Public(0); 128];
    for r in 0..16 {
        let val = match tc.ptr_reg {
            Some((pr, off)) if pr as usize == r => scratch_base.wrapping_add(off as u64),
            _ => tc.gprs[r],
        };
        let bs = val.to_le_bytes();
        for b in 0..8 {
            regs[r * 8 + b] = SecByte::Public(bs[b]);
        }
    }
    let mut ymm = [SecByte::Public(0); 512];
    for r in 0..16 {
        for b in 0..32 {
            ymm[r * 32 + b] = SecByte::Public(tc.ymm[r][b]);
        }
    }
    let mut cpu = RelCpu {
        regs,
        ymm,
        flags: RelFlags {
            cf: SecBit::Public(tc.flags.cf),
            pf: SecBit::Public(tc.flags.pf),
            af: SecBit::Public(tc.flags.af),
            zf: SecBit::Public(tc.flags.zf),
            sf: SecBit::Public(tc.flags.sf),
            of: SecBit::Public(tc.flags.of),
            df: SecBit::Public(tc.flags.df),
        },
        rip: 0x1000,
    };
    let empty_rdata: [u8; 0] = [];
    let mut stack = vec![SecByte::Public(0); 64];
    let mut arena: Vec<SecByte> = tc.scratch.iter().map(|&b| SecByte::Public(b)).collect();
    let stack_perm = [3u8; 64];
    let arena_perm = [3u8; 64];
    let layout = MemLayout {
        rdata_base: 0x2000_0000,
        rdata: &empty_rdata,
        extra_pub_base: 0,
        extra_pub: &[],
        stack_base: 0x1000_0000,
        stack_perm: &stack_perm,
        arena_base: scratch_base,
        arena_perm: &arena_perm,
    };
    let step_res = step_inst_ct_exec(&mut cpu, &layout, &mut stack, &mut arena, inst, dec_len);
    if tc.expect_gp {
        if step_res.is_ok() {
            return Err(format!(
                "{}: expected model to reject unaligned VMOVDQA",
                tc.name
            ));
        }
        if caught_trap.is_none() {
            return Err(format!(
                "{}: expected hardware #GP(0)/SIGSEGV on unaligned VMOVDQA",
                tc.name
            ));
        }
        return Ok(());
    }
    if let Some((vec, err)) = caught_trap {
        return Err(format!(
            "{}: unexpected hardware trap vec={vec} err={err}",
            tc.name
        ));
    }
    step_res.map_err(|e| {
        format!(
            "step_inst_ct_exec failed on SIMD case `{}` ({inst:?}): {e:?}",
            tc.name
        )
    })?;
    for (r, &hw_g) in hw_gprs.iter().enumerate() {
        if r == 4 {
            continue;
        }
        let mut got = 0u64;
        for b in 0..8 {
            match cpu.regs[r * 8 + b] {
                SecByte::Public(v) => got |= (v as u64) << (b * 8),
                other => return Err(format!("{}: gpr r{r}[{b}] became {other:?}", tc.name)),
            }
        }
        if got != hw_g {
            return Err(format!(
                "{}: gpr r{r} mismatch: model={got:#018x} hw={hw_g:#018x}",
                tc.name
            ));
        }
    }
    let hwf = unpack_arch_flags(hw_rflags);
    for (fname, mbit, hbit) in [
        ("cf", cpu.flags.cf, hwf.cf),
        ("pf", cpu.flags.pf, hwf.pf),
        ("af", cpu.flags.af, hwf.af),
        ("zf", cpu.flags.zf, hwf.zf),
        ("sf", cpu.flags.sf, hwf.sf),
        ("of", cpu.flags.of, hwf.of),
        ("df", cpu.flags.df, hwf.df),
    ] {
        match mbit {
            SecBit::Public(mb) if mb != hbit => {
                return Err(format!(
                    "{}: flag {fname} mismatch: model={mb} hw={hbit}",
                    tc.name
                ));
            }
            SecBit::Secret => {
                return Err(format!(
                    "{}: unexpected Secret flag {fname} on SIMD/BMI2/ADX op",
                    tc.name
                ));
            }
            _ => {}
        }
    }
    for i in 0..64 {
        let mb = match arena[i] {
            SecByte::Public(v) => v,
            other => return Err(format!("{}: mem[{i}] became {other:?}", tc.name)),
        };
        if mb != hw_scratch[i] {
            return Err(format!(
                "{}: mem[{i}] mismatch: model={mb:#04x} hw={:#04x}",
                tc.name, hw_scratch[i]
            ));
        }
    }
    for (r, hw_y) in hw_ymm.iter().enumerate() {
        for (b, &hb) in hw_y.iter().enumerate() {
            let mb = match cpu.ymm[r * 32 + b] {
                SecByte::Public(v) => v,
                other => return Err(format!("{}: ymm{r}[{b}] became {other:?}", tc.name)),
            };
            if mb != hb {
                return Err(format!(
                    "{}: ymm{r}[{b}] mismatch: model={mb:#04x} hw={hb:#04x}",
                    tc.name
                ));
            }
        }
    }
    Ok(())
}

pub fn verify_simd_semantics_against_qemu() -> Result<usize> {
    let cases = build_simd_qemu_test_cases();
    assert!(
        cases.len() >= 1_500,
        "expected >=1,500 SIMD vectors, got {}",
        cases.len()
    );
    for tc in &cases {
        let (_, dec_len) = decode_x86_64(&tc.inst_bytes, 0, 0x1000).ok_or_else(|| {
            format!(
                "pre-flight decode_x86_64 rejected SIMD case `{}` ({:02x?})",
                tc.name, tc.inst_bytes
            )
        })?;
        if dec_len != tc.inst_bytes.len() {
            return Err(format!(
                "SIMD decode length mismatch on `{}`: got {dec_len}, expected {}",
                tc.name,
                tc.inst_bytes.len()
            ));
        }
    }

    let efi_bytes = build_simd_qemu_harness_efi(&cases);
    let work_dir = build_dir().join("simd-sem-check");
    fs::create_dir_all(&work_dir).map_err(|e| e.to_string())?;
    let disk_raw = work_dir.join("simd-disk.raw");
    let log_path = work_dir.join("simd-qemu.log");
    write_gpt_fat16_disk(&disk_raw, &efi_bytes)?;

    let mut cmd = qemu_base_command(&disk_raw, "user,id=n0")?;
    let log_file = fs::File::create(&log_path).map_err(|e| e.to_string())?;
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(log_file.try_clone().map_err(|e| e.to_string())?)
        .stderr(log_file)
        .spawn()
        .map_err(|e| format!("spawn qemu for SIMD semantics check: {e}"))?;

    let deadline = Instant::now() + Duration::from_secs(180);
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(s);
        }
        if Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        thread::sleep(Duration::from_millis(50));
    };
    let output = fs::read_to_string(&log_path).unwrap_or_default();
    match status {
        Some(s) if s.code() == Some(QEMU_SUCCESS_STATUS) => {}
        other => {
            let lines: Vec<&str> = output.lines().collect();
            let tail = lines[lines.len().saturating_sub(25)..].join("\n");
            return Err(format!(
                "QEMU SIMD semantics harness failed ({other:?}); log at {}\n--- tail ---\n{tail}",
                log_path.display()
            ));
        }
    }

    let mut scratch_base_opt: Option<u64> = None;
    let mut records: Vec<Vec<u8>> = Vec::with_capacity(cases.len());
    let mut saw_done = false;
    for raw_line in output.lines() {
        let line = raw_line.trim_end_matches('\r').trim();
        if let Some(rest) = line.strip_prefix("BASE ") {
            scratch_base_opt = Some(u64::from_le_bytes(
                decode_hex_exact(rest, 8)?.try_into().unwrap(),
            ));
        } else if let Some(rest) = line.strip_prefix("TC ") {
            records.push(decode_hex_exact(rest, 728)?);
        } else if line == "DONE" {
            saw_done = true;
        }
    }
    let scratch_base = scratch_base_opt.ok_or("missing `BASE` in QEMU SIMD harness")?;
    if !saw_done || records.len() != cases.len() {
        return Err(format!(
            "incomplete QEMU SIMD output: saw_done={saw_done}, got {} for {}",
            records.len(),
            cases.len()
        ));
    }

    let mut gp_traps = 0usize;
    for (tc, qrec) in cases.iter().zip(records.iter()) {
        let mut hw_gprs = [0u64; 16];
        for r in 0..16 {
            hw_gprs[r] = u64::from_le_bytes(qrec[r * 8..r * 8 + 8].try_into().unwrap());
        }
        let hw_rflags = u64::from_le_bytes(qrec[128..136].try_into().unwrap());
        let mut hw_scratch = [0u8; 64];
        hw_scratch.copy_from_slice(&qrec[136..200]);
        let mut hw_ymm = [[0u8; 32]; 16];
        for r in 0..16 {
            hw_ymm[r].copy_from_slice(&qrec[200 + r * 32..232 + r * 32]);
        }
        let cvec = u64::from_le_bytes(qrec[712..720].try_into().unwrap());
        let cerr = u64::from_le_bytes(qrec[720..728].try_into().unwrap());
        let trap = if cvec != 0 {
            if tc.expect_gp {
                if cvec != 13 || cerr != 0 {
                    return Err(format!(
                        "{}: expected #GP(0), got vec={cvec} err={cerr}",
                        tc.name
                    ));
                }
                gp_traps += 1;
            }
            Some((cvec, cerr))
        } else {
            None
        };
        compare_simd_case_against_model(
            tc,
            scratch_base,
            &hw_gprs,
            hw_rflags,
            &hw_scratch,
            &hw_ymm,
            trap,
        )?;
    }

    eprintln!(
        "xtask: PASS: QEMU Broadwell TCG SIMD/BMI2/ADX differential check verified {} vectors ({gp_traps} #GP(0) unaligned VMOVDQA traps, full R8..R15/YMM0..YMM15/ptr_off)",
        cases.len(),
    );
    Ok(cases.len())
}

// ============================================================================
// Part D: Native `x86-64` Linux Silicon Differential Runner
// ============================================================================

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod native_linux {
    use super::*;
    use std::ffi::c_void;
    use std::ptr;
    use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};

    static FAULT_SIG: AtomicI32 = AtomicI32::new(0);
    static FAULT_CODE: AtomicI32 = AtomicI32::new(0);
    static FAULT_RIP: AtomicU64 = AtomicU64::new(0);
    static STUB_LO: AtomicU64 = AtomicU64::new(0);
    static STUB_HI: AtomicU64 = AtomicU64::new(0);
    static RESUME_RIP: AtomicU64 = AtomicU64::new(0);
    static ACTIVE_CTX: AtomicU64 = AtomicU64::new(0);
    static SAVED_RAX: AtomicU64 = AtomicU64::new(0);

    unsafe extern "C" fn fault_handler(
        sig: libc::c_int,
        info: *mut libc::siginfo_t,
        ucontext: *mut c_void,
    ) {
        let uc = ucontext as *mut libc::ucontext_t;
        let rip = unsafe { (*uc).uc_mcontext.gregs[libc::REG_RIP as usize] as u64 };
        let lo = STUB_LO.load(Ordering::Relaxed);
        let hi = STUB_HI.load(Ordering::Relaxed);
        let resume = RESUME_RIP.load(Ordering::Relaxed);
        if rip >= lo && rip < hi && resume != 0 {
            FAULT_SIG.store(sig, Ordering::Relaxed);
            FAULT_CODE.store(
                if info.is_null() {
                    0
                } else {
                    unsafe { (*info).si_code }
                },
                Ordering::Relaxed,
            );
            FAULT_RIP.store(rip, Ordering::Relaxed);
            unsafe {
                (*uc).uc_mcontext.gregs[libc::REG_RIP as usize] = resume as libc::greg_t;
            }
        }
    }

    struct ExecBuf {
        ptr: *mut u8,
        len: usize,
    }
    impl ExecBuf {
        fn new(len: usize) -> Result<Self> {
            let p = unsafe {
                libc::mmap(
                    ptr::null_mut(),
                    len,
                    libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            if p == libc::MAP_FAILED {
                return Err("mmap(RWX) failed for native x86-64 differential runner".into());
            }
            Ok(Self {
                ptr: p as *mut u8,
                len,
            })
        }
    }
    impl Drop for ExecBuf {
        fn drop(&mut self) {
            unsafe {
                libc::munmap(self.ptr as *mut c_void, self.len);
            }
        }
    }

    struct SignalGuard {
        old_segv: libc::sigaction,
        old_ill: libc::sigaction,
        old_fpe: libc::sigaction,
        old_stack: libc::stack_t,
        _alt_stack_mem: Vec<u8>,
    }
    impl SignalGuard {
        fn install() -> Result<Self> {
            let mut alt_stack_mem = vec![0u8; 64 * 1024];
            let ss = libc::stack_t {
                ss_sp: alt_stack_mem.as_mut_ptr() as *mut c_void,
                ss_flags: 0,
                ss_size: alt_stack_mem.len(),
            };
            let mut old_stack: libc::stack_t = unsafe { std::mem::zeroed() };
            if unsafe { libc::sigaltstack(&ss, &mut old_stack) } != 0 {
                return Err("sigaltstack failed".into());
            }
            let mut sa: libc::sigaction = unsafe { std::mem::zeroed() };
            sa.sa_sigaction = fault_handler as *const () as usize;
            sa.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
            unsafe {
                libc::sigemptyset(&mut sa.sa_mask);
            }
            let (mut old_segv, mut old_ill, mut old_fpe): (
                libc::sigaction,
                libc::sigaction,
                libc::sigaction,
            ) = unsafe { std::mem::zeroed() };
            if unsafe { libc::sigaction(libc::SIGSEGV, &sa, &mut old_segv) } != 0
                || unsafe { libc::sigaction(libc::SIGILL, &sa, &mut old_ill) } != 0
                || unsafe { libc::sigaction(libc::SIGFPE, &sa, &mut old_fpe) } != 0
            {
                let _ = unsafe { libc::sigaltstack(&old_stack, ptr::null_mut()) };
                return Err("sigaction install failed".into());
            }
            Ok(Self {
                old_segv,
                old_ill,
                old_fpe,
                old_stack,
                _alt_stack_mem: alt_stack_mem,
            })
        }
    }
    impl Drop for SignalGuard {
        fn drop(&mut self) {
            unsafe {
                let _ = libc::sigaction(libc::SIGSEGV, &self.old_segv, ptr::null_mut());
                let _ = libc::sigaction(libc::SIGILL, &self.old_ill, ptr::null_mut());
                let _ = libc::sigaction(libc::SIGFPE, &self.old_fpe, ptr::null_mut());
                let _ = libc::sigaltstack(&self.old_stack, ptr::null_mut());
            }
        }
    }

    #[repr(C, align(32))]
    struct NativeCtx {
        gprs: [u64; 16],
        rflags: u64,
        saved_rsp: u64,
        _pad: [u8; 16],
        ymm: [[u8; 32]; 16],
        stub_ptr: u64,
    }
    const _: () = {
        assert!(std::mem::offset_of!(NativeCtx, rflags) == 128);
        assert!(std::mem::offset_of!(NativeCtx, saved_rsp) == 136);
        assert!(std::mem::offset_of!(NativeCtx, ymm) == 160);
        assert!(std::mem::offset_of!(NativeCtx, stub_ptr) == 672);
    };

    unsafe fn run_stub(
        trampoline_fn: extern "C" fn(*mut NativeCtx),
        ctx: &mut NativeCtx,
        stub_lo: u64,
        stub_hi: u64,
        resume_rip: u64,
    ) -> (i32, i32, u64) {
        FAULT_SIG.store(0, Ordering::Relaxed);
        FAULT_CODE.store(0, Ordering::Relaxed);
        FAULT_RIP.store(0, Ordering::Relaxed);
        STUB_LO.store(stub_lo, Ordering::Relaxed);
        STUB_HI.store(stub_hi, Ordering::Relaxed);
        RESUME_RIP.store(resume_rip, Ordering::Relaxed);
        ctx.stub_ptr = stub_lo;
        trampoline_fn(ctx as *mut NativeCtx);
        (
            FAULT_SIG.load(Ordering::Relaxed),
            FAULT_CODE.load(Ordering::Relaxed),
            FAULT_RIP.load(Ordering::Relaxed),
        )
    }

    const STUB_SLOT_OFF: usize = 0x400;
    const RESUME_SLOT_OFF: usize = 0x408;
    const STUB_CODE_OFF: usize = 0x440;

    /// Emits a zero-stack-overhead System V AMD64 trampoline using `jmp qword [rip + disp32]`
    /// to enter and exit the instruction stub so ALL 16 GPRs (including `RSP` for `PUSH`/`POP`/
    /// `LEAVE`/`CALL`) and ALL 16 `YMM0..YMM15` are loaded and captured without touching flags
    /// or pushing a return frame onto the test stack.
    fn emit_native_trampoline(buf: &mut ExecBuf, use_avx: bool) -> (usize, usize) {
        let mut c: Vec<u8> = Vec::with_capacity(STUB_SLOT_OFF);
        let active_ctx_addr = &ACTIVE_CTX as *const AtomicU64 as u64;
        let saved_rax_addr = &SAVED_RAX as *const AtomicU64 as u64;
        c.extend_from_slice(&[0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57]);
        c.extend_from_slice(&[0x48, 0xb8]);
        c.extend_from_slice(&active_ctx_addr.to_le_bytes());
        c.extend_from_slice(&[0x48, 0x89, 0x38, 0x48, 0x89, 0xa7, 0x88, 0x00, 0x00, 0x00]);
        if use_avx {
            for r in 0u8..16 {
                let disp = 160u32 + (r as u32) * 32;
                if r < 8 {
                    c.extend_from_slice(&[0xc5, 0xfe, 0x6f, 0x87 | (r << 3)]);
                } else {
                    c.extend_from_slice(&[0xc4, 0x61, 0x7e, 0x6f, 0x87 | ((r & 7) << 3)]);
                }
                c.extend_from_slice(&disp.to_le_bytes());
            }
        }
        c.extend_from_slice(&[0x48, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00, 0x50, 0x9d]); // load rflags
        // Load ALL 16 GPRs including RSP (4), with RDI (7) loaded LAST.
        for r in [0u8, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 7] {
            let rex = 0x48 | if r >= 8 { 0x04 } else { 0 };
            c.extend_from_slice(&[rex, 0x8b, 0x87 | ((r & 7) << 3)]);
            c.extend_from_slice(&((r as u32) * 8).to_le_bytes());
        }
        // jmp qword [rip + disp32_to_STUB_SLOT_OFF] (zero register/flag/stack clobber)
        let jmp_disp = (STUB_SLOT_OFF as i32) - ((c.len() + 6) as i32);
        c.extend_from_slice(&[0xff, 0x25]);
        c.extend_from_slice(&jmp_disp.to_le_bytes());

        let resume_off = c.len();
        c.extend_from_slice(&[0x48, 0xa3]);
        c.extend_from_slice(&saved_rax_addr.to_le_bytes());
        c.extend_from_slice(&[0x48, 0xa1]);
        c.extend_from_slice(&active_ctx_addr.to_le_bytes());
        for r in 1u8..16 {
            let rex = 0x48 | if r >= 8 { 0x04 } else { 0 };
            c.extend_from_slice(&[rex, 0x89, 0x80 | ((r & 7) << 3)]);
            c.extend_from_slice(&((r as u32) * 8).to_le_bytes());
        }
        // Restore Rust stack (`saved_rsp`) before `pushfq`.
        c.extend_from_slice(&[0x48, 0x8b, 0xa0, 0x88, 0x00, 0x00, 0x00, 0x9c, 0x59, 0xfc]);
        c.extend_from_slice(&[
            0x48, 0x89, 0x88, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc7, 0x48, 0xa1,
        ]);
        c.extend_from_slice(&saved_rax_addr.to_le_bytes());
        c.extend_from_slice(&[0x48, 0x89, 0x07]);
        if use_avx {
            for r in 0u8..16 {
                let disp = 160u32 + (r as u32) * 32;
                if r < 8 {
                    c.extend_from_slice(&[0xc5, 0xfe, 0x7f, 0x87 | (r << 3)]);
                } else {
                    c.extend_from_slice(&[0xc4, 0x61, 0x7e, 0x7f, 0x87 | ((r & 7) << 3)]);
                }
                c.extend_from_slice(&disp.to_le_bytes());
            }
            c.extend_from_slice(&[0xc5, 0xf8, 0x77]); // vzeroupper
        }
        c.extend_from_slice(&[
            0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3,
        ]);
        assert!(
            c.len() <= STUB_SLOT_OFF,
            "native trampoline overflowed STUB_SLOT_OFF"
        );
        unsafe {
            ptr::copy_nonoverlapping(c.as_ptr(), buf.ptr, c.len());
            let stub_addr = buf.ptr.add(STUB_CODE_OFF) as u64;
            let resume_addr = buf.ptr.add(resume_off) as u64;
            ptr::write_unaligned(buf.ptr.add(STUB_SLOT_OFF) as *mut u64, stub_addr);
            ptr::write_unaligned(buf.ptr.add(RESUME_SLOT_OFF) as *mut u64, resume_addr);
        }
        (STUB_CODE_OFF, resume_off)
    }

    /// Writes `inst_bytes` followed by `jmp qword [rip + disp32_to_RESUME_SLOT_OFF]` into the stub area.
    unsafe fn write_stub(buf: &ExecBuf, inst_bytes: &[u8]) -> (u64, u64) {
        let stub_ptr = unsafe { buf.ptr.add(STUB_CODE_OFF) };
        let epilogue_off = STUB_CODE_OFF + inst_bytes.len();
        let disp = (RESUME_SLOT_OFF as i32) - ((epilogue_off + 6) as i32);
        unsafe {
            ptr::copy_nonoverlapping(inst_bytes.as_ptr(), stub_ptr, inst_bytes.len());
            let ep = stub_ptr.add(inst_bytes.len());
            *ep = 0xff;
            *ep.add(1) = 0x25;
            ptr::copy_nonoverlapping(disp.to_le_bytes().as_ptr(), ep.add(2), 4);
        }
        let lo = stub_ptr as u64;
        (lo, lo + inst_bytes.len() as u64 + 6)
    }

    fn simd_case_features_supported(inst: X86Inst) -> bool {
        let has_avx = std::arch::is_x86_feature_detected!("avx");
        let has_avx2 = std::arch::is_x86_feature_detected!("avx2");
        let has_bmi2 = std::arch::is_x86_feature_detected!("bmi2");
        let has_adx = std::arch::is_x86_feature_detected!("adx");
        let has_aes = std::arch::is_x86_feature_detected!("aes");
        let has_pclmul = std::arch::is_x86_feature_detected!("pclmulqdq");
        match inst {
            X86Inst::Mulx { .. } => has_bmi2,
            X86Inst::Adcx { .. } | X86Inst::Adox { .. } => has_adx,
            X86Inst::Simd(si) => match si {
                SimdInst::PxorSse { .. } => std::arch::is_x86_feature_detected!("sse2"),
                SimdInst::Vzeroupper
                | SimdInst::Vzeroall
                | SimdInst::VmovdquLoad { .. }
                | SimdInst::VmovdquStore { .. }
                | SimdInst::VmovdquReg { .. }
                | SimdInst::VmovdqaLoad { .. }
                | SimdInst::VmovdqaStore { .. }
                | SimdInst::VmovdqaReg { .. }
                | SimdInst::VmovdToXmm { .. }
                | SimdInst::VmovqToXmm { .. }
                | SimdInst::VmovdFromXmm { .. }
                | SimdInst::VmovqFromXmm { .. } => has_avx,
                SimdInst::SimdBin {
                    op: SimdAluOp::Vaesenc | SimdAluOp::Vaesenclast,
                    ..
                }
                | SimdInst::SimdShuffleImm {
                    op: SimdShuffleImmOp::Vaeskeygenassist,
                    ..
                } => has_avx && has_aes,
                SimdInst::SimdBinImm {
                    op: SimdBinImmOp::Vpclmulqdq,
                    ..
                } => has_avx && has_pclmul,
                _ => has_avx2,
            },
            _ => true,
        }
    }

    pub fn verify_native() -> Result<(usize, usize)> {
        let _sig_guard = SignalGuard::install()?;
        let has_avx = std::arch::is_x86_feature_detected!("avx");
        let has_rdrand = std::arch::is_x86_feature_detected!("rdrand");
        let has_rdseed = std::arch::is_x86_feature_detected!("rdseed");
        let mut exec = ExecBuf::new(64 * 1024)?;
        let (stub_off, resume_off) = emit_native_trampoline(&mut exec, has_avx);
        let trampoline_fn: extern "C" fn(*mut NativeCtx) = unsafe { std::mem::transmute(exec.ptr) };
        let resume_rip = exec.ptr as u64 + resume_off as u64;
        let mut ctx = NativeCtx {
            gprs: [0; 16],
            rflags: 0x2,
            saved_rsp: 0,
            _pad: [0; 16],
            ymm: [[0; 32]; 16],
            stub_ptr: 0,
        };

        #[repr(C, align(64))]
        struct AlignedScratch([u8; 64]);
        let mut scratch = AlignedScratch([0u8; 64]);

        let (mut scalar_checked, mut scalar_skipped) = (0usize, 0usize);
        for tc in &build_differential_test_cases() {
            let (inst, dec_len) =
                decode_x86_64(&tc.inst_bytes, 0, exec.ptr as u64 + stub_off as u64)
                    .ok_or_else(|| format!("decode failed on native scalar `{}`", tc.name))?;
            match inst {
                X86Inst::Cli
                | X86Inst::Sti
                | X86Inst::Hlt
                | X86Inst::Iretq
                | X86Inst::PortIn { .. }
                | X86Inst::PortOut { .. } => {
                    scalar_skipped += 1;
                    continue;
                }
                X86Inst::Rdrand { .. } if !has_rdrand => {
                    scalar_skipped += 1;
                    continue;
                }
                X86Inst::Rdseed { .. } if !has_rdseed => {
                    scalar_skipped += 1;
                    continue;
                }
                _ => {}
            }
            let (inst_rip, inst_hi) = unsafe { write_stub(&exec, &tc.inst_bytes) };
            scratch.0 = tc.scratch;
            let scratch_base = scratch.0.as_ptr() as u64;
            for r in 0..16 {
                ctx.gprs[r] = match tc.regs[r] {
                    RegInit::Val(v) => v,
                    RegInit::ScratchPtr(off) => scratch_base.wrapping_add(off),
                };
            }
            let pre = ConcreteSnap {
                regs: ctx.gprs,
                flags: tc.flags,
                scratch: scratch.0,
            };
            ctx.rflags = pack_arch_flags(tc.flags);
            let (sig, _, _) =
                unsafe { run_stub(trampoline_fn, &mut ctx, inst_rip, inst_hi, resume_rip) };
            if sig != 0 {
                return Err(format!(
                    "native x86-64 scalar `{}` trapped with sig={sig}",
                    tc.name
                ));
            }
            let hw_snap = ConcreteSnap {
                regs: ctx.gprs,
                flags: unpack_arch_flags(ctx.rflags),
                scratch: scratch.0,
            };
            let sdm_def = sdm_defined_flag_mask(inst, &pre);
            let (model_snap, rel_flags, model_rip, reg_pub_mask) = eval_model_on_snap_mode(
                inst,
                dec_len,
                inst_rip,
                scratch_base,
                &pre,
                Some(&hw_snap),
                false,
            )?;
            let mut masked_hw = hw_snap.clone();
            for (r, &mask) in reg_pub_mask.iter().enumerate() {
                if mask != u64::MAX {
                    masked_hw.regs[r] &= mask;
                }
            }
            let strict_pub = !matches!(
                inst,
                X86Inst::Shift { width, count, .. } | X86Inst::DoubleShift { width, count, .. } if {
                    let raw_c = match count { ShiftCount::Imm(c) => c, ShiftCount::Cl => (pre.regs[1] & 0xff) as u8 };
                    let cnt = raw_c & if width == Width::W64 { 63 } else { 31 };
                    let bits = match width { Width::W8 => 8, Width::W16 => 16, Width::W32 => 32, Width::W64 => 64 };
                    cnt >= bits
                }
            );
            compare_snap_with_sdm_mask(
                &tc.name,
                &model_snap,
                rel_flags,
                sdm_def,
                strict_pub,
                model_rip,
                inst_rip.wrapping_add(dec_len as u64),
                &masked_hw,
            )?;
            scalar_checked += 1;
        }

        // `UD2` -> `SIGILL`
        {
            let (inst_rip, inst_hi) = unsafe { write_stub(&exec, &[0x0f, 0x0b]) };
            let (sig, _, frip) =
                unsafe { run_stub(trampoline_fn, &mut ctx, inst_rip, inst_hi, resume_rip) };
            if sig != libc::SIGILL || frip != inst_rip {
                return Err(format!(
                    "native x86-64 UD2 did not raise SIGILL at {inst_rip:#x}: sig={sig} frip={frip:#x}"
                ));
            }
            scalar_checked += 1;
        }

        // SIMD / BMI2 / ADX / AES-NI / PCLMULQDQ + unaligned VMOVDQA -> SIGSEGV
        let (mut simd_checked, mut simd_skipped, mut segv_traps) = (0usize, 0usize, 0usize);
        for tc in &build_simd_qemu_test_cases() {
            let (inst, _) = decode_x86_64(&tc.inst_bytes, 0, 0x1000)
                .ok_or_else(|| format!("decode failed on native SIMD `{}`", tc.name))?;
            if !simd_case_features_supported(inst) {
                simd_skipped += 1;
                continue;
            }
            let (inst_rip, inst_hi) = unsafe { write_stub(&exec, &tc.inst_bytes) };
            scratch.0 = tc.scratch;
            let scratch_base = scratch.0.as_ptr() as u64;
            for r in 0..16 {
                ctx.gprs[r] = match tc.ptr_reg {
                    Some((pr, off)) if pr as usize == r => scratch_base.wrapping_add(off as u64),
                    _ => tc.gprs[r],
                };
            }
            ctx.rflags = pack_arch_flags(tc.flags);
            ctx.ymm = tc.ymm;
            let (sig, _, _) =
                unsafe { run_stub(trampoline_fn, &mut ctx, inst_rip, inst_hi, resume_rip) };
            let trap = if sig != 0 {
                if tc.expect_gp {
                    if sig != libc::SIGSEGV {
                        return Err(format!(
                            "native x86-64 `{}` expected SIGSEGV, got sig={sig}",
                            tc.name
                        ));
                    }
                    segv_traps += 1;
                }
                Some((sig as u64, 0))
            } else {
                None
            };
            compare_simd_case_against_model(
                tc,
                scratch_base,
                &ctx.gprs,
                ctx.rflags,
                &scratch.0,
                &ctx.ymm,
                trap,
            )?;
            simd_checked += 1;
        }
        eprintln!(
            "xtask: PASS: native x86-64 Linux silicon differential check verified {scalar_checked} scalar ({scalar_skipped} ring-0/unsupported skipped) + {simd_checked} SIMD/BMI2/ADX ({simd_skipped} feature-gated skipped, {segv_traps} unaligned VMOVDQA SIGSEGV traps)"
        );
        Ok((scalar_checked, simd_checked))
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub fn verify_semantics_on_native_x86_64() -> Result<(usize, usize)> {
    native_linux::verify_native()
}

#[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
#[allow(dead_code)]
pub fn verify_semantics_on_native_x86_64() -> Result<(usize, usize)> {
    eprintln!(
        "xtask: note: skipping native x86-64 Linux silicon differential runner on non-Linux/non-x86_64 host"
    );
    Ok((0, 0))
}

/// Post-link check asserting that all 12 Tier-3 `global_asm!` crypto kernels proved in
/// `crates/asm-equiv` match the linked `BOOTX64.EFI` `.text` section byte-for-byte, end
/// with `0xc3` (`ret`), and contain zero PE base relocations.
fn verify_proved_asm_kernels_in_pe(
    pe: &PeSections,
    symbols: &[(u64, String)],
    kernels: &[(&str, &[u8])],
) -> Result<usize> {
    if kernels.is_empty() {
        return Err("ALL_PROVED_KERNELS table is empty".into());
    }
    let code_end = pe.code_base.saturating_add(pe.code.len() as u64);
    let mut total_bytes = 0usize;
    for &(sym, expected) in kernels {
        if expected.is_empty() {
            return Err(format!(
                "proved asm kernel `{sym}` has empty expected byte slice"
            ));
        }
        if *expected.last().unwrap_or(&0) != 0xc3 {
            return Err(format!(
                "proved asm kernel `{sym}` does not terminate with 0xc3 (`ret`)"
            ));
        }
        let mut matches = symbols.iter().filter(|(_, name)| name == sym);
        let Some(&(addr, _)) = matches.next() else {
            return Err(format!(
                "proved asm kernel `{sym}` not found in LLD map symbols"
            ));
        };
        if matches.next().is_some() {
            return Err(format!(
                "proved asm kernel `{sym}` appears multiple times in LLD map symbols"
            ));
        }
        let end_addr = addr
            .checked_add(expected.len() as u64)
            .ok_or_else(|| format!("proved asm kernel `{sym}` address overflow"))?;
        if addr < pe.code_base || end_addr > code_end {
            return Err(format!(
                "proved asm kernel `{sym}` [{addr:#x}, {end_addr:#x}) falls outside .text [{:#x}, {code_end:#x})",
                pe.code_base
            ));
        }
        let off = (addr - pe.code_base) as usize;
        let actual = &pe.code[off..off + expected.len()];
        if actual != expected {
            let diff_idx = actual
                .iter()
                .zip(expected.iter())
                .position(|(a, b)| a != b)
                .unwrap_or(0);
            return Err(format!(
                "proved asm kernel `{sym}` byte mismatch at +{diff_idx:#x} (vma {:#x}): linked={:#04x}, proved={:#04x}",
                addr + diff_idx as u64,
                actual[diff_idx],
                expected[diff_idx],
            ));
        }
        for &(rel_vma, rel_len) in &pe.reloc_ranges {
            let rel_end = rel_vma.saturating_add(rel_len as u64);
            if rel_vma < end_addr && rel_end > addr {
                return Err(format!(
                    "proved asm kernel `{sym}` [{addr:#x}, {end_addr:#x}) overlaps PE base relocation [{rel_vma:#x}, {rel_end:#x})"
                ));
            }
        }
        total_bytes += expected.len();
    }
    Ok(total_bytes)
}

/// Verify that every kernel proved in `uws_asm_equiv::kernel_bytes::ALL_PROVED_KERNELS`
/// matches the linked `BOOTX64.EFI` `.text` bytes byte-for-byte with zero relocations.
pub fn verify_proved_asm_kernels_match_efi(efi_path: &Path, map_path: &Path) -> Result<usize> {
    let kernels = uws_asm_equiv::kernel_bytes::ALL_PROVED_KERNELS;
    if kernels.len() != 12 {
        return Err(format!(
            "expected 12 Tier-3 proved asm kernels in ALL_PROVED_KERNELS, found {}",
            kernels.len()
        ));
    }
    let pe_bytes = fs::read(efi_path).map_err(|e| format!("read {}: {e}", efi_path.display()))?;
    let map_text =
        fs::read_to_string(map_path).map_err(|e| format!("read {}: {e}", map_path.display()))?;
    let pe: PeSections = extract_pe32_plus_sections(&pe_bytes)?;
    let symbols = parse_lld_map_symbols_checked(&map_text, &pe)?;
    let total_bytes = verify_proved_asm_kernels_in_pe(&pe, &symbols, kernels)?;
    eprintln!(
        "xtask: PASS: {}/{} Verus-proved Tier-3 global_asm! crypto kernels ({total_bytes} B, 0 relocs) match {} byte-for-byte",
        kernels.len(),
        kernels.len(),
        efi_path.display(),
    );
    Ok(total_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::target_dir;

    #[test]
    fn test_decoder_cross_check_and_negative_mutations() {
        let add_eax = X86Inst::AluBin {
            bin_op: AluOp::Add,
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Reg(1),
        };
        assert!(
            compare_decoded_entry(
                0x1000,
                2,
                "add eax, ecx",
                &RefInst::Modeled(add_eax),
                Some((add_eax, 3))
            )
            .is_err()
        );
        let sub_eax = X86Inst::AluBin {
            bin_op: AluOp::Sub,
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Reg(1),
        };
        assert!(
            compare_decoded_entry(
                0x1000,
                2,
                "add eax, ecx",
                &RefInst::Modeled(add_eax),
                Some((sub_eax, 2))
            )
            .is_err()
        );
        let add_edx = X86Inst::AluBin {
            bin_op: AluOp::Add,
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(2),
            src_op: Operand::Reg(1),
        };
        assert!(
            compare_decoded_entry(
                0x1000,
                2,
                "add eax, ecx",
                &RefInst::Modeled(add_eax),
                Some((add_edx, 2))
            )
            .is_err()
        );
        let mov_ah = X86Inst::Mov {
            width: Width::W8,
            has_rex: false,
            dst: RegOrMem::Reg(4),
            src_op: Operand::Reg(0),
        };
        let mov_spl = X86Inst::Mov {
            width: Width::W8,
            has_rex: true,
            dst: RegOrMem::Reg(4),
            src_op: Operand::Reg(0),
        };
        assert!(
            compare_decoded_entry(
                0x1000,
                2,
                "mov ah, al",
                &RefInst::Modeled(mov_ah),
                Some((mov_spl, 2))
            )
            .is_err()
        );

        let efi_path = target_dir().join("x86_64-unknown-uefi/release/uws-kernel.efi");
        let map_path = build_dir().join("uws-kernel.map");
        let stats = verify_decoder_against_iced(&efi_path, &map_path)
            .expect("decoder cross-check against iced-x86 failed");
        assert!(stats.modeled_insns > 60_000);
        assert!(stats.steady_state_reachable_insns > 10_000);
    }

    #[test]
    fn test_semantics_differential_against_qemu_and_negative_mutations() {
        let snap = ConcreteSnap {
            regs: [42; 16],
            flags: ArchFlags {
                cf: true,
                pf: false,
                af: false,
                zf: false,
                sf: false,
                of: false,
                df: false,
            },
            scratch: [0xaa; 64],
        };
        let rf_def = RelFlags {
            cf: SecBit::Public(true),
            pf: SecBit::Public(false),
            af: SecBit::Secret,
            zf: SecBit::Public(false),
            sf: SecBit::Public(false),
            of: SecBit::Public(false),
            df: SecBit::Public(false),
        };
        let mut bad_reg = snap.clone();
        bad_reg.regs[7] ^= 1;
        assert!(
            compare_snap_against_qemu("neg_reg", &snap, rf_def, 0x1003, 0x1003, &bad_reg).is_err()
        );
        let mut bad_mem = snap.clone();
        bad_mem.scratch[19] ^= 0x80;
        assert!(
            compare_snap_against_qemu("neg_mem", &snap, rf_def, 0x1003, 0x1003, &bad_mem).is_err()
        );
        let mut bad_cf = snap.clone();
        bad_cf.flags.cf = false;
        assert!(
            compare_snap_against_qemu("neg_cf", &snap, rf_def, 0x1003, 0x1003, &bad_cf).is_err()
        );
        assert!(
            compare_snap_against_qemu("neg_rip", &snap, rf_def, 0x1004, 0x1003, &snap).is_err()
        );
        let mut diff_undef_af = snap.clone();
        diff_undef_af.flags.af = true;
        assert!(
            compare_snap_against_qemu("undef_af_ok", &snap, rf_def, 0x1003, 0x1003, &diff_undef_af)
                .is_ok()
        );

        let rf_bad_cf_secret = RelFlags {
            cf: SecBit::Secret,
            ..rf_def
        };
        let all_def = ArchFlags {
            cf: true,
            pf: true,
            af: false,
            zf: true,
            sf: true,
            of: true,
            df: true,
        };
        assert!(
            compare_snap_with_sdm_mask(
                "overtainted_cf",
                &snap,
                rf_bad_cf_secret,
                all_def,
                true,
                0x1003,
                0x1003,
                &diff_undef_af
            )
            .is_err()
        );

        let mut div_zero_snap = snap.clone();
        div_zero_snap.regs[1] = 0;
        assert!(
            eval_model_on_snap(
                X86Inst::Div {
                    signed: false,
                    width: Width::W64,
                    src: RegOrMem::Reg(1)
                },
                3,
                0x1000,
                0x8000,
                &div_zero_snap,
                None
            )
            .is_err()
        );
        let mut div_ovf_snap = snap.clone();
        div_ovf_snap.regs[2] = 5;
        div_ovf_snap.regs[1] = 5;
        assert!(
            eval_model_on_snap(
                X86Inst::Div {
                    signed: false,
                    width: Width::W64,
                    src: RegOrMem::Reg(1)
                },
                3,
                0x1000,
                0x8000,
                &div_ovf_snap,
                None
            )
            .is_err()
        );
        let mut idiv_snap = snap.clone();
        idiv_snap.regs[2] = 0;
        idiv_snap.regs[0] = 100;
        idiv_snap.regs[1] = 7;
        assert!(
            eval_model_on_snap(
                X86Inst::Div {
                    signed: true,
                    width: Width::W64,
                    src: RegOrMem::Reg(1)
                },
                3,
                0x1000,
                0x8000,
                &idiv_snap,
                None
            )
            .is_err()
        );

        let count =
            verify_semantics_against_qemu().expect("QEMU differential semantics check failed");
        assert!(count >= 3_000);
    }

    #[test]
    fn test_decoder_fuzz_against_iced() {
        for bad in [
            &[0x66, 0x0f, 0xb7, 0xc1][..],
            &[0x66, 0x0f, 0xb7, 0x01][..],
            &[0x66, 0x0f, 0xbf, 0xc1][..],
            &[0x66, 0x0f, 0xbf, 0x01][..],
            &[0x66, 0x0f, 0xc8][..],
            &[0x66, 0x41, 0x0f, 0xcf][..],
            &[0x66, 0x0f, 0x84, 0, 0, 0, 0][..],
            &[0x66, 0x0f, 0x8f, 1, 0, 0, 0][..],
            &[0x66, 0x74, 0][..],
            &[0x66, 0xeb, 0][..],
            &[0x66, 0xc3][..],
            &[0x66, 0x48, 0xe5, 0x80][..],
            &[0x66, 0x48, 0xe7, 0x80][..],
            &[0x66, 0x48, 0xed][..],
            &[0x66, 0x48, 0xef][..],
            &[0xf6, 0xe4][..],
            &[0xf6, 0xec][..],
            &[0xf6, 0xf4][..],
            &[0xf6, 0xfc][..],
            &[0x0f, 0xbc, 0xc1][..],
            &[0x0f, 0xbd, 0xc1][..],
            &[0xf3, 0x0f, 0xbc, 0xc1][..],
            &[0xf3, 0x0f, 0xbd, 0xc1][..],
            &[0xf3, 0x48, 0x0f, 0xbc, 0xc1][..],
            &[0xf3, 0x48, 0x0f, 0xbd, 0xc1][..],
        ] {
            assert_eq!(
                decode_x86_64(bad, 0, 0x1000),
                None,
                "expected fail-closed None for {bad:02x?}"
            );
        }
        assert!(matches!(
            decode_x86_64(&[0x66, 0x48, 0x0f, 0xb7, 0xc1], 0, 0x1000),
            Some((
                X86Inst::Movzx {
                    dst_width: Width::W64,
                    src_width: Width::W16,
                    ..
                },
                5
            ))
        ));
        assert!(matches!(
            decode_x86_64(&[0x66, 0x48, 0x0f, 0xbf, 0xc1], 0, 0x1000),
            Some((
                X86Inst::Movsx {
                    dst_width: Width::W64,
                    src_width: Width::W16,
                    ..
                },
                5
            ))
        ));
        assert!(matches!(
            decode_x86_64(&[0x66, 0x48, 0x0f, 0xc8], 0, 0x1000),
            Some((
                X86Inst::Bswap {
                    width: Width::W64,
                    reg: 0
                },
                4
            ))
        ));

        let stats = verify_decoder_fuzz_against_iced(12_000, 0x5036_4953_415f_465a)
            .expect("decoder differential fuzz against iced-x86 failed");
        assert!(stats.total_cases >= 12_000);
        assert!(stats.accepted_cases > 1_000);
        assert!(stats.rejected_cases > 1_000);
    }

    #[test]
    fn test_simd_semantics_against_qemu() {
        let count = verify_simd_semantics_against_qemu()
            .expect("QEMU Broadwell SIMD/BMI2/ADX differential check failed");
        assert!(count >= 1_500);
    }

    #[test]
    fn test_proved_asm_kernels_match_efi_and_reject_tamper() {
        let efi_path = target_dir().join("x86_64-unknown-uefi/release/uws-kernel.efi");
        let map_path = build_dir().join("uws-kernel.map");
        let total = verify_proved_asm_kernels_match_efi(&efi_path, &map_path)
            .expect("12/12 proved Tier-3 asm kernels must match uws-kernel.efi byte-for-byte");
        assert!(total > 10_000);

        // Negative tamper check: flipping 1 byte of a proved kernel in .text must fail closed.
        let pe_bytes = fs::read(&efi_path).expect("read uws-kernel.efi");
        let map_text = fs::read_to_string(&map_path).expect("read uws-kernel.map");
        let mut pe = extract_pe32_plus_sections(&pe_bytes).expect("parse PE");
        let symbols = parse_lld_map_symbols_checked(&map_text, &pe).expect("parse map");
        let (sym0, expected0) = uws_asm_equiv::kernel_bytes::ALL_PROVED_KERNELS[0];
        let &(addr0, _) = symbols
            .iter()
            .find(|(_, n)| n == sym0)
            .expect("first kernel symbol");
        let off0 = (addr0 - pe.code_base) as usize;
        pe.code[off0 + expected0.len() / 2] ^= 0x01;
        let err = verify_proved_asm_kernels_in_pe(
            &pe,
            &symbols,
            uws_asm_equiv::kernel_bytes::ALL_PROVED_KERNELS,
        )
        .expect_err("1-byte tamper in proved asm kernel must fail closed");
        assert!(err.contains("byte mismatch"), "unexpected error: {err}");
    }

    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    #[test]
    fn test_native_x86_64_silicon_differential() {
        let (scalar, simd) = verify_semantics_on_native_x86_64()
            .expect("native x86-64 Linux silicon differential check failed");
        assert!(scalar > 3_000);
        assert!(simd > 500 || !std::arch::is_x86_feature_detected!("avx2"));
    }
}
