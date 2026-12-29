//! P4 Trusted-Model Cross-Checks (`plan.md` §P4):
//! 1. **Image-wide Decoder & Steady-State ISA Audit (`verify_decoder_against_objdump`)**:
//!    Disassembles every instruction in `uws-kernel.efi` with an independent reference
//!    disassembler (`objdump -d -M intel` / `llvm-objdump`) and verifies 100% agreement with
//!    `uws_x86_ct::isa::decoder::decode_x86_64` on byte length, opcode, and operands, plus zero
//!    `rdmsr`/`wrmsr` (Class 7) or unmodeled instructions reachable from `run_network`,
//!    `uws_irq_eoi_isr`, or any of the M1 entry points.
//! 2. **Emulator Differential Semantics Check (`verify_semantics_against_qemu`)**:
//!    Generates a standalone 64-bit UEFI PE32+ test image containing 3,500+ boundary and
//!    pseudo-random machine-code vectors across every modeled instruction class, executes them
//!    on `qemu-system-x86_64` TCG, and verifies 100% agreement on all GPRs, memory bytes,
//!    architecturally defined `RFLAGS`, and relational undefined-flag tainting (`SecBit::Secret`).
//! 3. **Randomized Decoder Differential Fuzz (`verify_decoder_fuzz_against_objdump`)**:
//!    Generates 12,000+ tricky prefix/REX/ModRM/SIB/displacement/immediate byte sequences and
//!    pure random noise, and verifies that whenever `decode_x86_64` accepts an instruction,
//!    `objdump` agrees 100% on byte length, mnemonic class, operands, and `has_rex` semantics.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use uws_x86_ct::concrete::verifier::{MemLayout, RelCpu, step_inst_ct_exec};
use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::isa::model::{
    AluOp, ArchFlags, MemAddr, MulForm, Operand, PortOperand, RegOrMem, RelFlags, SecBit, SecByte,
    ShiftCount, ShiftOp, UnaryOp, Width, X86Inst, compute_alu, width_mask,
};
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdBinImmOp, SimdElemWidth, SimdInst, SimdShiftImmOp, SimdShuffleImmOp,
};

use crate::{
    PeSections, QEMU_SUCCESS_STATUS, Result, build_dir, extract_pe32_plus_sections,
    find_crate_symbol, parse_lld_map_symbols_checked, qemu_base_command, write_gpt_fat16_disk,
};

// ============================================================================
// Part A: Image-Wide Reference Disassembler (`objdump`) Cross-Check
// ============================================================================

#[derive(Debug, Clone)]
pub struct DecoderCrossCheckStats {
    pub total_insns: usize,
    pub modeled_insns: usize,
    pub unmodeled_insns: usize,
    pub steady_state_reachable_insns: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum RefInst {
    Modeled(X86Inst),
    Unmodeled(String),
}

struct DisasmLine {
    vma: u64,
    bytes: Vec<u8>,
    asm: String,
}

fn find_intel_objdump() -> Result<(String, Vec<&'static str>)> {
    let candidates: &[(&str, &[&str])] = &[
        (
            "/opt/homebrew/opt/binutils/bin/objdump",
            &["-d", "-M", "intel", "--insn-width=16"],
        ),
        ("objdump", &["-d", "-M", "intel", "--insn-width=16"]),
        (
            "llvm-objdump",
            &["-d", "--x86-asm-syntax=intel", "--no-show-raw-insn"],
        ),
    ];
    for &(bin, args) in candidates {
        if let Ok(out) = Command::new(bin)
            .arg("--version")
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .output()
            && out.status.success()
        {
            let ver = String::from_utf8_lossy(&out.stdout);
            if bin.ends_with("objdump") && !bin.contains("llvm") && ver.contains("LLVM") {
                return Ok((bin.to_string(), vec!["-d", "--x86-asm-syntax=intel"]));
            }
            return Ok((bin.to_string(), args.to_vec()));
        }
    }
    Err("no reference x86_64 disassembler (`objdump` or `llvm-objdump`) found on PATH".into())
}

fn parse_hex_bytes(s: &str) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    for tok in s.split_whitespace() {
        if tok.len() != 2 || !tok.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        out.push(u8::from_str_radix(tok, 16).ok()?);
    }
    if out.is_empty() { None } else { Some(out) }
}

/// Stats from randomized decoder differential fuzzing against `objdump`.
#[cfg(test)]
#[derive(Debug, Clone)]
pub struct DecoderFuzzStats {
    pub total_cases: usize,
    pub accepted_cases: usize,
    pub rejected_cases: usize,
}

fn parse_objdump_lines_raw(disasm: &str) -> Vec<DisasmLine> {
    let mut lines: Vec<DisasmLine> = Vec::new();
    for raw_line in disasm.lines() {
        let cols: Vec<&str> = raw_line.split('\t').collect();
        if cols.len() < 2 {
            continue;
        }
        let Some(addr_hex) = cols[0].trim().strip_suffix(':') else {
            continue;
        };
        let Ok(vma) = u64::from_str_radix(addr_hex.trim(), 16) else {
            continue;
        };
        let Some(bytes) = parse_hex_bytes(cols[1]) else {
            continue;
        };
        if cols.len() >= 3 && !cols[2].trim().is_empty() {
            let asm_raw = cols[2].split('#').next().unwrap_or(cols[2]).trim();
            lines.push(DisasmLine {
                vma,
                bytes,
                asm: asm_raw.to_string(),
            });
        } else if let Some(prev) = lines.last_mut()
            && prev.vma + (prev.bytes.len() as u64) == vma
        {
            prev.bytes.extend_from_slice(&bytes);
        }
    }
    lines
}

fn parse_objdump_lines(disasm: &str, code_base: u64, code_end: u64) -> Result<Vec<DisasmLine>> {
    let lines: Vec<DisasmLine> = parse_objdump_lines_raw(disasm)
        .into_iter()
        .filter(|dl| dl.vma >= code_base && dl.vma < code_end)
        .collect();
    if lines.is_empty() {
        return Err("reference disassembler produced zero instructions in .text".into());
    }
    Ok(lines)
}

fn parse_reg(tok: &str) -> Option<(u8, Width, bool)> {
    let t = tok.trim();
    let (reg, w, hr) = match t {
        "al" => (0, Width::W8, false),
        "cl" => (1, Width::W8, false),
        "dl" => (2, Width::W8, false),
        "bl" => (3, Width::W8, false),
        "ah" => (4, Width::W8, false),
        "ch" => (5, Width::W8, false),
        "dh" => (6, Width::W8, false),
        "bh" => (7, Width::W8, false),
        "spl" => (4, Width::W8, true),
        "bpl" => (5, Width::W8, true),
        "sil" => (6, Width::W8, true),
        "dil" => (7, Width::W8, true),
        "r8b" => (8, Width::W8, true),
        "r9b" => (9, Width::W8, true),
        "r10b" => (10, Width::W8, true),
        "r11b" => (11, Width::W8, true),
        "r12b" => (12, Width::W8, true),
        "r13b" => (13, Width::W8, true),
        "r14b" => (14, Width::W8, true),
        "r15b" => (15, Width::W8, true),
        "ax" => (0, Width::W16, true),
        "cx" => (1, Width::W16, true),
        "dx" => (2, Width::W16, true),
        "bx" => (3, Width::W16, true),
        "sp" => (4, Width::W16, true),
        "bp" => (5, Width::W16, true),
        "si" => (6, Width::W16, true),
        "di" => (7, Width::W16, true),
        "r8w" => (8, Width::W16, true),
        "r9w" => (9, Width::W16, true),
        "r10w" => (10, Width::W16, true),
        "r11w" => (11, Width::W16, true),
        "r12w" => (12, Width::W16, true),
        "r13w" => (13, Width::W16, true),
        "r14w" => (14, Width::W16, true),
        "r15w" => (15, Width::W16, true),
        "eax" => (0, Width::W32, true),
        "ecx" => (1, Width::W32, true),
        "edx" => (2, Width::W32, true),
        "ebx" => (3, Width::W32, true),
        "esp" => (4, Width::W32, true),
        "ebp" => (5, Width::W32, true),
        "esi" => (6, Width::W32, true),
        "edi" => (7, Width::W32, true),
        "r8d" => (8, Width::W32, true),
        "r9d" => (9, Width::W32, true),
        "r10d" => (10, Width::W32, true),
        "r11d" => (11, Width::W32, true),
        "r12d" => (12, Width::W32, true),
        "r13d" => (13, Width::W32, true),
        "r14d" => (14, Width::W32, true),
        "r15d" => (15, Width::W32, true),
        "rax" => (0, Width::W64, true),
        "rcx" => (1, Width::W64, true),
        "rdx" => (2, Width::W64, true),
        "rbx" => (3, Width::W64, true),
        "rsp" => (4, Width::W64, true),
        "rbp" => (5, Width::W64, true),
        "rsi" => (6, Width::W64, true),
        "rdi" => (7, Width::W64, true),
        "r8" => (8, Width::W64, true),
        "r9" => (9, Width::W64, true),
        "r10" => (10, Width::W64, true),
        "r11" => (11, Width::W64, true),
        "r12" => (12, Width::W64, true),
        "r13" => (13, Width::W64, true),
        "r14" => (14, Width::W64, true),
        "r15" => (15, Width::W64, true),
        _ => return None,
    };
    Some((reg, w, hr))
}

fn parse_vec_reg(tok: &str) -> Option<(u8, bool)> {
    let t = tok.trim();
    if let Some(rest) = t.strip_prefix("ymm") {
        let idx: u8 = rest.parse().ok()?;
        if idx < 16 {
            return Some((idx, true));
        }
    } else if let Some(rest) = t.strip_prefix("xmm") {
        let idx: u8 = rest.parse().ok()?;
        if idx < 16 {
            return Some((idx, false));
        }
    }
    None
}

fn dummy_mem_addr() -> MemAddr {
    MemAddr {
        base: None,
        index: None,
        disp: 0,
        rip_rel: false,
    }
}

fn parse_vec_mem(tok: &str) -> Result<MemAddr> {
    let t = tok.trim();
    let rest = if let Some(r) = t.strip_prefix("YMMWORD PTR") {
        r
    } else if let Some(r) = t.strip_prefix("XMMWORD PTR") {
        r
    } else if let Some(r) = t.strip_prefix("OWORD PTR") {
        r
    } else if let Some(r) = t.strip_prefix("QWORD PTR") {
        r
    } else if let Some(r) = t.strip_prefix("DWORD PTR") {
        r
    } else if let Some(r) = t.strip_prefix("WORD PTR") {
        r
    } else if let Some(r) = t.strip_prefix("BYTE PTR") {
        r
    } else {
        t
    };
    let mut s = rest.trim();
    for seg in ["cs:", "ds:", "es:", "ss:"] {
        if let Some(after) = s.strip_prefix(seg) {
            s = after.trim();
        }
    }
    if !s.starts_with('[') && (s.starts_with("0x") || s.starts_with("0X") || s.starts_with("-0x")) {
        let disp = parse_signed_int(s)? as i64;
        return Ok(MemAddr {
            base: None,
            index: None,
            disp,
            rip_rel: false,
        });
    }
    parse_mem_expr(rest)
}

fn parse_vec_rm(tok: &str) -> Result<(bool, bool, u8, MemAddr)> {
    if let Some((r, is_256)) = parse_vec_reg(tok) {
        Ok((is_256, false, r, dummy_mem_addr()))
    } else {
        let m = parse_vec_mem(tok)?;
        let is_256 = tok.trim().starts_with("YMMWORD PTR");
        Ok((is_256, true, 0, m))
    }
}

fn is_seg_or_ctrl_reg(tok: &str) -> bool {
    let t = tok.trim();
    matches!(
        t,
        "cs" | "ds" | "es" | "fs" | "gs" | "ss" | "cr0" | "cr2" | "cr3" | "cr4" | "cr8"
    )
}

fn parse_signed_int(tok: &str) -> Result<i128> {
    let t = tok.trim();
    let (neg, body) = if let Some(r) = t.strip_prefix('-') {
        (true, r.trim())
    } else if let Some(r) = t.strip_prefix('+') {
        (false, r.trim())
    } else {
        (false, t)
    };
    let mag = if let Some(h) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        u64::from_str_radix(h, 16).map_err(|e| format!("bad hex `{tok}`: {e}"))? as i128
    } else {
        body.parse::<u64>()
            .map_err(|e| format!("bad int `{tok}`: {e}"))? as i128
    };
    Ok(if neg { -mag } else { mag })
}

fn parse_imm_u64(tok: &str, w_opt: Option<Width>) -> Result<u64> {
    let v = parse_signed_int(tok)?;
    let raw = v as i64 as u64;
    Ok(match w_opt {
        Some(w) => raw & width_mask(w),
        None => raw,
    })
}

fn parse_mem_expr(expr: &str) -> Result<MemAddr> {
    let mut s = expr.trim();
    for seg in ["cs:", "ds:", "es:", "ss:"] {
        if let Some(rest) = s.strip_prefix(seg) {
            s = rest.trim();
        }
    }
    if s.starts_with("fs:") || s.starts_with("gs:") {
        return Err(format!("unmodeled fs/gs segment override `{expr}`"));
    }
    let inner = s
        .strip_prefix('[')
        .and_then(|r| r.strip_suffix(']'))
        .ok_or_else(|| format!("expected `[...]` memory operand, got `{expr}`"))?
        .trim();

    // Tokenize `[term1 + term2 - term3]` preserving `+`/`-` signs.
    let mut terms: Vec<(bool, &str)> = Vec::new();
    let bytes = inner.as_bytes();
    let mut start = 0usize;
    let mut sign_neg = false;
    let mut i = 0usize;
    if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
        sign_neg = bytes[i] == b'-';
        i += 1;
        start = i;
    }
    while i < bytes.len() {
        if bytes[i] == b'+' || bytes[i] == b'-' {
            let part = inner[start..i].trim();
            if !part.is_empty() {
                terms.push((sign_neg, part));
            }
            sign_neg = bytes[i] == b'-';
            start = i + 1;
        }
        i += 1;
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        terms.push((sign_neg, tail));
    }

    let mut rip_rel = false;
    let mut base: Option<u8> = None;
    let mut index: Option<(u8, u8)> = None;
    let mut disp: i64 = 0;

    for (neg, term) in terms {
        if term == "rip" {
            if neg {
                return Err(format!("unexpected `-rip` in `{expr}`"));
            }
            rip_rel = true;
        } else if let Some((r_str, sc_str)) = term.split_once('*') {
            if neg {
                return Err(format!("unexpected negative index in `{expr}`"));
            }
            // GNU binutils prints `riz*N` for SIB `index == 4` (no index register).
            if r_str.trim() == "riz" {
                continue;
            }
            let (reg, w, _) =
                parse_reg(r_str).ok_or_else(|| format!("bad index reg `{r_str}` in `{expr}`"))?;
            if w != Width::W64 {
                return Err(format!("non-64-bit index reg `{r_str}` in `{expr}`"));
            }
            let sc: u8 = sc_str
                .trim()
                .parse()
                .map_err(|e| format!("bad scale `{sc_str}` in `{expr}`: {e}"))?;
            index = Some((reg, sc));
        } else if let Some((reg, w, _)) = parse_reg(term) {
            if neg || w != Width::W64 {
                return Err(format!("bad base reg `{term}` in `{expr}`"));
            }
            if base.is_none() {
                base = Some(reg);
            } else if index.is_none() {
                index = Some((reg, 1));
            } else {
                return Err(format!("too many registers in `{expr}`"));
            }
        } else {
            let v = parse_signed_int(term)?;
            let signed_v = if neg { -v } else { v };
            disp = disp.wrapping_add(signed_v as i64);
        }
    }

    Ok(MemAddr {
        base,
        index,
        disp,
        rip_rel,
    })
}

fn parse_mem_with_ptr(tok: &str) -> Result<(Option<Width>, MemAddr)> {
    let t = tok.trim();
    let (w_opt, rest) = if let Some(r) = t.strip_prefix("BYTE PTR") {
        (Some(Width::W8), r)
    } else if let Some(r) = t.strip_prefix("WORD PTR") {
        (Some(Width::W16), r)
    } else if let Some(r) = t.strip_prefix("DWORD PTR") {
        (Some(Width::W32), r)
    } else if let Some(r) = t.strip_prefix("QWORD PTR") {
        (Some(Width::W64), r)
    } else if let Some(r) = t.strip_prefix("XMMWORD PTR") {
        return Err(format!("unmodeled XMM memory `{r}`"));
    } else {
        (None, t)
    };
    let mut s = rest.trim();
    for seg in ["cs:", "ds:", "es:", "ss:"] {
        if let Some(after) = s.strip_prefix(seg) {
            s = after.trim();
        }
    }
    // GNU binutils formats SIB `mod=00, rm=100, index=4, base=101` (`[disp32]`) as
    // `PTR ds:0x40302010` without brackets.
    if !s.starts_with('[') && (s.starts_with("0x") || s.starts_with("0X") || s.starts_with("-0x")) {
        let disp = parse_signed_int(s)? as i64;
        return Ok((
            w_opt,
            MemAddr {
                base: None,
                index: None,
                disp,
                rip_rel: false,
            },
        ));
    }
    let addr = parse_mem_expr(rest)?;
    Ok((w_opt, addr))
}

fn is_mem_operand(tok: &str) -> bool {
    let t = tok.trim();
    t.contains('[')
        || t.contains("PTR ds:")
        || t.contains("PTR cs:")
        || t.contains("PTR es:")
        || t.contains("PTR ss:")
}

fn parse_rm(tok: &str) -> Result<(Option<Width>, bool, RegOrMem)> {
    let t = tok.trim();
    if let Some((r, w, hr)) = parse_reg(t) {
        return Ok((Some(w), hr, RegOrMem::Reg(r)));
    }
    if is_mem_operand(t) {
        let (w_opt, addr) = parse_mem_with_ptr(t)?;
        return Ok((w_opt, false, RegOrMem::Mem(addr)));
    }
    Err(format!("expected reg or mem operand, got `{tok}`"))
}

fn split_operands(s: &str) -> Vec<&str> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }
    trimmed.split(',').map(str::trim).collect()
}

fn parse_cc_suffix(suf: &str) -> Option<u8> {
    match suf {
        "o" => Some(0x0),
        "no" => Some(0x1),
        "b" | "c" | "nae" => Some(0x2),
        "ae" | "nb" | "nc" => Some(0x3),
        "e" | "z" => Some(0x4),
        "ne" | "nz" => Some(0x5),
        "be" | "na" => Some(0x6),
        "a" | "nbe" => Some(0x7),
        "s" => Some(0x8),
        "ns" => Some(0x9),
        "p" | "pe" => Some(0xa),
        "np" | "po" => Some(0xb),
        "l" | "nge" => Some(0xc),
        "ge" | "nl" => Some(0xd),
        "le" | "ng" => Some(0xe),
        "g" | "nle" => Some(0xf),
        _ => None,
    }
}

fn raw_has_rex_prefix(raw: &[u8]) -> bool {
    let mut i = 0usize;
    while i < raw.len() && i < 15 {
        match raw[i] {
            0x66 | 0xf0 | 0xf2 | 0xf3 | 0x2e | 0x3e => i += 1,
            b if (0x40..=0x4f).contains(&b) => return true,
            _ => return false,
        }
    }
    false
}

fn parse_objdump_inst(asm: &str, raw_bytes: &[u8]) -> Result<RefInst> {
    let mut rest = asm.trim();
    let mut has_rep = false;
    let mut saw_data16 = false;
    let mut saw_rex_w = false;
    while let Some((first, after)) = rest.split_once(char::is_whitespace) {
        if first == "data16" {
            saw_data16 = true;
            rest = after.trim_start();
            continue;
        }
        if matches!(first, "cs" | "ds" | "es" | "ss" | "lock")
            || first == "rex"
            || first.starts_with("rex.")
        {
            if first.starts_with("rex.") && first.contains('W') {
                saw_rex_w = true;
            }
            rest = after.trim_start();
            continue;
        }
        if first == "rep" || first == "repz" || first == "repe" {
            has_rep = true;
            rest = after.trim_start();
            continue;
        }
        break;
    }

    let (mnem, ops_str) = match rest.split_once(char::is_whitespace) {
        Some((m, o)) => (m.trim(), o.trim()),
        None => (rest, ""),
    };

    if saw_data16
        && (matches!(
            mnem,
            "jmp" | "call" | "ret" | "leave" | "iretq" | "hlt" | "cli" | "sti"
        ) || (matches!(mnem, "in" | "out")
            && saw_rex_w
            && ops_str
                .split(',')
                .any(|o| matches!(o.trim(), "eax" | "rax")))
            || (mnem.starts_with('j') && parse_cc_suffix(&mnem[1..]).is_some()))
    {
        return Ok(RefInst::Unmodeled(format!("data16 {mnem}")));
    }

    if matches!(
        mnem,
        "int3"
            | "lgdt"
            | "lidt"
            | "ltr"
            | "invlpg"
            | "retfq"
            | "rdmsr"
            | "wrmsr"
            | "ldmxcsr"
            | "xgetbv"
            | "xsetbv"
    ) {
        return Ok(RefInst::Unmodeled(mnem.to_string()));
    }
    if mnem.starts_with("rex") && ops_str.is_empty() {
        return Ok(RefInst::Unmodeled(mnem.to_string()));
    }

    if has_rep {
        let ops = split_operands(ops_str);
        return match mnem {
            "movs" | "movsb" | "movsw" | "movsd" | "movsq" => {
                let w = match mnem {
                    "movsb" => Width::W8,
                    "movsw" => Width::W16,
                    "movsd" => Width::W32,
                    "movsq" => Width::W64,
                    _ => parse_mem_with_ptr(ops.first().copied().unwrap_or(""))?
                        .0
                        .ok_or_else(|| format!("missing width on `{asm}`"))?,
                };
                Ok(RefInst::Modeled(X86Inst::RepMovs { width: w }))
            }
            "stos" | "stosb" | "stosw" | "stosd" | "stosq" => {
                let w = match mnem {
                    "stosb" => Width::W8,
                    "stosw" => Width::W16,
                    "stosd" => Width::W32,
                    "stosq" => Width::W64,
                    _ => parse_mem_with_ptr(ops.first().copied().unwrap_or(""))?
                        .0
                        .ok_or_else(|| format!("missing width on `{asm}`"))?,
                };
                Ok(RefInst::Modeled(X86Inst::RepStos { width: w }))
            }
            "nop" => Ok(RefInst::Modeled(X86Inst::Nop)),
            _ => Ok(RefInst::Unmodeled(format!("rep {mnem}"))),
        };
    }

    let ops = split_operands(ops_str);
    let has_rex_raw = raw_has_rex_prefix(raw_bytes);

    let modeled = match mnem {
        "nop" | "pause" | "endbr64" => X86Inst::Nop,
        "lfence" => X86Inst::Lfence,
        "cld" => X86Inst::Cld,
        "std" => X86Inst::Std,
        "cli" => X86Inst::Cli,
        "sti" => X86Inst::Sti,
        "hlt" => X86Inst::Hlt,
        "iretq" => X86Inst::Iretq,
        "ud2" => X86Inst::Ud2,
        "cpuid" => X86Inst::Cpuid,
        "rdtsc" => X86Inst::Rdtsc,
        "leave" => X86Inst::Leave,
        "ret" => {
            if !ops.is_empty() {
                return Ok(RefInst::Unmodeled("ret imm16".into()));
            }
            X86Inst::Ret
        }
        "cbw" => X86Inst::Cdqe { width: Width::W16 },
        "cwde" => X86Inst::Cdqe { width: Width::W32 },
        "cdqe" => X86Inst::Cdqe { width: Width::W64 },
        "cwd" => X86Inst::Cqo { width: Width::W16 },
        "cdq" => X86Inst::Cqo { width: Width::W32 },
        "cqo" => X86Inst::Cqo { width: Width::W64 },
        "mov" | "movabs" => {
            if ops.len() != 2 {
                return Err(format!("bad mov `{asm}`"));
            }
            if is_seg_or_ctrl_reg(ops[0]) || is_seg_or_ctrl_reg(ops[1]) {
                return Ok(RefInst::Unmodeled("mov seg/cr".into()));
            }
            if ops[0].contains("fs:")
                || ops[0].contains("gs:")
                || ops[1].contains("fs:")
                || ops[1].contains("gs:")
            {
                return Ok(RefInst::Unmodeled("mov fs/gs".into()));
            }
            let (w_dst, hr_dst, dst) = parse_rm(ops[0])?;
            if let Some((sr, sw, hr_src)) = parse_reg(ops[1]) {
                let w = w_dst.unwrap_or(sw);
                let hr = if w == Width::W8 {
                    hr_dst || hr_src || has_rex_raw
                } else {
                    true
                };
                X86Inst::Mov {
                    width: w,
                    has_rex: hr,
                    dst,
                    src_op: Operand::Reg(sr),
                }
            } else if is_mem_operand(ops[1]) {
                let (w_src, addr) = parse_mem_with_ptr(ops[1])?;
                let w = w_dst
                    .or(w_src)
                    .ok_or_else(|| format!("missing width on `{asm}`"))?;
                let hr = if w == Width::W8 {
                    hr_dst || has_rex_raw
                } else {
                    true
                };
                X86Inst::Mov {
                    width: w,
                    has_rex: hr,
                    dst,
                    src_op: Operand::Mem(addr),
                }
            } else {
                let w = w_dst.ok_or_else(|| format!("missing width on `{asm}`"))?;
                let imm = parse_imm_u64(ops[1], Some(w))?;
                let hr = if w == Width::W8 {
                    hr_dst || has_rex_raw
                } else {
                    true
                };
                X86Inst::Mov {
                    width: w,
                    has_rex: hr,
                    dst,
                    src_op: Operand::Imm(imm),
                }
            }
        }
        "movzx" => {
            if ops.len() != 2 {
                return Err(format!("bad movzx `{asm}`"));
            }
            let (dst_reg, dst_width, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad movzx dst `{asm}`"))?;
            let (sw_opt, hr_src, src) = parse_rm(ops[1])?;
            let src_width = sw_opt.ok_or_else(|| format!("missing movzx src width `{asm}`"))?;
            let src_has_rex = if src_width == Width::W8 {
                hr_src || has_rex_raw
            } else {
                true
            };
            X86Inst::Movzx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            }
        }
        "movsx" | "movsxd" => {
            if ops.len() != 2 {
                return Err(format!("bad movsx `{asm}`"));
            }
            let (dst_reg, dst_width, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad movsx dst `{asm}`"))?;
            let (sw_opt, hr_src, src) = parse_rm(ops[1])?;
            let src_width = sw_opt.unwrap_or(if mnem == "movsxd" {
                Width::W32
            } else {
                Width::W8
            });
            let src_has_rex = if src_width == Width::W8 {
                hr_src || has_rex_raw
            } else {
                true
            };
            X86Inst::Movsx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            }
        }
        "lea" => {
            if ops.len() != 2 {
                return Err(format!("bad lea `{asm}`"));
            }
            let (dst_reg, width, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad lea dst `{asm}`"))?;
            let (_, addr) = parse_mem_with_ptr(ops[1])?;
            X86Inst::Lea {
                width,
                dst_reg,
                addr,
            }
        }
        "add" | "or" | "adc" | "sbb" | "and" | "sub" | "xor" | "cmp" | "test" => {
            if ops.len() != 2 {
                return Err(format!("bad alu `{asm}`"));
            }
            let bin_op = match mnem {
                "add" => AluOp::Add,
                "or" => AluOp::Or,
                "adc" => AluOp::Adc,
                "sbb" => AluOp::Sbb,
                "and" => AluOp::And,
                "sub" => AluOp::Sub,
                "xor" => AluOp::Xor,
                "cmp" => AluOp::Cmp,
                _ => AluOp::Test,
            };
            let (w_dst, hr_dst, dst) = parse_rm(ops[0])?;
            if let Some((sr, sw, hr_src)) = parse_reg(ops[1]) {
                let w = w_dst.unwrap_or(sw);
                let hr = if w == Width::W8 {
                    hr_dst || hr_src || has_rex_raw
                } else {
                    true
                };
                X86Inst::AluBin {
                    bin_op,
                    width: w,
                    has_rex: hr,
                    dst,
                    src_op: Operand::Reg(sr),
                }
            } else if is_mem_operand(ops[1]) {
                let (w_src, addr) = parse_mem_with_ptr(ops[1])?;
                let w = w_dst
                    .or(w_src)
                    .ok_or_else(|| format!("missing width `{asm}`"))?;
                let hr = if w == Width::W8 {
                    hr_dst || has_rex_raw
                } else {
                    true
                };
                X86Inst::AluBin {
                    bin_op,
                    width: w,
                    has_rex: hr,
                    dst,
                    src_op: Operand::Mem(addr),
                }
            } else {
                let w = w_dst.ok_or_else(|| format!("missing width `{asm}`"))?;
                let imm = parse_imm_u64(ops[1], Some(w))?;
                let hr = if w == Width::W8 {
                    hr_dst || has_rex_raw
                } else {
                    true
                };
                X86Inst::AluBin {
                    bin_op,
                    width: w,
                    has_rex: hr,
                    dst,
                    src_op: Operand::Imm(imm),
                }
            }
        }
        "inc" | "dec" | "not" | "neg" => {
            if ops.len() != 1 {
                return Err(format!("bad unary `{asm}`"));
            }
            let un_op = match mnem {
                "inc" => UnaryOp::Inc,
                "dec" => UnaryOp::Dec,
                "not" => UnaryOp::Not,
                _ => UnaryOp::Neg,
            };
            let (w_opt, hr_dst, dst) = parse_rm(ops[0])?;
            let w = w_opt.ok_or_else(|| format!("missing unary width `{asm}`"))?;
            let hr = if w == Width::W8 {
                hr_dst || has_rex_raw
            } else {
                true
            };
            X86Inst::AluUnary {
                un_op,
                width: w,
                has_rex: hr,
                dst,
            }
        }
        "rol" | "ror" | "shl" | "sal" | "shr" | "sar" => {
            let sh_op = match mnem {
                "rol" => ShiftOp::Rol,
                "ror" => ShiftOp::Ror,
                "shl" | "sal" => ShiftOp::Shl,
                "shr" => ShiftOp::Shr,
                _ => ShiftOp::Sar,
            };
            let (w_opt, hr_dst, dst) = parse_rm(ops[0])?;
            let w = w_opt.ok_or_else(|| format!("missing shift width `{asm}`"))?;
            let count = if ops.len() == 1 {
                ShiftCount::Imm(1)
            } else if ops[1] == "cl" {
                ShiftCount::Cl
            } else {
                ShiftCount::Imm(parse_imm_u64(ops[1], Some(Width::W8))? as u8)
            };
            let hr = if w == Width::W8 {
                hr_dst || has_rex_raw
            } else {
                true
            };
            X86Inst::Shift {
                sh_op,
                width: w,
                has_rex: hr,
                dst,
                count,
            }
        }
        "shld" | "shrd" => {
            if ops.len() != 3 {
                return Err(format!("bad dshift `{asm}`"));
            }
            let left = mnem == "shld";
            let (w_dst, _, dst) = parse_rm(ops[0])?;
            let (src_reg, w_src, _) =
                parse_reg(ops[1]).ok_or_else(|| format!("bad dshift src `{asm}`"))?;
            let width = w_dst.unwrap_or(w_src);
            let count = if ops[2] == "cl" {
                ShiftCount::Cl
            } else {
                ShiftCount::Imm(parse_imm_u64(ops[2], Some(Width::W8))? as u8)
            };
            X86Inst::DoubleShift {
                left,
                width,
                dst,
                src_reg,
                count,
            }
        }
        "bt" | "bts" => {
            if ops.len() != 2 {
                return Err(format!("bad bt `{asm}`"));
            }
            let set_bit = mnem == "bts";
            let (w_base, _, base) = parse_rm(ops[0])?;
            if let Some((sr, w_src, _)) = parse_reg(ops[1]) {
                let width = w_base.unwrap_or(w_src);
                X86Inst::BitTest {
                    set_bit,
                    width,
                    base,
                    bit_off: Operand::Reg(sr),
                }
            } else {
                let width = w_base.ok_or_else(|| format!("missing bt width `{asm}`"))?;
                let imm = parse_imm_u64(ops[1], Some(Width::W8))?;
                X86Inst::BitTest {
                    set_bit,
                    width,
                    base,
                    bit_off: Operand::Imm(imm),
                }
            }
        }
        "mul" | "imul" => {
            let signed = mnem == "imul";
            if ops.len() == 1 {
                let (w_opt, hr, src) = parse_rm(ops[0])?;
                let width = w_opt.ok_or_else(|| format!("missing mul width `{asm}`"))?;
                if width == Width::W8
                    && !hr
                    && matches!(src, RegOrMem::Reg(r) if (4..8).contains(&r))
                {
                    return Ok(RefInst::Unmodeled("mul/div w8 ah..bh".into()));
                }
                X86Inst::Mul {
                    signed,
                    width,
                    form: MulForm::OneOp { src },
                }
            } else if ops.len() == 2 {
                let (dst_reg, width, _) =
                    parse_reg(ops[0]).ok_or_else(|| format!("bad imul2 dst `{asm}`"))?;
                if let Ok((_, _, src)) = parse_rm(ops[1]) {
                    X86Inst::Mul {
                        signed: true,
                        width,
                        form: MulForm::TwoOp { dst_reg, src },
                    }
                } else {
                    let imm = parse_imm_u64(ops[1], Some(width))?;
                    X86Inst::Mul {
                        signed: true,
                        width,
                        form: MulForm::ThreeOp {
                            dst_reg,
                            src: RegOrMem::Reg(dst_reg),
                            imm,
                        },
                    }
                }
            } else if ops.len() == 3 {
                let (dst_reg, width, _) =
                    parse_reg(ops[0]).ok_or_else(|| format!("bad imul3 dst `{asm}`"))?;
                let (_, _, src) = parse_rm(ops[1])?;
                let imm = parse_imm_u64(ops[2], Some(width))?;
                X86Inst::Mul {
                    signed: true,
                    width,
                    form: MulForm::ThreeOp { dst_reg, src, imm },
                }
            } else {
                return Err(format!("bad mul `{asm}`"));
            }
        }
        "div" | "idiv" => {
            let signed = mnem == "idiv";
            let (w_opt, hr, src) = parse_rm(ops[0])?;
            let width = w_opt.ok_or_else(|| format!("missing div width `{asm}`"))?;
            if width == Width::W8 && !hr && matches!(src, RegOrMem::Reg(r) if (4..8).contains(&r)) {
                return Ok(RefInst::Unmodeled("mul/div w8 ah..bh".into()));
            }
            X86Inst::Div { signed, width, src }
        }
        "bswap" => {
            let (reg, width, _) = parse_reg(ops[0]).ok_or_else(|| format!("bad bswap `{asm}`"))?;
            X86Inst::Bswap { width, reg }
        }
        "push" => {
            if let Some((r, w, _)) = parse_reg(ops[0]) {
                if w != Width::W64 {
                    return Ok(RefInst::Unmodeled("push w16".into()));
                }
                X86Inst::Push {
                    src_op: Operand::Reg(r),
                }
            } else if is_mem_operand(ops[0]) {
                let (w_opt, addr) = parse_mem_with_ptr(ops[0])?;
                if w_opt == Some(Width::W16) {
                    return Ok(RefInst::Unmodeled("push w16".into()));
                }
                X86Inst::Push {
                    src_op: Operand::Mem(addr),
                }
            } else {
                let imm = parse_imm_u64(ops[0], None)?;
                X86Inst::Push {
                    src_op: Operand::Imm(imm),
                }
            }
        }
        "pop" => {
            if let Some((r, w, _)) = parse_reg(ops[0]) {
                if w != Width::W64 {
                    return Ok(RefInst::Unmodeled("pop w16".into()));
                }
                X86Inst::Pop { dst_reg: r }
            } else {
                return Ok(RefInst::Unmodeled("pop mem".into()));
            }
        }
        "jmp" => {
            let t = ops[0];
            if parse_reg(t).is_some() || t.contains('[') || t.contains("PTR") {
                return Ok(RefInst::Unmodeled("indirect jmp".into()));
            }
            let target_tok = t.split_whitespace().next().unwrap_or(t);
            let target = parse_imm_u64(target_tok, None)?;
            X86Inst::Jmp { target }
        }
        "call" => {
            let t = ops[0];
            if parse_reg(t).is_some() || t.contains('[') || t.contains("PTR") {
                return Ok(RefInst::Unmodeled("indirect call".into()));
            }
            let target_tok = t.split_whitespace().next().unwrap_or(t);
            let target = parse_imm_u64(target_tok, None)?;
            X86Inst::Call { target }
        }
        "in" => {
            let (_, width, _) = parse_reg(ops[0]).ok_or_else(|| format!("bad in `{asm}`"))?;
            let port = if ops[1] == "dx" {
                PortOperand::Dx
            } else {
                PortOperand::Imm(parse_imm_u64(ops[1], Some(Width::W8))? as u8)
            };
            X86Inst::PortIn { width, port }
        }
        "out" => {
            let port = if ops[0] == "dx" {
                PortOperand::Dx
            } else {
                PortOperand::Imm(parse_imm_u64(ops[0], Some(Width::W8))? as u8)
            };
            let (_, width, _) = parse_reg(ops[1]).ok_or_else(|| format!("bad out `{asm}`"))?;
            X86Inst::PortOut { width, port }
        }
        "rdrand" => {
            let (dst_reg, width, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad rdrand `{asm}`"))?;
            X86Inst::Rdrand { width, dst_reg }
        }
        "rdseed" => {
            let (dst_reg, width, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad rdseed `{asm}`"))?;
            X86Inst::Rdseed { width, dst_reg }
        }
        "mulx" => {
            if ops.len() != 3 {
                return Err(format!("bad mulx `{asm}`"));
            }
            let (dst_hi, w0, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad mulx dst_hi `{asm}`"))?;
            let (dst_lo, w1, _) =
                parse_reg(ops[1]).ok_or_else(|| format!("bad mulx dst_lo `{asm}`"))?;
            let (w2, _, src) = parse_rm(ops[2])?;
            let width = w2.unwrap_or(w0);
            if w0 != w1 || w0 != width || !matches!(width, Width::W32 | Width::W64) {
                return Err(format!("bad mulx widths `{asm}`"));
            }
            X86Inst::Mulx {
                width,
                dst_hi,
                dst_lo,
                src,
            }
        }
        "adcx" => {
            if ops.len() != 2 {
                return Err(format!("bad adcx `{asm}`"));
            }
            let (dst_reg, w0, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad adcx dst `{asm}`"))?;
            let (_, _, src) = parse_rm(ops[1])?;
            X86Inst::Adcx {
                width: w0,
                dst_reg,
                src,
            }
        }
        "adox" => {
            if ops.len() != 2 {
                return Err(format!("bad adox `{asm}`"));
            }
            let (dst_reg, w0, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad adox dst `{asm}`"))?;
            let (_, _, src) = parse_rm(ops[1])?;
            X86Inst::Adox {
                width: w0,
                dst_reg,
                src,
            }
        }
        "pxor" => {
            if ops.len() != 2 {
                return Err(format!("bad pxor `{asm}`"));
            }
            let (dst, d256) = parse_vec_reg(ops[0]).ok_or_else(|| format!("bad pxor `{asm}`"))?;
            let (src, s256) = parse_vec_reg(ops[1]).ok_or_else(|| format!("bad pxor `{asm}`"))?;
            if d256 || s256 {
                return Ok(RefInst::Unmodeled(format!("pxor non-xmm `{asm}`")));
            }
            X86Inst::Simd(SimdInst::PxorSse { dst, src })
        }
        "vzeroupper" => X86Inst::Simd(SimdInst::Vzeroupper),
        "vzeroall" => X86Inst::Simd(SimdInst::Vzeroall),
        "vmovdqu" | "vmovdqa" => {
            if ops.len() != 2 {
                return Err(format!("bad {mnem} `{asm}`"));
            }
            let aligned = mnem == "vmovdqa";
            if let Some((dst, is_256)) = parse_vec_reg(ops[0]) {
                let (_, is_m, sr, sm) = parse_vec_rm(ops[1])?;
                let si = match (aligned, is_m) {
                    (false, false) => SimdInst::VmovdquReg {
                        is_256,
                        dst,
                        src: sr,
                    },
                    (false, true) => SimdInst::VmovdquLoad {
                        is_256,
                        dst,
                        src: sm,
                    },
                    (true, false) => SimdInst::VmovdqaReg {
                        is_256,
                        dst,
                        src: sr,
                    },
                    (true, true) => SimdInst::VmovdqaLoad {
                        is_256,
                        dst,
                        src: sm,
                    },
                };
                X86Inst::Simd(si)
            } else {
                let dst = parse_vec_mem(ops[0])?;
                let (src, is_256) =
                    parse_vec_reg(ops[1]).ok_or_else(|| format!("bad {mnem} src `{asm}`"))?;
                let si = if aligned {
                    SimdInst::VmovdqaStore { is_256, dst, src }
                } else {
                    SimdInst::VmovdquStore { is_256, dst, src }
                };
                X86Inst::Simd(si)
            }
        }
        "vmovd" => {
            if ops.len() != 2 {
                return Err(format!("bad vmovd `{asm}`"));
            }
            if let Some((dst, _)) = parse_vec_reg(ops[0]) {
                let (_, _, src) = parse_rm(ops[1])?;
                X86Inst::Simd(SimdInst::VmovdToXmm { dst, src })
            } else {
                let (_, _, dst) = parse_rm(ops[0])?;
                let (src, _) = parse_vec_reg(ops[1]).ok_or_else(|| format!("bad vmovd `{asm}`"))?;
                X86Inst::Simd(SimdInst::VmovdFromXmm { dst, src })
            }
        }
        "vmovq" => {
            if ops.len() != 2 {
                return Err(format!("bad vmovq `{asm}`"));
            }
            if let Some((dst, _)) = parse_vec_reg(ops[0]) {
                let (_, _, src) = parse_rm(ops[1])?;
                X86Inst::Simd(SimdInst::VmovqToXmm { dst, src })
            } else {
                let (_, _, dst) = parse_rm(ops[0])?;
                let (src, _) = parse_vec_reg(ops[1]).ok_or_else(|| format!("bad vmovq `{asm}`"))?;
                X86Inst::Simd(SimdInst::VmovqFromXmm { dst, src })
            }
        }
        "vpbroadcastb" | "vpbroadcastw" | "vpbroadcastd" | "vpbroadcastq" => {
            if ops.len() != 2 {
                return Err(format!("bad {mnem} `{asm}`"));
            }
            let (dst, is_256) =
                parse_vec_reg(ops[0]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let elem = match mnem {
                "vpbroadcastb" => SimdElemWidth::B8,
                "vpbroadcastw" => SimdElemWidth::W16,
                "vpbroadcastd" => SimdElemWidth::D32,
                _ => SimdElemWidth::Q64,
            };
            let (_, is_m, sr, sm) = parse_vec_rm(ops[1])?;
            X86Inst::Simd(SimdInst::Vpbroadcast {
                is_256,
                elem,
                dst,
                src_is_mem: is_m,
                src_reg: sr,
                src_mem: sm,
            })
        }
        "vbroadcasti128" => {
            if ops.len() != 2 {
                return Err(format!("bad vbroadcasti128 `{asm}`"));
            }
            let (dst, _) =
                parse_vec_reg(ops[0]).ok_or_else(|| format!("bad vbroadcasti128 `{asm}`"))?;
            let src = parse_vec_mem(ops[1])?;
            X86Inst::Simd(SimdInst::Vbroadcasti128 { dst, src })
        }
        "vextracti128" => {
            if ops.len() != 3 {
                return Err(format!("bad vextracti128 `{asm}`"));
            }
            let (_, is_m, dr, dm) = parse_vec_rm(ops[0])?;
            let (src, _) =
                parse_vec_reg(ops[1]).ok_or_else(|| format!("bad vextracti128 `{asm}`"))?;
            let imm = parse_imm_u64(ops[2], Some(Width::W8))? as u8;
            X86Inst::Simd(SimdInst::Vextracti128 {
                dst_is_mem: is_m,
                dst_reg: dr,
                dst_mem: dm,
                src,
                imm,
            })
        }
        "vpxor" | "vpand" | "vpandn" | "vpor" | "vpaddb" | "vpaddw" | "vpaddd" | "vpaddq"
        | "vpsubb" | "vpsubw" | "vpsubd" | "vpsubq" | "vpmullw" | "vpmulhw" | "vpmulhuw"
        | "vpmuludq" | "vpcmpgtw" | "vpcmpeqb" | "vpcmpeqw" | "vpcmpeqd" | "vpshufb"
        | "vpunpcklbw" | "vpunpcklwd" | "vpunpckldq" | "vpunpcklqdq" | "vpunpckhbw"
        | "vpunpckhwd" | "vpunpckhdq" | "vpunpckhqdq" | "vpermd" | "vaesenc" | "vaesenclast" => {
            if ops.len() != 3 {
                return Err(format!("bad {mnem} `{asm}`"));
            }
            let alu_op = match mnem {
                "vpxor" => SimdAluOp::Vpxor,
                "vpand" => SimdAluOp::Vpand,
                "vpandn" => SimdAluOp::Vpandn,
                "vpor" => SimdAluOp::Vpor,
                "vpaddb" => SimdAluOp::Vpaddb,
                "vpaddw" => SimdAluOp::Vpaddw,
                "vpaddd" => SimdAluOp::Vpaddd,
                "vpaddq" => SimdAluOp::Vpaddq,
                "vpsubb" => SimdAluOp::Vpsubb,
                "vpsubw" => SimdAluOp::Vpsubw,
                "vpsubd" => SimdAluOp::Vpsubd,
                "vpsubq" => SimdAluOp::Vpsubq,
                "vpmullw" => SimdAluOp::Vpmullw,
                "vpmulhw" => SimdAluOp::Vpmulhw,
                "vpmulhuw" => SimdAluOp::Vpmulhuw,
                "vpmuludq" => SimdAluOp::Vpmuludq,
                "vpcmpgtw" => SimdAluOp::Vpcmpgtw,
                "vpcmpeqb" => SimdAluOp::Vpcmpeqb,
                "vpcmpeqw" => SimdAluOp::Vpcmpeqw,
                "vpcmpeqd" => SimdAluOp::Vpcmpeqd,
                "vpshufb" => SimdAluOp::Vpshufb,
                "vpunpcklbw" => SimdAluOp::Vpunpcklbw,
                "vpunpcklwd" => SimdAluOp::Vpunpcklwd,
                "vpunpckldq" => SimdAluOp::Vpunpckldq,
                "vpunpcklqdq" => SimdAluOp::Vpunpcklqdq,
                "vpunpckhbw" => SimdAluOp::Vpunpckhbw,
                "vpunpckhwd" => SimdAluOp::Vpunpckhwd,
                "vpunpckhdq" => SimdAluOp::Vpunpckhdq,
                "vpunpckhqdq" => SimdAluOp::Vpunpckhqdq,
                "vpermd" => SimdAluOp::Vpermd,
                "vaesenc" => SimdAluOp::Vaesenc,
                _ => SimdAluOp::Vaesenclast,
            };
            let (dst, is_256) =
                parse_vec_reg(ops[0]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (src1, _) = parse_vec_reg(ops[1]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (_, is_m, sr, sm) = parse_vec_rm(ops[2])?;
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: is_m,
                src2_reg: sr,
                src2_mem: sm,
            })
        }
        "vpsllw" | "vpslld" | "vpsllq" | "vpsrlw" | "vpsrld" | "vpsrlq" | "vpsraw" | "vpsrad"
        | "vpslldq" | "vpsrldq" => {
            if ops.len() != 3
                || !ops[2].trim().starts_with("0x") && ops[2].trim().parse::<u8>().is_err()
            {
                return Ok(RefInst::Unmodeled(format!("non-imm shift `{asm}`")));
            }
            let sh_op = match mnem {
                "vpsllw" => SimdShiftImmOp::Vpsllw,
                "vpslld" => SimdShiftImmOp::Vpslld,
                "vpsllq" => SimdShiftImmOp::Vpsllq,
                "vpsrlw" => SimdShiftImmOp::Vpsrlw,
                "vpsrld" => SimdShiftImmOp::Vpsrld,
                "vpsrlq" => SimdShiftImmOp::Vpsrlq,
                "vpsraw" => SimdShiftImmOp::Vpsraw,
                "vpsrad" => SimdShiftImmOp::Vpsrad,
                "vpslldq" => SimdShiftImmOp::Vpslldq,
                _ => SimdShiftImmOp::Vpsrldq,
            };
            let (dst, is_256) =
                parse_vec_reg(ops[0]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (src, _) = parse_vec_reg(ops[1]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let imm = parse_imm_u64(ops[2], Some(Width::W8))? as u8;
            X86Inst::Simd(SimdInst::SimdShiftImm {
                op: sh_op,
                is_256,
                dst,
                src,
                imm,
            })
        }
        "vpshufd" | "vpshuflw" | "vpshufhw" | "vpermq" | "vaeskeygenassist" => {
            if ops.len() != 3 {
                return Err(format!("bad {mnem} `{asm}`"));
            }
            let sh_op = match mnem {
                "vpshufd" => SimdShuffleImmOp::Vpshufd,
                "vpshuflw" => SimdShuffleImmOp::Vpshuflw,
                "vpshufhw" => SimdShuffleImmOp::Vpshufhw,
                "vpermq" => SimdShuffleImmOp::Vpermq,
                _ => SimdShuffleImmOp::Vaeskeygenassist,
            };
            let (dst, is_256) =
                parse_vec_reg(ops[0]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (_, is_m, sr, sm) = parse_vec_rm(ops[1])?;
            let imm = parse_imm_u64(ops[2], Some(Width::W8))? as u8;
            X86Inst::Simd(SimdInst::SimdShuffleImm {
                op: sh_op,
                is_256,
                dst,
                src_is_mem: is_m,
                src_reg: sr,
                src_mem: sm,
                imm,
            })
        }
        "vpalignr" | "vperm2i128" | "vinserti128" | "vpblendd" | "vpblendw" | "vpclmulqdq" => {
            if ops.len() != 4 {
                return Err(format!("bad {mnem} `{asm}`"));
            }
            let bi_op = match mnem {
                "vpalignr" => SimdBinImmOp::Vpalignr,
                "vperm2i128" => SimdBinImmOp::Vperm2i128,
                "vinserti128" => SimdBinImmOp::Vinserti128,
                "vpblendd" => SimdBinImmOp::Vpblendd,
                "vpblendw" => SimdBinImmOp::Vpblendw,
                _ => SimdBinImmOp::Vpclmulqdq,
            };
            let (dst, is_256) =
                parse_vec_reg(ops[0]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (src1, _) = parse_vec_reg(ops[1]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (_, is_m, sr, sm) = parse_vec_rm(ops[2])?;
            let imm = parse_imm_u64(ops[3], Some(Width::W8))? as u8;
            X86Inst::Simd(SimdInst::SimdBinImm {
                op: bi_op,
                is_256,
                dst,
                src1,
                src2_is_mem: is_m,
                src2_reg: sr,
                src2_mem: sm,
                imm,
            })
        }
        "vpclmullqlqdq" | "vpclmulhqlqdq" | "vpclmullqhqdq" | "vpclmulhqhqdq" => {
            if ops.len() != 3 {
                return Err(format!("bad {mnem} `{asm}`"));
            }
            let imm = match mnem {
                "vpclmullqlqdq" => 0x00u8,
                "vpclmulhqlqdq" => 0x01u8,
                "vpclmullqhqdq" => 0x10u8,
                _ => 0x11u8,
            };
            let (dst, is_256) =
                parse_vec_reg(ops[0]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (src1, _) = parse_vec_reg(ops[1]).ok_or_else(|| format!("bad {mnem} `{asm}`"))?;
            let (_, is_m, sr, sm) = parse_vec_rm(ops[2])?;
            X86Inst::Simd(SimdInst::SimdBinImm {
                op: SimdBinImmOp::Vpclmulqdq,
                is_256,
                dst,
                src1,
                src2_is_mem: is_m,
                src2_reg: sr,
                src2_mem: sm,
                imm,
            })
        }
        "xchg" => {
            if (ops.as_slice() == ["ax", "ax"] || ops.as_slice() == ["rax", "rax"])
                && raw_bytes.last() == Some(&0x90)
            {
                X86Inst::Nop
            } else {
                let (w0, hr0, rm0) = parse_rm(ops[0])?;
                let (w1, hr1, rm1) = parse_rm(ops[1])?;
                let width = w0.or(w1).ok_or_else(|| format!("bad xchg `{asm}`"))?;
                let hr = if width == Width::W8 {
                    hr0 || hr1 || has_rex_raw
                } else {
                    true
                };
                match (rm0, rm1) {
                    (RegOrMem::Mem(a), RegOrMem::Reg(r)) => X86Inst::Xchg {
                        width,
                        has_rex: hr,
                        reg: r,
                        rm: RegOrMem::Mem(a),
                    },
                    (RegOrMem::Reg(r), other) => X86Inst::Xchg {
                        width,
                        has_rex: hr,
                        reg: r,
                        rm: other,
                    },
                    _ => return Err(format!("bad xchg `{asm}`")),
                }
            }
        }
        "xadd" => {
            let (w0, hr0, dst) = parse_rm(ops[0])?;
            let (src_reg, w1, hr1) =
                parse_reg(ops[1]).ok_or_else(|| format!("bad xadd `{asm}`"))?;
            let width = w0.unwrap_or(w1);
            let hr = if width == Width::W8 {
                hr0 || hr1 || has_rex_raw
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
        "cmpxchg" => {
            let (w0, hr0, dst) = parse_rm(ops[0])?;
            let (src_reg, w1, hr1) =
                parse_reg(ops[1]).ok_or_else(|| format!("bad cmpxchg `{asm}`"))?;
            let width = w0.unwrap_or(w1);
            let hr = if width == Width::W8 {
                hr0 || hr1 || has_rex_raw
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
        _ if mnem.starts_with("set") => {
            let cc = parse_cc_suffix(&mnem[3..]).ok_or_else(|| format!("unknown setcc `{asm}`"))?;
            let (_, hr_dst, dst) = parse_rm(ops[0])?;
            X86Inst::Setcc {
                cc,
                has_rex: hr_dst || has_rex_raw,
                dst,
            }
        }
        _ if mnem.starts_with("cmov") => {
            let cc =
                parse_cc_suffix(&mnem[4..]).ok_or_else(|| format!("unknown cmovcc `{asm}`"))?;
            let (dst_reg, width, _) =
                parse_reg(ops[0]).ok_or_else(|| format!("bad cmovcc `{asm}`"))?;
            let (_, _, src) = parse_rm(ops[1])?;
            X86Inst::Cmovcc {
                cc,
                width,
                dst_reg,
                src,
            }
        }
        _ if mnem.starts_with('j') => {
            let cc = parse_cc_suffix(&mnem[1..]).ok_or_else(|| format!("unknown jcc `{asm}`"))?;
            let target_tok = ops[0].split_whitespace().next().unwrap_or(ops[0]);
            let target = parse_imm_u64(target_tok, None)?;
            X86Inst::Jcc { cc, target }
        }
        _ => return Err(format!("unrecognized mnemonic in objdump output: `{asm}`")),
    };

    Ok(RefInst::Modeled(modeled))
}

/// Checks semantic AST equivalence between `got` (from `uws_x86_ct::isa::decoder::decode_x86_64`)
/// and `expected` (parsed independently from `objdump` Intel disassembly).
///
/// Note on `has_rex`: in `uws_x86_ct`, `has_rex` affects register byte indexing **if and only if**
/// `width == Width::W8` and a register operand lies in `4..8` (`AH..BH` when `!has_rex` vs
/// `SPL..DIL` when `has_rex`). Whenever `width == Width::W8` touches `4..8`, `has_rex` is
/// compared strictly!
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
                    "decoder length mismatch at {vma:#x} (`{asm}`): decoder returned {got_len} B, objdump has {raw_len} B"
                ));
            }
            let norm_got = normalize_inst_for_compare(got);
            let norm_exp = normalize_inst_for_compare(*exp);
            if norm_got != norm_exp {
                return Err(format!(
                    "decoder AST/operand mismatch at {vma:#x} (`{asm}`):\n  decoder = {norm_got:?}\n  objdump = {norm_exp:?}"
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

pub fn verify_decoder_against_objdump(
    efi_path: &Path,
    map_path: &Path,
) -> Result<DecoderCrossCheckStats> {
    let pe_bytes = fs::read(efi_path).map_err(|e| format!("read {}: {e}", efi_path.display()))?;
    let map_text =
        fs::read_to_string(map_path).map_err(|e| format!("read {}: {e}", map_path.display()))?;
    let pe: PeSections = extract_pe32_plus_sections(&pe_bytes)?;
    let symbols = parse_lld_map_symbols_checked(&map_text, &pe)?;

    let (bin, args) = find_intel_objdump()?;
    let out = Command::new(&bin)
        .args(&args)
        .arg(efi_path)
        .output()
        .map_err(|e| format!("run {bin}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{bin} failed with {}", out.status));
    }
    let disasm = String::from_utf8_lossy(&out.stdout);
    let code_end = pe.code_base + (pe.code.len() as u64);
    let lines = parse_objdump_lines(&disasm, pe.code_base, code_end)?;

    let mut insn_map: BTreeMap<u64, (usize, RefInst, String)> = BTreeMap::new();
    let mut modeled_insns = 0usize;
    let mut unmodeled_insns = 0usize;

    for dl in &lines {
        let off = (dl.vma - pe.code_base) as usize;
        if off + dl.bytes.len() > pe.code.len() {
            return Err(format!(
                "objdump instruction at {:#x} exceeds .text",
                dl.vma
            ));
        }
        if &pe.code[off..off + dl.bytes.len()] != dl.bytes.as_slice() {
            return Err(format!(
                "objdump bytes mismatch .text slice at {:#x}",
                dl.vma
            ));
        }
        let ref_inst = parse_objdump_inst(&dl.asm, &dl.bytes)?;
        let decoded = decode_x86_64(&pe.code, off, dl.vma);
        compare_decoded_entry(dl.vma, dl.bytes.len(), &dl.asm, &ref_inst, decoded)?;

        match ref_inst {
            RefInst::Modeled(_) => modeled_insns += 1,
            RefInst::Unmodeled(_) => unmodeled_insns += 1,
        }
        insn_map.insert(dl.vma, (dl.bytes.len(), ref_inst, dl.asm.clone()));
    }

    // Class 7 (`rdmsr`/`wrmsr`) & Steady-State Reachability Audit:
    // Collect `run_network`, `uws_irq_eoi_isr`, and all M1 entry points!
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
        let Some((len, ref_inst, asm)) = insn_map.get(&rip) else {
            return Err(format!(
                "steady-state control flow from `{origin}` reached non-instruction boundary {rip:#x}"
            ));
        };
        let ft = rip + (*len as u64);
        match ref_inst {
            RefInst::Unmodeled(kind) => {
                return Err(format!(
                    "steady-state reachable code from `{origin}` hit unmodeled instruction `{kind}` at {rip:#x} (`{asm}`)"
                ));
            }
            RefInst::Modeled(inst) => match *inst {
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
                    // `core::panicking::panic*` / `rust_begin_unwind` / `fatal_reboot_or_halt` diverge (`-> !`);
                    // `uws-x86-ct` requires every panic edge to be proved unreachable before entering the panic handler.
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
        total_insns: lines.len(),
        modeled_insns,
        unmodeled_insns,
        steady_state_reachable_insns: visited.len(),
    };
    eprintln!(
        "xtask: PASS: decoder cross-check against `{bin}` verified {} instructions ({} modeled, {} boot/padding unmodeled, {} steady-state reachable with 0 Class-7 MSR or unmodeled ops)",
        stats.total_insns,
        stats.modeled_insns,
        stats.unmodeled_insns,
        stats.steady_state_reachable_insns,
    );
    Ok(stats)
}

#[cfg(test)]
fn build_decoder_fuzz_cases(num_random: usize, seed: u64) -> Vec<(String, Vec<u8>)> {
    let mut rng = SplitMix64(seed);
    let mut cases: Vec<(String, Vec<u8>)> = Vec::new();

    // 1. Targeted prefix / REX / operand-size / mandatory-prefix corner cases.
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
        ("jcc_near_66", &[0x66, 0x0f, 0x84, 0x00, 0x00, 0x00, 0x00]),
        (
            "jcc_near_66_jne",
            &[0x66, 0x0f, 0x85, 0x02, 0x00, 0x00, 0x00],
        ),
        ("jmp_short_66", &[0x66, 0xeb, 0x00]),
        ("jcc_short_66", &[0x66, 0x74, 0x00]),
        ("ret_66_retw", &[0x66, 0xc3]),
        ("ret_48", &[0x48, 0xc3]),
        ("call_66_rel32", &[0x66, 0xe8, 0x00, 0x00, 0x00, 0x00]),
        ("jmp_66_rel32", &[0x66, 0xe9, 0x00, 0x00, 0x00, 0x00]),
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
        ("f3_66_endbr64", &[0xf3, 0x66, 0x0f, 0x1e, 0xfa]),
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
        (
            "rip_rel_rexb_still_rip",
            &[0x41, 0x8b, 0x05, 0x04, 0x00, 0x00, 0x00],
        ),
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
            &[0x48, 0xb8, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x80],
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
        (
            "prefix_limit_15_plus_nop",
            &[
                0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
                0x66,
            ],
        ),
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
        (
            "test_f7_ext1_w64",
            &[0x48, 0xf7, 0xc8, 0x01, 0x00, 0x00, 0x80],
        ),
        ("lea_w16_should_fail", &[0x66, 0x8d, 0x01]),
        ("lea_reg_should_fail", &[0x48, 0x8d, 0xc1]),
        ("66_48_lea_w64", &[0x66, 0x48, 0x8d, 0x44, 0x85, 0x00]),
        ("66_40_setcc_spl", &[0x66, 0x40, 0x0f, 0x94, 0xc4]),
        ("setcc_ah", &[0x0f, 0x94, 0xc4]),
        (
            "nop_0f_1f_sib_disp32",
            &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
        ),
        (
            "nop_66_0f_1f_sib_disp8",
            &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
        ),
        ("nop_0f_1f_ext1_fail", &[0x0f, 0x1f, 0x08]),
        // BMI2/ADX & VEX 128/256-bit SIMD corner cases
        ("mulx_64_rr", &[0xc4, 0xe2, 0xf3, 0xf6, 0xc1]),
        ("mulx_32_rr", &[0xc4, 0xe2, 0x73, 0xf6, 0xc1]),
        ("mulx_64_mem", &[0xc4, 0xe2, 0xf3, 0xf6, 0x01]),
        ("mulx_l1_fail", &[0xc4, 0xe2, 0xf7, 0xf6, 0xc1]),
        ("adcx_32", &[0x66, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adcx_64", &[0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adox_32", &[0xf3, 0x0f, 0x38, 0xf6, 0xc1]),
        ("adox_64", &[0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc1]),
        (
            "adx_both_66_f3_fail",
            &[0x66, 0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc1],
        ),
        ("pxor_sse_rr", &[0x66, 0x0f, 0xef, 0xc1]),
        ("pxor_sse_mem_fail", &[0x66, 0x0f, 0xef, 0x01]),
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
        ("vex_with_66_prefix_fail", &[0x66, 0xc5, 0xfd, 0xef, 0xc1]),
        ("vex_with_rex_prefix_fail", &[0x48, 0xc5, 0xfd, 0xef, 0xc1]),
    ];
    for &(name, bs) in prefix_corners {
        cases.push((name.to_string(), bs.to_vec()));
    }

    // 2. Structured mutated sweep over ALL modeled 1-byte and 0x0F 2-byte opcodes.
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
        0x0b, 0x1e, 0x1f, 0x31, 0x40, 0x44, 0x4f, 0x80, 0x84, 0x8f, 0x90, 0x94, 0x9f, 0xa2, 0xa3,
        0xa4, 0xa5, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0, 0xb1, 0xb6, 0xb7, 0xba, 0xbc, 0xbd, 0xbe,
        0xbf, 0xc0, 0xc1, 0xc7, 0xc8, 0xcc, 0xcf,
    ];
    let prefixes: &[u8] = &[0x66, 0xf0, 0xf2, 0xf3, 0x2e, 0x3e];
    let edge_modrms: &[u8] = &[
        0x00, 0x04, 0x05, 0x24, 0x25, 0x44, 0x45, 0x64, 0x84, 0x85, 0xc0, 0xc4, 0xc5, 0xe8, 0xf0,
        0xf8, 0xff,
    ];
    let edge_sibs: &[u8] = &[
        0x00, 0x20, 0x24, 0x25, 0x45, 0x60, 0x65, 0x85, 0xc5, 0xe4, 0xfd,
    ];

    let structured_count = (num_random * 3) / 4;
    for i in 0..structured_count {
        let mut bs = Vec::with_capacity(15);
        // 0..3 random legacy prefixes (including deliberate invalid orders!)
        let np = (rng.next_u64() % 4) as usize;
        let rex_early = (rng.next_u64() & 7) == 0;
        if rex_early && np > 0 {
            bs.push(0x40 | (rng.next_u64() as u8 & 0x0f));
        }
        for _ in 0..np {
            bs.push(prefixes[(rng.next_u64() as usize) % prefixes.len()]);
        }
        // Optional REX prefix
        if (rng.next_u64() & 1) == 0 && bs.len() < 14 {
            bs.push(0x40 | (rng.next_u64() as u8 & 0x0f));
        }
        // Opcode
        let use_0f = (rng.next_u64() & 1) == 0;
        if use_0f {
            bs.push(0x0f);
            bs.push(two_byte_ops[(rng.next_u64() as usize) % two_byte_ops.len()]);
        } else {
            bs.push(one_byte_ops[(rng.next_u64() as usize) % one_byte_ops.len()]);
        }
        // ModRM (bias toward edge ModRMs)
        if (rng.next_u64() & 1) == 0 {
            bs.push(edge_modrms[(rng.next_u64() as usize) % edge_modrms.len()]);
        } else {
            bs.push(rng.next_u64() as u8);
        }
        // SIB (bias toward edge SIBs)
        if (rng.next_u64() & 1) == 0 {
            bs.push(edge_sibs[(rng.next_u64() as usize) % edge_sibs.len()]);
        }
        while bs.len() < 15 {
            let v = rng.next_u64();
            bs.push(v as u8);
        }
        bs.truncate(15);
        cases.push((format!("struct_{i}"), bs));
    }

    // 3. Pure random 15-byte noise to catch unexpected decoder acceptances.
    let noise_count = num_random - structured_count;
    for i in 0..noise_count {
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

/// Randomized differential decoder fuzz test against GNU binutils `objdump` (or `llvm-objdump`).
///
/// Packs every test sequence into a fixed 32-byte slot padded with `0xcc` (`int3`) so a single
/// `objdump` invocation disassembles 12,000+ cases in <1 second. Whenever `decode_x86_64` accepts
/// an instruction, verifies:
/// 1. `1 <= len <= 15 && len <= case.len()` and `decode_x86_64(&case[..len], 0, rip) == Some((inst, len))`
/// 2. `objdump` agrees strictly on instruction byte length, mnemonic class, operands, and
///    `has_rex` for W8 `ah..bh` vs `spl..dil`.
#[cfg(test)]
pub fn verify_decoder_fuzz_against_objdump(
    num_random: usize,
    seed: u64,
) -> Result<DecoderFuzzStats> {
    let (bin, _base_args) = find_intel_objdump()?;
    let cases = build_decoder_fuzz_cases(num_random, seed);
    const SLOT: usize = 32;
    let mut blob = vec![0xccu8; cases.len() * SLOT];
    for (idx, (_, bs)) in cases.iter().enumerate() {
        let off = idx * SLOT;
        blob[off..off + bs.len()].copy_from_slice(bs);
    }

    let work_dir = build_dir().join("p6-dec-fuzz");
    fs::create_dir_all(&work_dir).map_err(|e| e.to_string())?;
    let bin_path = work_dir.join("dec-fuzz.bin");
    fs::write(&bin_path, &blob).map_err(|e| e.to_string())?;

    let is_llvm = bin.contains("llvm");
    let mut cmd = Command::new(&bin);
    if is_llvm {
        cmd.args([
            "-D",
            "--triple=x86_64-unknown-none",
            "--x86-asm-syntax=intel",
        ]);
    } else {
        cmd.args([
            "-D",
            "-b",
            "binary",
            "-m",
            "i386:x86-64",
            "-M",
            "intel",
            "--insn-width=16",
        ]);
    }
    let out = cmd
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("run {bin} on decoder fuzz blob: {e}"))?;
    if !out.status.success() {
        return Err(format!("{bin} failed with {}", out.status));
    }
    let disasm = String::from_utf8_lossy(&out.stdout);
    let mut slot_lines: BTreeMap<u64, DisasmLine> = BTreeMap::new();
    for dl in parse_objdump_lines_raw(&disasm) {
        if dl.vma % (SLOT as u64) == 0 {
            slot_lines.insert(dl.vma, dl);
        }
    }

    let mut accepted_cases = 0usize;
    let mut rejected_cases = 0usize;
    let mut failures: Vec<String> = Vec::new();
    let mut seen_kinds: BTreeSet<String> = BTreeSet::new();

    for (idx, (name, bs)) in cases.iter().enumerate() {
        let rip = (idx * SLOT) as u64;
        let decoded = decode_x86_64(bs, 0, rip);
        match decoded {
            None => {
                rejected_cases += 1;
            }
            Some((inst, dec_len)) => {
                accepted_cases += 1;
                if dec_len == 0 || dec_len > 15 || dec_len > bs.len() {
                    failures.push(format!("{name}: invalid length {dec_len} for {:02x?}", bs));
                    continue;
                }
                if decode_x86_64(&bs[..dec_len], 0, rip) != Some((inst, dec_len)) {
                    failures.push(format!(
                        "{name}: exact-slice re-decode mismatch for {:02x?} (len={dec_len})",
                        &bs[..dec_len]
                    ));
                    continue;
                }
                if let Some(dl) = slot_lines.get(&rip)
                    && dl.asm.trim_end().ends_with("data16")
                    && dl.bytes.len() == 14
                    && bs.get(14) == Some(&0x90)
                {
                    // GNU binutils emits a 14-byte prefix-only line before `nop` at +14.
                    continue;
                }
                let Some(dl) = slot_lines.get(&rip) else {
                    failures.push(format!(
                        "{name}: missing objdump line at {rip:#x} for {:02x?}",
                        &bs[..dec_len]
                    ));
                    continue;
                };
                let parsed = parse_objdump_inst(&dl.asm, &dl.bytes);
                let cmp = match parsed {
                    Ok(ref_inst) => {
                        compare_decoded_entry(rip, dl.bytes.len(), &dl.asm, &ref_inst, decoded)
                    }
                    Err(e) => Err(format!(
                        "parse_objdump_inst failed on `{}` ({:02x?}): {e}",
                        dl.asm,
                        &bs[..dec_len]
                    )),
                };
                if let Err(err) = cmp {
                    // Group duplicate noise hits by mnemonic + mismatch kind for readability.
                    let key = dl.asm.split_whitespace().next().unwrap_or("?").to_string();
                    if seen_kinds.insert(format!("{key}|{}", err.split(':').nth(1).unwrap_or("")))
                        || failures.len() < 40
                    {
                        failures.push(format!(
                            "{name} bytes={:02x?} objdump=`{}`: {err}",
                            &bs[..dec_len],
                            dl.asm
                        ));
                    }
                }
            }
        }
    }

    if !failures.is_empty() {
        let mut msg = format!(
            "decoder differential fuzz found {} discrepancy(ies) across {} cases ({accepted_cases} accepted, {rejected_cases} rejected):\n",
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
        "xtask: PASS: decoder differential fuzz against `{bin}` verified {} cases ({} accepted, {} rejected, 0 silent mis-decodes)",
        stats.total_cases, stats.accepted_cases, stats.rejected_cases,
    );
    Ok(stats)
}

// ============================================================================
// Part B: QEMU TCG Differential Semantics Check (`verify_semantics_against_qemu`)
// ============================================================================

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

#[derive(Clone, Debug, PartialEq, Eq)]
struct ConcreteSnap {
    regs: [u64; 16],
    flags: ArchFlags,
    scratch: [u8; 64],
}

fn pack_arch_flags(f: ArchFlags) -> u64 {
    0x0002u64
        | (if f.cf { 1 << 0 } else { 0 })
        | (if f.pf { 1 << 2 } else { 0 })
        | (if f.af { 1 << 4 } else { 0 })
        | (if f.zf { 1 << 6 } else { 0 })
        | (if f.sf { 1 << 7 } else { 0 })
        | (if f.df { 1 << 10 } else { 0 })
        | (if f.of { 1 << 11 } else { 0 })
}

fn unpack_arch_flags(rflags: u64) -> ArchFlags {
    ArchFlags {
        cf: (rflags & (1 << 0)) != 0,
        pf: (rflags & (1 << 2)) != 0,
        af: (rflags & (1 << 4)) != 0,
        zf: (rflags & (1 << 6)) != 0,
        sf: (rflags & (1 << 7)) != 0,
        df: (rflags & (1 << 10)) != 0,
        of: (rflags & (1 << 11)) != 0,
    }
}

fn read_reg_snap(regs: &[u64; 16], r: u8, w: Width, has_rex: bool) -> u64 {
    if w == Width::W8 && !has_rex && (4..8).contains(&r) {
        (regs[(r - 4) as usize] >> 8) & 0xff
    } else {
        regs[r as usize] & width_mask(w)
    }
}

fn write_reg_snap(regs: &mut [u64; 16], r: u8, w: Width, has_rex: bool, val: u64) {
    match w {
        Width::W8 => {
            let b = val & 0xff;
            if !has_rex && (4..8).contains(&r) {
                let idx = (r - 4) as usize;
                regs[idx] = (regs[idx] & !0xff00) | (b << 8);
            } else {
                let idx = r as usize;
                regs[idx] = (regs[idx] & !0xff) | b;
            }
        }
        Width::W16 => {
            let idx = r as usize;
            regs[idx] = (regs[idx] & !0xffff) | (val & 0xffff);
        }
        Width::W32 => {
            regs[r as usize] = val & 0xffff_ffff;
        }
        Width::W64 => {
            regs[r as usize] = val;
        }
    }
}

fn eval_addr_snap(s: &ConcreteSnap, addr: MemAddr, fallthrough: u64) -> u64 {
    if addr.rip_rel {
        fallthrough.wrapping_add(addr.disp as u64)
    } else {
        let b = addr.base.map_or(0u64, |r| s.regs[r as usize]);
        let ix = addr
            .index
            .map_or(0u64, |(r, sc)| s.regs[r as usize].wrapping_mul(sc as u64));
        b.wrapping_add(ix).wrapping_add(addr.disp as u64)
    }
}

fn read_mem_snap(s: &ConcreteSnap, scratch_base: u64, ea: u64, w: Width) -> Result<u64> {
    let n = w.byte_len();
    let off = ea
        .checked_sub(scratch_base)
        .ok_or_else(|| format!("read_mem_snap OOB {ea:#x} < {scratch_base:#x}"))?
        as usize;
    if off + n > s.scratch.len() {
        return Err(format!("read_mem_snap OOB off={off} len={n}"));
    }
    let mut v = 0u64;
    for k in 0..n {
        v |= (s.scratch[off + k] as u64) << (k * 8);
    }
    Ok(v)
}

fn write_mem_snap(
    s: &mut ConcreteSnap,
    scratch_base: u64,
    ea: u64,
    w: Width,
    val: u64,
) -> Result<()> {
    let n = w.byte_len();
    let off = ea
        .checked_sub(scratch_base)
        .ok_or_else(|| format!("write_mem_snap OOB {ea:#x} < {scratch_base:#x}"))?
        as usize;
    if off + n > s.scratch.len() {
        return Err(format!("write_mem_snap OOB off={off} len={n}"));
    }
    for k in 0..n {
        s.scratch[off + k] = ((val >> (k * 8)) & 0xff) as u8;
    }
    Ok(())
}

/// Returns `true` for every `X86Inst` variant modeled by the Verus-verified
/// `uws_x86_ct::concrete::verifier::step_inst_ct_exec` relational stepper.
///
/// Variants returning `false` are those for which `step_inst_ct_exec` returns
/// `Err(CtViolationKind::DecodeOrTrapError)` (`Xchg`, `Xadd`, `Cmpxchg`, `PortIn`,
/// `PortOut`, `Rdrand`, `Rdseed`, `Cpuid`, `Rdtsc`, `Cli`, `Sti`, `Hlt`, `Iretq`, `Ud2`).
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

/// Evaluates `inst` on `pre`.
///
/// For every instruction supported by `uws_x86_ct::concrete::verifier::step_inst_ct_exec`
/// (which delegates pure ISA execution to `uws_x86_ct::isa::semantics::eval_inst_spec`), this
/// extracts ALL post-state fields (GPRs, flags, `RIP`, and `stack_sec` memory window)
/// directly from `step_inst_ct_exec`'s output state so QEMU is diffed directly against
/// the Verus-verified relational stepper.
///
/// The 10 system/atomic/I/O opcodes for which `step_inst_ct_exec` returns
/// `Err(CtViolationKind::DecodeOrTrapError)` (`Xchg`, `Xadd`, `Cmpxchg`, `PortIn`, `PortOut`,
/// `Rdrand`, `Rdseed`, `Cpuid`, `Rdtsc`, `Cli`) are validated against the explicit host
/// reference semantics below instead of `eval_inst_spec`.
fn eval_model_on_snap(
    inst: X86Inst,
    inst_len: usize,
    inst_rip: u64,
    scratch_base: u64,
    pre: &ConcreteSnap,
    qemu_ext_opt: Option<&ConcreteSnap>,
) -> Result<(ConcreteSnap, RelFlags, u64, [u64; 16])> {
    let fallthrough = inst_rip.wrapping_add(inst_len as u64);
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
                                "step_inst_ct_exec produced unexpected non-public reg byte on {inst:?} r{r}[{b}]: Secret"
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
        let out_flags = ArchFlags {
            cf: bit_or_false(cpu.flags.cf),
            pf: bit_or_false(cpu.flags.pf),
            af: bit_or_false(cpu.flags.af),
            zf: bit_or_false(cpu.flags.zf),
            sf: bit_or_false(cpu.flags.sf),
            of: bit_or_false(cpu.flags.of),
            df: bit_or_false(cpu.flags.df),
        };

        return Ok((
            ConcreteSnap {
                regs: out_regs,
                flags: out_flags,
                scratch: out_scratch,
            },
            cpu.flags,
            cpu.rip,
            reg_pub_mask,
        ));
    }

    // Host reference semantics only for the 10 system/atomic/I/O opcodes that
    // `step_inst_ct_exec` / `eval_inst_spec` does not model.
    let mut s = pre.clone();
    let read_rm = |st: &ConcreteSnap, rm: RegOrMem, w: Width, hr: bool| -> Result<u64> {
        match rm {
            RegOrMem::Reg(r) => Ok(read_reg_snap(&st.regs, r, w, hr)),
            RegOrMem::Mem(a) => {
                read_mem_snap(st, scratch_base, eval_addr_snap(st, a, fallthrough), w)
            }
        }
    };
    let write_rm =
        |st: &mut ConcreteSnap, rm: RegOrMem, w: Width, hr: bool, v: u64| -> Result<()> {
            match rm {
                RegOrMem::Reg(r) => {
                    write_reg_snap(&mut st.regs, r, w, hr, v);
                    Ok(())
                }
                RegOrMem::Mem(a) => {
                    let ea = eval_addr_snap(st, a, fallthrough);
                    write_mem_snap(st, scratch_base, ea, w, v)
                }
            }
        };

    let mut reg_pub_mask = [u64::MAX; 16];
    let rf_expected = match inst {
        X86Inst::Xchg {
            width,
            has_rex,
            reg,
            rm,
        } => {
            let v_reg = read_reg_snap(&s.regs, reg, width, has_rex);
            let v_rm = read_rm(&s, rm, width, has_rex)?;
            match rm {
                RegOrMem::Reg(r2) => {
                    write_reg_snap(&mut s.regs, r2, width, has_rex, v_reg);
                    write_reg_snap(&mut s.regs, reg, width, has_rex, v_rm);
                }
                RegOrMem::Mem(_) => {
                    write_reg_snap(&mut s.regs, reg, width, has_rex, v_rm);
                    write_rm(&mut s, rm, width, has_rex, v_reg)?;
                }
            }
            pub_flags(s.flags)
        }
        X86Inst::Xadd {
            width,
            has_rex,
            dst,
            src_reg,
        } => {
            let vd = read_rm(&s, dst, width, has_rex)?;
            let vs = read_reg_snap(&s.regs, src_reg, width, has_rex);
            let (sum, f_out) = compute_alu(AluOp::Add, width, vd, vs, false, s.flags.df);
            s.flags = f_out;
            write_reg_snap(&mut s.regs, src_reg, width, has_rex, vd);
            write_rm(&mut s, dst, width, has_rex, sum)?;
            pub_flags(s.flags)
        }
        X86Inst::Cmpxchg {
            width,
            has_rex,
            dst,
            src_reg,
        } => {
            let vd = read_rm(&s, dst, width, has_rex)?;
            let vs = read_reg_snap(&s.regs, src_reg, width, has_rex);
            let vacc = read_reg_snap(&s.regs, 0, width, true);
            let (_, f_out) = compute_alu(AluOp::Cmp, width, vacc, vd, false, s.flags.df);
            s.flags = f_out;
            if f_out.zf {
                write_rm(&mut s, dst, width, has_rex, vs)?;
            } else {
                // Intel SDM Vol. 2A CMPXCHG: on compare failure, DEST is loaded into rAX and,
                // when DEST is a register, written back with its current value (zero-extending
                // a 32-bit GPR destination into 64 bits).
                // QEMU TCG omits the upper-32-bit zero-extension on failed 32-bit `cmpxchg reg`,
                // so mask the upper 32 bits when comparing against QEMU while keeping the host
                // reference model faithful to Intel SDM.
                if let RegOrMem::Reg(dst_r) = dst {
                    write_rm(&mut s, dst, width, has_rex, vd)?;
                    if matches!(width, Width::W32) {
                        reg_pub_mask[dst_r as usize] = 0xffff_ffff;
                    }
                }
                write_reg_snap(&mut s.regs, 0, width, true, vd);
            }
            pub_flags(s.flags)
        }
        X86Inst::Cli => pub_flags(s.flags),
        X86Inst::PortOut { .. } => pub_flags(s.flags),
        X86Inst::PortIn { width, .. } => {
            let q = qemu_ext_opt.ok_or("missing QEMU oracle for PortIn")?;
            let ext_val = q.regs[0] & width_mask(width);
            write_reg_snap(&mut s.regs, 0, width, true, ext_val);
            pub_flags(s.flags)
        }
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
            let q = qemu_ext_opt.ok_or("missing QEMU oracle for Rdrand/Rdseed")?;
            let rand_ok = q.flags.cf;
            let out_v = if rand_ok {
                q.regs[dst_reg as usize] & width_mask(width)
            } else {
                0
            };
            write_reg_snap(&mut s.regs, dst_reg, width, true, out_v);
            s.flags = ArchFlags {
                cf: rand_ok,
                pf: false,
                af: false,
                zf: false,
                sf: false,
                of: false,
                df: s.flags.df,
            };
            pub_flags(s.flags)
        }
        X86Inst::Cpuid => {
            let q = qemu_ext_opt.ok_or("missing QEMU oracle for Cpuid")?;
            for r in 0u8..4 {
                let v32 = q.regs[r as usize] & 0xffff_ffff;
                write_reg_snap(&mut s.regs, r, Width::W32, true, v32);
            }
            pub_flags(s.flags)
        }
        X86Inst::Rdtsc => {
            let q = qemu_ext_opt.ok_or("missing QEMU oracle for Rdtsc")?;
            write_reg_snap(&mut s.regs, 0, Width::W32, true, q.regs[0] & 0xffff_ffff);
            write_reg_snap(&mut s.regs, 2, Width::W32, true, q.regs[2] & 0xffff_ffff);
            pub_flags(s.flags)
        }
        other => return Err(format!("unexpected instruction in QEMU harness: {other:?}")),
    };

    Ok((s, rf_expected, fallthrough, reg_pub_mask))
}

fn compare_snap_against_qemu(
    tc_name: &str,
    model_snap: &ConcreteSnap,
    rel_flags: RelFlags,
    model_rip: u64,
    expected_rip: u64,
    qemu_snap: &ConcreteSnap,
) -> Result<()> {
    if model_rip != expected_rip {
        return Err(format!(
            "QEMU differential RIP mismatch on `{tc_name}`: model={model_rip:#018x}, expected={expected_rip:#018x}"
        ));
    }
    for r in 0..16 {
        if model_snap.regs[r] != qemu_snap.regs[r] {
            return Err(format!(
                "QEMU differential mismatch on `{tc_name}` reg r{r}: model={:#018x}, qemu={:#018x}",
                model_snap.regs[r], qemu_snap.regs[r]
            ));
        }
    }
    if model_snap.scratch != qemu_snap.scratch {
        return Err(format!(
            "QEMU differential scratch memory mismatch on `{tc_name}`:\n  model={:02x?}\n  qemu ={:02x?}",
            model_snap.scratch, qemu_snap.scratch
        ));
    }
    let checks: &[(&str, SecBit, bool, bool)] = &[
        ("CF", rel_flags.cf, model_snap.flags.cf, qemu_snap.flags.cf),
        ("PF", rel_flags.pf, model_snap.flags.pf, qemu_snap.flags.pf),
        ("AF", rel_flags.af, model_snap.flags.af, qemu_snap.flags.af),
        ("ZF", rel_flags.zf, model_snap.flags.zf, qemu_snap.flags.zf),
        ("SF", rel_flags.sf, model_snap.flags.sf, qemu_snap.flags.sf),
        ("OF", rel_flags.of, model_snap.flags.of, qemu_snap.flags.of),
        ("DF", rel_flags.df, model_snap.flags.df, qemu_snap.flags.df),
    ];
    for &(fname, rel_b, model_b, qemu_b) in checks {
        if let SecBit::Public(pub_b) = rel_b
            && (pub_b != model_b || model_b != qemu_b)
        {
            return Err(format!(
                "QEMU differential defined-flag mismatch on `{tc_name}` flag {fname}: rel={pub_b}, model={model_b}, qemu={qemu_b}"
            ));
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

/// Builds a minimal standalone 64-bit UEFI PE32+ image (`BOOTX64.EFI`) executing `cases`
/// sequentially with interrupts disabled (`cli`), printing `BASE <scratch_ptr>\n`,
/// `<200-byte hex state>\n` per test case, and `DONE\n` over `COM1` (`0x3f8`), then exiting
/// QEMU cleanly via `isa-debug-exit` (`0xf4`, status `33`).
///
/// Returns `(pe_bytes, inst_offsets_from_scratch_base)` where each entry is the signed byte
/// offset `inst_rva as i64 - scratch_rva as i64` so the exact runtime `inst_rip` is known!
fn build_qemu_harness_efi(cases: &[SemTestCase]) -> (Vec<u8>, Vec<i64>) {
    const TEXT_RVA: u32 = 0x1000;
    let text_max: usize = ((cases.len().saturating_mul(600) + 0x2000) + 0xfff) & !0xfff;
    let data_rva: u32 = TEXT_RVA + (text_max as u32);
    const DATA_SIZE: usize = 0x1000;
    let reloc_rva: u32 = data_rva + (DATA_SIZE as u32);
    const RELOC_SIZE: usize = 0x1000;
    let image_size: u32 = reloc_rva + (RELOC_SIZE as u32);

    // Layout inside `.data`:
    //   +0x000..+0x040: `scratch` (64 B)
    //   +0x080..+0x100: `out_regs` (16 * 8 = 128 B)
    //   +0x100..+0x108: `out_rflags` (8 B)
    //   +0x108..+0x148: `out_scratch` (64 B) => contiguous 200-byte record at `+0x080..+0x148`!
    //   +0x180..+0x188: `saved_uefi_rsp` (8 B)
    let scratch_rva: u32 = data_rva;
    let rec_rva: u32 = data_rva + 0x080; // 16*8 regs + 8 rflags + 64 scratch = 200 bytes!
    let rflags_rva: u32 = data_rva + 0x100;
    let out_scratch_rva: u32 = data_rva + 0x108;
    let saved_rsp_rva: u32 = data_rva + 0x180;

    let mut text: Vec<u8> = Vec::with_capacity(65536);

    // Jump over helper subroutines at start of `.text`:
    text.extend_from_slice(&[0xe9, 0, 0, 0, 0]); // patched below to `entry_rva`

    // Helper 1 (`putc_al_rva`): sends `AL` to COM1 (`0x3f8`), clobbers `DX`, `AH`.
    let putc_rva = TEXT_RVA + (text.len() as u32);
    text.extend_from_slice(&[
        0x88, 0xc4, // mov ah, al
        0xba, 0xfd, 0x03, 0x00, 0x00, // mov edx, 0x3fd
        // .wait:
        0xec, // in al, dx
        0xa8, 0x20, // test al, 0x20
        0x74, 0xfb, // jz .wait
        0x88, 0xe0, // mov al, ah
        0xba, 0xf8, 0x03, 0x00, 0x00, // mov edx, 0x3f8
        0xee, // out dx, al
        0xc3, // ret
    ]);

    // Helper 2 (`dump_hex_buf_rva`): dumps `RCX` bytes at `[RSI]` as lowercase hex + `\n`!
    let dump_hex_rva = TEXT_RVA + (text.len() as u32);
    // Loop:
    //   test rcx, rcx; jz .nl
    //   movzx ebx, byte ptr [rsi]
    //   mov eax, ebx; shr al, 4; cmp al, 10; jb .d1; add al, 39; .d1: add al, '0'; call putc
    //   mov eax, ebx; and al, 0x0f; cmp al, 10; jb .d2; add al, 39; .d2: add al, '0'; call putc
    //   inc rsi; dec rcx; jmp .loop
    // .nl: mov al, '\n'; call putc; ret
    let loop_top = text.len();
    text.extend_from_slice(&[0x48, 0x85, 0xc9]); // test rcx, rcx
    let jz_nl_pos = text.len();
    text.extend_from_slice(&[0x74, 0x00]); // jz .nl (patched)
    text.extend_from_slice(&[
        0x0f, 0xb6, 0x1e, // movzx ebx, byte ptr [rsi]
        0x89, 0xd8, // mov eax, ebx
        0xc0, 0xe8, 0x04, // shr al, 4
        0x3c, 0x0a, // cmp al, 10
        0x72, 0x02, // jb +2
        0x04, 0x27, // add al, 39
        0x04, 0x30, // add al, '0'
    ]);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.extend_from_slice(&[
        0x89, 0xd8, // mov eax, ebx
        0x24, 0x0f, // and al, 0x0f
        0x3c, 0x0a, // cmp al, 10
        0x72, 0x02, // jb +2
        0x04, 0x27, // add al, 39
        0x04, 0x30, // add al, '0'
    ]);
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.extend_from_slice(&[
        0x48, 0xff, 0xc6, // inc rsi
        0x48, 0xff, 0xc9, // dec rcx
    ]);
    let jmp_back_disp = (loop_top as isize - (text.len() as isize + 2)) as i8;
    text.extend_from_slice(&[0xeb, jmp_back_disp as u8]);
    let nl_pos = text.len();
    text[jz_nl_pos + 1] = (nl_pos - (jz_nl_pos + 2)) as u8;
    text.extend_from_slice(&[0xb0, b'\n']); // mov al, '\n'
    emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    text.push(0xc3); // ret

    // Entry point:
    let entry_off = text.len();
    let entry_jmp_disp = (entry_off as i32) - 5;
    text[1..5].copy_from_slice(&entry_jmp_disp.to_le_bytes());

    text.push(0xfa); // cli
    text.push(0xfc); // cld
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva); // save UEFI RSP

    // Emit `"BASE "` + 8-byte little-endian `scratch_ptr` hex:
    for &ch in b"BASE " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 0, scratch_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, rec_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 6, rec_rva); // rsi = &rec_rva
    emit_movabs(&mut text, 1, 8); // rcx = 8
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    let mut inst_rel_offsets: Vec<i64> = Vec::with_capacity(cases.len());

    for tc in cases {
        // 1. Restore UEFI stack & `DF = 0` so `pushfq`/`popfq` work safely:
        text.push(0xfc); // cld
        emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);

        // 2. Populate `scratch[0..64]`:
        emit_lea_rip(&mut text, TEXT_RVA, 7, scratch_rva);
        for q in 0..8 {
            let word = u64::from_le_bytes(tc.scratch[q * 8..q * 8 + 8].try_into().unwrap());
            emit_movabs(&mut text, 0, word);
            text.extend_from_slice(&[0x48, 0x89, 0x47, (q * 8) as u8]); // mov [rdi + q*8], rax
        }

        // 3. Load initial `RFLAGS` via `push rax; popfq`:
        let init_rf = pack_arch_flags(tc.flags);
        emit_movabs(&mut text, 0, init_rf);
        text.push(0x50); // push rax
        text.push(0x9d); // popfq

        // 4. Load all 16 GPRs (`0..16`):
        for r in 0u8..16 {
            match tc.regs[r as usize] {
                RegInit::Val(v) => emit_movabs(&mut text, r, v),
                RegInit::ScratchPtr(off) => {
                    emit_lea_rip(&mut text, TEXT_RVA, r, scratch_rva + (off as u32))
                }
            }
        }

        // 5. Execute the exact instruction bytes under test!
        let inst_rva = TEXT_RVA + (text.len() as u32);
        inst_rel_offsets.push((inst_rva as i64) - (scratch_rva as i64));
        text.extend_from_slice(&tc.inst_bytes);

        // 6. Save all 16 GPRs (`rec_rva + r*8`) without touching flags first!
        for r in 0u8..16 {
            emit_mov_to_rip_mem(&mut text, TEXT_RVA, r, rec_rva + (r as u32) * 8);
        }
        // Restore UEFI RSP before `pushfq` so stack is guaranteed valid even if test modified `RSP`!
        emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
        text.push(0x9c); // pushfq
        text.push(0x58); // pop rax
        text.push(0xfc); // cld
        emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, rflags_rva);

        // 7. Copy post-`scratch[0..64]` into `out_scratch_rva`:
        emit_lea_rip(&mut text, TEXT_RVA, 6, scratch_rva);
        emit_lea_rip(&mut text, TEXT_RVA, 7, out_scratch_rva);
        emit_movabs(&mut text, 1, 8);
        text.extend_from_slice(&[0xf3, 0x48, 0xa5]); // rep movsq

        // 8. Dump `"TC "` + 200-byte record (`16*8 + 8 + 64`):
        for &ch in b"TC " {
            text.extend_from_slice(&[0xb0, ch]);
            emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
        }
        emit_lea_rip(&mut text, TEXT_RVA, 6, rec_rva);
        emit_movabs(&mut text, 1, 200);
        emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);
    }

    for &ch in b"DONE\n" {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    // Exit QEMU with `QEMU_SUCCESS_STATUS` (`0x10 << 1 | 1 = 33`):
    text.extend_from_slice(&[
        0xb0, 0x10, // mov al, 0x10
        0xe6, 0xf4, // out 0xf4, al
        0xf4, // hlt
    ]);

    assert!(
        text.len() <= text_max,
        "generated QEMU test .text ({}) exceeded {text_max}",
        text.len()
    );

    // Assemble PE32+ image (`0x400` header + `.text` + `.data` + dummy `.reloc`):
    let hdr_size = 0x400usize;
    let total_file_size = hdr_size + text_max + DATA_SIZE + RELOC_SIZE;
    let mut pe = vec![0u8; total_file_size];

    // DOS Header
    pe[0..2].copy_from_slice(b"MZ");
    pe[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());

    // PE\0\0 + COFF Header at 0x80
    let coff = 0x84usize;
    pe[0x80..0x84].copy_from_slice(b"PE\0\0");
    pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes()); // Machine = AMD64
    pe[coff + 2..coff + 4].copy_from_slice(&3u16.to_le_bytes()); // NumberOfSections = 3
    pe[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes()); // SizeOfOptionalHeader
    pe[coff + 18..coff + 20].copy_from_slice(&0x0022u16.to_le_bytes()); // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE

    // Optional Header PE32+ at `coff + 20`
    let opt = coff + 20;
    pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes()); // PE32+
    pe[opt + 4..opt + 8].copy_from_slice(&(text_max as u32).to_le_bytes()); // SizeOfCode
    pe[opt + 8..opt + 12].copy_from_slice(&((DATA_SIZE + RELOC_SIZE) as u32).to_le_bytes());
    pe[opt + 16..opt + 20].copy_from_slice(&TEXT_RVA.to_le_bytes()); // AddressOfEntryPoint
    pe[opt + 20..opt + 24].copy_from_slice(&TEXT_RVA.to_le_bytes()); // BaseOfCode
    pe[opt + 24..opt + 32].copy_from_slice(&0x0000_0001_4000_0000u64.to_le_bytes()); // ImageBase
    pe[opt + 32..opt + 36].copy_from_slice(&0x1000u32.to_le_bytes()); // SectionAlignment
    pe[opt + 36..opt + 40].copy_from_slice(&0x200u32.to_le_bytes()); // FileAlignment
    pe[opt + 56..opt + 60].copy_from_slice(&image_size.to_le_bytes()); // SizeOfImage
    pe[opt + 60..opt + 64].copy_from_slice(&(hdr_size as u32).to_le_bytes()); // SizeOfHeaders
    pe[opt + 68..opt + 70].copy_from_slice(&10u16.to_le_bytes()); // Subsystem = EFI_APPLICATION
    pe[opt + 72..opt + 80].copy_from_slice(&0x100000u64.to_le_bytes()); // StackReserve
    pe[opt + 80..opt + 88].copy_from_slice(&0x10000u64.to_le_bytes()); // StackCommit
    pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes
    // Base Relocation Directory (`DataDirectory[5]` at `opt + 112 + 5*8`):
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
    let text_file_off = hdr_size;
    let data_file_off = text_file_off + text_max;
    let reloc_file_off = data_file_off + DATA_SIZE;
    write_sec(
        &mut pe,
        0,
        b".text\0\0\0",
        text_max as u32,
        TEXT_RVA,
        text_max as u32,
        text_file_off as u32,
        0x6000_0020, // MEM_READ | MEM_EXECUTE | CNT_CODE
    );
    write_sec(
        &mut pe,
        1,
        b".data\0\0\0",
        DATA_SIZE as u32,
        data_rva,
        DATA_SIZE as u32,
        data_file_off as u32,
        0xc000_0040, // MEM_READ | MEM_WRITE | CNT_INITIALIZED_DATA
    );
    write_sec(
        &mut pe,
        2,
        b".reloc\0\0",
        RELOC_SIZE as u32,
        reloc_rva,
        RELOC_SIZE as u32,
        reloc_file_off as u32,
        0x4200_0040, // MEM_READ | MEM_DISCARDABLE | CNT_INITIALIZED_DATA
    );

    pe[text_file_off..text_file_off + text.len()].copy_from_slice(&text);
    // Empty 8-byte relocation block (`PageRVA = 0x1000, BlockSize = 8`) so UEFI loader relocates cleanly:
    pe[reloc_file_off..reloc_file_off + 4].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[reloc_file_off + 4..reloc_file_off + 8].copy_from_slice(&8u32.to_le_bytes());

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
        let b = u8::from_str_radix(&h[i * 2..i * 2 + 2], 16)
            .map_err(|e| format!("bad hex byte in `{h}`: {e}"))?;
        out.push(b);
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
            return Err(format!(
                "QEMU differential semantics harness failed ({other:?}); log at {}",
                log_path.display()
            ));
        }
    }

    let mut scratch_base_opt: Option<u64> = None;
    let mut qemu_records: Vec<ConcreteSnap> = Vec::with_capacity(cases.len());
    let mut saw_done = false;

    for raw_line in output.lines() {
        let line = raw_line.trim_end_matches('\r').trim();
        if let Some(rest) = line.strip_prefix("BASE ") {
            let raw = decode_hex_exact(rest, 8)?;
            scratch_base_opt = Some(u64::from_le_bytes(raw.try_into().unwrap()));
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
        } else if line == "DONE" {
            saw_done = true;
        }
    }

    let scratch_base = scratch_base_opt.ok_or("missing `BASE` line from QEMU semantics harness")?;
    if !saw_done || qemu_records.len() != cases.len() {
        return Err(format!(
            "incomplete QEMU semantics output: saw_done={saw_done}, got {} records for {} cases",
            qemu_records.len(),
            cases.len()
        ));
    }

    let mut stepper_checked = 0usize;
    let mut fallback_checked = 0usize;
    for (idx, (tc, qemu_snap)) in cases.iter().zip(qemu_records.iter()).enumerate() {
        let inst_rip = (scratch_base as i64 + inst_rel_offsets[idx]) as u64;
        let (inst, dec_len) = decode_x86_64(&tc.inst_bytes, 0, inst_rip).ok_or_else(|| {
            format!(
                "decoder failed on differential test case `{}` ({:02x?})",
                tc.name, tc.inst_bytes
            )
        })?;
        if dec_len != tc.inst_bytes.len() {
            return Err(format!(
                "decoder length mismatch on `{}`: got {dec_len}, expected {}",
                tc.name,
                tc.inst_bytes.len()
            ));
        }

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
        let fallthrough = inst_rip.wrapping_add(dec_len as u64);
        let (model_snap, rel_flags, model_rip, reg_pub_mask) =
            eval_model_on_snap(inst, dec_len, inst_rip, scratch_base, &pre, Some(qemu_snap))?;
        let mut masked_qemu = qemu_snap.clone();
        for (r, &mask) in reg_pub_mask.iter().enumerate() {
            if mask != u64::MAX {
                masked_qemu.regs[r] &= mask;
            }
        }
        compare_snap_against_qemu(
            &tc.name,
            &model_snap,
            rel_flags,
            model_rip,
            fallthrough,
            &masked_qemu,
        )?;
        if step_inst_ct_supports(inst) {
            stepper_checked += 1;
        } else {
            fallback_checked += 1;
        }
    }

    eprintln!(
        "xtask: PASS: QEMU TCG differential semantics check verified {} instruction vectors ({} directly via step_inst_ct_exec [GPR/mem/flags/RIP], {} via explicit fallback for unmodeled variants: Xchg/Xadd/Cmpxchg/PortIn/PortOut/Rdrand/Rdseed/Cpuid/Rdtsc/Cli)",
        cases.len(),
        stepper_checked,
        fallback_checked,
    );
    Ok(cases.len())
}

// ============================================================================
// Part C: Broadwell TCG Differential Semantics Check for BMI2/ADX & VEX SIMD
// ============================================================================

#[cfg(test)]
#[derive(Clone)]
struct SimdSemCase {
    name: String,
    inst_bytes: Vec<u8>,
    gprs: [u64; 6], // rax, rbx, rcx, rdx, rsi, rdi
    ptr_reg: Option<(u8, usize)>,
    flags: ArchFlags,
    scratch: [u8; 64],
    ymm0_3: [[u8; 32]; 4],
    ymm15: [u8; 32],
}

#[cfg(test)]
fn enc_vex2(vvvv: u8, l: u8, pp: u8, op: u8, tail: &[u8]) -> Vec<u8> {
    let mut v = vec![
        0xc5,
        0x80 | ((!vvvv & 0x0f) << 3) | ((l & 1) << 2) | (pp & 3),
        op,
    ];
    v.extend_from_slice(tail);
    v
}

#[cfg(test)]
fn enc_vex3(map: u8, w: u8, vvvv: u8, l: u8, pp: u8, op: u8, tail: &[u8]) -> Vec<u8> {
    let mut v = vec![
        0xc4,
        0xe0 | (map & 0x1f),
        ((w & 1) << 7) | ((!vvvv & 0x0f) << 3) | ((l & 1) << 2) | (pp & 3),
        op,
    ];
    v.extend_from_slice(tail);
    v
}

#[cfg(test)]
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
            let mut gprs = [0u64; 6];
            for g in &mut gprs {
                *g = rng.next_u64();
            }
            let mut scratch = [0u8; 64];
            rand_bytes(&mut rng, &mut scratch);
            let mut ymm0_3 = [[0u8; 32]; 4];
            for y in &mut ymm0_3 {
                rand_bytes(&mut rng, y);
            }
            let mut ymm15 = [0u8; 32];
            rand_bytes(&mut rng, &mut ymm15);
            SimdSemCase {
                name,
                inst_bytes,
                gprs,
                ptr_reg,
                flags,
                scratch,
                ymm0_3,
                ymm15,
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
    let f_cf = ArchFlags {
        cf: true,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    };
    let f_of = ArchFlags {
        cf: false,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: true,
        df: false,
    };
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

    // 1. BMI2 `MULX` (32/64-bit, reg & mem, `dst_hi == dst_lo`, dual-flag preservation)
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
            // mulx rax, rbx, rcx (W=1) & mulx eax, ebx, ecx (W=0)
            for w in [0u8, 1u8] {
                let mut c = make_case(
                    format!("mulx_w{w}_rr_{rdx_v:#x}_{src_v:#x}"),
                    enc_vex3(2, w, 3, 0, 3, 0xf6, &[0xc1]),
                    None,
                    fl,
                );
                c.gprs[2] = src_v;
                c.gprs[3] = rdx_v;
                cases.push(c);
            }
            // mulx rax, rax, rcx (dst_hi == dst_lo)
            let mut cs = make_case(
                format!("mulx_same_dst_{rdx_v:#x}_{src_v:#x}"),
                enc_vex3(2, 1, 0, 0, 3, 0xf6, &[0xc1]),
                None,
                fl,
            );
            cs.gprs[2] = src_v;
            cs.gprs[3] = rdx_v;
            cases.push(cs);
            // mulx rax, rbx, [rdi]
            let mut cm = make_case(
                format!("mulx_mem_{rdx_v:#x}"),
                enc_vex3(2, 1, 3, 0, 3, 0xf6, &[0x07]),
                Some((5, 0)),
                fl,
            );
            cm.gprs[3] = rdx_v;
            cm.scratch[0..8].copy_from_slice(&src_v.to_le_bytes());
            cases.push(cm);
        }
    }

    // 2. ADX `ADCX` & `ADOX` (32/64-bit, reg & mem, proving CF/OF independence!)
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
                        vec![pfx, 0x48, 0x0f, 0x38, 0xf6, 0xc3] // dst=rax, src=rbx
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
                    c.gprs[1] = b_v;
                    cases.push(c);
                }
                let mut cm = make_case(
                    format!("{name}_mem_{a_v:#x}"),
                    vec![pfx, 0x48, 0x0f, 0x38, 0xf6, 0x07],
                    Some((5, 0)),
                    fl,
                );
                cm.gprs[0] = a_v;
                cm.scratch[0..8].copy_from_slice(&b_v.to_le_bytes());
                cases.push(cm);
            }
        }
    }

    // 3. `PXOR` (SSE2 upper-128 preservation!), `VZEROUPPER`, `VZEROALL`
    for i in 0..16usize {
        cases.push(make_case(
            format!("pxor_xmm0_xmm1_{i}"),
            vec![0x66, 0x0f, 0xef, 0xc1],
            None,
            f_all,
        ));
        cases.push(make_case(
            format!("pxor_xmm0_xmm0_{i}"),
            vec![0x66, 0x0f, 0xef, 0xc0],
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

    // 4. Moves & Broadcasts (checking VEX.L=0 upper-128 zeroing!)
    for l in [0u8, 1u8] {
        for i in 0..12usize {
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
                Some((5, 0)),
                f_cf,
            ));
            cases.push(make_case(
                format!("vmovdqu_ld_l{l}_{i}"),
                enc_vex2(0, l, 2, 0x6f, &[0x07]),
                Some((5, 0)),
                f_of,
            ));
            cases.push(make_case(
                format!("vmovdqa_st_l{l}_{i}"),
                enc_vex2(0, l, 1, 0x7f, &[0x07]),
                Some((5, 0)),
                f_all,
            ));
            cases.push(make_case(
                format!("vmovdqu_st_l{l}_{i}"),
                enc_vex2(0, l, 2, 0x7f, &[0x07]),
                Some((5, 0)),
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
                    Some((5, 0)),
                    f_zero,
                ));
            }
        }
    }
    for i in 0..16usize {
        cases.push(make_case(
            format!("vmovd_to_r_{i}"),
            enc_vex2(0, 0, 1, 0x6e, &[0xc0]),
            None,
            f_zero,
        ));
        cases.push(make_case(
            format!("vmovd_to_m_{i}"),
            enc_vex2(0, 0, 1, 0x6e, &[0x07]),
            Some((5, 0)),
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
            Some((5, 0)),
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
            Some((5, 0)),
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
            Some((5, 0)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vbroadcasti128_{i}"),
            enc_vex3(2, 0, 0, 1, 1, 0x5a, &[0x07]),
            Some((5, 0)),
            f_zero,
        ));
    }

    // 5. All map1 66 ALU ops (128 & 256, reg & mem, plus self-op zero-idioms)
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
            for i in 0..8usize {
                cases.push(make_case(
                    format!("{name}_l{l}_rr_{i}"),
                    enc_vex2(1, l, 1, op, &[0xc2]),
                    None,
                    f_cf,
                ));
                if i < 2 {
                    cases.push(make_case(
                        format!("{name}_l{l}_mem_{i}"),
                        enc_vex2(1, l, 1, op, &[0x07]),
                        Some((5, 0)),
                        f_of,
                    ));
                }
                if i == 0 {
                    // Self-operand zero/identity idiom check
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

    // 6. Map2 66: `VPSHUFB` (128/256 + high-bit zero mask), `VPERMD` (256), `VAESENC`/`VAESENCLAST` (128)
    for l in [0u8, 1u8] {
        for i in 0..24usize {
            let mut c = make_case(
                format!("vpshufb_l{l}_{i}"),
                enc_vex3(2, 0, 1, l, 1, 0x00, &[0xc2]),
                None,
                f_zero,
            );
            if i == 0 {
                // Force 0x80 high-bit zeroing lanes across ymm2
                for b in (0..32).step_by(2) {
                    c.ymm0_3[2][b] |= 0x80;
                }
            }
            cases.push(c);
        }
    }
    for i in 0..24usize {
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
    for i in 0..6usize {
        cases.push(make_case(
            format!("vaesenc_mem_{i}"),
            enc_vex3(2, 0, 1, 0, 1, 0xdc, &[0x07]),
            Some((5, 0)),
            f_zero,
        ));
        cases.push(make_case(
            format!("vaesenclast_mem_{i}"),
            enc_vex3(2, 0, 1, 0, 1, 0xdd, &[0x07]),
            Some((5, 0)),
            f_zero,
        ));
    }

    // 7. Immediate shifts (all 10 variants, 128/256, boundary & out-of-range imm8)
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
                let modrm = 0xc0 | (ext << 3) | 1; // src = ymm1, dst = ymm0 (vvvv = 0)
                let mut c = make_case(
                    format!("{name}_l{l}_imm{imm}"),
                    enc_vex2(0, l, 1, op, &[modrm, imm]),
                    None,
                    f_zero,
                );
                if name.starts_with("vpsra") {
                    c.ymm0_3[1][3] |= 0x80; // negative lane sign-fill check
                    c.ymm0_3[1][19] |= 0x80;
                }
                cases.push(c);
            }
        }
    }

    // 8. Immediate shuffles / permutes / AES keygen assist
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
            Some((5, 0)),
            f_zero,
        ));
    }

    // 9. `SimdBinImmOp` & `VEXTRACTI128` (`VPCLMULQDQ`, `VPALIGNR`, `VPERM2I128`, `VINSERTI128`, `VPBLENDD`, `VPBLENDW`)
    for &imm in &[0x00u8, 0x01, 0x10, 0x11] {
        for i in 0..8usize {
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
                    Some((5, 0)),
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
            Some((5, 0)),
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
            Some((5, 0)),
            f_zero,
        ));
    }

    // 10. Extra deterministic fuzz sweep across VEX ALU / shifts / shuffles / crypto to clear 1,500+ vectors cleanly
    let mut fuzz_rng = SplitMix64(0x5349_4d44_4655_5a5a);
    let extra_ops: &[u8] = &[
        0xef, 0xdb, 0xdf, 0xeb, 0xfc, 0xfd, 0xfe, 0xd4, 0xf8, 0xf9, 0xfa, 0xfb, 0xd5, 0xe4, 0xe5,
        0xf4, 0x65, 0x74, 0x75, 0x76,
    ];
    for i in 0..420usize {
        let pick = i % 6;
        let l = (i as u8) & 1;
        let c = match pick {
            0 => {
                let op = extra_ops[(fuzz_rng.next_u64() as usize) % extra_ops.len()];
                make_case(
                    format!("fuzz_alu_{i}"),
                    enc_vex2(1, l, 1, op, &[0xc2]),
                    None,
                    flags_set[i % 4],
                )
            }
            1 => make_case(
                format!("fuzz_vpshufb_{i}"),
                enc_vex3(2, 0, 1, l, 1, 0x00, &[0xc2]),
                None,
                f_zero,
            ),
            2 => make_case(
                format!("fuzz_vaesenc_{i}"),
                enc_vex3(2, 0, 1, 0, 1, 0xdc, &[0xc2]),
                None,
                f_zero,
            ),
            3 => {
                let imm = fuzz_rng.next_u64() as u8;
                make_case(
                    format!("fuzz_vpclmul_{i}"),
                    enc_vex3(3, 0, 1, 0, 1, 0x44, &[0xc2, imm & 0x11]),
                    None,
                    f_zero,
                )
            }
            4 => {
                let imm = fuzz_rng.next_u64() as u8;
                make_case(
                    format!("fuzz_vpalignr_{i}"),
                    enc_vex3(3, 0, 1, l, 1, 0x0f, &[0xc2, imm & 0x3f]),
                    None,
                    f_zero,
                )
            }
            _ => {
                let imm = fuzz_rng.next_u64() as u8;
                make_case(
                    format!("fuzz_vpshufd_{i}"),
                    enc_vex2(0, l, 1, 0x70, &[0xc1, imm]),
                    None,
                    f_zero,
                )
            }
        };
        cases.push(c);
    }

    cases
}

#[cfg(test)]
fn build_simd_qemu_harness_efi(cases: &[SimdSemCase]) -> Vec<u8> {
    const TEXT_RVA: u32 = 0x1000;
    const TEXT_SIZE: usize = 0x10000; // 64 KiB plenty for loop + stubs!
    let data_rva: u32 = TEXT_RVA + (TEXT_SIZE as u32);
    // Input record layout (288 B, 32-byte aligned):
    //   +0x000: stub_off (u32), ptr_reg (u8), ptr_off (u8), pad (u16)
    //   +0x008..+0x038: gprs[0..6] (rax, rbx, rcx, rdx, rsi, rdi)
    //   +0x038..+0x040: rflags (u64)
    //   +0x040..+0x080: scratch[64]
    //   +0x080..+0x100: ymm0..ymm3 (4 * 32 = 128 B)
    //   +0x100..+0x120: ymm15 (32 B)
    const REC_IN_SIZE: usize = 288;
    let table_size_aligned = ((cases.len() * REC_IN_SIZE) + 0xfff) & !0xfff;
    let data_size: usize = 0x1000 + table_size_aligned;
    let reloc_rva: u32 = data_rva + (data_size as u32);
    const RELOC_SIZE: usize = 0x1000;
    let image_size: u32 = reloc_rva + (RELOC_SIZE as u32);

    // Fixed `.data` header (32-byte aligned):
    let scratch_rva: u32 = data_rva; // 64 B aligned
    let out_rva: u32 = data_rva + 0x080; // 280 B output record (regs 48 + rflags 8 + scratch 64 + ymm0..3 128 + ymm15 32)
    let saved_rsp_rva: u32 = data_rva + 0x200;
    let saved_idx_rva: u32 = data_rva + 0x208;
    let saved_ptr_rva: u32 = data_rva + 0x210;
    let cur_stub_rva: u32 = data_rva + 0x218;
    let mxcsr_rva: u32 = data_rva + 0x220;
    let stubs_base_rva: u32 = TEXT_RVA + 0x1000;
    let table_rva: u32 = data_rva + 0x1000;

    // Deduplicate instruction stubs inside `.text` starting at `stubs_base_rva` (offset 0x1000).
    let mut stub_map: BTreeMap<Vec<u8>, u32> = BTreeMap::new();
    let mut stubs_buf: Vec<u8> = Vec::new();
    let mut case_stub_offs: Vec<u32> = Vec::with_capacity(cases.len());
    for tc in cases {
        let off = *stub_map.entry(tc.inst_bytes.clone()).or_insert_with(|| {
            let o = stubs_buf.len() as u32;
            stubs_buf.extend_from_slice(&tc.inst_bytes);
            stubs_buf.push(0xc3); // ret
            o
        });
        case_stub_offs.push(off);
    }
    assert!(
        0x1000 + stubs_buf.len() <= TEXT_SIZE,
        "SIMD stubs overflow TEXT_SIZE"
    );

    let mut text: Vec<u8> = Vec::with_capacity(TEXT_SIZE);
    text.extend_from_slice(&[0xe9, 0, 0, 0, 0]); // jmp entry

    // putc_al
    let putc_rva = TEXT_RVA + (text.len() as u32);
    text.extend_from_slice(&[
        0x88, 0xc4, 0xba, 0xfd, 0x03, 0x00, 0x00, 0xec, 0xa8, 0x20, 0x74, 0xfb, 0x88, 0xe0, 0xba,
        0xf8, 0x03, 0x00, 0x00, 0xee, 0xc3,
    ]);

    // dump_hex (RSI = ptr, RCX = len)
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

    // Entry point
    let entry_off = text.len();
    text[1..5].copy_from_slice(&((entry_off as i32) - 5).to_le_bytes());
    text.push(0xfa); // cli
    text.push(0xfc); // cld
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);

    // Enable SSE2 + OSFXSR + OSXMMEXCPT + OSXSAVE + LDMXCSR 0x1F80 + XCR0[2:1]=0b11
    text.extend_from_slice(&[
        0x0f, 0x20, 0xc0, // mov rax, cr0
        0x48, 0x83, 0xe0, 0xfb, // and rax, -5 (clear EM)
        0x48, 0x83, 0xc8, 0x02, // or rax, 2 (set MP)
        0x0f, 0x22, 0xc0, // mov cr0, rax
        0x0f, 0x20, 0xe0, // mov rax, cr4
        0x48, 0x0d, 0x00, 0x06, 0x04, 0x00, // or rax, (1<<9)|(1<<10)|(1<<18)
        0x0f, 0x22, 0xe0, // mov cr4, rax
    ]);
    // ldmxcsr [rip + mxcsr_rva]
    let ldmx_disp = (mxcsr_rva as i32) - ((TEXT_RVA as i32) + (text.len() as i32) + 7);
    text.extend_from_slice(&[0x0f, 0xae, 0x15]);
    text.extend_from_slice(&ldmx_disp.to_le_bytes());
    text.extend_from_slice(&[
        0x31, 0xc9, // xor ecx, ecx
        0x0f, 0x01, 0xd0, // xgetbv
        0x83, 0xc8, 0x06, // or eax, 6
        0x0f, 0x01, 0xd1, // xsetbv
    ]);

    // Emit `BASE <scratch_ptr>\n`
    for &ch in b"BASE " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 0, scratch_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, out_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 6, out_rva);
    emit_movabs(&mut text, 1, 8);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    // Initialize loop state: idx = 0, ptr = table_rva
    emit_movabs(&mut text, 0, 0);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, saved_idx_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 0, table_rva);
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, saved_ptr_rva);

    let main_loop_rva = TEXT_RVA + (text.len() as u32);
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, saved_idx_rva);
    emit_movabs(&mut text, 1, cases.len() as u64);
    text.extend_from_slice(&[0x48, 0x39, 0xc8]); // cmp rax, rcx
    let jge_done_pos = text.len();
    text.extend_from_slice(&[0x0f, 0x8d, 0, 0, 0, 0]); // jge .done

    // Load `r14 = cur_input_ptr`, compute `cur_stub_rva = stubs_base + *(u32*)(r14+0)`
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 14, saved_ptr_rva);
    text.extend_from_slice(&[0x41, 0x8b, 0x06]); // mov eax, [r14]
    emit_lea_rip(&mut text, TEXT_RVA, 1, stubs_base_rva);
    text.extend_from_slice(&[0x48, 0x01, 0xc8]); // add rax, rcx
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, cur_stub_rva);

    // Copy scratch[0..64] from [r14 + 0x40] into aligned scratch_rva
    text.extend_from_slice(&[0x49, 0x8d, 0x76, 0x40]); // lea rsi, [r14 + 0x40]
    emit_lea_rip(&mut text, TEXT_RVA, 7, scratch_rva);
    emit_movabs(&mut text, 1, 8);
    text.extend_from_slice(&[0xfc, 0xf3, 0x48, 0xa5]); // cld; rep movsq

    // Load ymm0..3 from [r14 + 0x80..0x100] and ymm15 from [r14 + 0x100..0x120]
    for r in 0u8..4 {
        let off = 0x80u32 + (r as u32) * 32;
        text.extend_from_slice(&[0xc4, 0xc1, 0x7e, 0x6f, 0x86 | (r << 3)]); // vmovdqu ymm{r}, [r14 + disp32]
        text.extend_from_slice(&off.to_le_bytes());
    }
    text.extend_from_slice(&[0xc4, 0x41, 0x7e, 0x6f, 0xbe]); // vmovdqu ymm15, [r14 + 0x100]
    text.extend_from_slice(&0x100u32.to_le_bytes());

    // Load rflags from [r14 + 0x38]
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    text.extend_from_slice(&[0x49, 0x8b, 0x46, 0x38, 0x50, 0x9d]); // mov rax, [r14+0x38]; push rax; popfq

    // Load gprs rax..rdi (0..6) from [r14 + 8..0x38]; note rdi (5) loaded last!
    // If ptr_reg (`byte [r14+4]`) < 6, replace that GPR with `scratch_base + byte [r14+5]`.
    text.extend_from_slice(&[
        0x49, 0x8b, 0x46, 0x08, // mov rax, [r14+0x08]
        0x49, 0x8b, 0x5e, 0x10, // mov rbx, [r14+0x10]
        0x49, 0x8b, 0x4e, 0x18, // mov rcx, [r14+0x18]
        0x49, 0x8b, 0x56, 0x20, // mov rdx, [r14+0x20]
        0x49, 0x8b, 0x76, 0x28, // mov rsi, [r14+0x28]
        0x49, 0x8b, 0x7e, 0x30, // mov rdi, [r14+0x30]
        0x45, 0x0f, 0xb6, 0x7e, 0x04, // movzx r15d, byte [r14+4]
        0x41, 0x83, 0xff, 0x05, // cmp r15d, 5
    ]);
    let jne_no_ptr_pos = text.len();
    text.extend_from_slice(&[0x75, 0x00]); // jne .no_ptr (patched)
    emit_lea_rip(&mut text, TEXT_RVA, 7, scratch_rva);
    let no_ptr_pos = text.len();
    text[jne_no_ptr_pos + 1] = (no_ptr_pos - (jne_no_ptr_pos + 2)) as u8;
    // Note: `cmp r15d, 5` above modified flags, so always reload rflags + rax here!
    text.extend_from_slice(&[0x49, 0x8b, 0x46, 0x38, 0x50, 0x9d]); // reload rflags
    text.extend_from_slice(&[0x49, 0x8b, 0x46, 0x08]); // reload rax
    // Call stub (`call [rip + cur_stub_rva]`)
    let call_disp = (cur_stub_rva as i32) - ((TEXT_RVA as i32) + (text.len() as i32) + 6);
    text.extend_from_slice(&[0xff, 0x15]);
    text.extend_from_slice(&call_disp.to_le_bytes());

    // Save rax, rbx, rcx, rdx, rsi, rdi into out_rva + 0..48 (flags untouched!)
    for (i, &r) in [0u8, 3, 1, 2, 6, 7].iter().enumerate() {
        emit_mov_to_rip_mem(&mut text, TEXT_RVA, r, out_rva + (i as u32) * 8);
    }
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 4, saved_rsp_rva);
    text.extend_from_slice(&[0x9c, 0x58, 0xfc]); // pushfq; pop rax; cld
    emit_mov_to_rip_mem(&mut text, TEXT_RVA, 0, out_rva + 48);

    // Save scratch[0..64] -> out_rva + 56
    emit_lea_rip(&mut text, TEXT_RVA, 6, scratch_rva);
    emit_lea_rip(&mut text, TEXT_RVA, 7, out_rva + 56);
    emit_movabs(&mut text, 1, 8);
    text.extend_from_slice(&[0xf3, 0x48, 0xa5]);

    // Save ymm0..3 -> out_rva + 120..248, ymm15 -> out_rva + 248..280
    emit_lea_rip(&mut text, TEXT_RVA, 7, out_rva + 120);
    for r in 0u8..4 {
        text.extend_from_slice(&[0xc5, 0xfe, 0x7f, 0x47 | (r << 3), (r * 32)]); // vmovdqu [rdi + r*32], ymm{r}
    }
    text.extend_from_slice(&[0xc5, 0x7e, 0x7f, 0xbf]); // vmovdqu [rdi + 128], ymm15
    text.extend_from_slice(&128u32.to_le_bytes());

    // Emit `TC <280 B hex>\n`
    for &ch in b"TC " {
        text.extend_from_slice(&[0xb0, ch]);
        emit_call_rel32(&mut text, TEXT_RVA, putc_rva);
    }
    emit_lea_rip(&mut text, TEXT_RVA, 6, out_rva);
    emit_movabs(&mut text, 1, 280);
    emit_call_rel32(&mut text, TEXT_RVA, dump_hex_rva);

    // Advance idx & ptr, loop back
    emit_mov_from_rip_mem(&mut text, TEXT_RVA, 0, saved_idx_rva);
    text.extend_from_slice(&[0x48, 0xff, 0xc0]); // inc rax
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

    // Build PE32+ image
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
    // Write `0x1F80u32` MXCSR default at `mxcsr_rva`
    pe[data_fo + 0x220..data_fo + 0x224].copy_from_slice(&0x1f80u32.to_le_bytes());
    // Write table records
    for (idx, tc) in cases.iter().enumerate() {
        let base = data_fo + 0x1000 + idx * REC_IN_SIZE;
        pe[base..base + 4].copy_from_slice(&case_stub_offs[idx].to_le_bytes());
        let (pr, po) = match tc.ptr_reg {
            Some((r, o)) => (r, o as u8),
            None => (0xff, 0),
        };
        pe[base + 4] = pr;
        pe[base + 5] = po;
        for g in 0..6 {
            pe[base + 8 + g * 8..base + 16 + g * 8].copy_from_slice(&tc.gprs[g].to_le_bytes());
        }
        pe[base + 56..base + 64].copy_from_slice(&pack_arch_flags(tc.flags).to_le_bytes());
        pe[base + 64..base + 128].copy_from_slice(&tc.scratch);
        for y in 0..4 {
            pe[base + 128 + y * 32..base + 160 + y * 32].copy_from_slice(&tc.ymm0_3[y]);
        }
        pe[base + 256..base + 288].copy_from_slice(&tc.ymm15);
    }
    pe[reloc_fo..reloc_fo + 4].copy_from_slice(&TEXT_RVA.to_le_bytes());
    pe[reloc_fo + 4..reloc_fo + 8].copy_from_slice(&8u32.to_le_bytes());
    pe
}

/// Runs 1,500+ BMI2/ADX & VEX 128/256-bit SIMD differential vectors on QEMU `-cpu Broadwell`
/// (with `OSFXSR`, `OSXMMEXCPT`, `OSXSAVE`, `LDMXCSR 0x1F80`, `XCR0[2:1]=0b11`) and compares
/// GPRs, defined `RFLAGS`, 64-byte aligned scratch memory, `YMM0..YMM3`, and `YMM15`
/// byte-for-byte against `uws_x86_ct::concrete::verifier::step_inst_ct_exec`.
#[cfg(test)]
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
            return Err(format!(
                "QEMU SIMD semantics harness failed ({other:?}); log at {}",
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
            let raw = decode_hex_exact(rest, 8)?;
            scratch_base_opt = Some(u64::from_le_bytes(raw.try_into().unwrap()));
        } else if let Some(rest) = line.strip_prefix("TC ") {
            records.push(decode_hex_exact(rest, 280)?);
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

    const GPR_MAP: [usize; 6] = [0, 3, 1, 2, 6, 7]; // rax, rbx, rcx, rdx, rsi, rdi
    let empty_rdata: [u8; 0] = [];
    for (tc, qrec) in cases.iter().zip(records.iter()) {
        let (inst, dec_len) = decode_x86_64(&tc.inst_bytes, 0, 0x1000).unwrap();
        let mut regs = [SecByte::Public(0); 128];
        for (gi, &xreg) in GPR_MAP.iter().enumerate() {
            let val = if tc.ptr_reg == Some((gi as u8, 0)) {
                scratch_base
            } else {
                tc.gprs[gi]
            };
            let bs = val.to_le_bytes();
            for b in 0..8 {
                regs[xreg * 8 + b] = SecByte::Public(bs[b]);
            }
        }
        let mut ymm = [SecByte::Public(0xa5); 512];
        for r in 0..4 {
            for b in 0..32 {
                ymm[r * 32 + b] = SecByte::Public(tc.ymm0_3[r][b]);
            }
        }
        for b in 0..32 {
            ymm[15 * 32 + b] = SecByte::Public(tc.ymm15[b]);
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
        step_inst_ct_exec(&mut cpu, &layout, &mut stack, &mut arena, inst, dec_len).map_err(
            |e| {
                format!(
                    "step_inst_ct_exec failed on SIMD case `{}` ({inst:?}): {e:?}",
                    tc.name
                )
            },
        )?;

        for (gi, &xreg) in GPR_MAP.iter().enumerate() {
            let mut got = [0u8; 8];
            for (b, slot) in got.iter_mut().enumerate() {
                *slot = match cpu.regs[xreg * 8 + b] {
                    SecByte::Public(v) => v,
                    other => return Err(format!("{}: gpr {xreg}[{b}] became {other:?}", tc.name)),
                };
            }
            let exp = &qrec[gi * 8..gi * 8 + 8];
            if got != exp {
                return Err(format!(
                    "{}: gpr {xreg} mismatch: model={:02x?} qemu={:02x?}",
                    tc.name, got, exp
                ));
            }
        }
        let qf = unpack_arch_flags(u64::from_le_bytes(qrec[48..56].try_into().unwrap()));
        for (fname, mbit, qbit) in [
            ("cf", cpu.flags.cf, qf.cf),
            ("pf", cpu.flags.pf, qf.pf),
            ("af", cpu.flags.af, qf.af),
            ("zf", cpu.flags.zf, qf.zf),
            ("sf", cpu.flags.sf, qf.sf),
            ("of", cpu.flags.of, qf.of),
            ("df", cpu.flags.df, qf.df),
        ] {
            if let SecBit::Public(mb) = mbit
                && mb != qbit
            {
                return Err(format!(
                    "{}: flag {fname} mismatch: model={mb} qemu={qbit}",
                    tc.name
                ));
            }
        }
        for i in 0..64 {
            let mb = match arena[i] {
                SecByte::Public(v) => v,
                other => return Err(format!("{}: mem[{i}] became {other:?}", tc.name)),
            };
            if mb != qrec[56 + i] {
                return Err(format!(
                    "{}: mem[{i}] mismatch: model={mb:#04x} qemu={:#04x}",
                    tc.name,
                    qrec[56 + i]
                ));
            }
        }
        for r in 0..4 {
            for b in 0..32 {
                let mb = match cpu.ymm[r * 32 + b] {
                    SecByte::Public(v) => v,
                    other => return Err(format!("{}: ymm{r}[{b}] became {other:?}", tc.name)),
                };
                let qb = qrec[120 + r * 32 + b];
                if mb != qb {
                    return Err(format!(
                        "{}: ymm{r}[{b}] mismatch: model={mb:#04x} qemu={qb:#04x}",
                        tc.name
                    ));
                }
            }
        }
        for b in 0..32 {
            let mb = match cpu.ymm[15 * 32 + b] {
                SecByte::Public(v) => v,
                other => return Err(format!("{}: ymm15[{b}] became {other:?}", tc.name)),
            };
            let qb = qrec[248 + b];
            if mb != qb {
                return Err(format!(
                    "{}: ymm15[{b}] mismatch: model={mb:#04x} qemu={qb:#04x}",
                    tc.name
                ));
            }
        }
    }

    eprintln!(
        "xtask: PASS: QEMU Broadwell TCG SIMD/BMI2/ADX differential check verified {} vectors (GPR/flags/mem/YMM0..3/YMM15)",
        cases.len(),
    );
    Ok(cases.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::target_dir;

    #[test]
    fn test_decoder_cross_check_and_negative_mutations() {
        // 1. Negative self-checks on comparator: length mismatch, opcode mismatch, operand mismatch,
        //    and W8 `ah` vs `spl` `has_rex` mismatch MUST all fail!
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
                Some((add_eax, 3)),
            )
            .is_err(),
            "length mismatch must be rejected"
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
                Some((sub_eax, 2)),
            )
            .is_err(),
            "opcode mismatch must be rejected"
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
                Some((add_edx, 2)),
            )
            .is_err(),
            "operand mismatch must be rejected"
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
                Some((mov_spl, 2)),
            )
            .is_err(),
            "AH vs SPL REX mismatch must be rejected"
        );

        // 2. Full image-wide cross-check on built `uws-kernel.efi`:
        let efi_path = target_dir().join("x86_64-unknown-uefi/release/uws-kernel.efi");
        let map_path = build_dir().join("uws-kernel.map");
        let stats = verify_decoder_against_objdump(&efi_path, &map_path)
            .expect("decoder cross-check against objdump failed");
        assert!(stats.modeled_insns > 60_000);
        assert!(stats.steady_state_reachable_insns > 10_000);
    }

    #[test]
    fn test_semantics_differential_against_qemu_and_negative_mutations() {
        // 1. Negative self-checks on state comparator:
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

        // Undefined flag (`AF` = `SecBit::Secret`) is allowed to differ in concrete hardware:
        let mut diff_undef_af = snap.clone();
        diff_undef_af.flags.af = true;
        assert!(
            compare_snap_against_qemu("undef_af_ok", &snap, rf_def, 0x1003, 0x1003, &diff_undef_af)
                .is_ok()
        );

        // Fail-closed division checks: `idiv`, divide-by-zero, and quotient overflow must all trap/reject:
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
                None,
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
                None,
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
                None,
            )
            .is_err()
        );

        // 2. Full QEMU TCG differential run:
        let count =
            verify_semantics_against_qemu().expect("QEMU differential semantics check failed");
        assert!(count >= 3_000);
    }

    #[test]
    fn test_decoder_fuzz_against_objdump() {
        // Regression checks for fail-closed rejection of:
        // - 16-bit operand-size (`0x66`) overrides on `0F B7/BF`, `0F C8..CF`, `0F 80..8F`, `70..7F`, `EB`, `C3`
        // - `0x66` + `REX.W` on `in`/`out` (`REX.W` is ignored by hardware for port I/O)
        // - non-REX `F6 /4..7` `ah..bh` (`mul`/`imul`/`div`/`idiv`)
        // - unmodeled `bsf`/`bsr`/`tzcnt`/`lzcnt`
        // while ensuring `66 48 ...` (`REX.W` overrides `0x66`) on `movzx`/`movsx`/`bswap` still decodes.
        for bad in [
            &[0x66, 0x0f, 0xb7, 0xc1][..],                   // movzx ax, cx
            &[0x66, 0x0f, 0xb7, 0x01][..],                   // movzx ax, WORD PTR [rcx]
            &[0x66, 0x0f, 0xbf, 0xc1][..],                   // movsx ax, cx
            &[0x66, 0x0f, 0xbf, 0x01][..],                   // movsx ax, WORD PTR [rcx]
            &[0x66, 0x0f, 0xc8][..],                         // bswap ax
            &[0x66, 0x41, 0x0f, 0xcf][..],                   // bswap r15w
            &[0x66, 0x0f, 0x84, 0x00, 0x00, 0x00, 0x00][..], // jew rel16 (5 B vs 7 B)
            &[0x66, 0x0f, 0x8f, 0x01, 0x00, 0x00, 0x00][..], // jgw rel16
            &[0x66, 0x74, 0x00][..],                         // data16 je rel8
            &[0x66, 0xeb, 0x00][..],                         // data16 jmp rel8
            &[0x66, 0xc3][..],                               // retw
            &[0x66, 0x48, 0xe5, 0x80][..],                   // 66+REX.W in eax, 0x80
            &[0x66, 0x48, 0xe7, 0x80][..],                   // 66+REX.W out 0x80, eax
            &[0x66, 0x48, 0xed][..],                         // 66+REX.W in eax, dx
            &[0x66, 0x48, 0xef][..],                         // 66+REX.W out dx, eax
            &[0xf6, 0xe4][..],                               // mul ah
            &[0xf6, 0xec][..],                               // imul ah
            &[0xf6, 0xf4][..],                               // div ah
            &[0xf6, 0xfc][..],                               // idiv ah
            &[0x0f, 0xbc, 0xc1][..],                         // bsf eax, ecx
            &[0x0f, 0xbd, 0xc1][..],                         // bsr eax, ecx
            &[0xf3, 0x0f, 0xbc, 0xc1][..],                   // tzcnt eax, ecx
            &[0xf3, 0x0f, 0xbd, 0xc1][..],                   // lzcnt eax, ecx
            &[0xf3, 0x48, 0x0f, 0xbc, 0xc1][..],             // tzcnt rax, rcx
            &[0xf3, 0x48, 0x0f, 0xbd, 0xc1][..],             // lzcnt rax, rcx
        ] {
            assert_eq!(
                decode_x86_64(bad, 0, 0x1000),
                None,
                "expected fail-closed None for {:02x?}",
                bad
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

        let stats = verify_decoder_fuzz_against_objdump(12_000, 0x5036_4953_415f_465a)
            .expect("decoder differential fuzz against objdump failed");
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
}
