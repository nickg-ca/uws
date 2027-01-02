//! Formal clause-by-clause Intel SDM Vol. 2 / Sail `x86` ISA corner-case
//! regression suite covering `isa/{decoder,model,semantics,simd,refinement}.rs`
//! across `decode_x86_64`, `eval_inst_ext_exec`, and `step_inst_ct_exec`.

use crate::concrete::verifier::{
    ConcreteExecState, ExtStepInputExec, MemLayout, RelCpu, eval_inst_ext_exec, step_inst_ct_exec,
};
use crate::isa::decoder::decode_x86_64;
use crate::isa::model::{
    AluOp, ArchFlags, CtViolationKind, MemAddr, MulForm, Operand, RegOrMem, RelFlags, SecBit,
    SecByte, ShiftCount, ShiftOp, SpecObs, Width, X86Inst,
};
use crate::isa::simd::{
    SimdAluOp, SimdBinImmOp, SimdElemWidth, SimdInst, SimdShiftImmOp, SimdShuffleImmOp, aes_sbox,
    clmul64, eval_simd_bin_exec, eval_simd_bin_imm_exec, eval_simd_shift_imm_exec,
    eval_simd_shuffle_imm_exec,
};

use super::{ARENA_BASE, CODE_BASE, RDATA_BASE, STACK_BASE};

const MEM_BASE: u64 = 0x0010_0000;
const TEST_RIP: u64 = 0x0000_2000;

fn all_flags(b: bool) -> ArchFlags {
    ArchFlags {
        cf: b,
        pf: b,
        af: b,
        zf: b,
        sf: b,
        of: b,
        df: b,
    }
}

fn rel_flags_from_arch(f: ArchFlags) -> RelFlags {
    RelFlags {
        cf: SecBit::Public(f.cf),
        pf: SecBit::Public(f.pf),
        af: SecBit::Public(f.af),
        zf: SecBit::Public(f.zf),
        sf: SecBit::Public(f.sf),
        of: SecBit::Public(f.of),
        df: SecBit::Public(f.df),
    }
}

fn ext_undef(undef_b: bool, undef_val: u64) -> ExtStepInputExec {
    ExtStepInputExec {
        undef_flags: ArchFlags {
            cf: undef_b,
            pf: undef_b,
            af: undef_b,
            zf: undef_b,
            sf: undef_b,
            of: undef_b,
            df: false,
        },
        undef_val,
        ..ExtStepInputExec::default_exec()
    }
}

struct ConcreteHarness {
    regs: [u8; 128],
    ymm: [u8; 512],
    flags: ArchFlags,
    if_flag: bool,
    rip: u64,
    mem: [u8; 4096],
    perm: [u8; 4096],
}

impl ConcreteHarness {
    fn new() -> Self {
        Self {
            regs: [0u8; 128],
            ymm: [0u8; 512],
            flags: all_flags(false),
            if_flag: false,
            rip: TEST_RIP,
            mem: [0u8; 4096],
            perm: [3u8; 4096],
        }
    }

    fn set_reg(&mut self, r: usize, v: u64) {
        self.regs[r * 8..(r + 1) * 8].copy_from_slice(&v.to_le_bytes());
    }

    fn get_reg(&self, r: usize) -> u64 {
        let mut b = [0u8; 8];
        b.copy_from_slice(&self.regs[r * 8..(r + 1) * 8]);
        u64::from_le_bytes(b)
    }

    fn set_mem_u8(&mut self, ea: u64, v: u8) {
        self.mem[(ea - MEM_BASE) as usize] = v;
    }

    fn get_mem_u8(&self, ea: u64) -> u8 {
        self.mem[(ea - MEM_BASE) as usize]
    }

    fn set_mem_u32(&mut self, ea: u64, v: u32) {
        let off = (ea - MEM_BASE) as usize;
        self.mem[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }

    fn get_mem_u32(&self, ea: u64) -> u32 {
        let off = (ea - MEM_BASE) as usize;
        let mut b = [0u8; 4];
        b.copy_from_slice(&self.mem[off..off + 4]);
        u32::from_le_bytes(b)
    }

    fn set_mem_u64(&mut self, ea: u64, v: u64) {
        let off = (ea - MEM_BASE) as usize;
        self.mem[off..off + 8].copy_from_slice(&v.to_le_bytes());
    }

    fn get_mem_u64(&self, ea: u64) -> u64 {
        let off = (ea - MEM_BASE) as usize;
        let mut b = [0u8; 8];
        b.copy_from_slice(&self.mem[off..off + 8]);
        u64::from_le_bytes(b)
    }

    fn exec_inst(&mut self, inst: X86Inst, len: u64, ext: ExtStepInputExec) -> Option<SpecObs> {
        let rng = [0x1122_3344_5566_7788u64];
        let mut s = ConcreteExecState {
            regs: self.regs,
            ymm: self.ymm,
            flags: self.flags,
            if_flag: self.if_flag,
            rip: self.rip,
            irq_handler_rip: 0x9000,
            mem_base: MEM_BASE,
            mem: &mut self.mem,
            mem_perm: &self.perm,
            rng_tape: &rng,
            rng_pos: 0,
        };
        assert!(s.check_wf());
        let obs = eval_inst_ext_exec(inst, len, ext, &mut s);
        self.regs = s.regs;
        self.ymm = s.ymm;
        self.flags = s.flags;
        self.if_flag = s.if_flag;
        self.rip = s.rip;
        obs
    }

    fn decode_and_exec(&mut self, code: &[u8], ext: ExtStepInputExec) -> Option<SpecObs> {
        let (inst, len) =
            decode_x86_64(code, 0, self.rip).expect("expected valid x86_64 instruction encoding");
        assert_eq!(len, code.len(), "decoded length must consume exact slice");
        self.exec_inst(inst, len as u64, ext)
    }
}

struct RelHarness {
    cpu: RelCpu,
    rdata: [u8; 256],
    stack_perm: [u8; 4096],
    arena_perm: [u8; 4096],
    stack: [SecByte; 4096],
    arena: [SecByte; 4096],
}

impl RelHarness {
    fn new() -> Self {
        Self {
            cpu: RelCpu {
                regs: [SecByte::Public(0); 128],
                ymm: [SecByte::Public(0); 512],
                flags: rel_flags_from_arch(all_flags(false)),
                rip: CODE_BASE,
            },
            rdata: [0u8; 256],
            stack_perm: [3u8; 4096],
            arena_perm: [3u8; 4096],
            stack: [SecByte::Public(0); 4096],
            arena: [SecByte::Public(0); 4096],
        }
    }

    fn set_reg_pub(&mut self, r: usize, v: u64) {
        for (k, b) in v.to_le_bytes().iter().enumerate() {
            self.cpu.regs[r * 8 + k] = SecByte::Public(*b);
        }
    }

    fn get_reg_pub(&self, r: usize) -> Option<u64> {
        let mut out = [0u8; 8];
        for (k, slot) in out.iter_mut().enumerate() {
            match self.cpu.regs[r * 8 + k] {
                SecByte::Public(b) => *slot = b,
                _ => return None,
            }
        }
        Some(u64::from_le_bytes(out))
    }

    fn set_ymm_pub(&mut self, r: usize, v: [u8; 32]) {
        for (k, b) in v.iter().enumerate() {
            self.cpu.ymm[r * 32 + k] = SecByte::Public(*b);
        }
    }

    fn get_ymm_pub(&self, r: usize) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (k, slot) in out.iter_mut().enumerate() {
            match self.cpu.ymm[r * 32 + k] {
                SecByte::Public(b) => *slot = b,
                other => panic!("expected Public byte at ymm{r}[{k}], got {other:?}"),
            }
        }
        out
    }

    fn set_arena_bytes(&mut self, offset: usize, bytes: &[u8]) {
        for (k, b) in bytes.iter().enumerate() {
            self.arena[offset + k] = SecByte::Public(*b);
        }
    }

    fn get_arena_bytes<const N: usize>(&self, offset: usize) -> [u8; N] {
        let mut out = [0u8; N];
        for (k, slot) in out.iter_mut().enumerate() {
            match self.arena[offset + k] {
                SecByte::Public(b) => *slot = b,
                other => panic!("expected Public arena byte at +{k}, got {other:?}"),
            }
        }
        out
    }

    fn step_inst(&mut self, inst: X86Inst, len: usize) -> Result<(), CtViolationKind> {
        let cfg = MemLayout {
            rdata: &self.rdata,
            rdata_base: RDATA_BASE,
            extra_pub: &[],
            extra_pub_base: 0,
            stack_perm: &self.stack_perm,
            stack_base: STACK_BASE,
            arena_perm: &self.arena_perm,
            arena_base: ARENA_BASE,
        };
        assert!(cfg.check_wf(self.stack.len(), self.arena.len()));
        step_inst_ct_exec(
            &mut self.cpu,
            &cfg,
            &mut self.stack,
            &mut self.arena,
            inst,
            len,
        )
    }

    fn decode_and_step(&mut self, code: &[u8]) -> Result<(), CtViolationKind> {
        let (inst, len) = decode_x86_64(code, 0, self.cpu.rip)
            .expect("expected valid x86_64 instruction encoding");
        assert_eq!(len, code.len(), "decoded length must consume exact slice");
        self.step_inst(inst, len)
    }
}

// ============================================================================
// 1. Prefix, REX, VEX, EVEX/XOP, 15-Byte Limit, ModRM & SIB Decoding
// ============================================================================

#[test]
fn decoder_prefix_rex_vex_evex_xop_lock_and_15_byte_limit() {
    let rip = 0x1000u64;

    // --- Multiple REX bytes must fail closed ---
    assert_eq!(decode_x86_64(&[0x48, 0x48, 0x01, 0xc8], 0, rip), None);
    assert_eq!(decode_x86_64(&[0x40, 0x41, 0x90], 0, rip), None);
    assert_eq!(decode_x86_64(&[0x44, 0x48, 0x89, 0xc0], 0, rip), None);

    // --- Legacy prefix AFTER REX must fail closed ---
    assert_eq!(decode_x86_64(&[0x48, 0x66, 0x01, 0xc8], 0, rip), None);
    assert_eq!(decode_x86_64(&[0x48, 0xf0, 0x01, 0x00], 0, rip), None);
    assert_eq!(decode_x86_64(&[0x48, 0xf2, 0x90], 0, rip), None);
    assert_eq!(decode_x86_64(&[0x48, 0xf3, 0x90], 0, rip), None);
    assert_eq!(decode_x86_64(&[0x48, 0x2e, 0x90], 0, rip), None);
    assert_eq!(decode_x86_64(&[0x48, 0x3e, 0x90], 0, rip), None);
    // Legacy prefix BEFORE REX is valid (`66 48 01 c8` -> REX.W overrides 0x66 -> W64)
    assert_eq!(
        decode_x86_64(&[0x66, 0x48, 0x01, 0xc8], 0, rip),
        Some((
            X86Inst::AluBin {
                bin_op: AluOp::Add,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(0),
                src_op: Operand::Reg(1),
            },
            4
        ))
    );

    // --- VEX2 (0xC5) & VEX3 (0xC4) prefix exclusions (Intel SDM Vol. 2A §2.3.5.1) ---
    // Baseline valid VEX2 (`vpxor xmm0, xmm0, xmm0`: C5 F9 EF C0)
    // and VEX3 (`vpshufb xmm0, xmm1, xmm2`: C4 E2 71 00 C2; `mulx rax, rcx, rdx`: C4 E2 F3 F6 C2)
    assert!(decode_x86_64(&[0xc5, 0xf9, 0xef, 0xc0], 0, rip).is_some());
    assert!(decode_x86_64(&[0xc4, 0xe2, 0x71, 0x00, 0xc2], 0, rip).is_some());
    assert!(decode_x86_64(&[0xc4, 0xe2, 0xf3, 0xf6, 0xc2], 0, rip).is_some());

    // Preceding REX (0x40..0x4f), 0x66, 0xF2, 0xF3, 0xF0 (LOCK) MUST fail closed!
    for bad_prefix in [0x40u8, 0x41, 0x48, 0x4f, 0x66, 0xf2, 0xf3, 0xf0] {
        assert_eq!(
            decode_x86_64(&[bad_prefix, 0xc5, 0xf9, 0xef, 0xc0], 0, rip),
            None,
            "VEX2 with preceding prefix {bad_prefix:#x} must fail closed"
        );
        assert_eq!(
            decode_x86_64(&[bad_prefix, 0xc4, 0xe2, 0x71, 0x00, 0xc2], 0, rip),
            None,
            "VEX3 SIMD with preceding prefix {bad_prefix:#x} must fail closed"
        );
        assert_eq!(
            decode_x86_64(&[bad_prefix, 0xc4, 0xe2, 0xf3, 0xf6, 0xc2], 0, rip),
            None,
            "VEX3 MULX with preceding prefix {bad_prefix:#x} must fail closed"
        );
    }
    // Segment override (0x2E / 0x3E) before VEX is architecturally permitted per SDM §2.3.5.1
    assert!(decode_x86_64(&[0x2e, 0xc5, 0xf9, 0xef, 0xc0], 0, rip).is_some());
    assert!(decode_x86_64(&[0x3e, 0xc4, 0xe2, 0x71, 0x00, 0xc2], 0, rip).is_some());

    // VEX3 invalid map (map=0 or map>=4) must fail closed
    assert_eq!(decode_x86_64(&[0xc4, 0xe0, 0x79, 0xef, 0xc0], 0, rip), None);
    assert_eq!(decode_x86_64(&[0xc4, 0xe4, 0x79, 0xef, 0xc0], 0, rip), None);

    // --- EVEX (0x62) & XOP (0x8F) must fail closed ---
    assert_eq!(
        decode_x86_64(&[0x62, 0xf1, 0x7d, 0x48, 0xef, 0xc0], 0, rip),
        None
    );
    assert_eq!(
        decode_x86_64(&[0x8f, 0xe8, 0x78, 0xa2, 0xc0, 0x00], 0, rip),
        None
    );
    assert_eq!(decode_x86_64(&[0x8f, 0x00], 0, rip), None); // POP r/m64 unmodeled -> fail closed

    // --- LOCK (0xF0) prefix rules ---
    // Legal: memory-dst ADD/INC/BTS/XCHG/XADD/CMPXCHG
    assert!(decode_x86_64(&[0xf0, 0x48, 0x01, 0x08], 0, rip).is_some()); // lock add [rax], rcx
    assert!(decode_x86_64(&[0xf0, 0x48, 0xff, 0x00], 0, rip).is_some()); // lock inc qword [rax]
    assert!(decode_x86_64(&[0xf0, 0x48, 0x0f, 0xba, 0x28, 0x03], 0, rip).is_some()); // lock bts [rax], 3
    assert!(decode_x86_64(&[0xf0, 0x48, 0x87, 0x08], 0, rip).is_some()); // lock xchg [rax], rcx
    assert!(decode_x86_64(&[0xf0, 0x48, 0x0f, 0xc1, 0x08], 0, rip).is_some()); // lock xadd [rax], rcx
    assert!(decode_x86_64(&[0xf0, 0x48, 0x0f, 0xb1, 0x08], 0, rip).is_some()); // lock cmpxchg [rax], rcx
    // Illegal LOCK: reg-dst, CMP, TEST, BT (read-only), MOV, NOP, F0+F3
    assert_eq!(decode_x86_64(&[0xf0, 0x48, 0x01, 0xc8], 0, rip), None); // lock add rax, rcx
    assert_eq!(decode_x86_64(&[0xf0, 0x48, 0x87, 0xc8], 0, rip), None); // lock xchg rax, rcx
    assert_eq!(decode_x86_64(&[0xf0, 0x48, 0x39, 0x08], 0, rip), None); // lock cmp [rax], rcx
    assert_eq!(decode_x86_64(&[0xf0, 0x48, 0x85, 0x08], 0, rip), None); // lock test [rax], rcx
    assert_eq!(
        decode_x86_64(&[0xf0, 0x48, 0x0f, 0xba, 0x20, 0x03], 0, rip),
        None
    ); // lock bt [rax], 3
    assert_eq!(decode_x86_64(&[0xf0, 0x48, 0x89, 0x08], 0, rip), None); // lock mov [rax], rcx
    assert_eq!(decode_x86_64(&[0xf0, 0x90], 0, rip), None);
    assert_eq!(decode_x86_64(&[0xf0, 0xf3, 0xa4], 0, rip), None);

    // --- 0x90 NOP vs REX.B XCHG vs 0x87 XCHG ---
    assert_eq!(decode_x86_64(&[0x90], 0, rip), Some((X86Inst::Nop, 1)));
    assert_eq!(
        decode_x86_64(&[0x48, 0x90], 0, rip),
        Some((X86Inst::Nop, 2))
    );
    assert_eq!(
        decode_x86_64(&[0x66, 0x90], 0, rip),
        Some((X86Inst::Nop, 2))
    );
    assert_eq!(
        decode_x86_64(&[0x41, 0x90], 0, rip),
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
    assert_eq!(
        decode_x86_64(&[0x49, 0x90], 0, rip),
        Some((
            X86Inst::Xchg {
                width: Width::W64,
                has_rex: true,
                reg: 0,
                rm: RegOrMem::Reg(8),
            },
            2
        ))
    );
    assert_eq!(
        decode_x86_64(&[0x87, 0xc0], 0, rip),
        Some((
            X86Inst::Xchg {
                width: Width::W32,
                has_rex: true,
                reg: 0,
                rm: RegOrMem::Reg(0),
            },
            2
        ))
    );

    // --- Miscellaneous SDM #UD / fail-closed decode checks ---
    assert_eq!(decode_x86_64(&[0x66, 0x0f, 0xc8], 0, rip), None); // bswap r16 undefined
    assert_eq!(
        decode_x86_64(&[0x66, 0x48, 0x0f, 0xc8], 0, rip),
        Some((
            X86Inst::Bswap {
                width: Width::W64,
                reg: 0,
            },
            4
        ))
    ); // REX.W overrides 0x66 -> bswap rax
    assert_eq!(
        decode_x86_64(&[0x66, 0xf3, 0x0f, 0x38, 0xf6, 0xc1], 0, rip),
        None
    ); // 66+F3 on ADCX/ADOX
    assert_eq!(decode_x86_64(&[0x48, 0x8d, 0xc0], 0, rip), None); // lea rax, rax (mod=11 #UD)
    assert_eq!(decode_x86_64(&[0x66, 0x8d, 0x00], 0, rip), None); // lea ax, [rax] (W16 rejected)
    assert_eq!(decode_x86_64(&[0x63, 0xc1], 0, rip), None); // movsxd without REX.W rejected
    assert_eq!(decode_x86_64(&[0xcf], 0, rip), None); // iretd without REX.W rejected
    assert_eq!(decode_x86_64(&[0x66, 0xcf], 0, rip), None); // iret16 rejected
    assert_eq!(decode_x86_64(&[0xc6, 0xc8, 0x01], 0, rip), None); // mov r/m8, imm8 ext_f=1 invalid
    assert_eq!(
        decode_x86_64(&[0xc7, 0xc8, 0x01, 0x00, 0x00, 0x00], 0, rip),
        None
    ); // mov r/m32, imm32 ext_f=1 invalid

    // --- Exact 15-byte vs 16-byte instruction length boundary ---
    // 5x 0x2e + 48 b8 imm64 = 5 + 1 + 1 + 8 = 15 bytes (VALID)
    let mov64_15 = [
        0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x48, 0xb8, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
    ];
    assert_eq!(
        decode_x86_64(&mov64_15, 0, rip),
        Some((
            X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(0),
                src_op: Operand::Imm(0x0807_0605_0403_0201),
            },
            15
        ))
    );
    // 6x 0x2e + 48 b8 imm64 = 16 bytes (MUST FAIL CLOSED!)
    let mov64_16 = [
        0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x48, 0xb8, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
        0x08,
    ];
    assert_eq!(decode_x86_64(&mov64_16, 0, rip), None);

    // 15 legacy prefixes + 1-byte NOP = 16 bytes -> MUST FAIL CLOSED!
    let pfx15_nop = [
        0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e, 0x2e,
        0x90,
    ];
    assert_eq!(decode_x86_64(&pfx15_nop, 0, rip), None);
    // 14 legacy prefixes + 1-byte NOP = 15 bytes -> VALID!
    assert_eq!(
        decode_x86_64(&pfx15_nop[1..], 0, rip),
        Some((X86Inst::Nop, 15))
    );
}

#[test]
fn decoder_modrm_rip_rel_and_sib_corners() {
    let rip = 0x10_0000u64;

    // 1. RIP-relative (`mod=00, rm=5`): REX.B=0 AND REX.B=1 BOTH yield rip_rel=true, base=None!
    // `8b 05 fc ff ff ff` -> mov eax, [rip - 4] (len=6, next_rip=rip+6, ea=rip+2)
    let (inst_rip0, len0) = decode_x86_64(&[0x8b, 0x05, 0xfc, 0xff, 0xff, 0xff], 0, rip).unwrap();
    assert_eq!(len0, 6);
    assert_eq!(
        inst_rip0,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: None,
                index: None,
                disp: -4,
                rip_rel: true,
            }),
        }
    );
    // `41 8b 05 10 00 00 00` -> REX.B=1, mod=00, rm=5 -> STILL [rip + 0x10], NOT [r13 + 0x10]!
    let (inst_rip1, len1) =
        decode_x86_64(&[0x41, 0x8b, 0x05, 0x10, 0x00, 0x00, 0x00], 0, rip).unwrap();
    assert_eq!(len1, 7);
    assert_eq!(
        inst_rip1,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: None,
                index: None,
                disp: 0x10,
                rip_rel: true,
            }),
        }
    );
    // Contrast: `mod=01, rm=5, REX.B=1` -> `41 8b 45 10` = mov eax, [r13 + 0x10]
    let (inst_r13, len_r13) = decode_x86_64(&[0x41, 0x8b, 0x45, 0x10], 0, rip).unwrap();
    assert_eq!(len_r13, 4);
    assert_eq!(
        inst_r13,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: Some(13),
                index: None,
                disp: 0x10,
                rip_rel: false,
            }),
        }
    );

    // 2. `mod=00, rm=4, REX.B=1` STILL requires SIB (`41 8b 04 24` -> mov eax, [r12])
    let (inst_r12, len_r12) = decode_x86_64(&[0x41, 0x8b, 0x04, 0x24], 0, rip).unwrap();
    assert_eq!(len_r12, 4);
    assert_eq!(
        inst_r12,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: Some(12),
                index: None,
                disp: 0,
                rip_rel: false,
            }),
        }
    );

    // 3. SIB `index=4`: REX.X=0 -> None (RSP cannot be index), REX.X=1 -> Some((12, scale)) (R12 IS index!)
    // `8b 04 a0`: SIB=0xa0 (scale=4, idx=4, base=0) -> [rax] (index: None)
    let (inst_noidx, _) = decode_x86_64(&[0x8b, 0x04, 0xa0], 0, rip).unwrap();
    assert_eq!(
        inst_noidx,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: Some(0),
                index: None,
                disp: 0,
                rip_rel: false,
            }),
        }
    );
    // `42 8b 04 a0`: REX.X=1, SIB=0xa0 (scale=4, idx=4|8=12, base=0) -> [rax + r12*4]
    let (inst_r12idx, _) = decode_x86_64(&[0x42, 0x8b, 0x04, 0xa0], 0, rip).unwrap();
    assert_eq!(
        inst_r12idx,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: Some(0),
                index: Some((12, 4)),
                disp: 0,
                rip_rel: false,
            }),
        }
    );

    // 4. SIB `mod=00, base=5`: disp32 with NO base even when REX.B=1 (`R13` also uses disp32, no base!)
    // `8b 04 8d 00 01 10 00` -> [rcx*4 + 0x100100] (base=None, rip_rel=false)
    let (inst_sib_b5_0, _) =
        decode_x86_64(&[0x8b, 0x04, 0x8d, 0x00, 0x01, 0x10, 0x00], 0, rip).unwrap();
    assert_eq!(
        inst_sib_b5_0,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: None,
                index: Some((1, 4)),
                disp: 0x10_0100,
                rip_rel: false,
            }),
        }
    );
    // `41 8b 04 8d 00 01 10 00` -> REX.B=1, mod=00, SIB.base=5 -> STILL base=None!
    let (inst_sib_b5_1, _) =
        decode_x86_64(&[0x41, 0x8b, 0x04, 0x8d, 0x00, 0x01, 0x10, 0x00], 0, rip).unwrap();
    assert_eq!(
        inst_sib_b5_1,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: None,
                index: Some((1, 4)),
                disp: 0x10_0100,
                rip_rel: false,
            }),
        }
    );
    // Contrast: `mod=01, base=5, REX.B=1` -> `41 8b 44 8d 08` -> [r13 + rcx*4 + 8] (base=Some(13)!)
    let (inst_sib_b5_m1, _) = decode_x86_64(&[0x41, 0x8b, 0x44, 0x8d, 0x08], 0, rip).unwrap();
    assert_eq!(
        inst_sib_b5_m1,
        X86Inst::Mov {
            width: Width::W32,
            has_rex: true,
            dst: RegOrMem::Reg(0),
            src_op: Operand::Mem(MemAddr {
                base: Some(13),
                index: Some((1, 4)),
                disp: 8,
                rip_rel: false,
            }),
        }
    );

    // Execute RIP-rel and SIB cases concretely to verify effective address calculation end-to-end
    let mut h = ConcreteHarness::new();
    h.rip = MEM_BASE + 0x200;
    h.set_reg(13, 0xdead_beef); // must be IGNORED by REX.B=1 RIP-rel & mod=00 SIB base=5!
    h.set_reg(12, 5);
    h.set_reg(0, MEM_BASE + 0x40);
    h.set_reg(1, 3);
    h.set_mem_u32(MEM_BASE + 0x200 + 7 + 0x10, 0x1122_3344); // for RIP-rel (+7+0x10)
    h.set_mem_u32(MEM_BASE + 0x40 + 5 * 4, 0x5566_7788); // for [rax + r12*4]
    h.set_mem_u32(MEM_BASE + 0x100 + 3 * 4, 0x99aa_bbcc); // for [rcx*4 + MEM_BASE+0x100]

    let ext = ExtStepInputExec::default_exec();
    // REX.B=1 RIP-rel ignores R13
    assert!(
        h.decode_and_exec(&[0x41, 0x8b, 0x05, 0x10, 0x00, 0x00, 0x00], ext)
            .is_some()
    );
    assert_eq!(h.get_reg(0), 0x1122_3344);
    // REX.X=1 SIB index=R12
    h.set_reg(0, MEM_BASE + 0x40);
    assert!(h.decode_and_exec(&[0x42, 0x8b, 0x04, 0xa0], ext).is_some());
    assert_eq!(h.get_reg(0), 0x5566_7788);
    // REX.B=1 mod=00 SIB base=5 ignores R13
    assert!(
        h.decode_and_exec(&[0x41, 0x8b, 0x04, 0x8d, 0x00, 0x01, 0x10, 0x00], ext)
            .is_some()
    );
    assert_eq!(h.get_reg(0), 0x99aa_bbcc);
}

#[test]
fn decoder_and_exec_high_byte_ah_bh_vs_rex_spl_dil() {
    let ext = ExtStepInputExec::default_exec();

    // Helper: set distinct bytes in AH/CH/DH/BH (byte 1 of r0..r3) and SPL/BPL/SIL/DIL (byte 0 of r4..r7)
    let init_regs = |h: &mut ConcreteHarness| {
        h.set_reg(0, 0x0000_0000_0000_a1_01); // AH = 0xa1, AL = 0x01
        h.set_reg(1, 0x0000_0000_0000_b2_02); // CH = 0xb2, CL = 0x02
        h.set_reg(2, 0x0000_0000_0000_c3_03); // DH = 0xc3, DL = 0x03
        h.set_reg(3, 0x0000_0000_0000_d4_04); // BH = 0xd4, BL = 0x04
        h.set_reg(4, MEM_BASE + 0x80 + 0x11); // SPL = 0x91
        h.set_reg(5, 0x0000_0000_0000_00_22); // BPL = 0x22
        h.set_reg(6, 0x0000_0000_0000_00_33); // SIL = 0x33
        h.set_reg(7, 0x0000_0000_0000_00_44); // DIL = 0x44
    };

    // 1. MOV: `88 e0` = mov al, ah vs `40 88 e0` = mov al, spl
    let mut h = ConcreteHarness::new();
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x88, 0xe0], ext).is_some());
    assert_eq!(h.get_reg(0) & 0xff, 0xa1); // copied AH -> AL
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0x88, 0xe0], ext).is_some());
    assert_eq!(h.get_reg(0) & 0xff, 0x91); // copied SPL -> AL

    // MOV with [rsp] memory base + AH (`88 24 24`) vs SPL (`40 88 24 24`):
    // base register MUST stay 64-bit RSP in both cases while src switches AH <-> SPL!
    init_regs(&mut h);
    let rsp_addr = h.get_reg(4);
    assert!(h.decode_and_exec(&[0x88, 0x24, 0x24], ext).is_some());
    assert_eq!(h.get_mem_u8(rsp_addr), 0xa1); // AH stored to [rsp]
    assert!(h.decode_and_exec(&[0x40, 0x88, 0x24, 0x24], ext).is_some());
    assert_eq!(h.get_mem_u8(rsp_addr), 0x91); // SPL stored to [rsp]

    // MOV imm8: `b4 77` = mov ah, 0x77 vs `40 b4 77` = mov spl, 0x77
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0xb4, 0x77], ext).is_some());
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0x77);
    assert_eq!(h.get_reg(4) & 0xff, 0x91);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0xb4, 0x77], ext).is_some());
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0xa1);
    assert_eq!(h.get_reg(4) & 0xff, 0x77);

    // 2. MOVZX / MOVSX: `0f b6 c4` (movzx eax, ah) vs `40 0f b6 c4` (movzx eax, spl)
    //                   `0f be c7` (movsx eax, bh) vs `40 0f be c7` (movsx eax, dil)
    init_regs(&mut h);
    h.set_reg(0, 0xffff_ffff_0000_a1_01);
    assert!(h.decode_and_exec(&[0x0f, 0xb6, 0xc4], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_00a1);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0x0f, 0xb6, 0xc4], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_0091);

    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x0f, 0xbe, 0xc7], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_ffff_ffd4); // sign-ext of BH=0xd4 to W32 (zero-ext to W64)
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0x0f, 0xbe, 0xc7], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_0044); // sign-ext of DIL=0x44

    // 3. AluBin: `00 ec` (add ah, ch) vs `40 00 ec` (add spl, bpl)
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x00, 0xec], ext).is_some());
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0xa1u8.wrapping_add(0xb2) as u64);
    assert_eq!(h.get_reg(4) & 0xff, 0x91);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0x00, 0xec], ext).is_some());
    assert_eq!(h.get_reg(4) & 0xff, 0x91u8.wrapping_add(0x22) as u64);
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0xa1);

    // 4. AluUnary: `fe c6` (inc dh) vs `40 fe c6` (inc sil); `f6 d7` (not bh) vs `40 f6 d7` (not dil)
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0xfe, 0xc6], ext).is_some());
    assert_eq!((h.get_reg(2) >> 8) & 0xff, 0xc4);
    assert_eq!(h.get_reg(6) & 0xff, 0x33);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0xfe, 0xc6], ext).is_some());
    assert_eq!(h.get_reg(6) & 0xff, 0x34);
    assert_eq!((h.get_reg(2) >> 8) & 0xff, 0xc3);

    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0xf6, 0xd7], ext).is_some());
    assert_eq!((h.get_reg(3) >> 8) & 0xff, (!0xd4u8) as u64);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0xf6, 0xd7], ext).is_some());
    assert_eq!(h.get_reg(7) & 0xff, (!0x44u8) as u64);

    // 5. Shift: `c0 e4 01` (shl ah, 1) vs `40 c0 e4 01` (shl spl, 1)
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0xc0, 0xe4, 0x01], ext).is_some());
    assert_eq!((h.get_reg(0) >> 8) & 0xff, (0xa1u8 << 1) as u64);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0xc0, 0xe4, 0x01], ext).is_some());
    assert_eq!(h.get_reg(4) & 0xff, (0x91u8 << 1) as u64);

    // 6. Mul / Div W8: `!has_rex` on r4..r7 MUST fail closed (`None`), WITH `0x40` REX uses SPL..DIL!
    for ext_code in [0xe4u8, 0xec, 0xf4, 0xfc] {
        // f6 /4 (mul), /5 (imul), /6 (div), /7 (idiv) with rm=4 (AH) without REX -> None
        assert_eq!(decode_x86_64(&[0xf6, ext_code], 0, TEST_RIP), None);
    }
    // `40 f6 e5` = mul bpl (`AL * BPL -> AX`)
    init_regs(&mut h);
    h.set_reg(0, 0x1234_5678_9abc_00_03); // AL = 3
    assert!(h.decode_and_exec(&[0x40, 0xf6, 0xe5], ext).is_some()); // 3 * 0x22 = 0x0066
    assert_eq!(h.get_reg(0), 0x1234_5678_9abc_0066);
    // `40 f6 f5` = div bpl (`AX / BPL -> AL=q, AH=r`)
    h.set_reg(0, 0x1234_5678_9abc_0069); // AX = 0x69 = 105; BPL = 0x22 = 34 -> q=3, r=3
    assert!(h.decode_and_exec(&[0x40, 0xf6, 0xf5], ext).is_some());
    assert_eq!(h.get_reg(0), 0x1234_5678_9abc_0303);

    // 7. Setcc: `0f 94 c4` (sete ah) vs `40 0f 94 c4` (sete spl)
    init_regs(&mut h);
    h.flags.zf = true;
    assert!(h.decode_and_exec(&[0x0f, 0x94, 0xc4], ext).is_some());
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 1);
    assert_eq!(h.get_reg(4) & 0xff, 0x91);
    init_regs(&mut h);
    h.flags.zf = true;
    assert!(h.decode_and_exec(&[0x40, 0x0f, 0x94, 0xc4], ext).is_some());
    assert_eq!(h.get_reg(4) & 0xff, 1);
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0xa1);

    // 8. XCHG / XADD / CMPXCHG W8: AH/CH vs SPL/BPL
    // `86 ec` = xchg ah, ch vs `40 86 ec` = xchg spl, bpl
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x86, 0xec], ext).is_some());
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0xb2);
    assert_eq!((h.get_reg(1) >> 8) & 0xff, 0xa1);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0x86, 0xec], ext).is_some());
    assert_eq!(h.get_reg(4) & 0xff, 0x22);
    assert_eq!(h.get_reg(5) & 0xff, 0x91);

    // `0f c0 ec` = xadd ah, ch vs `40 0f c0 ec` = xadd spl, bpl
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x0f, 0xc0, 0xec], ext).is_some());
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0xa1u8.wrapping_add(0xb2) as u64);
    assert_eq!((h.get_reg(1) >> 8) & 0xff, 0xa1);
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0x0f, 0xc0, 0xec], ext).is_some());
    assert_eq!(h.get_reg(4) & 0xff, 0x91u8.wrapping_add(0x22) as u64);
    assert_eq!(h.get_reg(5) & 0xff, 0x91);

    // `0f b0 ec` = cmpxchg ah, ch (compares AL with AH; if eq, AH <- CH, else AL <- AH)
    init_regs(&mut h);
    h.set_reg(0, 0x0000_0000_0000_a1_a1); // AL == AH == 0xa1 (HIT)
    assert!(h.decode_and_exec(&[0x0f, 0xb0, 0xec], ext).is_some());
    assert!(h.flags.zf);
    assert_eq!((h.get_reg(0) >> 8) & 0xff, 0xb2); // AH <- CH
    assert_eq!(h.get_reg(0) & 0xff, 0xa1); // AL unchanged

    // `40 0f b0 ec` = cmpxchg spl, bpl (compares AL with SPL; miss -> AL <- SPL, SPL unchanged)
    init_regs(&mut h);
    assert!(h.decode_and_exec(&[0x40, 0x0f, 0xb0, 0xec], ext).is_some());
    assert!(!h.flags.zf);
    assert_eq!(h.get_reg(0) & 0xff, 0x91); // AL <- SPL
    assert_eq!(h.get_reg(4) & 0xff, 0x91); // SPL unchanged

    // Cross-check `step_inst_ct_exec` agrees on AH vs SPL
    let mut rh = RelHarness::new();
    rh.set_reg_pub(0, 0x0000_0000_0000_a1_01);
    rh.set_reg_pub(4, 0x0000_0000_0000_00_91);
    assert_eq!(rh.decode_and_step(&[0x88, 0xe0]), Ok(())); // mov al, ah
    assert_eq!(rh.get_reg_pub(0), Some(0xa1a1));
    assert_eq!(rh.decode_and_step(&[0x40, 0x88, 0xe0]), Ok(())); // mov al, spl
    assert_eq!(rh.get_reg_pub(0), Some(0xa191));
}

// ============================================================================
// 2. Scalar ALU, Bit, Shift, Multiply/Divide, RMW & Control Semantics
// ============================================================================

#[test]
fn scalar_alu_add_adc_sub_sbb_cmp_carry_and_flag_corners() {
    let ext = ExtStepInputExec::default_exec();
    let mut h = ConcreteHarness::new();

    // --- ADC with b == u64::MAX && cf == true (must NOT wrap `b + 1` to 0!) ---
    for &(a, exp_res, exp_cf, exp_of, exp_zf, exp_sf, exp_af) in &[
        (0u64, 0u64, true, false, true, false, true),
        (1u64, 1u64, true, false, false, false, true),
        (u64::MAX, u64::MAX, true, false, false, true, true),
        (
            0x8000_0000_0000_0000,
            0x8000_0000_0000_0000,
            true,
            false,
            false,
            true,
            true,
        ),
        (
            0x7fff_ffff_ffff_ffff,
            0x7fff_ffff_ffff_ffff,
            true,
            false,
            false,
            false,
            true,
        ),
    ] {
        h.set_reg(0, a);
        h.set_reg(1, u64::MAX);
        h.flags = all_flags(false);
        h.flags.cf = true;
        h.flags.df = true; // DF must be preserved
        assert!(h.decode_and_exec(&[0x48, 0x11, 0xc8], ext).is_some()); // adc rax, rcx
        assert_eq!(h.get_reg(0), exp_res, "adc({a:#x}, MAX, CF=1)");
        assert_eq!(h.flags.cf, exp_cf);
        assert_eq!(h.flags.of, exp_of);
        assert_eq!(h.flags.zf, exp_zf);
        assert_eq!(h.flags.sf, exp_sf);
        assert_eq!(h.flags.af, exp_af);
        assert!(h.flags.df);

        // Also check `step_inst_ct_exec` matches exactly
        let mut rh = RelHarness::new();
        rh.set_reg_pub(0, a);
        rh.set_reg_pub(1, u64::MAX);
        rh.cpu.flags = rel_flags_from_arch(ArchFlags {
            cf: true,
            df: true,
            ..all_flags(false)
        });
        assert_eq!(rh.decode_and_step(&[0x48, 0x11, 0xc8]), Ok(()));
        assert_eq!(rh.get_reg_pub(0), Some(exp_res));
        assert_eq!(rh.cpu.flags.cf, SecBit::Public(exp_cf));
        assert_eq!(rh.cpu.flags.of, SecBit::Public(exp_of));
        assert_eq!(rh.cpu.flags.zf, SecBit::Public(exp_zf));
    }

    // --- SBB with b == u64::MAX && cf == true (must NOT wrap `b + 1` to 0!) ---
    for &(a, exp_res, exp_cf, exp_of, exp_zf, exp_sf, exp_af) in &[
        (0u64, 0u64, true, false, true, false, true),
        (1u64, 1u64, true, false, false, false, true),
        (u64::MAX, u64::MAX, true, false, false, true, true),
        (
            0x8000_0000_0000_0000,
            0x8000_0000_0000_0000,
            true,
            false,
            false,
            true,
            true,
        ),
    ] {
        h.set_reg(0, a);
        h.set_reg(1, u64::MAX);
        h.flags = all_flags(false);
        h.flags.cf = true;
        assert!(h.decode_and_exec(&[0x48, 0x19, 0xc8], ext).is_some()); // sbb rax, rcx
        assert_eq!(h.get_reg(0), exp_res, "sbb({a:#x}, MAX, CF=1)");
        assert_eq!(h.flags.cf, exp_cf);
        assert_eq!(h.flags.of, exp_of);
        assert_eq!(h.flags.zf, exp_zf);
        assert_eq!(h.flags.sf, exp_sf);
        assert_eq!(h.flags.af, exp_af);
    }

    // --- Signed OF / AF / PF edge cases on W8 (`adc al, cl`, `sbb al, cl`) ---
    // 0x7f + 0x00 + CF=1 = 0x80 -> OF=1, CF=0, AF=1, SF=1, PF=0 (1 bit set in 0x80)
    h.set_reg(0, 0x7f);
    h.set_reg(1, 0x00);
    h.flags = all_flags(false);
    h.flags.cf = true;
    assert!(h.decode_and_exec(&[0x10, 0xc8], ext).is_some());
    assert_eq!(h.get_reg(0) & 0xff, 0x80);
    assert!(!h.flags.cf && h.flags.of && h.flags.af && h.flags.sf && !h.flags.pf && !h.flags.zf);

    // 0x80 - 0x00 - CF=1 = 0x7f -> OF=1, CF=0, AF=1, SF=0, PF=0 (7 bits set in 0x7f)
    h.set_reg(0, 0x80);
    h.set_reg(1, 0x00);
    h.flags = all_flags(false);
    h.flags.cf = true;
    assert!(h.decode_and_exec(&[0x18, 0xc8], ext).is_some());
    assert_eq!(h.get_reg(0) & 0xff, 0x7f);
    assert!(!h.flags.cf && h.flags.of && h.flags.af && !h.flags.sf && !h.flags.pf && !h.flags.zf);

    // 0x80 + 0x80 + CF=1 = 0x01 -> CF=1, OF=1, AF=0, SF=0, PF=0
    h.set_reg(0, 0x80);
    h.set_reg(1, 0x80);
    h.flags = all_flags(false);
    h.flags.cf = true;
    assert!(h.decode_and_exec(&[0x10, 0xc8], ext).is_some());
    assert_eq!(h.get_reg(0) & 0xff, 0x01);
    assert!(h.flags.cf && h.flags.of && !h.flags.af && !h.flags.sf && !h.flags.pf);

    // PF depends ONLY on low byte: `add eax, ecx` with 0x0100 + 0x0003 = 0x0103 (low byte 0x03 -> 2 bits -> PF=true!)
    h.set_reg(0, 0xdead_beef_0000_0100);
    h.set_reg(1, 0x0000_0003);
    assert!(h.decode_and_exec(&[0x01, 0xc8], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_0103); // W32 zero-extends RAX[63:32]
    assert!(h.flags.pf && !h.flags.af && !h.flags.cf && !h.flags.of);

    // CMP W32 MUST NOT zero-extend RAX[63:32]!
    h.set_reg(0, 0xdead_beef_0000_0010);
    h.set_reg(1, 0x0000_0001);
    assert!(h.decode_and_exec(&[0x39, 0xc8], ext).is_some()); // cmp eax, ecx
    assert_eq!(h.get_reg(0), 0xdead_beef_0000_0010);
    assert!(!h.flags.cf && h.flags.af && !h.flags.zf && !h.flags.sf && !h.flags.of);

    // Unary INC/DEC preserve CF; NOT preserves ALL flags; NEG sets CF=(a!=0), OF=(a==MIN_INT)
    h.set_reg(0, 0x7fff_ffff);
    h.flags = all_flags(true);
    assert!(h.decode_and_exec(&[0xff, 0xc0], ext).is_some()); // inc eax
    assert_eq!(h.get_reg(0), 0x8000_0000);
    assert!(h.flags.cf && h.flags.of && h.flags.af && h.flags.sf && !h.flags.zf && h.flags.df);

    h.flags.cf = false;
    assert!(h.decode_and_exec(&[0xff, 0xc8], ext).is_some()); // dec eax (0x8000_0000 -> 0x7fff_ffff)
    assert_eq!(h.get_reg(0), 0x7fff_ffff);
    assert!(!h.flags.cf && h.flags.of && h.flags.af && !h.flags.sf && !h.flags.zf);

    let saved_f = ArchFlags {
        cf: true,
        pf: false,
        af: true,
        zf: false,
        sf: true,
        of: false,
        df: true,
    };
    h.flags = saved_f;
    assert!(h.decode_and_exec(&[0xf7, 0xd0], ext).is_some()); // not eax
    assert_eq!(h.get_reg(0), 0x8000_0000);
    assert_eq!(h.flags, saved_f); // NOT leaves all flags untouched!

    // NEG 0 -> CF=0, OF=0, AF=0, ZF=1; NEG 0x8000_0000 -> CF=1, OF=1, AF=0, SF=1
    h.set_reg(0, 0);
    assert!(h.decode_and_exec(&[0xf7, 0xd8], ext).is_some()); // neg eax
    assert!(!h.flags.cf && !h.flags.of && !h.flags.af && h.flags.zf && !h.flags.sf && h.flags.pf);
    h.set_reg(0, 0x8000_0000);
    assert!(h.decode_and_exec(&[0xf7, 0xd8], ext).is_some()); // neg eax
    assert_eq!(h.get_reg(0), 0x8000_0000);
    assert!(h.flags.cf && h.flags.of && !h.flags.af && !h.flags.zf && h.flags.sf);
}

#[test]
fn scalar_shift_rotate_and_double_shift_corners() {
    let ext_t = ext_undef(true, 0xface_b00c_1234_5678);
    let ext_f = ext_undef(false, 0x0);
    let mut h = ConcreteHarness::new();

    // --- 1. 32-bit shift with masked_cnt == 0 (cl=0 and cl=32) MUST STILL zero-extend RAX[63:32]
    //        while preserving ALL flags! ---
    let sentinel_flags = ArchFlags {
        cf: true,
        pf: false,
        af: true,
        zf: true,
        sf: false,
        of: true,
        df: true,
    };
    for cl_val in [0u64, 32u64, 64u64, 224u64] {
        h.set_reg(0, 0xdead_beef_1234_5678);
        h.set_reg(1, cl_val);
        h.flags = sentinel_flags;
        assert!(h.decode_and_exec(&[0xd3, 0xe0], ext_t).is_some()); // shl eax, cl
        assert_eq!(
            h.get_reg(0),
            0x0000_0000_1234_5678,
            "shl eax, cl (cl={cl_val}) must zero-extend RAX[63:32]"
        );
        assert_eq!(
            h.flags, sentinel_flags,
            "shl eax, cl (cl={cl_val}) must preserve all flags"
        );

        // Verify `step_inst_ct_exec` agrees!
        let mut rh = RelHarness::new();
        rh.set_reg_pub(0, 0xdead_beef_1234_5678);
        rh.set_reg_pub(1, cl_val);
        rh.cpu.flags = rel_flags_from_arch(sentinel_flags);
        assert_eq!(rh.decode_and_step(&[0xd3, 0xe0]), Ok(()));
        assert_eq!(rh.get_reg_pub(0), Some(0x0000_0000_1234_5678));
        assert_eq!(rh.cpu.flags, rel_flags_from_arch(sentinel_flags));
    }

    // Immediate 0 on W32 (`c1 e0 00` = shl eax, 0) also zero-extends RAX[63:32] and preserves flags!
    h.set_reg(0, 0xcafe_babe_8765_4321);
    h.flags = sentinel_flags;
    assert!(h.decode_and_exec(&[0xc1, 0xe0, 0x00], ext_t).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_8765_4321);
    assert_eq!(h.flags, sentinel_flags);

    // W8 / W16 shift by 0 preserves upper bytes of RAX AND preserves flags
    h.set_reg(0, 0xdead_beef_1234_5678);
    h.flags = sentinel_flags;
    assert!(
        h.decode_and_exec(&[0x66, 0xc1, 0xe0, 0x00], ext_t)
            .is_some()
    ); // shl ax, 0
    assert_eq!(h.get_reg(0), 0xdead_beef_1234_5678);
    assert_eq!(h.flags, sentinel_flags);

    // --- 2. W64 masks count by 63 (cl=32 shifts by 32; cl=64 is 0-shift!) ---
    h.set_reg(0, 1);
    h.set_reg(1, 32);
    assert!(h.decode_and_exec(&[0x48, 0xd3, 0xe0], ext_f).is_some()); // shl rax, cl
    assert_eq!(h.get_reg(0), 1u64 << 32);
    h.set_reg(1, 64);
    h.flags = sentinel_flags;
    assert!(h.decode_and_exec(&[0x48, 0xd3, 0xe0], ext_t).is_some()); // shl rax, 64 -> cnt=0
    assert_eq!(h.get_reg(0), 1u64 << 32);
    assert_eq!(h.flags, sentinel_flags);

    // --- 3. ROL / ROR on W8 (cnt = 8, 16, 24) and W16 (cnt = 16):
    //        masked_cnt > 0 && effective_rot == 0 -> value unchanged, CF updated (LSB/MSB),
    //        OF undefined (drawn from ext), PF/AF/ZF/SF/DF preserved! ---
    for &cnt in &[8u8, 16u8, 24u8] {
        // ROL al, cnt with al = 0x01 (LSB=1, MSB=0): CF must become 1!
        h.set_reg(0, 0x1122_3344_5566_7701);
        h.flags = ArchFlags {
            cf: false,
            pf: true,
            af: true,
            zf: true,
            sf: true,
            of: false,
            df: true,
        };
        assert!(h.decode_and_exec(&[0xc0, 0xc0, cnt], ext_t).is_some()); // rol al, cnt
        assert_eq!(h.get_reg(0), 0x1122_3344_5566_7701);
        assert!(h.flags.cf, "rol al, {cnt} sets CF = LSB(al) = 1");
        assert!(h.flags.of, "rol al, {cnt} draws OF from ext_t");
        assert!(h.flags.pf && h.flags.af && h.flags.zf && h.flags.sf && h.flags.df);

        // ROL al, cnt with al = 0x80 (LSB=0, MSB=1): CF must become 0!
        h.set_reg(0, 0x80);
        h.flags = all_flags(true);
        assert!(h.decode_and_exec(&[0xc0, 0xc0, cnt], ext_f).is_some());
        assert_eq!(h.get_reg(0), 0x80);
        assert!(!h.flags.cf, "rol al, {cnt} sets CF = LSB(al) = 0");
        assert!(!h.flags.of, "rol al, {cnt} draws OF from ext_f");
        assert!(h.flags.pf && h.flags.af && h.flags.zf && h.flags.sf && h.flags.df);

        // ROR al, cnt with al = 0x80 (MSB=1): CF must become 1!
        h.set_reg(0, 0x80);
        h.flags = ArchFlags {
            cf: false,
            pf: true,
            af: false,
            zf: true,
            sf: false,
            of: false,
            df: true,
        };
        assert!(h.decode_and_exec(&[0xc0, 0xc8, cnt], ext_t).is_some()); // ror al, cnt
        assert_eq!(h.get_reg(0), 0x80);
        assert!(h.flags.cf, "ror al, {cnt} sets CF = MSB(al) = 1");
        assert!(h.flags.of);
        assert!(h.flags.pf && !h.flags.af && h.flags.zf && !h.flags.sf && h.flags.df);

        // In `step_inst_ct_exec`, cnt >= bits conservatively marks CF & OF Secret while preserving PF/AF/ZF/SF!
        let mut rh = RelHarness::new();
        rh.set_reg_pub(0, 0x81);
        rh.cpu.flags = rel_flags_from_arch(sentinel_flags);
        assert_eq!(rh.decode_and_step(&[0xc0, 0xc0, cnt]), Ok(()));
        assert_eq!(rh.get_reg_pub(0), Some(0x81));
        assert_eq!(rh.cpu.flags.cf, SecBit::Secret);
        assert_eq!(rh.cpu.flags.of, SecBit::Secret);
        assert_eq!(rh.cpu.flags.pf, SecBit::Public(sentinel_flags.pf));
        assert_eq!(rh.cpu.flags.af, SecBit::Public(sentinel_flags.af));
        assert_eq!(rh.cpu.flags.zf, SecBit::Public(sentinel_flags.zf));
        assert_eq!(rh.cpu.flags.sf, SecBit::Public(sentinel_flags.sf));
    }

    // W16 ROR ax, 16 with ax = 0x8001 -> value unchanged, CF = MSB(ax) = 1, OF = ext.undef
    h.set_reg(0, 0xdead_beef_0000_8001);
    h.flags = all_flags(false);
    assert!(h.decode_and_exec(&[0x66, 0xc1, 0xc8, 16], ext_t).is_some());
    assert_eq!(h.get_reg(0), 0xdead_beef_0000_8001);
    assert!(h.flags.cf && h.flags.of && !h.flags.pf && !h.flags.af && !h.flags.zf && !h.flags.sf);

    // Count == 1 rotate computes EXACT OF (NOT from ext!)
    // `rol al, 1` on 0x80 -> res = 0x01, CF = 1, MSB(res) = 0 -> OF = 0 ^ 1 = true (even with ext_f!)
    h.set_reg(0, 0x80);
    assert!(h.decode_and_exec(&[0xd0, 0xc0], ext_f).is_some());
    assert_eq!(h.get_reg(0), 0x01);
    assert!(h.flags.cf && h.flags.of);
    // `ror al, 1` on 0x01 -> res = 0x80, CF = 1, bit6 = 0 -> OF = 1 ^ 0 = true (even with ext_f!)
    h.set_reg(0, 0x01);
    assert!(h.decode_and_exec(&[0xd0, 0xc8], ext_f).is_some());
    assert_eq!(h.get_reg(0), 0x80);
    assert!(h.flags.cf && h.flags.of);

    // --- 4. SHL/SHR/SAR on W8 with cnt == 8 vs cnt == 9 (> bits) ---
    // `sar al, 9` on 0x80 -> res = 0xff, CF from ext.undef (cnt > 8)
    h.set_reg(0, 0x80);
    assert!(h.decode_and_exec(&[0xc0, 0xf8, 9], ext_f).is_some());
    assert_eq!(h.get_reg(0), 0xff);
    assert!(!h.flags.cf && !h.flags.af && !h.flags.of && h.flags.sf && !h.flags.zf && h.flags.pf);
    h.set_reg(0, 0x80);
    assert!(h.decode_and_exec(&[0xc0, 0xf8, 9], ext_t).is_some());
    assert_eq!(h.get_reg(0), 0xff);
    assert!(h.flags.cf && h.flags.af && h.flags.of);

    // --- 5. SHLD / SHRD corners ---
    // W32 `shld eax, ebx, cl` with cl = 32 (masked to 0) zero-extends RAX[63:32] and preserves flags!
    h.set_reg(0, 0xdead_beef_aabb_ccdd);
    h.set_reg(3, 0x1122_3344);
    h.set_reg(1, 32);
    h.flags = sentinel_flags;
    assert!(h.decode_and_exec(&[0x0f, 0xa5, 0xd8], ext_t).is_some()); // shld eax, ebx, cl
    assert_eq!(h.get_reg(0), 0x0000_0000_aabb_ccdd);
    assert_eq!(h.flags, sentinel_flags);

    // W16 `shld ax, bx, 16`: cnt == bits -> res = bx, CF = bit 0 of old ax
    h.set_reg(0, 0xdead_beef_0000_0001);
    h.set_reg(3, 0x1234);
    assert!(
        h.decode_and_exec(&[0x66, 0x0f, 0xa4, 0xd8, 16], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(0), 0xdead_beef_0000_1234);
    assert!(h.flags.cf && !h.flags.zf && !h.flags.sf);

    // W16 `shrd ax, bx, 20` (cnt > 16): dst & all 6 arith flags come from ext (DF preserved)
    h.set_reg(0, 0xdead_beef_0000_aaaa);
    h.set_reg(3, 0x5555);
    h.flags = ArchFlags {
        df: true,
        ..all_flags(false)
    };
    assert!(
        h.decode_and_exec(&[0x66, 0x0f, 0xac, 0xd8, 20], ext_t)
            .is_some()
    );
    assert_eq!(h.get_reg(0), 0xdead_beef_0000_5678);
    assert!(
        h.flags.cf
            && h.flags.pf
            && h.flags.af
            && h.flags.zf
            && h.flags.sf
            && h.flags.of
            && h.flags.df
    );
    // And in `step_inst_ct_exec`, dst low 16 bits and all 6 arith flags become Secret!
    let mut rh = RelHarness::new();
    rh.set_reg_pub(0, 0xdead_beef_0000_aaaa);
    rh.set_reg_pub(3, 0x5555);
    assert_eq!(rh.decode_and_step(&[0x66, 0x0f, 0xac, 0xd8, 20]), Ok(()));
    assert_eq!(rh.cpu.regs[0], SecByte::Secret);
    assert_eq!(rh.cpu.regs[1], SecByte::Secret);
    assert_eq!(rh.cpu.regs[2], SecByte::Public(0x00)); // upper bytes preserved!
    assert_eq!(rh.cpu.flags.cf, SecBit::Secret);
    assert_eq!(rh.cpu.flags.zf, SecBit::Secret);
}

#[test]
fn scalar_bittest_bt_bts_corners() {
    let ext_t = ext_undef(true, 0);
    let ext_f = ext_undef(false, 0);
    let mut h = ConcreteHarness::new();

    // 1. `bt r64, imm8`: masks imm8 & 63 (`67 & 63 == 3`); ZF MUST BE PRESERVED!
    h.set_reg(0, 1u64 << 3);
    h.flags = ArchFlags {
        zf: false,
        df: true,
        ..all_flags(false)
    };
    assert!(
        h.decode_and_exec(&[0x48, 0x0f, 0xba, 0xe0, 67], ext_t)
            .is_some()
    ); // bt rax, 67
    assert!(h.flags.cf && !h.flags.zf && h.flags.df);
    assert!(h.flags.pf && h.flags.af && h.flags.sf && h.flags.of); // undef from ext_t

    h.flags.zf = true;
    assert!(
        h.decode_and_exec(&[0x48, 0x0f, 0xba, 0xe0, 68], ext_f)
            .is_some()
    ); // bt rax, 68 (bit 4 == 0)
    assert!(!h.flags.cf && h.flags.zf && h.flags.df);
    assert!(!h.flags.pf && !h.flags.af && !h.flags.sf && !h.flags.of); // undef from ext_f

    // 2. `bt r32, r32`: masks bit_off & 31 (`0xffff_ffe5 & 31 == 5`), PRESERVES dst[63:32]!
    h.set_reg(0, 0xdead_beef_0000_0020); // bit 5 set
    h.set_reg(1, 0xffff_ffe5); // -27 == 5 mod 32
    h.flags.zf = true;
    assert!(h.decode_and_exec(&[0x0f, 0xa3, 0xc8], ext_f).is_some()); // bt eax, ecx
    assert!(h.flags.cf && h.flags.zf);
    assert_eq!(h.get_reg(0), 0xdead_beef_0000_0020); // BT does not modify dst!

    // 3. `bts r32, r32`: sets bit AND zero-extends dst[63:32] = 0!
    h.set_reg(0, 0xdead_beef_0000_0000);
    h.set_reg(1, 32 + 7); // bit 7
    h.flags.zf = false;
    assert!(h.decode_and_exec(&[0x0f, 0xab, 0xc8], ext_t).is_some()); // bts eax, ecx
    assert!(!h.flags.cf && !h.flags.zf); // old bit 7 was 0, ZF preserved
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_0080); // bit 7 set & upper 32 zeroed!

    // 4. `bt r16, r16`: masks bit_off & 15 (`19 & 15 == 3`)
    h.set_reg(0, 0xdead_beef_0000_0008);
    h.set_reg(1, 19);
    assert!(
        h.decode_and_exec(&[0x66, 0x0f, 0xa3, 0xc8], ext_f)
            .is_some()
    ); // bt ax, cx
    assert!(h.flags.cf);

    // 5. Memory base: `bt/bts [mem], imm8` works (mod width), `bt/bts [mem], reg` FAILS CLOSED!
    h.set_reg(0, MEM_BASE + 0x100);
    h.set_mem_u64(MEM_BASE + 0x100, 0);
    h.flags.zf = true;
    // `48 0f ba 28 45`: bts qword [rax], 0x45 (0x45 & 63 = 5)
    assert!(
        h.decode_and_exec(&[0x48, 0x0f, 0xba, 0x28, 0x45], ext_f)
            .is_some()
    );
    assert!(!h.flags.cf && h.flags.zf);
    assert_eq!(h.get_mem_u64(MEM_BASE + 0x100), 1u64 << 5);

    // `48 0f a3 08`: bt qword [rax], rcx -> decoded, but eval & step_ct MUST fail closed (None / Err)!
    let (bt_mem_reg, bt_len) = decode_x86_64(&[0x48, 0x0f, 0xa3, 0x08], 0, TEST_RIP).unwrap();
    assert_eq!(h.exec_inst(bt_mem_reg, bt_len as u64, ext_f), None);
    let mut rh = RelHarness::new();
    rh.set_reg_pub(0, ARENA_BASE);
    assert!(rh.step_inst(bt_mem_reg, bt_len).is_err());

    // `step_inst_ct_exec` verifies BT preserves ZF while marking OF/SF/AF/PF Secret
    rh.set_reg_pub(0, 1u64 << 3);
    rh.cpu.flags = rel_flags_from_arch(ArchFlags {
        zf: true,
        df: false,
        ..all_flags(false)
    });
    assert_eq!(rh.decode_and_step(&[0x48, 0x0f, 0xba, 0xe0, 67]), Ok(()));
    assert_eq!(rh.cpu.flags.cf, SecBit::Public(true));
    assert_eq!(rh.cpu.flags.zf, SecBit::Public(true));
    assert_eq!(rh.cpu.flags.of, SecBit::Secret);
    assert_eq!(rh.cpu.flags.sf, SecBit::Secret);
    assert_eq!(rh.cpu.flags.af, SecBit::Secret);
    assert_eq!(rh.cpu.flags.pf, SecBit::Secret);
}

#[test]
fn scalar_mul_imul_mulx_adcx_adox_and_div_corners() {
    let ext_t = ext_undef(true, 0);
    let ext_f = ext_undef(false, 0);
    let mut h = ConcreteHarness::new();

    // --- 1. MUL / IMUL 1-op, 2-op, 3-op exact CF == OF non-truncation boundaries ---
    // Unsigned W8: 0x10 * 0x10 = 0x0100 -> AX=0x0100, CF=OF=true (AH != 0), RAX[63:16] preserved
    h.set_reg(0, 0xdead_beef_cafe_0010);
    h.set_reg(1, 0x10);
    assert!(h.decode_and_exec(&[0xf6, 0xe1], ext_t).is_some()); // mul cl
    assert_eq!(h.get_reg(0), 0xdead_beef_cafe_0100);
    assert!(h.flags.cf && h.flags.of && h.flags.pf && h.flags.af && h.flags.zf && h.flags.sf);

    // Signed W8: (-1) * (-1) = +1 -> AX=0x0001, CF=OF=false (fits in i8!)
    h.set_reg(0, 0xff);
    h.set_reg(1, 0xff);
    assert!(h.decode_and_exec(&[0xf6, 0xe9], ext_t).is_some()); // imul cl
    assert_eq!(h.get_reg(0) & 0xffff, 0x0001);
    assert!(!h.flags.cf && !h.flags.of);

    // Signed W8: (-128) * (-1) = +128 (0x0080) -> does NOT fit in i8 -> CF=OF=true!
    h.set_reg(0, 0x80);
    h.set_reg(1, 0xff);
    assert!(h.decode_and_exec(&[0xf6, 0xe9], ext_f).is_some());
    assert_eq!(h.get_reg(0) & 0xffff, 0x0080);
    assert!(h.flags.cf && h.flags.of);

    // Signed W64 1-op: i64::MIN * -1 = +2^63 -> lo = 0x8000_0000_0000_0000, hi = 0, CF=OF=true!
    h.set_reg(0, 0x8000_0000_0000_0000);
    h.set_reg(1, u64::MAX);
    assert!(h.decode_and_exec(&[0x48, 0xf7, 0xe9], ext_f).is_some()); // imul rcx
    assert_eq!(h.get_reg(0), 0x8000_0000_0000_0000);
    assert_eq!(h.get_reg(2), 0);
    assert!(h.flags.cf && h.flags.of);

    // Signed W32 2-op: `0f af c1` = imul eax, ecx -> (-2) * 3 = -6 (fits in i32 -> CF=OF=false, upper 32 zeroed)
    h.set_reg(0, 0xdead_beef_ffff_fffe);
    h.set_reg(1, 3);
    assert!(h.decode_and_exec(&[0x0f, 0xaf, 0xc1], ext_f).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_ffff_fffa);
    assert!(!h.flags.cf && !h.flags.of);

    // Signed W16 3-op: `66 6b c1 80` = imul ax, cx, -128 with cx=2 -> -256 (0xff00, fits in i16 -> CF=OF=false)
    h.set_reg(0, 0x1122_3344_5566_0000);
    h.set_reg(1, 2);
    assert!(
        h.decode_and_exec(&[0x66, 0x6b, 0xc1, 0x80], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(0), 0x1122_3344_5566_ff00);
    assert!(!h.flags.cf && !h.flags.of);

    // Signed W16 3-op overflow: cx = 256, imm = 128 (-128) -> -32768 (0x8000, FITS in i16 -> CF=OF=false!)
    h.set_reg(1, 256);
    assert!(
        h.decode_and_exec(&[0x66, 0x6b, 0xc1, 0x80], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(0) & 0xffff, 0x8000);
    assert!(!h.flags.cf && !h.flags.of);
    // cx = -256, imm = -128 -> +32768 (0x8000, OVERFLOWS i16 -> CF=OF=true!)
    h.set_reg(1, (-256i16) as u16 as u64);
    assert!(
        h.decode_and_exec(&[0x66, 0x6b, 0xc1, 0x80], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(0) & 0xffff, 0x8000);
    assert!(h.flags.cf && h.flags.of);

    // --- 2. MULX (BMI2): dst_hi == dst_lo -> HIGH half wins, ZERO flags modified! ---
    // `c4 e2 fb f6 c1`: VEX3 map=2(0F38), W=1, vvvv=0(rax), L=0, pp=3(F2), op=F6, modrm=c1(reg=0=rax, rm=1=rcx)
    // -> `mulx rax, rax, rcx` (rdx * rcx -> hi=rax, lo=rax -> rax gets HIGH half!)
    let sentinel_flags = ArchFlags {
        cf: true,
        pf: false,
        af: true,
        zf: true,
        sf: false,
        of: true,
        df: true,
    };
    h.set_reg(2, 0x0000_0001_0000_0000); // RDX = 2^32
    h.set_reg(1, 0x0000_0005_0000_0003); // RCX -> product = hi=5, lo=0x0000_0003_0000_0000
    h.flags = sentinel_flags;
    assert!(
        h.decode_and_exec(&[0xc4, 0xe2, 0xfb, 0xf6, 0xc1], ext_t)
            .is_some()
    );
    assert_eq!(
        h.get_reg(0),
        5,
        "mulx with dst_hi == dst_lo must write HIGH half"
    );
    assert_eq!(h.flags, sentinel_flags, "mulx must modify ZERO flags");

    // Distinct dst_hi (r8) and dst_lo (r9), W32 zeroes upper 32 bits of both!
    // `c4 62 33 f6 c1`: R=0(r8), X=1, B=1, map=2, W=0(W32), ~vvvv=0110(vvvv=9=r9), L=0, pp=3
    h.set_reg(2, 0xdead_beef_ffff_ffff); // EDX = 0xffff_ffff
    h.set_reg(1, 0xcafe_babe_ffff_ffff); // ECX = 0xffff_ffff -> 0xffff_fffe_0000_0001
    h.set_reg(8, u64::MAX);
    h.set_reg(9, u64::MAX);
    assert!(
        h.decode_and_exec(&[0xc4, 0x62, 0x33, 0xf6, 0xc1], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(8), 0x0000_0000_ffff_fffe); // dst_hi zero-extended
    assert_eq!(h.get_reg(9), 0x0000_0000_0000_0001); // dst_lo zero-extended
    assert_eq!(h.flags, sentinel_flags);

    // --- 3. ADCX (updates CF ONLY) & ADOX (updates OF ONLY) + interleaved dual-carry chain ---
    // `66 48 0f 38 f6 c1` = adcx rax, rcx
    // `f3 48 0f 38 f6 d3` = adox rdx, rbx
    h.set_reg(0, u64::MAX);
    h.set_reg(1, u64::MAX);
    h.flags = ArchFlags {
        cf: true,
        pf: false,
        af: true,
        zf: true,
        sf: false,
        of: false,
        df: true,
    };
    assert!(
        h.decode_and_exec(&[0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc1], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(0), u64::MAX);
    // CF=true, ALL OTHER FLAGS (OF/SF/ZF/AF/PF/DF) strictly preserved!
    assert_eq!(
        h.flags,
        ArchFlags {
            cf: true,
            pf: false,
            af: true,
            zf: true,
            sf: false,
            of: false,
            df: true,
        }
    );

    // Now ADOX with OF=false, 0x8000... + 0x8000... -> res=0, OF=true, CF/PF/AF/ZF/SF/DF strictly preserved!
    h.set_reg(2, 0x8000_0000_0000_0000);
    h.set_reg(3, 0x8000_0000_0000_0000);
    assert!(
        h.decode_and_exec(&[0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xd3], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(2), 0);
    assert_eq!(
        h.flags,
        ArchFlags {
            cf: true, // preserved from ADCX!
            pf: false,
            af: true,
            zf: true, // preserved!
            sf: false,
            of: true, // updated by ADOX!
            df: true,
        }
    );
    // Second step: ADCX 0 + 0 + CF=1 -> 1, CF=0, OF stays true!
    h.set_reg(0, 0);
    h.set_reg(1, 0);
    assert!(
        h.decode_and_exec(&[0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc1], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(0), 1);
    assert!(!h.flags.cf && h.flags.of);
    // Second step: ADOX 0 + 0 + OF=1 -> 1, OF=0, CF stays false!
    h.set_reg(2, 0);
    h.set_reg(3, 0);
    assert!(
        h.decode_and_exec(&[0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xd3], ext_f)
            .is_some()
    );
    assert_eq!(h.get_reg(2), 1);
    assert!(!h.flags.cf && !h.flags.of);

    // --- 4. DIV traps on divide-by-zero & quotient overflow; IDIV fails closed ---
    h.set_reg(2, 0);
    h.set_reg(0, 100);
    h.set_reg(1, 0);
    assert_eq!(h.decode_and_exec(&[0x48, 0xf7, 0xf1], ext_f), None); // div by 0
    h.set_reg(2, 1);
    h.set_reg(0, 0);
    h.set_reg(1, 1);
    assert_eq!(h.decode_and_exec(&[0x48, 0xf7, 0xf1], ext_f), None); // quotient 2^64 overflows u64
    h.set_reg(2, 0);
    h.set_reg(0, 10);
    h.set_reg(1, 2);
    assert_eq!(h.decode_and_exec(&[0x48, 0xf7, 0xf9], ext_f), None); // idiv fail-closed
}

#[test]
fn scalar_rmw_cmpxchg_xadd_xchg_bswap_cmov_cdqe_cqo_corners() {
    let ext = ExtStepInputExec::default_exec();
    let mut h = ConcreteHarness::new();

    // --- 1. CMPXCHG: W32 reg-dst miss preserves dst[63:32], zero-extends RAX[63:32];
    //                 W32 reg-dst hit zero-extends dst[63:32] ---
    // `0f b1 d1` = cmpxchg ecx, edx
    h.set_reg(0, 0xaaaa_bbbb_0000_0001); // EAX = 1
    h.set_reg(1, 0xdead_beef_0000_0002); // ECX = 2 (mismatch!)
    h.set_reg(2, 0x1111_2222_0000_0099); // EDX = 0x99
    assert!(h.decode_and_exec(&[0x0f, 0xb1, 0xd1], ext).is_some());
    assert!(!h.flags.zf && h.flags.cf); // 1 - 2 borrows
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_0002); // EAX <- ECX, RAX[63:32] zeroed!
    assert_eq!(h.get_reg(1), 0xdead_beef_0000_0002); // RCX[63:32] PRESERVED on miss!

    // Now hit (`EAX == ECX == 2`) -> ECX <- EDX (0x99) and RCX[63:32] zeroed!
    h.set_reg(0, 0xaaaa_bbbb_0000_0002);
    assert!(h.decode_and_exec(&[0x0f, 0xb1, 0xd1], ext).is_some());
    assert!(h.flags.zf && !h.flags.cf);
    assert_eq!(h.get_reg(0), 0xaaaa_bbbb_0000_0002); // RAX untouched on hit!
    assert_eq!(h.get_reg(1), 0x0000_0000_0000_0099); // RCX[63:32] zeroed on hit!

    // Memory-dst CMPXCHG emits mem_read AND mem_write on BOTH hit and miss!
    h.set_reg(3, MEM_BASE + 0x120);
    h.set_mem_u32(MEM_BASE + 0x120, 0x4444_5555);
    h.set_reg(0, 0xdead_beef_0000_0001); // miss
    h.set_reg(2, 0x7777_8888);
    let obs_miss = h.decode_and_exec(&[0x0f, 0xb1, 0x13], ext).unwrap(); // cmpxchg [rbx], edx
    assert!(!h.flags.zf);
    assert_eq!(obs_miss.mem_read, Some((MEM_BASE + 0x120, 4)));
    assert_eq!(obs_miss.mem_write, Some((MEM_BASE + 0x120, 4)));
    assert_eq!(h.get_reg(0), 0x0000_0000_4444_5555);
    assert_eq!(h.get_mem_u32(MEM_BASE + 0x120), 0x4444_5555);

    let obs_hit = h.decode_and_exec(&[0x0f, 0xb1, 0x13], ext).unwrap(); // hit (EAX == 0x4444_5555)
    assert!(h.flags.zf);
    assert_eq!(obs_hit.mem_write, Some((MEM_BASE + 0x120, 4)));
    assert_eq!(h.get_mem_u32(MEM_BASE + 0x120), 0x7777_8888);

    // --- 2. XADD: src == dst register aliasing (`xadd rax, rax` -> `2 * rax`) ---
    h.set_reg(0, 0x1234_5678_9abc_def0);
    assert!(h.decode_and_exec(&[0x48, 0x0f, 0xc1, 0xc0], ext).is_some()); // xadd rax, rax
    assert_eq!(h.get_reg(0), 0x1234_5678_9abc_def0u64.wrapping_mul(2));
    assert!(!h.flags.cf && !h.flags.of);

    // `xadd eax, eax` -> zero-extended `2 * eax`
    h.set_reg(0, 0xdead_beef_8000_0001);
    assert!(h.decode_and_exec(&[0x0f, 0xc1, 0xc0], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_0002);
    assert!(h.flags.cf && h.flags.of);

    // Distinct regs: `xadd rax, rcx` -> rcx = old_rax, rax = old_rax + old_rcx
    h.set_reg(0, 100);
    h.set_reg(1, 25);
    assert!(h.decode_and_exec(&[0x48, 0x0f, 0xc1, 0xc8], ext).is_some());
    assert_eq!((h.get_reg(0), h.get_reg(1)), (125, 100));

    // --- 3. XCHG `87 c0` (`xchg eax, eax`) zero-extends RAX[63:32], unlike `90` (NOP)! ---
    h.set_reg(0, 0xdead_beef_1234_5678);
    assert!(h.decode_and_exec(&[0x90], ext).is_some());
    assert_eq!(h.get_reg(0), 0xdead_beef_1234_5678); // NOP preserves RAX[63:32]
    assert!(h.decode_and_exec(&[0x87, 0xc0], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_1234_5678); // 87 C0 zero-extends RAX[63:32]!

    // --- 4. BSWAP: W16 rejected, W32 reverses + zero-extends, W64 reverses, 0 flags touched ---
    assert_eq!(
        h.exec_inst(
            X86Inst::Bswap {
                width: Width::W16,
                reg: 0,
            },
            3,
            ext
        ),
        None
    );
    let saved_f = all_flags(true);
    h.flags = saved_f;
    h.set_reg(0, 0xdead_beef_1122_3344);
    assert!(h.decode_and_exec(&[0x0f, 0xc8], ext).is_some()); // bswap eax
    assert_eq!(h.get_reg(0), 0x0000_0000_4433_2211);
    assert_eq!(h.flags, saved_f);
    h.set_reg(0, 0x0102_0304_0506_0708);
    assert!(h.decode_and_exec(&[0x48, 0x0f, 0xc8], ext).is_some()); // bswap rax
    assert_eq!(h.get_reg(0), 0x0807_0605_0403_0201);
    assert_eq!(h.flags, saved_f);

    // --- 5. CMOVcc W32 with FALSE condition STILL zeroes dst[63:32]; W16 preserves dst[63:16]! ---
    h.set_reg(0, 0xdead_beef_1234_5678);
    h.set_reg(1, 0x9999_8888_7777_6666);
    h.flags.zf = false;
    assert!(h.decode_and_exec(&[0x0f, 0x44, 0xc1], ext).is_some()); // cmove eax, ecx (FALSE!)
    assert_eq!(
        h.get_reg(0),
        0x0000_0000_1234_5678,
        "cmovcc r32 must zero-extend upper 32 bits even when condition is FALSE"
    );
    h.set_reg(0, 0xdead_beef_1234_5678);
    assert!(h.decode_and_exec(&[0x66, 0x0f, 0x44, 0xc1], ext).is_some()); // cmove ax, cx (FALSE)
    assert_eq!(h.get_reg(0), 0xdead_beef_1234_5678);

    // Verify all 16 condition codes (`0x0..=0xF`) via `setcc al` across flag combinations!
    let flag_combos: &[ArchFlags] = &[
        ArchFlags {
            cf: false,
            pf: false,
            af: false,
            zf: false,
            sf: false,
            of: false,
            df: false,
        },
        ArchFlags {
            cf: true,
            pf: false,
            af: false,
            zf: false,
            sf: true,
            of: false,
            df: false,
        },
        ArchFlags {
            cf: false,
            pf: true,
            af: false,
            zf: true,
            sf: true,
            of: true,
            df: false,
        },
        ArchFlags {
            cf: true,
            pf: true,
            af: false,
            zf: true,
            sf: false,
            of: true,
            df: false,
        },
    ];
    for &f in flag_combos {
        let expected: [bool; 16] = [
            f.of,
            !f.of,
            f.cf,
            !f.cf,
            f.zf,
            !f.zf,
            f.cf || f.zf,
            !f.cf && !f.zf,
            f.sf,
            !f.sf,
            f.pf,
            !f.pf,
            f.sf != f.of,
            f.sf == f.of,
            f.zf || (f.sf != f.of),
            !f.zf && (f.sf == f.of),
        ];
        for (cc, &exp) in expected.iter().enumerate() {
            h.flags = f;
            h.set_reg(0, 0x55);
            assert!(
                h.decode_and_exec(&[0x0f, 0x90 + (cc as u8), 0xc0], ext)
                    .is_some()
            );
            assert_eq!(
                h.get_reg(0) & 0xff,
                u64::from(exp),
                "setcc cc={cc:#x} flags={f:?}"
            );
        }
    }

    // Memory byte sign-ext & zero-ext (`movsx eax, byte [rbx]`, `movzx eax, byte [rbx]`)
    h.set_reg(3, MEM_BASE + 0x130);
    h.set_mem_u8(MEM_BASE + 0x130, 0xfe);
    h.set_reg(0, 0xdead_beef_0000_0000);
    assert!(h.decode_and_exec(&[0x0f, 0xbe, 0x03], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_ffff_fffe);
    h.set_reg(0, 0xdead_beef_0000_0000);
    assert!(h.decode_and_exec(&[0x0f, 0xb6, 0x03], ext).is_some());
    assert_eq!(h.get_reg(0), 0x0000_0000_0000_00fe);

    // --- 6. CBW/CWDE/CDQE (0x98) and CWD/CDQ/CQO (0x99) ---
    h.set_reg(0, 0xdead_beef_0000_0080);
    assert!(h.decode_and_exec(&[0x66, 0x98], ext).is_some()); // cbw: AL=0x80 -> AX=0xff80
    assert_eq!(h.get_reg(0), 0xdead_beef_0000_ff80);
    assert!(h.decode_and_exec(&[0x98], ext).is_some()); // cwde: AX=0xff80 -> EAX=0xffff_ff80, RAX[63:32]=0
    assert_eq!(h.get_reg(0), 0x0000_0000_ffff_ff80);
    assert!(h.decode_and_exec(&[0x48, 0x98], ext).is_some()); // cdqe: EAX -> RAX
    assert_eq!(h.get_reg(0), 0xffff_ffff_ffff_ff80);

    h.set_reg(2, 0xdead_beef_1234_5678);
    assert!(h.decode_and_exec(&[0x66, 0x99], ext).is_some()); // cwd: AX<0 -> DX=0xffff
    assert_eq!(h.get_reg(2), 0xdead_beef_1234_ffff);
    assert!(h.decode_and_exec(&[0x99], ext).is_some()); // cdq: EAX<0 -> EDX=0xffff_ffff, RDX[63:32]=0
    assert_eq!(h.get_reg(2), 0x0000_0000_ffff_ffff);
    assert!(h.decode_and_exec(&[0x48, 0x99], ext).is_some()); // cqo: RAX<0 -> RDX=u64::MAX
    assert_eq!(h.get_reg(2), u64::MAX);
}

#[test]
fn scalar_stack_push_pop_rsp_leave_call_ret_and_rep_corners() {
    let ext = ExtStepInputExec::default_exec();
    let mut h = ConcreteHarness::new();

    // --- 1. PUSH rsp pushes PRE-DECREMENT RSP, then decrements RSP by 8 ---
    let rsp0 = MEM_BASE + 0x800;
    h.set_reg(4, rsp0);
    assert!(h.decode_and_exec(&[0x54], ext).is_some()); // push rsp
    assert_eq!(h.get_reg(4), rsp0 - 8);
    assert_eq!(
        h.get_mem_u64(rsp0 - 8),
        rsp0,
        "PUSH rsp must store pre-decrement RSP"
    );

    // --- 2. POP rsp loads popped value directly into RSP (NO extra +8!) ---
    let target_rsp = MEM_BASE + 0x420;
    h.set_mem_u64(rsp0 - 8, target_rsp);
    assert!(h.decode_and_exec(&[0x5c], ext).is_some()); // pop rsp
    assert_eq!(
        h.get_reg(4),
        target_rsp,
        "POP rsp must set RSP to popped value without extra +8"
    );

    // Verify `step_inst_ct_exec` agrees on PUSH rsp & POP rsp!
    let mut rh = RelHarness::new();
    let s0 = STACK_BASE + 0x800;
    rh.set_reg_pub(4, s0);
    assert_eq!(rh.decode_and_step(&[0x54]), Ok(())); // push rsp
    assert_eq!(rh.get_reg_pub(4), Some(s0 - 8));
    assert_eq!(rh.decode_and_step(&[0x5c]), Ok(())); // pop rsp -> restores exact s0!
    assert_eq!(rh.get_reg_pub(4), Some(s0));

    // --- 3. LEAVE: RSP <- RBP + 8, RBP <- [old_RBP] ---
    let frame_rbp = MEM_BASE + 0x600;
    h.set_reg(5, frame_rbp);
    h.set_reg(4, MEM_BASE + 0x520);
    h.set_mem_u64(frame_rbp, 0x1122_3344_5566_7788);
    assert!(h.decode_and_exec(&[0xc9], ext).is_some()); // leave
    assert_eq!(h.get_reg(4), frame_rbp + 8);
    assert_eq!(h.get_reg(5), 0x1122_3344_5566_7788);

    // --- 4. CALL rel32 + RET round-trip ---
    h.rip = 0x5000;
    h.set_reg(4, rsp0);
    // `e8 10 00 00 00` = call +0x10 (fallthrough=0x5005, target=0x5015)
    assert!(
        h.decode_and_exec(&[0xe8, 0x10, 0x00, 0x00, 0x00], ext)
            .is_some()
    );
    assert_eq!(h.rip, 0x5015);
    assert_eq!(h.get_reg(4), rsp0 - 8);
    assert_eq!(h.get_mem_u64(rsp0 - 8), 0x5005);
    assert!(h.decode_and_exec(&[0xc3], ext).is_some()); // ret
    assert_eq!(h.rip, 0x5005);
    assert_eq!(h.get_reg(4), rsp0);

    // --- 5. REP MOVS / REP STOS: RCX == 0 zero-step no-op (even with unmapped RSI/RDI!),
    //        DF=0 (+width) vs DF=1 (-width), RIP stays on instruction until RCX == 0! ---
    h.rip = 0x6000;
    h.set_reg(1, 0); // RCX = 0
    h.set_reg(6, 0); // unmapped RSI = 0
    h.set_reg(7, 0); // unmapped RDI = 0
    let obs_z = h.decode_and_exec(&[0xf3, 0xa4], ext).unwrap(); // rep movsb
    assert_eq!(h.rip, 0x6002);
    assert_eq!(obs_z.rep_active, Some((false, false)));
    assert_eq!(obs_z.mem_read, None);
    assert_eq!(obs_z.mem_write, None);

    h.rip = 0x6010;
    let obs_sz = h.decode_and_exec(&[0xf3, 0x48, 0xab], ext).unwrap(); // rep stosq with RCX=0
    assert_eq!(h.rip, 0x6013);
    assert_eq!(obs_sz.rep_active, Some((false, false)));
    assert_eq!(obs_sz.mem_write, None);

    // DF = 0 (`rep movsd`, width=4, 2 iterations)
    let src_addr = MEM_BASE + 0x200;
    let dst_addr = MEM_BASE + 0x300;
    h.set_mem_u32(src_addr, 0x1111_2222);
    h.set_mem_u32(src_addr + 4, 0x3333_4444);
    h.rip = 0x6020;
    h.flags.df = false;
    h.set_reg(1, 2);
    h.set_reg(6, src_addr);
    h.set_reg(7, dst_addr);
    assert!(h.decode_and_exec(&[0xf3, 0xa5], ext).is_some()); // iter 1
    assert_eq!(h.rip, 0x6020); // stays on REP!
    assert_eq!(
        (h.get_reg(1), h.get_reg(6), h.get_reg(7)),
        (1, src_addr + 4, dst_addr + 4)
    );
    assert!(h.decode_and_exec(&[0xf3, 0xa5], ext).is_some()); // iter 2
    assert_eq!(h.rip, 0x6020);
    assert_eq!(
        (h.get_reg(1), h.get_reg(6), h.get_reg(7)),
        (0, src_addr + 8, dst_addr + 8)
    );
    assert!(h.decode_and_exec(&[0xf3, 0xa5], ext).is_some()); // RCX==0 exits loop!
    assert_eq!(h.rip, 0x6022);
    assert_eq!(h.get_mem_u32(dst_addr), 0x1111_2222);
    assert_eq!(h.get_mem_u32(dst_addr + 4), 0x3333_4444);

    // DF = 1 (`rep stosq`, width=8, decrements RDI by 8)
    let end_dst = MEM_BASE + 0x410;
    h.rip = 0x6030;
    h.flags.df = true;
    h.set_reg(0, 0xdead_beef_cafe_babe);
    h.set_reg(1, 2);
    h.set_reg(7, end_dst);
    assert!(h.decode_and_exec(&[0xf3, 0x48, 0xab], ext).is_some());
    assert_eq!(
        (h.rip, h.get_reg(1), h.get_reg(7)),
        (0x6030, 1, end_dst - 8)
    );
    assert!(h.decode_and_exec(&[0xf3, 0x48, 0xab], ext).is_some());
    assert_eq!(
        (h.rip, h.get_reg(1), h.get_reg(7)),
        (0x6030, 0, end_dst - 16)
    );
    assert!(h.decode_and_exec(&[0xf3, 0x48, 0xab], ext).is_some());
    assert_eq!(h.rip, 0x6033);
    assert_eq!(h.get_mem_u64(end_dst), 0xdead_beef_cafe_babe);
    assert_eq!(h.get_mem_u64(end_dst - 8), 0xdead_beef_cafe_babe);
}

// ============================================================================
// 3. SIMD / VEX / AES-NI / PCLMULQDQ Semantics (`isa/simd.rs`)
// ============================================================================

#[test]
fn simd_vex128_zeroes_upper_vs_legacy_sse_pxor_preserves_upper() {
    let mut rh = RelHarness::new();
    let mut init0 = [0u8; 32];
    let mut init1 = [0u8; 32];
    for i in 0..16 {
        init0[i] = 0x10 + i as u8;
        init0[16 + i] = 0xa0 + i as u8; // non-zero upper 128 bits!
        init1[i] = 0x0f;
        init1[16 + i] = 0x55;
    }

    // 1. Legacy SSE2 `pxor xmm0, xmm1` (`66 0f ef c1`) MUST preserve YMM0[255:128]!
    rh.set_ymm_pub(0, init0);
    rh.set_ymm_pub(1, init1);
    assert_eq!(rh.decode_and_step(&[0x66, 0x0f, 0xef, 0xc1]), Ok(()));
    let after_sse = rh.get_ymm_pub(0);
    for i in 0..16 {
        assert_eq!(after_sse[i], init0[i] ^ init1[i]);
        assert_eq!(
            after_sse[16 + i],
            init0[16 + i],
            "legacy SSE PXOR must preserve YMM_dst[255:128]"
        );
    }

    // Legacy SSE2 self-zero `pxor xmm0, xmm0` (`66 0f ef c0`) zeroes [127:0] and preserves [255:128]!
    assert_eq!(rh.decode_and_step(&[0x66, 0x0f, 0xef, 0xc0]), Ok(()));
    let after_self_sse = rh.get_ymm_pub(0);
    assert_eq!(&after_self_sse[..16], &[0u8; 16]);
    assert_eq!(&after_self_sse[16..], &init0[16..]);

    // 2. VEX 128-bit (`L=0`) instructions MUST unconditionally zero YMM_dst[255:128]!
    let vex128_cases: &[(&str, &[u8])] = &[
        ("vpxor xmm0, xmm1, xmm1", &[0xc5, 0xf1, 0xef, 0xc1]),
        ("vpaddd xmm0, xmm1, xmm1", &[0xc5, 0xf1, 0xfe, 0xc1]),
        ("vmovdqu xmm0, xmm1", &[0xc5, 0xfa, 0x6f, 0xc1]),
        ("vmovdqa xmm0, xmm1", &[0xc5, 0xf9, 0x6f, 0xc1]),
        ("vmovd xmm0, eax", &[0xc5, 0xf9, 0x6e, 0xc0]),
        ("vmovq xmm0, rax", &[0xc4, 0xe1, 0xf9, 0x6e, 0xc0]),
        ("vpbroadcastd xmm0, xmm1", &[0xc4, 0xe2, 0x79, 0x58, 0xc1]),
        ("vpsllq xmm0, xmm1, 1", &[0xc5, 0xf9, 0x73, 0xf1, 0x01]),
        ("vpshufd xmm0, xmm1, 0xe4", &[0xc5, 0xf9, 0x70, 0xc1, 0xe4]),
        (
            "vextracti128 xmm0, ymm1, 1",
            &[0xc4, 0xe3, 0x7d, 0x39, 0xc8, 0x01],
        ),
        (
            "vpclmulqdq xmm0, xmm1, xmm1, 0",
            &[0xc4, 0xe3, 0x71, 0x44, 0xc1, 0x00],
        ),
        ("vaesenc xmm0, xmm1, xmm1", &[0xc4, 0xe2, 0x71, 0xdc, 0xc1]),
        (
            "vaesenclast xmm0, xmm1, xmm1",
            &[0xc4, 0xe2, 0x71, 0xdd, 0xc1],
        ),
        (
            "vaeskeygenassist xmm0, xmm1, 1",
            &[0xc4, 0xe3, 0x79, 0xdf, 0xc1, 0x01],
        ),
    ];
    for &(name, bytes) in vex128_cases {
        rh.set_ymm_pub(0, init0);
        rh.set_ymm_pub(1, init1);
        rh.set_reg_pub(0, 0x1122_3344_5566_7788);
        assert_eq!(rh.decode_and_step(bytes), Ok(()), "failed executing {name}");
        let out = rh.get_ymm_pub(0);
        assert_eq!(
            &out[16..],
            &[0u8; 16],
            "VEX 128-bit `{name}` must zero YMM_dst[255:128]"
        );
    }

    // 3. `vzeroupper` zeroes upper 128 bits of ALL 16 YMMs while preserving lower 128 bits;
    //    `vzeroall` zeroes all 512 bytes.
    for r in 0..16 {
        rh.set_ymm_pub(r, init0);
    }
    assert_eq!(rh.decode_and_step(&[0xc5, 0xf8, 0x77]), Ok(())); // vzeroupper
    for r in 0..16 {
        let v = rh.get_ymm_pub(r);
        assert_eq!(&v[..16], &init0[..16]);
        assert_eq!(&v[16..], &[0u8; 16]);
    }
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfc, 0x77]), Ok(())); // vzeroall
    for r in 0..16 {
        assert_eq!(rh.get_ymm_pub(r), [0u8; 32]);
    }
}

#[test]
fn simd_shifts_saturate_and_in_lane_byte_shifts() {
    let mut rh = RelHarness::new();
    let mut src = [0u8; 32];
    for (i, slot) in src.iter_mut().enumerate() {
        *slot = (i as u8) + 1; // 1..=32
    }

    // --- 1. VPSRLQ / VPSLLQ with imm >= 64 (64, 65, 255) -> ZEROES entire lane (NO mod-64!) ---
    for &imm in &[64u8, 65u8, 128u8, 255u8] {
        // `c5 fd 73 d1 imm` = vpsrlq ymm0, ymm1, imm
        rh.set_ymm_pub(1, src);
        assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xd1, imm]), Ok(()));
        assert_eq!(
            rh.get_ymm_pub(0),
            [0u8; 32],
            "vpsrlq imm={imm} must zero entire lane (no mod-64)"
        );
        // `c5 fd 73 f1 imm` = vpsllq ymm0, ymm1, imm
        assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xf1, imm]), Ok(()));
        assert_eq!(
            rh.get_ymm_pub(0),
            [0u8; 32],
            "vpsllq imm={imm} must zero entire lane (no mod-64)"
        );
    }
    // Contrast: imm = 63 keeps bit 63 (vpsrlq) / bit 0 (vpsllq)
    let mut msb_lsb = [0u8; 32];
    msb_lsb[0] = 0x01;
    msb_lsb[7] = 0x80;
    rh.set_ymm_pub(1, msb_lsb);
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xd1, 63]), Ok(()));
    assert_eq!(rh.get_ymm_pub(0)[0], 0x01);
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xf1, 63]), Ok(()));
    assert_eq!(rh.get_ymm_pub(0)[7], 0x80);

    // --- 2. VPSRLW/VPSLLW (>=16 -> 0), VPSRLD/VPSLLD (>=32 -> 0), VPSRAW (>=16 -> sign), VPSRAD (>=32 -> sign) ---
    assert_eq!(
        eval_simd_shift_imm_exec(SimdShiftImmOp::Vpsrlw, &src, 16, true),
        [0u8; 32]
    );
    assert_eq!(
        eval_simd_shift_imm_exec(SimdShiftImmOp::Vpsllw, &src, 16, true),
        [0u8; 32]
    );
    assert_eq!(
        eval_simd_shift_imm_exec(SimdShiftImmOp::Vpsrld, &src, 32, true),
        [0u8; 32]
    );
    assert_eq!(
        eval_simd_shift_imm_exec(SimdShiftImmOp::Vpslld, &src, 32, true),
        [0u8; 32]
    );
    let mut signed_w = [0u8; 32];
    signed_w[1] = 0x80; // word 0 = -32768
    signed_w[3] = 0x7f; // word 1 = +32767
    let raw_out = eval_simd_shift_imm_exec(SimdShiftImmOp::Vpsraw, &signed_w, 200, true);
    assert_eq!(&raw_out[0..4], &[0xff, 0xff, 0x00, 0x00]);
    let mut signed_d = [0u8; 32];
    signed_d[3] = 0x80; // dword 0 < 0
    signed_d[7] = 0x7f; // dword 1 >= 0
    let rad_out = eval_simd_shift_imm_exec(SimdShiftImmOp::Vpsrad, &signed_d, 200, true);
    assert_eq!(&rad_out[0..8], &[0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0]);

    // --- 3. VPSRLDQ / VPSLLDQ: imm >= 16 zeroes lane, L=1 operates strictly IN-LANE! ---
    rh.set_ymm_pub(1, src);
    // `c5 fd 73 d9 10` = vpsrldq ymm0, ymm1, 16 -> all zeroes!
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xd9, 16]), Ok(()));
    assert_eq!(rh.get_ymm_pub(0), [0u8; 32]);
    // `c5 fd 73 f9 ff` = vpslldq ymm0, ymm1, 255 -> all zeroes!
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xf9, 255]), Ok(()));
    assert_eq!(rh.get_ymm_pub(0), [0u8; 32]);

    // `vpsrldq ymm0, ymm1, 1`: byte 15 MUST be 0 (NOT byte 16!), byte 31 MUST be 0!
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xd9, 1]), Ok(()));
    let out_r = rh.get_ymm_pub(0);
    assert_eq!(out_r[0], 2);
    assert_eq!(out_r[14], 16);
    assert_eq!(
        out_r[15], 0,
        "vpsrldq L=1 must NOT cross 128-bit lane boundary"
    );
    assert_eq!(out_r[16], 18);
    assert_eq!(out_r[30], 32);
    assert_eq!(out_r[31], 0);

    // `vpslldq ymm0, ymm1, 1`: byte 0 MUST be 0, byte 16 MUST be 0 (NOT byte 15!)
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x73, 0xf9, 1]), Ok(()));
    let out_l = rh.get_ymm_pub(0);
    assert_eq!(out_l[0], 0);
    assert_eq!(out_l[1], 1);
    assert_eq!(out_l[15], 15);
    assert_eq!(
        out_l[16], 0,
        "vpslldq L=1 must NOT cross 128-bit lane boundary"
    );
    assert_eq!(out_l[17], 17);
    assert_eq!(out_l[31], 31);
}

#[test]
fn simd_pshufb_permq_pshufd_unpck_insert_extract_blend_alignr_and_vmovdqa_corners() {
    let mut rh = RelHarness::new();
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    for i in 0..32 {
        a[i] = (i as u8) + 0x10; // lane0: 0x10..0x1f, lane1: 0x20..0x2f
        b[i] = (i as u8) + 0x80; // lane0: 0x80..0x8f, lane1: 0x90..0x9f
    }

    // --- 1. VPSHUFB: bit 7 zeroes byte, bits [6:4] ignored, L=1 strictly IN-LANE! ---
    let mut ctrl = [0u8; 32];
    ctrl[0] = 0x80; // bit 7 -> 0
    ctrl[1] = 0xff; // bit 7 -> 0
    ctrl[2] = 0x73; // bit 7=0, low nibble=3 -> a[3] = 0x13
    ctrl[15] = 0x00; // a[0] = 0x10
    ctrl[16] = 0x03; // lane 1: a[16 + 3] = 0x23 (NOT a[3]!)
    ctrl[17] = 0x8f; // bit 7 -> 0
    ctrl[31] = 0x5f; // lane 1: low nibble=15 -> a[31] = 0x2f
    rh.set_ymm_pub(1, a);
    rh.set_ymm_pub(2, ctrl);
    // `c4 e2 75 00 c2` = vpshufb ymm0, ymm1, ymm2
    assert_eq!(rh.decode_and_step(&[0xc4, 0xe2, 0x75, 0x00, 0xc2]), Ok(()));
    let shufb = rh.get_ymm_pub(0);
    assert_eq!(shufb[0], 0);
    assert_eq!(shufb[1], 0);
    assert_eq!(shufb[2], a[3]);
    assert_eq!(shufb[15], a[0]);
    assert_eq!(
        shufb[16], a[19],
        "vpshufb L=1 must operate within each 128-bit lane"
    );
    assert_eq!(shufb[17], 0);
    assert_eq!(shufb[31], a[31]);

    // --- 2. VPERMQ (L=1, W=1, cross-lane!) vs VPSHUFD (L=1, IN-LANE!) ---
    rh.set_ymm_pub(1, a);
    // `c4 e3 fd 00 c1 1b` = vpermq ymm0, ymm1, 0x1b (qwords [3, 2, 1, 0])
    assert_eq!(
        rh.decode_and_step(&[0xc4, 0xe3, 0xfd, 0x00, 0xc1, 0x1b]),
        Ok(())
    );
    let permq = rh.get_ymm_pub(0);
    assert_eq!(&permq[0..8], &a[24..32]);
    assert_eq!(&permq[8..16], &a[16..24]);
    assert_eq!(&permq[16..24], &a[8..16]);
    assert_eq!(&permq[24..32], &a[0..8]);

    // `c5 fd 70 c1 1b` = vpshufd ymm0, ymm1, 0x1b (reverses dwords WITHIN each 128-bit lane!)
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x70, 0xc1, 0x1b]), Ok(()));
    let shufd = rh.get_ymm_pub(0);
    assert_eq!(&shufd[0..4], &a[12..16]);
    assert_eq!(&shufd[12..16], &a[0..4]);
    assert_eq!(&shufd[16..20], &a[28..32]);
    assert_eq!(&shufd[28..32], &a[16..20]);

    // `c5 ff 70 c1 1b` = vpshuflw ymm0, ymm1, 0x1b (in-lane low 64 bits shuffled, high 64 bits untouched)
    assert_eq!(rh.decode_and_step(&[0xc5, 0xff, 0x70, 0xc1, 0x1b]), Ok(()));
    let shuflw = rh.get_ymm_pub(0);
    assert_eq!(&shuflw[0..2], &a[6..8]);
    assert_eq!(&shuflw[8..16], &a[8..16]);
    assert_eq!(&shuflw[16..18], &a[22..24]);
    assert_eq!(&shuflw[24..32], &a[24..32]);

    // `c5 fe 70 c1 1b` = vpshufhw ymm0, ymm1, 0x1b (in-lane high 64 bits shuffled, low 64 bits untouched)
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfe, 0x70, 0xc1, 0x1b]), Ok(()));
    let shufhw = rh.get_ymm_pub(0);
    assert_eq!(&shufhw[0..8], &a[0..8]);
    assert_eq!(&shufhw[8..10], &a[14..16]);
    assert_eq!(&shufhw[16..24], &a[16..24]);
    assert_eq!(&shufhw[24..26], &a[30..32]);

    // `c4 e2 75 36 c2` = vpermd ymm0, ymm1, ymm2 (cross-lane 32-bit dword permute, masks index & 7!)
    let mut perm_idx = [0u8; 32];
    for d in 0..8usize {
        // Store `(7 - d) | 0xffff_fff8` to verify upper 29 bits of each index dword are ignored!
        let idx_val: u32 = ((7 - d) as u32) | 0xdead_be00;
        perm_idx[d * 4..d * 4 + 4].copy_from_slice(&idx_val.to_le_bytes());
    }
    rh.set_ymm_pub(1, perm_idx);
    rh.set_ymm_pub(2, b);
    assert_eq!(rh.decode_and_step(&[0xc4, 0xe2, 0x75, 0x36, 0xc2]), Ok(()));
    let permd = rh.get_ymm_pub(0);
    for d in 0..8usize {
        let src_d = 7 - d;
        assert_eq!(&permd[d * 4..d * 4 + 4], &b[src_d * 4..src_d * 4 + 4]);
    }
    rh.set_ymm_pub(1, a);

    // --- 3. VPUNPCKLQDQ / VPUNPCKHQDQ (L=1 strictly IN-LANE!) ---
    rh.set_ymm_pub(1, a);
    rh.set_ymm_pub(2, b);
    // `c5 f5 6c c2` = vpunpcklqdq ymm0, ymm1, ymm2
    assert_eq!(rh.decode_and_step(&[0xc5, 0xf5, 0x6c, 0xc2]), Ok(()));
    let lqdq = rh.get_ymm_pub(0);
    assert_eq!(&lqdq[0..8], &a[0..8]);
    assert_eq!(&lqdq[8..16], &b[0..8]);
    assert_eq!(&lqdq[16..24], &a[16..24]);
    assert_eq!(&lqdq[24..32], &b[16..24]);
    // `c5 f5 6d c2` = vpunpckhqdq ymm0, ymm1, ymm2
    assert_eq!(rh.decode_and_step(&[0xc5, 0xf5, 0x6d, 0xc2]), Ok(()));
    let hqdq = rh.get_ymm_pub(0);
    assert_eq!(&hqdq[0..8], &a[8..16]);
    assert_eq!(&hqdq[8..16], &b[8..16]);
    assert_eq!(&hqdq[16..24], &a[24..32]);
    assert_eq!(&hqdq[24..32], &b[24..32]);

    // --- 4. VINSERTI128 & VEXTRACTI128: ONLY `imm8 & 1` is inspected (bits [7:1] ignored!) ---
    rh.set_ymm_pub(1, a);
    rh.set_ymm_pub(2, b);
    // `vinserti128 ymm0, ymm1, xmm2, 0xfe` (bit0=0 -> replaces low 128, preserves a[16..32])
    assert_eq!(
        rh.decode_and_step(&[0xc4, 0xe3, 0x75, 0x38, 0xc2, 0xfe]),
        Ok(())
    );
    let ins_lo = rh.get_ymm_pub(0);
    assert_eq!(&ins_lo[0..16], &b[0..16]);
    assert_eq!(&ins_lo[16..32], &a[16..32]);
    // `vinserti128 ymm0, ymm1, xmm2, 0xff` (bit0=1 -> replaces high 128 with b[0..16], preserves a[0..16])
    assert_eq!(
        rh.decode_and_step(&[0xc4, 0xe3, 0x75, 0x38, 0xc2, 0xff]),
        Ok(())
    );
    let ins_hi = rh.get_ymm_pub(0);
    assert_eq!(&ins_hi[0..16], &a[0..16]);
    assert_eq!(&ins_hi[16..32], &b[0..16]);

    // `vextracti128 xmm0, ymm1, 0xfe` (bit0=0 -> low 128 + zeroes upper 128)
    rh.set_ymm_pub(0, b);
    assert_eq!(
        rh.decode_and_step(&[0xc4, 0xe3, 0x7d, 0x39, 0xc8, 0xfe]),
        Ok(())
    );
    let ext_lo = rh.get_ymm_pub(0);
    assert_eq!(&ext_lo[0..16], &a[0..16]);
    assert_eq!(&ext_lo[16..32], &[0u8; 16]);
    // `vextracti128 xmm0, ymm1, 0xff` (bit0=1 -> high 128 + zeroes upper 128)
    rh.set_ymm_pub(0, b);
    assert_eq!(
        rh.decode_and_step(&[0xc4, 0xe3, 0x7d, 0x39, 0xc8, 0xff]),
        Ok(())
    );
    let ext_hi = rh.get_ymm_pub(0);
    assert_eq!(&ext_hi[0..16], &a[16..32]);
    assert_eq!(&ext_hi[16..32], &[0u8; 16]);
    // `vextracti128 [rax], ymm1, 0xff` (memory store writes high 128-bit lane, ignoring bits [7:1])
    rh.set_reg_pub(0, ARENA_BASE + 128);
    assert_eq!(
        rh.decode_and_step(&[0xc4, 0xe3, 0x7d, 0x39, 0x08, 0xff]),
        Ok(())
    );
    assert_eq!(rh.get_arena_bytes::<16>(128), a[16..32]);

    // --- 5. VPERM2I128 (bits 2/6 ignored, bits 3/7 zero), VPBLENDD vs VPBLENDW, VPALIGNR ---
    // VPERM2I128: imm=0x84 (low sel=0x4 -> bit2 ignored -> a[0..16]; high sel=0x8 -> zero!)
    let p2 = eval_simd_bin_imm_exec(SimdBinImmOp::Vperm2i128, &a, &b, 0x84, true);
    assert_eq!(&p2[0..16], &a[0..16]);
    assert_eq!(&p2[16..32], &[0u8; 16]);
    // VPBLENDD 256-bit uses all 8 bits independently (0xa5 = 0b1010_0101)
    let bd = eval_simd_bin_imm_exec(SimdBinImmOp::Vpblendd, &a, &b, 0xa5, true);
    for d in 0..8 {
        let exp = if ((0xa5 >> d) & 1) != 0 {
            &b[d * 4..d * 4 + 4]
        } else {
            &a[d * 4..d * 4 + 4]
        };
        assert_eq!(&bd[d * 4..d * 4 + 4], exp);
    }
    // VPBLENDW 256-bit repeats the SAME 8 bits in BOTH 128-bit lanes
    let bw = eval_simd_bin_imm_exec(SimdBinImmOp::Vpblendw, &a, &b, 0x05, true);
    for lane in [0usize, 16usize] {
        for w in 0..8 {
            let off = lane + w * 2;
            let exp = if ((0x05 >> w) & 1) != 0 {
                &b[off..off + 2]
            } else {
                &a[off..off + 2]
            };
            assert_eq!(&bw[off..off + 2], exp);
        }
    }
    // VPALIGNR L=1: imm=16 picks `a` per lane, imm=32 zeroes all!
    assert_eq!(
        eval_simd_bin_imm_exec(SimdBinImmOp::Vpalignr, &a, &b, 16, true),
        a
    );
    assert_eq!(
        eval_simd_bin_imm_exec(SimdBinImmOp::Vpalignr, &a, &b, 32, true),
        [0u8; 32]
    );

    // --- 6. VMOVDQA alignment check (#GP(0) on unaligned) vs VMOVDQU (unaligned OK) ---
    rh.set_arena_bytes(0, &a);
    rh.set_arena_bytes(32, &b);
    // Aligned 32B load (`c5 fd 6f 00` = vmovdqa ymm0, [rax]) succeeds
    rh.set_reg_pub(0, ARENA_BASE);
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfd, 0x6f, 0x00]), Ok(()));
    assert_eq!(rh.get_ymm_pub(0), a);
    // 16B-aligned but NOT 32B-aligned (`ARENA_BASE + 16`): VMOVDQA ymm fails, VMOVDQA xmm succeeds, VMOVDQU ymm succeeds!
    rh.set_reg_pub(0, ARENA_BASE + 16);
    assert!(rh.decode_and_step(&[0xc5, 0xfd, 0x6f, 0x00]).is_err()); // vmovdqa ymm0, [rax] -> #GP
    assert_eq!(rh.decode_and_step(&[0xc5, 0xf9, 0x6f, 0x00]), Ok(())); // vmovdqa xmm0, [rax] -> OK
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfe, 0x6f, 0x00]), Ok(())); // vmovdqu ymm0, [rax] -> OK
    // Unaligned (`ARENA_BASE + 1`): VMOVDQA xmm fails, VMOVDQU xmm succeeds!
    rh.set_reg_pub(0, ARENA_BASE + 1);
    assert!(rh.decode_and_step(&[0xc5, 0xf9, 0x6f, 0x00]).is_err());
    assert_eq!(rh.decode_and_step(&[0xc5, 0xfa, 0x6f, 0x00]), Ok(()));
}

#[test]
fn simd_vpmuludq_vpclmulqdq_and_fips197_aes128_end_to_end_kat() {
    let mut rh = RelHarness::new();

    // --- 1. VPMULUDQ: even 32-bit unsigned dwords 0, 2 per 128-bit lane (odd dwords IGNORED!) ---
    let mut ma = [0u8; 32];
    let mut mb = [0u8; 32];
    // qword 0: 0xffff_ffff * 0xffff_ffff = 0xffff_fffe_0000_0001 (odd dword = 0xdead_beef ignored!)
    ma[0..4].copy_from_slice(&0xffff_ffffu32.to_le_bytes());
    ma[4..8].copy_from_slice(&0xdead_beefu32.to_le_bytes());
    mb[0..4].copy_from_slice(&0xffff_ffffu32.to_le_bytes());
    mb[4..8].copy_from_slice(&0xcafe_babeu32.to_le_bytes());
    // qword 1: 0x8000_0000 * 3 = 0x0000_0001_8000_0000 (unsigned, NOT signed!)
    ma[8..12].copy_from_slice(&0x8000_0000u32.to_le_bytes());
    mb[8..12].copy_from_slice(&3u32.to_le_bytes());
    // qword 2 (lane 1): 7 * 11 = 77
    ma[16..20].copy_from_slice(&7u32.to_le_bytes());
    mb[16..20].copy_from_slice(&11u32.to_le_bytes());
    // qword 3 (lane 1): 0x1234_5678 * 0x9abc_def0
    ma[24..28].copy_from_slice(&0x1234_5678u32.to_le_bytes());
    mb[24..28].copy_from_slice(&0x9abc_def0u32.to_le_bytes());

    rh.set_ymm_pub(1, ma);
    rh.set_ymm_pub(2, mb);
    // `c5 f5 f4 c2` = vpmuludq ymm0, ymm1, ymm2
    assert_eq!(rh.decode_and_step(&[0xc5, 0xf5, 0xf4, 0xc2]), Ok(()));
    let mul_out = rh.get_ymm_pub(0);
    assert_eq!(
        u64::from_le_bytes(mul_out[0..8].try_into().unwrap()),
        0xffff_fffe_0000_0001
    );
    assert_eq!(
        u64::from_le_bytes(mul_out[8..16].try_into().unwrap()),
        0x0000_0001_8000_0000
    );
    assert_eq!(u64::from_le_bytes(mul_out[16..24].try_into().unwrap()), 77);
    assert_eq!(
        u64::from_le_bytes(mul_out[24..32].try_into().unwrap()),
        0x1234_5678u64 * 0x9abc_def0u64
    );

    // VPMULHW (-32768 * -32768 -> high 16 = 0x4000) & VPMULHUW (0xffff * 0xffff -> 0xfffe)
    let mut wa = [0u8; 32];
    let mut wb = [0u8; 32];
    wa[0..2].copy_from_slice(&0x8000u16.to_le_bytes());
    wb[0..2].copy_from_slice(&0x8000u16.to_le_bytes());
    wa[2..4].copy_from_slice(&0xffffu16.to_le_bytes());
    wb[2..4].copy_from_slice(&0xffffu16.to_le_bytes());
    let hw = eval_simd_bin_exec(SimdAluOp::Vpmulhw, &wa, &wb, false);
    assert_eq!(u16::from_le_bytes([hw[0], hw[1]]), 0x4000);
    assert_eq!(u16::from_le_bytes([hw[2], hw[3]]), 0x0000); // (-1)*(-1) = 1 -> hi=0
    let huw = eval_simd_bin_exec(SimdAluOp::Vpmulhuw, &wa, &wb, false);
    assert_eq!(u16::from_le_bytes([huw[2], huw[3]]), 0xfffe);

    // --- 2. VPCLMULQDQ: bits [3:1] and [7:5] of imm8 ignored; exact GF(2)[x] carryless product ---
    let mut pa = [0u8; 32];
    let mut pb = [0u8; 32];
    pa[0..8].copy_from_slice(&0x8000_0000_0000_0000u64.to_le_bytes());
    pa[8..16].copy_from_slice(&0x0123_4567_89ab_cdefu64.to_le_bytes());
    pb[0..8].copy_from_slice(&0x8000_0000_0000_0000u64.to_le_bytes());
    pb[8..16].copy_from_slice(&0xfedc_ba98_7654_3210u64.to_le_bytes());
    rh.set_ymm_pub(1, pa);
    rh.set_ymm_pub(2, pb);

    // High-bit product: x^63 * x^63 = x^126 -> lo = 0, hi = 0x4000_0000_0000_0000
    // Test BOTH imm=0x00 AND imm=0xee (bits [3:1]=111, [7:5]=111 ignored!)
    for &imm in &[0x00u8, 0xeeu8] {
        assert_eq!(
            rh.decode_and_step(&[0xc4, 0xe3, 0x71, 0x44, 0xc2, imm]),
            Ok(())
        );
        let r = rh.get_ymm_pub(0);
        assert_eq!(u64::from_le_bytes(r[0..8].try_into().unwrap()), 0);
        assert_eq!(
            u64::from_le_bytes(r[8..16].try_into().unwrap()),
            0x4000_0000_0000_0000
        );
        assert_eq!(&r[16..32], &[0u8; 16]);
    }
    // Check imm=0x11 == imm=0xff matches clmul64(pa_hi, pb_hi)
    let (exp_lo, exp_hi) = clmul64(0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210);
    for &imm in &[0x11u8, 0xffu8] {
        assert_eq!(
            rh.decode_and_step(&[0xc4, 0xe3, 0x71, 0x44, 0xc2, imm]),
            Ok(())
        );
        let r = rh.get_ymm_pub(0);
        assert_eq!(u64::from_le_bytes(r[0..8].try_into().unwrap()), exp_lo);
        assert_eq!(u64::from_le_bytes(r[8..16].try_into().unwrap()), exp_hi);
    }
    // GF(2)[x] distributivity check: clmul(a ^ b, c) == clmul(a, c) ^ clmul(b, c)
    let (ac_l, ac_h) = clmul64(0x1357_9bdf_2468_ace0, 0xdead_beef_cafe_babe);
    let (bc_l, bc_h) = clmul64(0x0fed_cba9_8765_4321, 0xdead_beef_cafe_babe);
    let (abc_l, abc_h) = clmul64(
        0x1357_9bdf_2468_ace0 ^ 0x0fed_cba9_8765_4321,
        0xdead_beef_cafe_babe,
    );
    assert_eq!((abc_l, abc_h), (ac_l ^ bc_l, ac_h ^ bc_h));

    // --- 3. FIPS-197 Appendix B AES-128 End-to-End Known-Answer Test via decoded VEX AES-NI ---
    // Verify FIPS-197 S-box spot checks
    assert_eq!(aes_sbox(0x00), 0x63);
    assert_eq!(aes_sbox(0x53), 0xed);
    assert_eq!(aes_sbox(0xff), 0x16);

    let key: [u8; 16] = [
        0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f,
        0x3c,
    ];
    let pt: [u8; 16] = [
        0x32, 0x43, 0xf6, 0xa8, 0x88, 0x5a, 0x30, 0x8d, 0x31, 0x31, 0x98, 0xa2, 0xe0, 0x37, 0x07,
        0x34,
    ];
    let expected_ct: [u8; 16] = [
        0x39, 0x25, 0x84, 0x1d, 0x02, 0xdc, 0x09, 0xfb, 0xdc, 0x11, 0x85, 0x97, 0x19, 0x6a, 0x0b,
        0x32,
    ];

    let mut st32 = [0u8; 32];
    let mut rk32 = [0u8; 32];
    st32[..16].copy_from_slice(&pt);
    rk32[..16].copy_from_slice(&key);
    rh.set_ymm_pub(0, st32); // xmm0 = state
    rh.set_ymm_pub(1, rk32); // xmm1 = round key (updated in place)

    // Initial AddRoundKey: `vpxor xmm0, xmm0, xmm1` (`c5 f9 ef c1`)
    assert_eq!(rh.decode_and_step(&[0xc5, 0xf9, 0xef, 0xc1]), Ok(()));

    let rcons: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];
    for (round_idx, &rcon) in rcons.iter().enumerate() {
        // Key schedule round using Intel AES-NI sequence on xmm1 (rk), xmm2 (tmp), xmm3 (sh):
        // vaeskeygenassist xmm2, xmm1, rcon  (`c4 e3 79 df d1 rcon`)
        assert_eq!(
            rh.decode_and_step(&[0xc4, 0xe3, 0x79, 0xdf, 0xd1, rcon]),
            Ok(())
        );
        // vpshufd xmm2, xmm2, 0xff           (`c5 f9 70 d2 ff`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xf9, 0x70, 0xd2, 0xff]), Ok(()));
        // vpslldq xmm3, xmm1, 4              (`c5 e1 73 f9 04`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xe1, 0x73, 0xf9, 0x04]), Ok(()));
        // vpxor xmm1, xmm1, xmm3             (`c5 f1 ef cb`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xf1, 0xef, 0xcb]), Ok(()));
        // vpslldq xmm3, xmm1, 4              (`c5 e1 73 f9 04`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xe1, 0x73, 0xf9, 0x04]), Ok(()));
        // vpxor xmm1, xmm1, xmm3             (`c5 f1 ef cb`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xf1, 0xef, 0xcb]), Ok(()));
        // vpslldq xmm3, xmm1, 4              (`c5 e1 73 f9 04`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xe1, 0x73, 0xf9, 0x04]), Ok(()));
        // vpxor xmm1, xmm1, xmm3             (`c5 f1 ef cb`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xf1, 0xef, 0xcb]), Ok(()));
        // vpxor xmm1, xmm1, xmm2             (`c5 f1 ef ca`)
        assert_eq!(rh.decode_and_step(&[0xc5, 0xf1, 0xef, 0xca]), Ok(()));

        if round_idx < 9 {
            // vaesenc xmm0, xmm0, xmm1       (`c4 e2 79 dc c1`)
            assert_eq!(rh.decode_and_step(&[0xc4, 0xe2, 0x79, 0xdc, 0xc1]), Ok(()));
        } else {
            // vaesenclast xmm0, xmm0, xmm1   (`c4 e2 79 dd c1`)
            assert_eq!(rh.decode_and_step(&[0xc4, 0xe2, 0x79, 0xdd, 0xc1]), Ok(()));
        }
    }

    let ct_out = rh.get_ymm_pub(0);
    assert_eq!(
        &ct_out[..16],
        &expected_ct,
        "FIPS-197 Appendix B AES-128 KAT mismatch!"
    );
    assert_eq!(&ct_out[16..], &[0u8; 16]);

    // Verify unused imports / direct SimdInst types remain exercised
    let _ = (
        MulForm::OneOp {
            src: RegOrMem::Reg(0),
        },
        ShiftOp::Rol,
        ShiftCount::Imm(1),
        SimdElemWidth::D32,
        SimdShuffleImmOp::Vpermq,
        SimdInst::Vzeroupper,
    );
}
