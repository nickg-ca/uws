use crate::concrete::verifier::{
    CachedCallSite, CalleeContract, MemLayout, NamedReleaseSpec, RelCpu,
    init_ms_x64_nonvolatile_params, verify_function_ct_direct, verify_function_ct_with_contracts,
    verify_function_ct_with_release, word_from_public_exec, write_mem_rel_exec, write_reg_rel_exec,
};
use crate::isa::model::{CtViolation, CtViolationKind, RelFlags, SecBit, SecByte, SecWord, Width};

use super::{ARENA_BASE, CODE_BASE, RDATA_BASE, SENTINEL_RIP, STACK_BASE};

fn run_snippet<F>(code: &[u8], customize: F) -> Result<(), CtViolation>
where
    F: FnOnce(&mut RelCpu),
{
    let rdata = [0x5au8; 256];
    let stack_perm = [3u8; 4096];
    let arena_perm = [3u8; 4096];
    let mut stack = [SecByte::Secret; 4096];
    let mut arena = [SecByte::Secret; 4096];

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
    assert!(cfg.check_wf(stack.len(), arena.len()));

    let entry_rsp = STACK_BASE + 4000;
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
    // Default MS x64 args: rcx = Secret, rdx = Public(ARENA_BASE), r8 = Secret, r9 = Public(ARENA_BASE + 256)
    write_reg_rel_exec(
        &mut cpu.regs,
        2,
        Width::W64,
        true,
        word_from_public_exec(ARENA_BASE),
    );
    write_reg_rel_exec(
        &mut cpu.regs,
        9,
        Width::W64,
        true,
        word_from_public_exec(ARENA_BASE + 256),
    );
    customize(&mut cpu);

    let snap = cpu;
    assert!(write_mem_rel_exec(
        &snap,
        &cfg,
        &mut stack,
        &mut arena,
        entry_rsp,
        Width::W64,
        word_from_public_exec(SENTINEL_RIP),
    ));

    verify_function_ct_direct(
        &mut cpu,
        &cfg,
        &mut stack,
        &mut arena,
        code,
        CODE_BASE,
        entry_rsp,
        SENTINEL_RIP,
        10_000,
    )
}

// ============================================================================
// Positive Constant-Time Machine-Code Tests
// ============================================================================

#[test]
fn accepts_branchless_cmov_and_alu_on_secret() {
    // test ecx, ecx; mov eax, 0x2a; mov r10d, 0x99; cmove eax, r10d; lfence; xor eax, ecx; shl eax, 3; ret
    let code: &[u8] = &[
        0x85, 0xc9, // test ecx, ecx
        0xb8, 0x2a, 0x00, 0x00, 0x00, // mov eax, 0x2a
        0x41, 0xba, 0x99, 0x00, 0x00, 0x00, // mov r10d, 0x99
        0x41, 0x0f, 0x44, 0xc2, // cmove eax, r10d
        0x0f, 0xae, 0xe8, // lfence
        0x31, 0xc8, // xor eax, ecx
        0xc1, 0xe0, 0x03, // shl eax, 3
        0xc3, // ret
    ];
    assert_eq!(run_snippet(code, |_| {}), Ok(()));
}

#[test]
fn accepts_public_counted_loop_over_secret_memory() {
    // xor eax, eax          (2 bytes: 0..2)
    // mov ecx, 16           (5 bytes: 2..7)
    // .loop (offset 7):
    //   xor al, [rdx]       (2 bytes: 7..9)
    //   add rdx, 1          (4 bytes: 9..13)
    //   sub ecx, 1          (3 bytes: 13..16)
    //   jne .loop (-11)     (2 bytes: 16..18 -> target 7)
    // ret                   (1 byte:  18..19)
    let code: &[u8] = &[
        0x31, 0xc0, // xor eax, eax
        0xb9, 0x10, 0x00, 0x00, 0x00, // mov ecx, 16
        0x32, 0x02, // xor al, [rdx]
        0x48, 0x83, 0xc2, 0x01, // add rdx, 1
        0x83, 0xe9, 0x01, // sub ecx, 1
        0x75, 0xf5, // jne -11
        0xc3, // ret
    ];
    assert_eq!(run_snippet(code, |_| {}), Ok(()));
}

#[test]
fn accepts_lea_on_secret_and_callee_saved_preservation() {
    // push rbx; lea rbx, [rcx + r8*4 + 16]; mov [rdx], rbx; xor eax, eax; pop rbx; ret
    let code: &[u8] = &[
        0x53, // push rbx
        0x4a, 0x8d, 0x5c, 0x81, 0x10, // lea rbx, [rcx + r8*4 + 16]
        0x48, 0x89, 0x1a, // mov [rdx], rbx
        0x31, 0xc0, // xor eax, eax
        0x5b, // pop rbx
        0xc3, // ret
    ];
    assert_eq!(run_snippet(code, |_| {}), Ok(()));
}

#[test]
fn accepts_sandbox_verified_callee_contract_and_rejects_out_of_bounds_callee() {
    // Entry at +0x00:
    //   push rbx           (53)          -> 0..1
    //   push rsi           (56)          -> 1..2
    //   push rdi           (57)          -> 2..3
    //   mov rbx, rcx       (48 89 cb)    -> 3..6
    //   mov rsi, rdx       (48 89 d6)    -> 6..9
    //   mov rdi, r8        (4c 89 c7)    -> 9..12
    //   call 0x30          (e8 1f 00 00 00) -> 12..17 (17 + 0x1f = 48 = 0x30)
    //   mov rcx, rbx       (48 89 d9)    -> 17..20
    //   mov rdx, rsi       (48 89 f2)    -> 20..23
    //   mov r8, rdi        (49 89 f8)    -> 23..26
    //   call 0x30          (e8 11 00 00 00) -> 26..31 (31 + 0x11 = 48 = 0x30)
    //   pop rdi            (5f)          -> 31..32
    //   pop rsi            (5e)          -> 32..33
    //   pop rbx            (5b)          -> 33..34
    //   ret                (c3)          -> 34..35
    let mut code = [0x90u8; 80];
    let caller: &[u8] = &[
        0x53, // push rbx
        0x56, // push rsi
        0x57, // push rdi
        0x48, 0x89, 0xcb, // mov rbx, rcx
        0x48, 0x89, 0xd6, // mov rsi, rdx
        0x4c, 0x89, 0xc7, // mov rdi, r8
        0xe8, 0x1f, 0x00, 0x00, 0x00, // call 0x30
        0x48, 0x89, 0xd9, // mov rcx, rbx
        0x48, 0x89, 0xf2, // mov rdx, rsi
        0x49, 0x89, 0xf8, // mov r8, rdi
        0xe8, 0x11, 0x00, 0x00, 0x00, // call 0x30
        0x5f, // pop rdi
        0x5e, // pop rsi
        0x5b, // pop rbx
        0xc3, // ret
    ];
    let callee_ok: &[u8] = &[
        0x48, 0x8b, 0x02, // mov rax, [rdx]
        0x49, 0x33, 0x00, // xor rax, [r8]
        0x48, 0x89, 0x01, // mov [rcx], rax
        0xc3, // ret
    ];
    code[..caller.len()].copy_from_slice(caller);
    code[0x30..0x30 + callee_ok.len()].copy_from_slice(callee_ok);

    let rdata = [0u8; 64];
    let stack_perm = [3u8; 4096];
    let arena_perm = [3u8; 4096];
    let mut stack = [SecByte::Secret; 4096];
    let mut arena = [SecByte::Secret; 4096];
    let mut sbx_stack = [SecByte::Secret; 4096];
    let mut sbx_stack_perm = [0u8; 4096];
    let mut sbx_arena = [SecByte::Secret; 4096];
    let mut sbx_arena_perm = [0u8; 4096];
    let mut cache = [CachedCallSite::empty(); 8];
    let mut cache_len = 0usize;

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
    write_reg_rel_exec(
        &mut cpu.regs,
        8,
        Width::W64,
        true,
        word_from_public_exec(ARENA_BASE + 128),
    );
    let snap = cpu;
    assert!(write_mem_rel_exec(
        &snap,
        &cfg,
        &mut stack,
        &mut arena,
        entry_rsp,
        Width::W64,
        word_from_public_exec(SENTINEL_RIP),
    ));

    let contracts = [CalleeContract {
        entry_rip: CODE_BASE + 0x30,
        sret_len: 8,
        arg1_len: 8,
        arg2_len: 8,
        arg3_len: 0,
        stack_frame_bytes: 64,
        sub_max_steps: 1000,
    }];
    assert_eq!(
        verify_function_ct_with_contracts(
            &mut cpu,
            &cfg,
            &mut stack,
            &mut arena,
            &code,
            CODE_BASE,
            entry_rsp,
            SENTINEL_RIP,
            10_000,
            &contracts,
            &mut sbx_stack,
            &mut sbx_stack_perm,
            &mut sbx_arena,
            &mut sbx_arena_perm,
            &mut cache,
            &mut cache_len,
        ),
        Ok(())
    );
    assert_eq!(cache_len, 2);

    // Now make the callee write out-of-bounds `[rcx + 8]` (beyond `sret_len: 8`) — sandbox MUST reject!
    let callee_oob: &[u8] = &[
        0x48, 0x89, 0x41, 0x08, // mov [rcx + 8], rax
        0xc3,
    ];
    code[0x30..0x30 + callee_oob.len()].copy_from_slice(callee_oob);
    let mut cpu2 = snap;
    let mut cache_len2 = 0usize;
    let res = verify_function_ct_with_contracts(
        &mut cpu2,
        &cfg,
        &mut stack,
        &mut arena,
        &code,
        CODE_BASE,
        entry_rsp,
        SENTINEL_RIP,
        10_000,
        &contracts,
        &mut sbx_stack,
        &mut sbx_stack_perm,
        &mut sbx_arena,
        &mut sbx_arena_perm,
        &mut cache,
        &mut cache_len2,
    );
    assert_eq!(
        res,
        Err(CtViolation {
            rip: CODE_BASE + 0x30,
            kind: CtViolationKind::MemoryAccessViolation,
        })
    );
}

// ============================================================================
// Adversarial Negative Machine-Code Tests (Side-Channel & Trap Rejection)
// ============================================================================

#[test]
fn rejects_secret_conditional_branch_jcc() {
    // 1. Secret branch (`test cl, cl; jne +2; xor eax, eax; ret`)
    let code: &[u8] = &[
        0x84, 0xc9, // test cl, cl
        0x75, 0x02, // jne +2
        0x31, 0xc0, // xor eax, eax
        0xc3, // ret
    ];
    assert_eq!(
        run_snippet(code, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE + 2,
            kind: CtViolationKind::SecretBranch,
        })
    );
}

#[test]
fn rejects_llvm_pointer_cmov_cache_line_leak() {
    // 2. Classic LLVM `cmov`-selected pointer dereference (`test r8d, r8d; cmove rcx, rdx; mov eax, [rcx]; ret`)
    let code: &[u8] = &[
        0x45, 0x85, 0xc0, // test r8d, r8d (r8 is Secret)
        0x48, 0x0f, 0x44, 0xca, // cmove rcx, rdx
        0x8b, 0x01, // mov eax, [rcx]  <-- leaks which pointer cmove chose!
        0xc3, // ret
    ];
    let res = run_snippet(code, |cpu| {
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
    });
    assert_eq!(
        res,
        Err(CtViolation {
            rip: CODE_BASE + 7,
            kind: CtViolationKind::SecretMemoryAddress,
        })
    );
}

#[test]
fn rejects_secret_sbox_table_lookup() {
    // 3. Secret-indexed S-box table lookup (`movzx ecx, cl; mov al, [rdx + rcx]; ret`)
    let code: &[u8] = &[
        0x0f, 0xb6, 0xc9, // movzx ecx, cl (rcx is Secret)
        0x8a, 0x04, 0x0a, // mov al, [rdx + rcx]
        0xc3, // ret
    ];
    let res = run_snippet(code, |cpu| {
        write_reg_rel_exec(
            &mut cpu.regs,
            2,
            Width::W64,
            true,
            word_from_public_exec(RDATA_BASE),
        );
    });
    assert_eq!(
        res,
        Err(CtViolation {
            rip: CODE_BASE + 3,
            kind: CtViolationKind::SecretMemoryAddress,
        })
    );
}

#[test]
fn rejects_secret_dynamic_cl_shift() {
    // 4. Secret dynamic `%cl` shift count (`shr rdx, cl; ret`)
    let code: &[u8] = &[
        0x48, 0xd3, 0xea, // shr rdx, cl (cl is Secret)
        0xc3, // ret
    ];
    assert_eq!(
        run_snippet(code, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE,
            kind: CtViolationKind::SecretShiftCount,
        })
    );
}

#[test]
fn rejects_secret_div_instruction() {
    // 5. Variable-time hardware division on secret operand (`xor edx, edx; div rcx; ret`)
    let code: &[u8] = &[
        0x31, 0xd2, // xor edx, edx
        0x48, 0xf7, 0xf1, // div rcx (rcx is Secret)
        0xc3, // ret
    ];
    assert_eq!(
        run_snippet(code, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE + 2,
            kind: CtViolationKind::SecretOrFaultingDiv,
        })
    );
}

#[test]
fn rejects_trap_ud2_and_int3_instructions() {
    // 6a. `ud2` (0f 0b) must fail closed
    assert_eq!(
        run_snippet(&[0x0f, 0x0b], |_| {}),
        Err(CtViolation {
            rip: CODE_BASE,
            kind: CtViolationKind::DecodeOrTrapError,
        })
    );
    // 6b. `int3` (cc) must fail closed
    assert_eq!(
        run_snippet(&[0xcc], |_| {}),
        Err(CtViolation {
            rip: CODE_BASE,
            kind: CtViolationKind::DecodeOrTrapError,
        })
    );
}

#[test]
fn accepts_multi_prefix_alignment_nops_and_rejects_over_15_bytes() {
    // Canonical LLVM / Intel SDM 14-byte and 15-byte loop-alignment NOPs followed by ret
    let ok_code: &[u8] = &[
        0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66,
        0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc3,
    ];
    assert_eq!(run_snippet(ok_code, |_| {}), Ok(()));

    // 16-byte over-prefixed NOP exceeds x86_64 15-byte instruction limit -> must fail closed
    let too_long: &[u8] = &[
        0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00,
        0x00, 0xc3,
    ];
    assert_eq!(
        run_snippet(too_long, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE,
            kind: CtViolationKind::DecodeOrTrapError,
        })
    );
}

#[test]
fn rejects_ms_x64_nonvolatile_register_clobber() {
    // Clobbering callee-saved RBX without restoring it (`xor ebx, ebx; ret`) must fail ABI check!
    let code: &[u8] = &[
        0x31, 0xdb, // xor ebx, ebx
        0xc3, // ret
    ];
    assert_eq!(
        run_snippet(code, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE + 2,
            kind: CtViolationKind::AbiViolation,
        })
    );
    let _ = SecWord {
        bytes: [SecByte::Secret; 8],
    };
}

#[test]
fn rejects_simd_exit_without_ymm0_zero_vzeroupper_or_xmm6_preservation() {
    // 1. Positive: `vzeroall; ret` zeroes YMM0..15, wait — `vzeroall` clobbers XMM6..15!
    //    So `vzeroall; ret` MUST be rejected for clobbering MS x64 non-volatile XMM6..15[127:0]!
    let vzeroall_ret: &[u8] = &[0xc5, 0xfc, 0x77, 0xc3];
    assert_eq!(
        run_snippet(vzeroall_ret, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE + 3,
            kind: CtViolationKind::AbiViolation,
        })
    );

    // 2. Negative: `vpxor xmm0, xmm0, xmm0; ret` zeroes YMM0, leaves YMM6..15[255:128] Secret
    //    (missing `vzeroupper` / upper-half cleanup) -> must fail closed!
    let no_vzeroupper: &[u8] = &[0xc5, 0xf9, 0xef, 0xc0, 0xc3];
    assert_eq!(
        run_snippet(no_vzeroupper, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE + 4,
            kind: CtViolationKind::AbiViolation,
        })
    );

    // 3. Negative: `vzeroupper; ret` cleans YMM6..15[255:128] and YMM0..5[255:128],
    //    but leaves YMM0..5[127:0] unzeroed -> must fail closed!
    let no_ymm0_zero: &[u8] = &[0xc5, 0xf8, 0x77, 0xc3];
    assert_eq!(
        run_snippet(no_ymm0_zero, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE + 3,
            kind: CtViolationKind::AbiViolation,
        })
    );

    // 4. Negative: `vpxor xmm6, xmm6, xmm6; vzeroupper; ret` clobbers XMM6[127:0] -> must fail!
    let clobber_xmm6: &[u8] = &[0xc5, 0xc9, 0xef, 0xf6, 0xc5, 0xf8, 0x77, 0xc3];
    assert_eq!(
        run_snippet(clobber_xmm6, |_| {}),
        Err(CtViolation {
            rip: CODE_BASE + 7,
            kind: CtViolationKind::AbiViolation,
        })
    );

    // 5. Positive: zeroing YMM0..YMM5 (`vpxor ymm{r}, ymm{r}, ymm{r}`) + `vzeroupper; ret` passes!
    let clean_exit: &[u8] = &[
        0xc5, 0xfd, 0xef, 0xc0, // vpxor ymm0, ymm0, ymm0
        0xc5, 0xf5, 0xef, 0xc9, // vpxor ymm1, ymm1, ymm1
        0xc5, 0xed, 0xef, 0xd2, // vpxor ymm2, ymm2, ymm2
        0xc5, 0xe5, 0xef, 0xdb, // vpxor ymm3, ymm3, ymm3
        0xc5, 0xdd, 0xef, 0xe4, // vpxor ymm4, ymm4, ymm4
        0xc5, 0xd5, 0xef, 0xed, // vpxor ymm5, ymm5, ymm5
        0xc5, 0xf8, 0x77, // vzeroupper
        0xc3, // ret
    ];
    assert_eq!(run_snippet(clean_exit, |_| {}), Ok(()));
}

#[test]
fn rejects_66_prefix_on_endbr64_and_pause() {
    use crate::isa::decoder::decode_x86_64;
    use crate::isa::model::X86Inst;

    // Valid endbr64 / pause encodings
    assert_eq!(
        decode_x86_64(&[0xf3, 0x0f, 0x1e, 0xfa], 0, 0x1000),
        Some((X86Inst::Nop, 4))
    );
    assert_eq!(
        decode_x86_64(&[0xf3, 0x48, 0x0f, 0x1e, 0xfa], 0, 0x1000),
        Some((X86Inst::Nop, 5))
    );
    assert_eq!(
        decode_x86_64(&[0xf3, 0x90], 0, 0x1000),
        Some((X86Inst::Nop, 2))
    );

    // 0x66 prefix on endbr64 / pause must fail closed as None
    assert_eq!(
        decode_x86_64(&[0xf3, 0x66, 0x0f, 0x1e, 0xfa], 0, 0x1000),
        None
    );
    assert_eq!(decode_x86_64(&[0xf3, 0x66, 0x90], 0, 0x1000), None);
}

#[test]
fn eval_inst_ext_exec_respects_sdm_undef_and_system_opcodes() {
    use crate::concrete::verifier::{ConcreteExecState, ExtStepInputExec, eval_inst_ext_exec};
    use crate::isa::model::{
        AluOp, ArchFlags, KERNEL_CS_SEL, KERNEL_SS_SEL, MulForm, Operand, PortIoObs, PortOperand,
        RegOrMem, ShiftCount, ShiftOp, Width, X86Inst,
    };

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

    fn set_reg(s: &mut ConcreteExecState<'_>, r: usize, v: u64) {
        s.regs[r * 8..(r + 1) * 8].copy_from_slice(&v.to_le_bytes());
    }

    fn get_reg(s: &ConcreteExecState<'_>, r: usize) -> u64 {
        let mut b = [0u8; 8];
        b.copy_from_slice(&s.regs[r * 8..(r + 1) * 8]);
        u64::from_le_bytes(b)
    }

    let mut mem = [0u8; 128];
    let perm = [3u8; 128];
    let rng = [0x1122_3344_5566_7788u64, 0xaabb_ccdd_eeff_0099u64];
    let base = 0x10_0000u64;

    let mut s = ConcreteExecState {
        regs: [0u8; 128],
        ymm: [0u8; 512],
        flags: all_flags(false),
        if_flag: false,
        rip: 0x2000,
        irq_handler_rip: 0x9000,
        mem_base: base,
        mem: &mut mem,
        mem_perm: &perm,
        rng_tape: &rng,
        rng_pos: 0,
    };
    assert!(s.check_wf());

    let ext_t = ExtStepInputExec {
        port_in_val: 0x1234_5678,
        cpuid_out: (1, 2, 3, 4),
        rdtsc_val: 0xdead_beef_cafe_babe,
        rng_ok: true,
        irq_deliver: true,
        undef_flags: ArchFlags {
            cf: true,
            pf: true,
            af: true,
            zf: true,
            sf: true,
            of: true,
            df: false,
        },
        undef_val: 0xface_b00c_1234_5678,
    };
    let ext_f = ExtStepInputExec {
        undef_flags: all_flags(false),
        undef_val: 0,
        ..ext_t
    };

    // 1. Logical op: AF drawn from ext.undef_flags.af
    let inst_and = X86Inst::AluBin {
        bin_op: AluOp::And,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(0),
        src_op: Operand::Reg(1),
    };
    assert!(eval_inst_ext_exec(inst_and, 3, ext_t, &mut s).is_some());
    assert!(s.flags.af);
    assert!(eval_inst_ext_exec(inst_and, 3, ext_f, &mut s).is_some());
    assert!(!s.flags.af);

    // 2. Shift W16 cnt=20 (> 16): CF, AF, OF drawn from ext.undef_flags
    let inst_shl16 = X86Inst::Shift {
        sh_op: ShiftOp::Shl,
        width: Width::W16,
        has_rex: false,
        dst: RegOrMem::Reg(0),
        count: ShiftCount::Imm(20),
    };
    assert!(eval_inst_ext_exec(inst_shl16, 4, ext_t, &mut s).is_some());
    assert!(s.flags.cf && s.flags.af && s.flags.of);
    assert!(eval_inst_ext_exec(inst_shl16, 4, ext_f, &mut s).is_some());
    assert!(!s.flags.cf && !s.flags.af && !s.flags.of);

    // 3. Rotate W64 cnt=3 (> 1): OF drawn from ext.undef_flags.of; AF preserved!
    s.flags.af = true;
    let inst_rol = X86Inst::Shift {
        sh_op: ShiftOp::Rol,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(0),
        count: ShiftCount::Imm(3),
    };
    assert!(eval_inst_ext_exec(inst_rol, 4, ext_f, &mut s).is_some());
    assert!(!s.flags.of && s.flags.af);
    s.flags.af = false;
    assert!(eval_inst_ext_exec(inst_rol, 4, ext_t, &mut s).is_some());
    assert!(s.flags.of && !s.flags.af);

    // 4. DoubleShift W16 cnt=20 (> 16): dst (masked to 16 bits) + all arith flags from ext
    set_reg(&mut s, 0, 0xaaaa_1111);
    let inst_shld16 = X86Inst::DoubleShift {
        left: true,
        width: Width::W16,
        dst: RegOrMem::Reg(0),
        src_reg: 1,
        count: ShiftCount::Imm(20),
    };
    assert!(eval_inst_ext_exec(inst_shld16, 5, ext_t, &mut s).is_some());
    assert_eq!(get_reg(&s, 0), 0xaaaa_5678);
    assert!(s.flags.cf && s.flags.pf && s.flags.af && s.flags.zf && s.flags.sf && s.flags.of);

    // 5. BitTest: ZF preserved, PF/AF/SF/OF from ext.undef_flags, CF exact bit
    set_reg(&mut s, 0, 0x0008);
    s.flags.zf = false;
    let inst_bt = X86Inst::BitTest {
        set_bit: false,
        width: Width::W64,
        base: RegOrMem::Reg(0),
        bit_off: Operand::Imm(3),
    };
    assert!(eval_inst_ext_exec(inst_bt, 4, ext_t, &mut s).is_some());
    assert!(s.flags.cf && !s.flags.zf && s.flags.pf && s.flags.af && s.flags.sf && s.flags.of);

    // 6. MUL & DIV undef flags
    set_reg(&mut s, 0, 2);
    set_reg(&mut s, 1, 3);
    let inst_mul = X86Inst::Mul {
        signed: false,
        width: Width::W64,
        form: MulForm::OneOp {
            src: RegOrMem::Reg(1),
        },
    };
    assert!(eval_inst_ext_exec(inst_mul, 3, ext_t, &mut s).is_some());
    assert_eq!(get_reg(&s, 0), 6);
    assert!(!s.flags.cf && !s.flags.of && s.flags.pf && s.flags.af && s.flags.zf && s.flags.sf);

    set_reg(&mut s, 2, 0);
    set_reg(&mut s, 0, 17);
    set_reg(&mut s, 1, 5);
    let inst_div = X86Inst::Div {
        signed: false,
        width: Width::W64,
        src: RegOrMem::Reg(1),
    };
    assert!(eval_inst_ext_exec(inst_div, 3, ext_t, &mut s).is_some());
    assert_eq!(get_reg(&s, 0), 3);
    assert_eq!(get_reg(&s, 2), 2);
    assert!(s.flags.cf && s.flags.pf && s.flags.af && s.flags.zf && s.flags.sf && s.flags.of);

    // 7. System / atomic / I/O / control opcodes
    set_reg(&mut s, 0, 10);
    set_reg(&mut s, 1, 20);
    assert!(
        eval_inst_ext_exec(
            X86Inst::Xchg {
                width: Width::W64,
                has_rex: true,
                reg: 0,
                rm: RegOrMem::Reg(1),
            },
            3,
            ext_f,
            &mut s,
        )
        .is_some()
    );
    assert_eq!((get_reg(&s, 0), get_reg(&s, 1)), (20, 10));

    assert!(
        eval_inst_ext_exec(
            X86Inst::Xadd {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(0),
                src_reg: 1,
            },
            4,
            ext_f,
            &mut s,
        )
        .is_some()
    );
    assert_eq!((get_reg(&s, 0), get_reg(&s, 1)), (30, 20));

    set_reg(&mut s, 0, 30);
    set_reg(&mut s, 3, 99);
    assert!(
        eval_inst_ext_exec(
            X86Inst::Cmpxchg {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(0),
                src_reg: 3,
            },
            4,
            ext_f,
            &mut s,
        )
        .is_some()
    );
    assert_eq!(get_reg(&s, 0), 99);
    assert!(s.flags.zf);

    let obs_in = eval_inst_ext_exec(
        X86Inst::PortIn {
            width: Width::W16,
            port: PortOperand::Imm(0x80),
        },
        2,
        ext_t,
        &mut s,
    )
    .unwrap();
    assert_eq!(
        obs_in.port_io,
        Some(PortIoObs::In {
            port: 0x80,
            width: Width::W16,
        })
    );
    assert_eq!(get_reg(&s, 0) & 0xffff, 0x5678);

    set_reg(&mut s, 2, 0x3f8);
    let obs_out = eval_inst_ext_exec(
        X86Inst::PortOut {
            width: Width::W8,
            port: PortOperand::Dx,
        },
        1,
        ext_t,
        &mut s,
    )
    .unwrap();
    assert_eq!(
        obs_out.port_io,
        Some(PortIoObs::Out {
            port: 0x3f8,
            width: Width::W8,
            val: 0x78,
        })
    );

    assert!(
        eval_inst_ext_exec(
            X86Inst::Rdrand {
                width: Width::W64,
                dst_reg: 8,
            },
            4,
            ext_t,
            &mut s,
        )
        .is_some()
    );
    assert_eq!(get_reg(&s, 8), rng[0]);
    assert_eq!(s.rng_pos, 1);

    assert!(
        eval_inst_ext_exec(
            X86Inst::Rdseed {
                width: Width::W64,
                dst_reg: 9,
            },
            4,
            ext_t,
            &mut s,
        )
        .is_some()
    );
    assert_eq!(get_reg(&s, 9), rng[1]);
    assert_eq!(s.rng_pos, 2);

    assert!(eval_inst_ext_exec(X86Inst::Cpuid, 2, ext_t, &mut s).is_some());
    assert_eq!(
        (
            get_reg(&s, 0),
            get_reg(&s, 3),
            get_reg(&s, 1),
            get_reg(&s, 2)
        ),
        (1, 2, 3, 4)
    );
    assert!(eval_inst_ext_exec(X86Inst::Rdtsc, 2, ext_t, &mut s).is_some());
    assert_eq!(get_reg(&s, 0), 0xcafe_babe);
    assert_eq!(get_reg(&s, 2), 0xdead_beef);

    // STI -> HLT (IRQ delivery) -> IRETQ roundtrip, then CLI, then UD2 -> None
    assert!(eval_inst_ext_exec(X86Inst::Sti, 1, ext_f, &mut s).is_some());
    assert!(s.if_flag);
    let orig_rip = s.rip;
    set_reg(&mut s, 4, base + 96);
    let hlt_obs = eval_inst_ext_exec(X86Inst::Hlt, 1, ext_t, &mut s).unwrap();
    assert_eq!(s.rip, 0x9000);
    assert!(!s.if_flag);
    assert_eq!(hlt_obs.mem_write, Some((base + 56, 40)));
    // Confirm pushed CS/SS match KERNEL_CS_SEL / KERNEL_SS_SEL
    let mut q = [0u8; 8];
    q.copy_from_slice(&s.mem[56 + 8..56 + 16]);
    assert_eq!(u64::from_le_bytes(q), KERNEL_CS_SEL);
    q.copy_from_slice(&s.mem[56 + 32..56 + 40]);
    assert_eq!(u64::from_le_bytes(q), KERNEL_SS_SEL);

    assert!(eval_inst_ext_exec(X86Inst::Iretq, 2, ext_f, &mut s).is_some());
    assert_eq!(s.rip, orig_rip + 1);
    assert!(s.if_flag);
    assert_eq!(get_reg(&s, 4), base + 96);

    assert!(eval_inst_ext_exec(X86Inst::Cli, 1, ext_f, &mut s).is_some());
    assert!(!s.if_flag);
    assert!(eval_inst_ext_exec(X86Inst::Ud2, 2, ext_f, &mut s).is_none());
}
