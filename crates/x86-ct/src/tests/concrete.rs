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
