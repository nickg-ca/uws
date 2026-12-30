//! Formal `x86_64` concrete semantics, side-channel leakage model (`SpecObs`),
//! byte-granular relational security state (`SpecRelState`), and Verus-proved
//! constant-time non-interference theorems (`lemma_step_ct_noninterference`
//! and `lemma_trace_ct_noninterference`).

use vstd::prelude::*;

verus! {

// ============================================================================
// Security Lattice & Architectural Types
// ============================================================================

/// Security classification of a single architectural flag bit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SecBit {
    Public(bool),
    Secret,
}

/// Security classification of a single byte in a register or memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SecByte {
    /// Known concrete public byte (identical across all secret inputs).
    Public(u8),
    /// Opaque caller-preserved byte slot (`0..128` for caller GPR bytes; `0..64` for MS x64 non-volatiles).
    /// Treated identically to `Secret` for control flow, memory addresses, shift
    /// counts, and arithmetic, while preserving exact byte identity across pure
    /// data movement (`mov`, `push`, `pop`, `bswap`).
    Param(u8),
    /// Opaque caller-preserved MS x64 non-volatile `XMM6..XMM15[127:0]` byte slot (`0..160`,
    /// indexed as `(reg - 6) * 16 + byte_idx` and matched against `env[128 + slot]`).
    CallerXmm(u8),
    /// Secret-tainted byte (may vary arbitrarily between two executions).
    Secret,
}

/// An 8-byte word of `SecByte`s representing a register value or memory load/store.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SecWord {
    pub bytes: [SecByte; 8],
}

/// Architectural `RFLAGS` subset modeled by the verifier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ArchFlags {
    pub cf: bool,
    pub pf: bool,
    pub af: bool,
    pub zf: bool,
    pub sf: bool,
    pub of: bool,
    pub df: bool,
}

/// Relational `RFLAGS` where each flag is independently `Public(bool)` or `Secret`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelFlags {
    pub cf: SecBit,
    pub pf: SecBit,
    pub af: SecBit,
    pub zf: SecBit,
    pub sf: SecBit,
    pub of: SecBit,
    pub df: SecBit,
}

/// Operand width in bytes (`1`, `2`, `4`, or `8`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Width {
    W8,
    W16,
    W32,
    W64,
}

impl Width {
    pub open spec fn spec_bytes(self) -> int {
        match self {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 => 4,
            Width::W64 => 8,
        }
    }

    pub fn byte_len(self) -> (n: usize)
        ensures
            n as int == self.spec_bytes(),
            1 <= n <= 8,
    {
        match self {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 => 4,
            Width::W64 => 8,
        }
    }

    pub fn u8_len(self) -> (n: u8)
        ensures
            n as int == self.spec_bytes(),
            1 <= n <= 8,
    {
        match self {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 => 4,
            Width::W64 => 8,
        }
    }
}

/// `x86_64` effective memory address `[base + index * scale + disp]` or `[rip + disp]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemAddr {
    pub base: Option<u8>,
    pub index: Option<(u8, u8)>,
    pub disp: i64,
    pub rip_rel: bool,
}

/// Register (`0..16`) or memory destination/source operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegOrMem {
    Reg(u8),
    Mem(MemAddr),
}

/// General source operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operand {
    Reg(u8),
    Mem(MemAddr),
    Imm(u64),
}

/// Binary ALU operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AluOp {
    Add,
    Or,
    Adc,
    Sbb,
    And,
    Sub,
    Xor,
    Cmp,
    Test,
}

/// Unary ALU operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnaryOp {
    Inc,
    Dec,
    Not,
    Neg,
}

/// Bitwise shift and rotate operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShiftOp {
    Rol,
    Ror,
    Shl,
    Shr,
    Sar,
}

/// Shift count operand (`imm8` or `%cl`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShiftCount {
    Imm(u8),
    Cl,
}

/// Integer multiply forms (`mul`/`imul`, fixed-latency under Intel DOIT).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MulForm {
    OneOp { src: RegOrMem },
    TwoOp { dst_reg: u8, src: RegOrMem },
    ThreeOp { dst_reg: u8, src: RegOrMem, imm: u64 },
}

/// Port address operand for `IN` / `OUT` (`imm8` zero-extended to `u16`, or `DX`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PortOperand {
    Imm(u8),
    Dx,
}

/// Decoded `x86_64` machine instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum X86Inst {
    Nop,
    Lfence,
    Cld,
    Std,
    Mov { width: Width, has_rex: bool, dst: RegOrMem, src_op: Operand },
    Movzx { dst_width: Width, src_width: Width, src_has_rex: bool, dst_reg: u8, src: RegOrMem },
    Movsx { dst_width: Width, src_width: Width, src_has_rex: bool, dst_reg: u8, src: RegOrMem },
    Cdqe { width: Width },
    Cqo { width: Width },
    Lea { width: Width, dst_reg: u8, addr: MemAddr },
    AluBin { bin_op: AluOp, width: Width, has_rex: bool, dst: RegOrMem, src_op: Operand },
    AluUnary { un_op: UnaryOp, width: Width, has_rex: bool, dst: RegOrMem },
    Shift { sh_op: ShiftOp, width: Width, has_rex: bool, dst: RegOrMem, count: ShiftCount },
    DoubleShift { left: bool, width: Width, dst: RegOrMem, src_reg: u8, count: ShiftCount },
    BitTest { set_bit: bool, width: Width, base: RegOrMem, bit_off: Operand },
    Mul { signed: bool, width: Width, form: MulForm },
    /// `BMI2` flag-preserving unsigned multiply: `(dst_hi, dst_lo) = RDX * src`.
    Mulx { width: Width, dst_hi: u8, dst_lo: u8, src: RegOrMem },
    /// `ADX` carry-only unsigned add: `dst = dst + src + CF` (updates only `CF`).
    Adcx { width: Width, dst_reg: u8, src: RegOrMem },
    /// `ADX` overflow-only unsigned add: `dst = dst + src + OF` (updates only `OF`).
    Adox { width: Width, dst_reg: u8, src: RegOrMem },
    Div { signed: bool, width: Width, src: RegOrMem },
    Simd(crate::isa::simd::SimdInst),
    Bswap { width: Width, reg: u8 },
    Setcc { cc: u8, has_rex: bool, dst: RegOrMem },
    Cmovcc { cc: u8, width: Width, dst_reg: u8, src: RegOrMem },
    Push { src_op: Operand },
    Pop { dst_reg: u8 },
    Leave,
    Jmp { target: u64 },
    Jcc { cc: u8, target: u64 },
    Call { target: u64 },
    Ret,
    RepMovs { width: Width },
    RepStos { width: Width },
    PortIn { width: Width, port: PortOperand },
    PortOut { width: Width, port: PortOperand },
    Rdrand { width: Width, dst_reg: u8 },
    Rdseed { width: Width, dst_reg: u8 },
    Xchg { width: Width, has_rex: bool, reg: u8, rm: RegOrMem },
    Xadd { width: Width, has_rex: bool, dst: RegOrMem, src_reg: u8 },
    Cmpxchg { width: Width, has_rex: bool, dst: RegOrMem, src_reg: u8 },
    Cpuid,
    Rdtsc,
    Sti,
    Cli,
    Hlt,
    Iretq,
    Ud2,
}

/// Exact reason why machine code was rejected by the constant-time verifier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CtViolationKind {
    /// Unmodeled, trap (`ud2` / `int3`), or malformed `x86_64` instruction at `rip`.
    DecodeOrTrapError,
    /// Conditional branch (`jcc`) whose condition depends on secret data.
    SecretBranch,
    /// Memory read or write whose effective address depends on secret data
    /// (including S-box lookups and `cmov`-selected pointers).
    SecretMemoryAddress,
    /// Dynamic shift/rotate count (`%cl`) depends on secret data.
    SecretShiftCount,
    /// Variable-latency instruction (`div` / `idiv`) depends on secret dividend or divisor,
    /// or divides by zero.
    SecretOrFaultingDiv,
    /// `rep movs` / `rep stos` count (`%rcx`) or direction flag (`DF`) depends on secret data.
    SecretStringRep,
    /// Return address on stack (`[rsp]`) or stack pointer (`%rsp`) is secret-tainted.
    SecretControlFlow,
    /// Memory read or write outside mapped/permitted stack, arena, or `.rdata`/`.text` bounds.
    MemoryAccessViolation,
    /// Invalid architectural register encoding (`>= 16`).
    InvalidRegister,
    /// Callee modified a Microsoft x64 non-volatile register (`RBX, RBP, RDI, RSI, R12..R15`)
    /// or returned with misaligned stack.
    AbiViolation,
    /// Execution exceeded bounded verification step budget without reaching top-level `retq`.
    StepBudgetExceeded,
}

/// Detailed diagnostic returned when constant-time verification fails.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CtViolation {
    pub rip: u64,
    pub kind: CtViolationKind,
}

// ============================================================================
// Pure Concrete x86_64 Value & Flag Operations (Shared by Spec & Exec)
// ============================================================================

pub open spec fn spec_width_mask(w: Width) -> u64 {
    match w {
        Width::W8 => 0xffu64,
        Width::W16 => 0xffffu64,
        Width::W32 => 0xffff_ffffu64,
        Width::W64 => 0xffff_ffff_ffff_ffffu64,
    }
}

pub fn width_mask(w: Width) -> (m: u64)
    ensures
        m == spec_width_mask(w),
{
    match w {
        Width::W8 => 0xffu64,
        Width::W16 => 0xffffu64,
        Width::W32 => 0xffff_ffffu64,
        Width::W64 => 0xffff_ffff_ffff_ffffu64,
    }
}

/// Per Intel SDM Vol. 2A Table 3-8 ("Information Returned by CPUID Instruction"),
/// basic leaves `0x00..=0x03`, `0x05`, `0x06`, `0x09`, `0x0a` and extended leaves
/// `0x8000_0000..=0x8000_0008` ignore `ECX` on input (`__cpuid(leaf)` leaves `ECX`
/// uninitialized); subleaf-indexed leaves (`0x04`, `0x07`, `0x0b`, `0x0d`, etc.) read `ECX`.
#[verifier::opaque]
pub open spec fn spec_cpuid_leaf_uses_ecx(leaf: u32) -> bool {
    !(leaf == 0u32
        || leaf == 1u32
        || leaf == 2u32
        || leaf == 3u32
        || leaf == 5u32
        || leaf == 6u32
        || leaf == 9u32
        || leaf == 10u32
        || (0x8000_0000u32 <= leaf && leaf <= 0x8000_0008u32))
}

pub fn cpuid_leaf_uses_ecx(leaf: u32) -> (b: bool)
    ensures
        b == spec_cpuid_leaf_uses_ecx(leaf),
{
    reveal(spec_cpuid_leaf_uses_ecx);
    !(leaf == 0u32
        || leaf == 1u32
        || leaf == 2u32
        || leaf == 3u32
        || leaf == 5u32
        || leaf == 6u32
        || leaf == 9u32
        || leaf == 10u32
        || (0x8000_0000u32 <= leaf && leaf <= 0x8000_0008u32))
}

pub open spec fn spec_width_sign_bit(w: Width) -> u64 {
    match w {
        Width::W8 => 0x80u64,
        Width::W16 => 0x8000u64,
        Width::W32 => 0x8000_0000u64,
        Width::W64 => 0x8000_0000_0000_0000u64,
    }
}

pub fn width_sign_bit(w: Width) -> (s: u64)
    ensures
        s == spec_width_sign_bit(w),
{
    match w {
        Width::W8 => 0x80u64,
        Width::W16 => 0x8000u64,
        Width::W32 => 0x8000_0000u64,
        Width::W64 => 0x8000_0000_0000_0000u64,
    }
}

pub open spec fn spec_parity8(b: u8) -> bool {
    let x1 = b ^ (b >> 4u8);
    let x2 = x1 ^ (x1 >> 2u8);
    let x3 = x2 ^ (x2 >> 1u8);
    (x3 & 1u8) == 0u8
}

pub fn parity8(b: u8) -> (p: bool)
    ensures
        p == spec_parity8(b),
{
    let x1 = b ^ (b >> 4);
    let x2 = x1 ^ (x1 >> 2);
    let x3 = x2 ^ (x2 >> 1);
    (x3 & 1) == 0
}

pub open spec fn spec_pack_u64(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
) -> u64 {
    (b0 as u64)
        | ((b1 as u64) << 8u64)
        | ((b2 as u64) << 16u64)
        | ((b3 as u64) << 24u64)
        | ((b4 as u64) << 32u64)
        | ((b5 as u64) << 40u64)
        | ((b6 as u64) << 48u64)
        | ((b7 as u64) << 56u64)
}

pub fn pack_u64(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
) -> (v: u64)
    ensures
        v == spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7),
{
    (b0 as u64)
        | ((b1 as u64) << 8)
        | ((b2 as u64) << 16)
        | ((b3 as u64) << 24)
        | ((b4 as u64) << 32)
        | ((b5 as u64) << 40)
        | ((b6 as u64) << 48)
        | ((b7 as u64) << 56)
}

pub open spec fn spec_extract_byte(v: u64, idx: int) -> u8 {
    if idx == 0 {
        (v & 0xffu64) as u8
    } else if idx == 1 {
        ((v >> 8u64) & 0xffu64) as u8
    } else if idx == 2 {
        ((v >> 16u64) & 0xffu64) as u8
    } else if idx == 3 {
        ((v >> 24u64) & 0xffu64) as u8
    } else if idx == 4 {
        ((v >> 32u64) & 0xffu64) as u8
    } else if idx == 5 {
        ((v >> 40u64) & 0xffu64) as u8
    } else if idx == 6 {
        ((v >> 48u64) & 0xffu64) as u8
    } else {
        ((v >> 56u64) & 0xffu64) as u8
    }
}

pub fn extract_byte(v: u64, idx: usize) -> (b: u8)
    requires
        idx < 8,
    ensures
        b == spec_extract_byte(v, idx as int),
{
    assert((v & 0xffu64) <= 255u64
        && ((v >> 8u64) & 0xffu64) <= 255u64
        && ((v >> 16u64) & 0xffu64) <= 255u64
        && ((v >> 24u64) & 0xffu64) <= 255u64
        && ((v >> 32u64) & 0xffu64) <= 255u64
        && ((v >> 40u64) & 0xffu64) <= 255u64
        && ((v >> 48u64) & 0xffu64) <= 255u64
        && ((v >> 56u64) & 0xffu64) <= 255u64) by (bit_vector);
    if idx == 0 {
        (v & 0xff) as u8
    } else if idx == 1 {
        ((v >> 8) & 0xff) as u8
    } else if idx == 2 {
        ((v >> 16) & 0xff) as u8
    } else if idx == 3 {
        ((v >> 24) & 0xff) as u8
    } else if idx == 4 {
        ((v >> 32) & 0xff) as u8
    } else if idx == 5 {
        ((v >> 40) & 0xff) as u8
    } else if idx == 6 {
        ((v >> 48) & 0xff) as u8
    } else {
        ((v >> 56) & 0xff) as u8
    }
}

pub open spec fn spec_sign_extend(v: u64, src_w: Width, dst_w: Width) -> u64 {
    let masked = v & spec_width_mask(src_w);
    let sb = spec_width_sign_bit(src_w);
    let ext = if (masked & sb) != 0u64 {
        masked | (!spec_width_mask(src_w))
    } else {
        masked
    };
    ext & spec_width_mask(dst_w)
}

pub fn sign_extend_val(v: u64, src_w: Width, dst_w: Width) -> (r: u64)
    ensures
        r == spec_sign_extend(v, src_w, dst_w),
{
    let src_m = width_mask(src_w);
    let masked = v & src_m;
    let sb = width_sign_bit(src_w);
    let ext = if (masked & sb) != 0 {
        masked | (!src_m)
    } else {
        masked
    };
    ext & width_mask(dst_w)
}

pub open spec fn spec_eval_cond(f: ArchFlags, cc: u8) -> bool {
    let low = cc & 0xfu8;
    if low == 0x0u8 {
        f.of
    } else if low == 0x1u8 {
        !f.of
    } else if low == 0x2u8 {
        f.cf
    } else if low == 0x3u8 {
        !f.cf
    } else if low == 0x4u8 {
        f.zf
    } else if low == 0x5u8 {
        !f.zf
    } else if low == 0x6u8 {
        f.cf || f.zf
    } else if low == 0x7u8 {
        !f.cf && !f.zf
    } else if low == 0x8u8 {
        f.sf
    } else if low == 0x9u8 {
        !f.sf
    } else if low == 0xau8 {
        f.pf
    } else if low == 0xbu8 {
        !f.pf
    } else if low == 0xcu8 {
        f.sf != f.of
    } else if low == 0xdu8 {
        f.sf == f.of
    } else if low == 0xeu8 {
        f.zf || (f.sf != f.of)
    } else {
        !f.zf && (f.sf == f.of)
    }
}

pub open spec fn spec_eval_cond_ct(rf: RelFlags, cc: u8) -> SecBit {
    let low = cc & 0xfu8;
    if low == 0x0u8 {
        rf.of
    } else if low == 0x1u8 {
        match rf.of { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0x2u8 {
        rf.cf
    } else if low == 0x3u8 {
        match rf.cf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0x4u8 {
        rf.zf
    } else if low == 0x5u8 {
        match rf.zf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0x6u8 {
        match (rf.cf, rf.zf) {
            (SecBit::Public(c), SecBit::Public(z)) => SecBit::Public(c || z),
            _ => SecBit::Secret,
        }
    } else if low == 0x7u8 {
        match (rf.cf, rf.zf) {
            (SecBit::Public(c), SecBit::Public(z)) => SecBit::Public(!c && !z),
            _ => SecBit::Secret,
        }
    } else if low == 0x8u8 {
        rf.sf
    } else if low == 0x9u8 {
        match rf.sf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0xau8 {
        rf.pf
    } else if low == 0xbu8 {
        match rf.pf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0xcu8 {
        match (rf.sf, rf.of) {
            (SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(s != o),
            _ => SecBit::Secret,
        }
    } else if low == 0xdu8 {
        match (rf.sf, rf.of) {
            (SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(s == o),
            _ => SecBit::Secret,
        }
    } else if low == 0xeu8 {
        match (rf.zf, rf.sf, rf.of) {
            (SecBit::Public(z), SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(z || (s != o)),
            _ => SecBit::Secret,
        }
    } else {
        match (rf.zf, rf.sf, rf.of) {
            (SecBit::Public(z), SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(!z && (s == o)),
            _ => SecBit::Secret,
        }
    }
}

pub fn eval_cond_ct(rf: RelFlags, cc: u8) -> (sb: SecBit)
    ensures
        sb == spec_eval_cond_ct(rf, cc),
{
    let low = cc & 0xf;
    if low == 0x0 {
        rf.of
    } else if low == 0x1 {
        match rf.of { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0x2 {
        rf.cf
    } else if low == 0x3 {
        match rf.cf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0x4 {
        rf.zf
    } else if low == 0x5 {
        match rf.zf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0x6 {
        match (rf.cf, rf.zf) {
            (SecBit::Public(c), SecBit::Public(z)) => SecBit::Public(c || z),
            _ => SecBit::Secret,
        }
    } else if low == 0x7 {
        match (rf.cf, rf.zf) {
            (SecBit::Public(c), SecBit::Public(z)) => SecBit::Public(!c && !z),
            _ => SecBit::Secret,
        }
    } else if low == 0x8 {
        rf.sf
    } else if low == 0x9 {
        match rf.sf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0xa {
        rf.pf
    } else if low == 0xb {
        match rf.pf { SecBit::Public(b) => SecBit::Public(!b), SecBit::Secret => SecBit::Secret }
    } else if low == 0xc {
        match (rf.sf, rf.of) {
            (SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(s != o),
            _ => SecBit::Secret,
        }
    } else if low == 0xd {
        match (rf.sf, rf.of) {
            (SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(s == o),
            _ => SecBit::Secret,
        }
    } else if low == 0xe {
        match (rf.zf, rf.sf, rf.of) {
            (SecBit::Public(z), SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(z || (s != o)),
            _ => SecBit::Secret,
        }
    } else {
        match (rf.zf, rf.sf, rf.of) {
            (SecBit::Public(z), SecBit::Public(s), SecBit::Public(o)) => SecBit::Public(!z && (s == o)),
            _ => SecBit::Secret,
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_compute_alu(
    op: AluOp,
    w: Width,
    a: u64,
    b: u64,
    cf_in: bool,
    df_in: bool,
) -> (u64, ArchFlags) {
    let mask = spec_width_mask(w);
    let sb = spec_width_sign_bit(w);
    let ua = a & mask;
    let ub = b & mask;
    let c_u64: u64 = if cf_in { 1u64 } else { 0u64 };
    match op {
        AluOp::Add => {
            let res = ua.wrapping_add(ub) & mask;
            let cf = res < ua;
            let of = ((!(ua ^ ub)) & (ua ^ res) & sb) != 0u64;
            let af = ((ua ^ ub ^ res) & 0x10u64) != 0u64;
            (res, ArchFlags { cf, pf: spec_parity8(spec_extract_byte(res, 0)), af, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: df_in })
        }
        AluOp::Adc => {
            let r1 = ua.wrapping_add(ub) & mask;
            let c1 = r1 < ua;
            let res = r1.wrapping_add(c_u64) & mask;
            let c2 = res < r1;
            let cf = c1 || c2;
            let of = ((!(ua ^ ub)) & (ua ^ res) & sb) != 0u64;
            let af = ((ua ^ ub ^ res) & 0x10u64) != 0u64;
            (res, ArchFlags { cf, pf: spec_parity8(spec_extract_byte(res, 0)), af, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: df_in })
        }
        AluOp::Sub | AluOp::Cmp => {
            let res = ua.wrapping_sub(ub) & mask;
            let cf = ua < ub;
            let of = ((ua ^ ub) & (ua ^ res) & sb) != 0u64;
            let af = ((ua ^ ub ^ res) & 0x10u64) != 0u64;
            (res, ArchFlags { cf, pf: spec_parity8(spec_extract_byte(res, 0)), af, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: df_in })
        }
        AluOp::Sbb => {
            let r1 = ua.wrapping_sub(ub) & mask;
            let b1 = ua < ub;
            let res = r1.wrapping_sub(c_u64) & mask;
            let b2 = r1 < c_u64;
            let cf = b1 || b2;
            let of = ((ua ^ ub) & (ua ^ res) & sb) != 0u64;
            let af = ((ua ^ ub ^ res) & 0x10u64) != 0u64;
            (res, ArchFlags { cf, pf: spec_parity8(spec_extract_byte(res, 0)), af, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: df_in })
        }
        AluOp::And | AluOp::Test => {
            let res = ua & ub;
            (res, ArchFlags { cf: false, pf: spec_parity8(spec_extract_byte(res, 0)), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of: false, df: df_in })
        }
        AluOp::Or => {
            let res = ua | ub;
            (res, ArchFlags { cf: false, pf: spec_parity8(spec_extract_byte(res, 0)), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of: false, df: df_in })
        }
        AluOp::Xor => {
            let res = ua ^ ub;
            (res, ArchFlags { cf: false, pf: spec_parity8(spec_extract_byte(res, 0)), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of: false, df: df_in })
        }
    }
}

pub fn compute_alu(
    op: AluOp,
    w: Width,
    a: u64,
    b: u64,
    cf_in: bool,
    df_in: bool,
) -> (out: (u64, ArchFlags))
    ensures
        out == spec_compute_alu(op, w, a, b, cf_in, df_in),
{
    proof { reveal(spec_compute_alu); }
    let mask = width_mask(w);
    let sb = width_sign_bit(w);
    let ua = a & mask;
    let ub = b & mask;
    let c_u64: u64 = if cf_in { 1 } else { 0 };
    match op {
        AluOp::Add => {
            let res = ua.wrapping_add(ub) & mask;
            let cf = res < ua;
            let of = ((!(ua ^ ub)) & (ua ^ res) & sb) != 0;
            let af = ((ua ^ ub ^ res) & 0x10) != 0;
            (res, ArchFlags { cf, pf: parity8(extract_byte(res, 0)), af, zf: res == 0, sf: (res & sb) != 0, of, df: df_in })
        }
        AluOp::Adc => {
            let r1 = ua.wrapping_add(ub) & mask;
            let c1 = r1 < ua;
            let res = r1.wrapping_add(c_u64) & mask;
            let c2 = res < r1;
            let cf = c1 || c2;
            let of = ((!(ua ^ ub)) & (ua ^ res) & sb) != 0;
            let af = ((ua ^ ub ^ res) & 0x10) != 0;
            (res, ArchFlags { cf, pf: parity8(extract_byte(res, 0)), af, zf: res == 0, sf: (res & sb) != 0, of, df: df_in })
        }
        AluOp::Sub | AluOp::Cmp => {
            let res = ua.wrapping_sub(ub) & mask;
            let cf = ua < ub;
            let of = ((ua ^ ub) & (ua ^ res) & sb) != 0;
            let af = ((ua ^ ub ^ res) & 0x10) != 0;
            (res, ArchFlags { cf, pf: parity8(extract_byte(res, 0)), af, zf: res == 0, sf: (res & sb) != 0, of, df: df_in })
        }
        AluOp::Sbb => {
            let r1 = ua.wrapping_sub(ub) & mask;
            let b1 = ua < ub;
            let res = r1.wrapping_sub(c_u64) & mask;
            let b2 = r1 < c_u64;
            let cf = b1 || b2;
            let of = ((ua ^ ub) & (ua ^ res) & sb) != 0;
            let af = ((ua ^ ub ^ res) & 0x10) != 0;
            (res, ArchFlags { cf, pf: parity8(extract_byte(res, 0)), af, zf: res == 0, sf: (res & sb) != 0, of, df: df_in })
        }
        AluOp::And | AluOp::Test => {
            let res = ua & ub;
            (res, ArchFlags { cf: false, pf: parity8(extract_byte(res, 0)), af: false, zf: res == 0, sf: (res & sb) != 0, of: false, df: df_in })
        }
        AluOp::Or => {
            let res = ua | ub;
            (res, ArchFlags { cf: false, pf: parity8(extract_byte(res, 0)), af: false, zf: res == 0, sf: (res & sb) != 0, of: false, df: df_in })
        }
        AluOp::Xor => {
            let res = ua ^ ub;
            (res, ArchFlags { cf: false, pf: parity8(extract_byte(res, 0)), af: false, zf: res == 0, sf: (res & sb) != 0, of: false, df: df_in })
        }
    }
}

pub proof fn lemma_self_clear_alu(op: AluOp, w: Width, a: u64, cf_in: bool, df_in: bool)
    requires
        op == AluOp::Xor || op == AluOp::Sub || op == AluOp::Cmp,
    ensures
        spec_compute_alu(op, w, a, a, cf_in, df_in) == (
            0u64,
            ArchFlags {
                cf: false,
                pf: true,
                af: false,
                zf: true,
                sf: false,
                of: false,
                df: df_in,
            },
        ),
{
    reveal(spec_compute_alu);
    let mask = spec_width_mask(w);
    let sb = spec_width_sign_bit(w);
    let ua = a & mask;
    assert(ua.wrapping_sub(ua) == 0u64);
    assert((ua ^ ua) == 0u64) by (bit_vector);
    assert((0u64 & mask) == 0u64) by (bit_vector);
    assert((0u64 & sb) == 0u64) by (bit_vector);
    assert(((ua ^ ua ^ 0u64) & 0x10u64) == 0u64) by (bit_vector);
    assert((((ua ^ ua) & (ua ^ 0u64)) & sb) == 0u64) by (bit_vector);
    assert(spec_extract_byte(0u64, 0) == 0u8) by (compute);
    assert(spec_parity8(0u8) == true) by (compute);
}

pub proof fn lemma_compute_alu_props(
    op: AluOp,
    w: Width,
    a: u64,
    b: u64,
    cf1: bool,
    cf2: bool,
    df1: bool,
    df2: bool,
)
    ensures
        spec_compute_alu(op, w, a, b, cf1, df1).1.df == df1,
        ((op != AluOp::Adc && op != AluOp::Sbb) || cf1 == cf2) ==> (
            spec_compute_alu(op, w, a, b, cf1, df1).0 == spec_compute_alu(op, w, a, b, cf2, df2).0
            && spec_compute_alu(op, w, a, b, cf1, df1).1.cf == spec_compute_alu(op, w, a, b, cf2, df2).1.cf
            && spec_compute_alu(op, w, a, b, cf1, df1).1.pf == spec_compute_alu(op, w, a, b, cf2, df2).1.pf
            && spec_compute_alu(op, w, a, b, cf1, df1).1.af == spec_compute_alu(op, w, a, b, cf2, df2).1.af
            && spec_compute_alu(op, w, a, b, cf1, df1).1.zf == spec_compute_alu(op, w, a, b, cf2, df2).1.zf
            && spec_compute_alu(op, w, a, b, cf1, df1).1.sf == spec_compute_alu(op, w, a, b, cf2, df2).1.sf
            && spec_compute_alu(op, w, a, b, cf1, df1).1.of == spec_compute_alu(op, w, a, b, cf2, df2).1.of
        ),
        (op == AluOp::And || op == AluOp::Test || op == AluOp::Or || op == AluOp::Xor) ==> (
            !spec_compute_alu(op, w, a, b, cf1, df1).1.cf
            && !spec_compute_alu(op, w, a, b, cf1, df1).1.af
            && !spec_compute_alu(op, w, a, b, cf1, df1).1.of
        ),
        op == AluOp::And ==>
            spec_compute_alu(op, w, a, b, cf1, df1).0 == ((a & spec_width_mask(w)) & (b & spec_width_mask(w))),
        op == AluOp::Or ==>
            spec_compute_alu(op, w, a, b, cf1, df1).0 == ((a & spec_width_mask(w)) | (b & spec_width_mask(w))),
{
    reveal(spec_compute_alu);
}

pub proof fn lemma_u8_and_zero_or_ff(x: u8)
    ensures
        (x & 0u8) == 0u8,
        (0u8 & x) == 0u8,
        (x | 0xffu8) == 0xffu8,
        (0xffu8 | x) == 0xffu8,
{
    assert((x & 0u8) == 0u8 && (0u8 & x) == 0u8 && (x | 0xffu8) == 0xffu8 && (0xffu8 | x) == 0xffu8)
        by (bit_vector);
}

#[verifier::opaque]
pub open spec fn spec_compute_unary(
    op: UnaryOp,
    w: Width,
    a: u64,
    f_in: ArchFlags,
) -> (u64, ArchFlags) {
    let mask = spec_width_mask(w);
    let sb = spec_width_sign_bit(w);
    let ua = a & mask;
    match op {
        UnaryOp::Inc => {
            let res = ua.wrapping_add(1u64) & mask;
            let of = ua == sb.wrapping_sub(1u64);
            let af = (ua & 0xfu64) == 0xfu64;
            (res, ArchFlags { cf: f_in.cf, pf: spec_parity8(spec_extract_byte(res, 0)), af, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: f_in.df })
        }
        UnaryOp::Dec => {
            let res = ua.wrapping_sub(1u64) & mask;
            let of = ua == sb;
            let af = (ua & 0xfu64) == 0u64;
            (res, ArchFlags { cf: f_in.cf, pf: spec_parity8(spec_extract_byte(res, 0)), af, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: f_in.df })
        }
        UnaryOp::Not => {
            let res = (!ua) & mask;
            (res, f_in)
        }
        UnaryOp::Neg => {
            let res = 0u64.wrapping_sub(ua) & mask;
            let cf = ua != 0u64;
            let of = ua == sb;
            let af = (ua & 0xfu64) != 0u64;
            (res, ArchFlags { cf, pf: spec_parity8(spec_extract_byte(res, 0)), af, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: f_in.df })
        }
    }
}

pub fn compute_unary(
    op: UnaryOp,
    w: Width,
    a: u64,
    f_in: ArchFlags,
) -> (out: (u64, ArchFlags))
    ensures
        out == spec_compute_unary(op, w, a, f_in),
{
    proof { reveal(spec_compute_unary); }
    let mask = width_mask(w);
    let sb = width_sign_bit(w);
    let ua = a & mask;
    match op {
        UnaryOp::Inc => {
            let res = ua.wrapping_add(1) & mask;
            let of = ua == sb.wrapping_sub(1);
            let af = (ua & 0xf) == 0xf;
            (res, ArchFlags { cf: f_in.cf, pf: parity8(extract_byte(res, 0)), af, zf: res == 0, sf: (res & sb) != 0, of, df: f_in.df })
        }
        UnaryOp::Dec => {
            let res = ua.wrapping_sub(1) & mask;
            let of = ua == sb;
            let af = (ua & 0xf) == 0;
            (res, ArchFlags { cf: f_in.cf, pf: parity8(extract_byte(res, 0)), af, zf: res == 0, sf: (res & sb) != 0, of, df: f_in.df })
        }
        UnaryOp::Not => {
            let res = (!ua) & mask;
            (res, f_in)
        }
        UnaryOp::Neg => {
            let res = 0u64.wrapping_sub(ua) & mask;
            let cf = ua != 0;
            let of = ua == sb;
            let af = (ua & 0xf) != 0;
            (res, ArchFlags { cf, pf: parity8(extract_byte(res, 0)), af, zf: res == 0, sf: (res & sb) != 0, of, df: f_in.df })
        }
    }
}

pub proof fn lemma_compute_unary_props(
    op: UnaryOp,
    w: Width,
    a: u64,
    f1: ArchFlags,
    f2: ArchFlags,
)
    ensures
        spec_compute_unary(op, w, a, f1).0 == spec_compute_unary(op, w, a, f2).0,
        spec_compute_unary(op, w, a, f1).1.df == f1.df,
        op == UnaryOp::Not ==> spec_compute_unary(op, w, a, f1).1 == f1,
        (op == UnaryOp::Inc || op == UnaryOp::Dec) ==> (
            spec_compute_unary(op, w, a, f1).1.cf == f1.cf
            && spec_compute_unary(op, w, a, f1).1.pf == spec_compute_unary(op, w, a, f2).1.pf
            && spec_compute_unary(op, w, a, f1).1.af == spec_compute_unary(op, w, a, f2).1.af
            && spec_compute_unary(op, w, a, f1).1.zf == spec_compute_unary(op, w, a, f2).1.zf
            && spec_compute_unary(op, w, a, f1).1.sf == spec_compute_unary(op, w, a, f2).1.sf
            && spec_compute_unary(op, w, a, f1).1.of == spec_compute_unary(op, w, a, f2).1.of
        ),
        op == UnaryOp::Neg ==> (
            spec_compute_unary(op, w, a, f1).1.cf == spec_compute_unary(op, w, a, f2).1.cf
            && spec_compute_unary(op, w, a, f1).1.pf == spec_compute_unary(op, w, a, f2).1.pf
            && spec_compute_unary(op, w, a, f1).1.af == spec_compute_unary(op, w, a, f2).1.af
            && spec_compute_unary(op, w, a, f1).1.zf == spec_compute_unary(op, w, a, f2).1.zf
            && spec_compute_unary(op, w, a, f1).1.sf == spec_compute_unary(op, w, a, f2).1.sf
            && spec_compute_unary(op, w, a, f1).1.of == spec_compute_unary(op, w, a, f2).1.of
        ),
{
    reveal(spec_compute_unary);
}

pub open spec fn spec_shift_mask(w: Width) -> u8 {
    match w {
        Width::W64 => 63u8,
        _ => 31u8,
    }
}

pub fn shift_mask(w: Width) -> (m: u8)
    ensures
        m == spec_shift_mask(w),
{
    match w {
        Width::W64 => 63,
        _ => 31,
    }
}

pub open spec fn spec_width_bits(w: Width) -> u64 {
    match w {
        Width::W8 => 8u64,
        Width::W16 => 16u64,
        Width::W32 => 32u64,
        Width::W64 => 64u64,
    }
}

pub fn width_bits(w: Width) -> (b: u64)
    ensures
        b == spec_width_bits(w),
        b == 8u64 || b == 16u64 || b == 32u64 || b == 64u64,
{
    match w {
        Width::W8 => 8,
        Width::W16 => 16,
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

#[verifier::opaque]
pub open spec fn spec_compute_shift(
    op: ShiftOp,
    w: Width,
    a: u64,
    raw_count: u8,
    f_in: ArchFlags,
) -> (u64, ArchFlags) {
    let mask = spec_width_mask(w);
    let sb = spec_width_sign_bit(w);
    let bits = spec_width_bits(w);
    let ua = a & mask;
    let cnt = (raw_count & spec_shift_mask(w)) as u64;
    if cnt == 0u64 {
        (ua, f_in)
    } else {
        match op {
            ShiftOp::Shl => {
                let res = if cnt >= 64u64 { 0u64 } else { (ua << cnt) & mask };
                let cf = if cnt > bits {
                    false
                } else {
                    ((ua >> sub(bits, cnt)) & 1u64) != 0u64
                };
                let of = ((res & sb) != 0u64) != cf;
                (res, ArchFlags { cf, pf: spec_parity8((res & 0xffu64) as u8), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: f_in.df })
            }
            ShiftOp::Shr => {
                let res = if cnt >= 64u64 { 0u64 } else { (ua >> cnt) & mask };
                let cf = if sub(cnt, 1u64) >= 64u64 {
                    false
                } else {
                    ((ua >> sub(cnt, 1u64)) & 1u64) != 0u64
                };
                let of = (ua & sb) != 0u64;
                (res, ArchFlags { cf, pf: spec_parity8((res & 0xffu64) as u8), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: f_in.df })
            }
            ShiftOp::Sar => {
                let neg = (ua & sb) != 0u64;
                let res = if cnt >= bits {
                    if neg { mask } else { 0u64 }
                } else {
                    let shifted = ua >> cnt;
                    let fill = if neg {
                        (mask << sub(bits, cnt)) & mask
                    } else {
                        0u64
                    };
                    (shifted | fill) & mask
                };
                let cf = if cnt > bits {
                    neg
                } else {
                    ((ua >> sub(cnt, 1u64)) & 1u64) != 0u64
                };
                (res, ArchFlags { cf, pf: spec_parity8((res & 0xffu64) as u8), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of: false, df: f_in.df })
            }
            ShiftOp::Rol => {
                let rcnt = cnt % bits;
                let res = if rcnt == 0u64 {
                    ua
                } else {
                    (((ua << rcnt) | (ua >> sub(bits, rcnt))) & mask)
                };
                let cf = (res & 1u64) != 0u64;
                let of = ((res & sb) != 0u64) != cf;
                (res, ArchFlags { cf, pf: f_in.pf, af: f_in.af, zf: f_in.zf, sf: f_in.sf, of, df: f_in.df })
            }
            ShiftOp::Ror => {
                let rcnt = cnt % bits;
                let res = if rcnt == 0u64 {
                    ua
                } else {
                    (((ua >> rcnt) | (ua << sub(bits, rcnt))) & mask)
                };
                let cf = (res & sb) != 0u64;
                let next_msb = (res & (sb >> 1u64)) != 0u64;
                let of = cf != next_msb;
                (res, ArchFlags { cf, pf: f_in.pf, af: f_in.af, zf: f_in.zf, sf: f_in.sf, of, df: f_in.df })
            }
        }
    }
}

#[verifier::rlimit(25)]
pub fn compute_shift(
    op: ShiftOp,
    w: Width,
    a: u64,
    raw_count: u8,
    f_in: ArchFlags,
) -> (out: (u64, ArchFlags))
    ensures
        out == spec_compute_shift(op, w, a, raw_count, f_in),
{
    proof { reveal(spec_compute_shift); }
    let mask = width_mask(w);
    let sb = width_sign_bit(w);
    let bits = width_bits(w);
    let ua = a & mask;
    let sm = shift_mask(w);
    assert((raw_count & sm) <= 63u8) by (bit_vector)
        requires sm == 63u8 || sm == 31u8;
    let cnt = (raw_count & sm) as u64;
    if cnt == 0 {
        (ua, f_in)
    } else {
        match op {
            ShiftOp::Shl => {
                let res = (ua << cnt) & mask;
                let cf = if cnt > bits {
                    false
                } else {
                    let sh = bits - cnt;
                    ((ua >> sh) & 1) != 0
                };
                let of = ((res & sb) != 0) != cf;
                (res, ArchFlags { cf, pf: parity8((res & 0xff) as u8), af: false, zf: res == 0, sf: (res & sb) != 0, of, df: f_in.df })
            }
            ShiftOp::Shr => {
                let res = (ua >> cnt) & mask;
                let sh = cnt - 1;
                let cf = ((ua >> sh) & 1) != 0;
                let of = (ua & sb) != 0;
                (res, ArchFlags { cf, pf: parity8((res & 0xff) as u8), af: false, zf: res == 0, sf: (res & sb) != 0, of, df: f_in.df })
            }
            ShiftOp::Sar => {
                let neg = (ua & sb) != 0;
                let res = if cnt >= bits {
                    if neg { mask } else { 0 }
                } else {
                    let shifted = ua >> cnt;
                    let fill_sh = bits - cnt;
                    let fill = if neg {
                        (mask << fill_sh) & mask
                    } else {
                        0
                    };
                    (shifted | fill) & mask
                };
                let cf = if cnt > bits {
                    neg
                } else {
                    let sh = cnt - 1;
                    ((ua >> sh) & 1) != 0
                };
                (res, ArchFlags { cf, pf: parity8((res & 0xff) as u8), af: false, zf: res == 0, sf: (res & sb) != 0, of: false, df: f_in.df })
            }
            ShiftOp::Rol => {
                let rcnt = cnt % bits;
                let res = if rcnt == 0 {
                    ua
                } else {
                    let inv = bits - rcnt;
                    ((ua << rcnt) | (ua >> inv)) & mask
                };
                let cf = (res & 1) != 0;
                let of = ((res & sb) != 0) != cf;
                (res, ArchFlags { cf, pf: f_in.pf, af: f_in.af, zf: f_in.zf, sf: f_in.sf, of, df: f_in.df })
            }
            ShiftOp::Ror => {
                let rcnt = cnt % bits;
                let res = if rcnt == 0 {
                    ua
                } else {
                    let inv = bits - rcnt;
                    ((ua >> rcnt) | (ua << inv)) & mask
                };
                let cf = (res & sb) != 0;
                let next_msb = (res & (sb >> 1)) != 0;
                let of = cf != next_msb;
                (res, ArchFlags { cf, pf: f_in.pf, af: f_in.af, zf: f_in.zf, sf: f_in.sf, of, df: f_in.df })
            }
        }
    }
}

pub proof fn lemma_compute_shift_props(
    op: ShiftOp,
    w: Width,
    a: u64,
    raw_count: u8,
    f1: ArchFlags,
    f2: ArchFlags,
)
    ensures
        (raw_count & spec_shift_mask(w)) == 0u8 ==>
            spec_compute_shift(op, w, a, raw_count, f1) == (a & spec_width_mask(w), f1),
        (raw_count & spec_shift_mask(w)) != 0u8 ==> (
            spec_compute_shift(op, w, a, raw_count, f1).0 == spec_compute_shift(op, w, a, raw_count, f2).0
            && spec_compute_shift(op, w, a, raw_count, f1).1.df == f1.df
            && spec_compute_shift(op, w, a, raw_count, f1).1.cf == spec_compute_shift(op, w, a, raw_count, f2).1.cf
            && spec_compute_shift(op, w, a, raw_count, f1).1.of == spec_compute_shift(op, w, a, raw_count, f2).1.of
            && ((op == ShiftOp::Rol || op == ShiftOp::Ror) ==> (
                spec_compute_shift(op, w, a, raw_count, f1).1.pf == f1.pf
                && spec_compute_shift(op, w, a, raw_count, f1).1.af == f1.af
                && spec_compute_shift(op, w, a, raw_count, f1).1.zf == f1.zf
                && spec_compute_shift(op, w, a, raw_count, f1).1.sf == f1.sf
            ))
            && ((op != ShiftOp::Rol && op != ShiftOp::Ror) ==> (
                spec_compute_shift(op, w, a, raw_count, f1).1.pf == spec_compute_shift(op, w, a, raw_count, f2).1.pf
                && spec_compute_shift(op, w, a, raw_count, f1).1.af == spec_compute_shift(op, w, a, raw_count, f2).1.af
                && spec_compute_shift(op, w, a, raw_count, f1).1.zf == spec_compute_shift(op, w, a, raw_count, f2).1.zf
                && spec_compute_shift(op, w, a, raw_count, f1).1.sf == spec_compute_shift(op, w, a, raw_count, f2).1.sf
            ))
        ),
{
    reveal(spec_compute_shift);
}

#[verifier::opaque]
pub open spec fn spec_compute_double_shift(
    left: bool,
    w: Width,
    dst_val: u64,
    src_val: u64,
    raw_count: u8,
    f_in: ArchFlags,
) -> (u64, ArchFlags) {
    let mask = spec_width_mask(w);
    let sb = spec_width_sign_bit(w);
    let bits = spec_width_bits(w);
    let ud = dst_val & mask;
    let us = src_val & mask;
    let cnt = (raw_count & spec_shift_mask(w)) as u64;
    if cnt == 0u64 || cnt > bits {
        (ud, f_in)
    } else if left {
        let res = if cnt == bits {
            us
        } else {
            (((ud << cnt) | (us >> sub(bits, cnt))) & mask)
        };
        let cf = ((ud >> sub(bits, cnt)) & 1u64) != 0u64;
        let of = ((res & sb) != 0u64) != ((ud & sb) != 0u64);
        (res, ArchFlags { cf, pf: spec_parity8((res & 0xffu64) as u8), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: f_in.df })
    } else {
        let res = if cnt == bits {
            us
        } else {
            (((ud >> cnt) | (us << sub(bits, cnt))) & mask)
        };
        let cf = ((ud >> sub(cnt, 1u64)) & 1u64) != 0u64;
        let of = ((res & sb) != 0u64) != ((ud & sb) != 0u64);
        (res, ArchFlags { cf, pf: spec_parity8((res & 0xffu64) as u8), af: false, zf: res == 0u64, sf: (res & sb) != 0u64, of, df: f_in.df })
    }
}

pub fn compute_double_shift(
    left: bool,
    w: Width,
    dst_val: u64,
    src_val: u64,
    raw_count: u8,
    f_in: ArchFlags,
) -> (out: (u64, ArchFlags))
    ensures
        out == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f_in),
{
    proof { reveal(spec_compute_double_shift); }
    let mask = width_mask(w);
    let sb = width_sign_bit(w);
    let bits = width_bits(w);
    let ud = dst_val & mask;
    let us = src_val & mask;
    let sm = shift_mask(w);
    assert((raw_count & sm) <= 63u8) by (bit_vector)
        requires sm == 63u8 || sm == 31u8;
    let cnt = (raw_count & sm) as u64;
    if cnt == 0 || cnt > bits {
        (ud, f_in)
    } else if left {
        let res = if cnt == bits {
            us
        } else {
            let inv = bits - cnt;
            ((ud << cnt) | (us >> inv)) & mask
        };
        let sh = bits - cnt;
        let cf = ((ud >> sh) & 1) != 0;
        let of = ((res & sb) != 0) != ((ud & sb) != 0);
        (res, ArchFlags { cf, pf: parity8((res & 0xff) as u8), af: false, zf: res == 0, sf: (res & sb) != 0, of, df: f_in.df })
    } else {
        let res = if cnt == bits {
            us
        } else {
            let inv = bits - cnt;
            ((ud >> cnt) | (us << inv)) & mask
        };
        let sh = cnt - 1;
        let cf = ((ud >> sh) & 1) != 0;
        let of = ((res & sb) != 0) != ((ud & sb) != 0);
        (res, ArchFlags { cf, pf: parity8((res & 0xff) as u8), af: false, zf: res == 0, sf: (res & sb) != 0, of, df: f_in.df })
    }
}

pub proof fn lemma_compute_double_shift_props(
    left: bool,
    w: Width,
    dst_val: u64,
    src_val: u64,
    raw_count: u8,
    f1: ArchFlags,
    f2: ArchFlags,
)
    ensures
        ({
            let cnt = (raw_count & spec_shift_mask(w)) as u64;
            let bits = spec_width_bits(w);
            (cnt == 0u64 || cnt > bits) ==>
                spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1) == (dst_val & spec_width_mask(w), f1)
        }),
        ({
            let cnt = (raw_count & spec_shift_mask(w)) as u64;
            let bits = spec_width_bits(w);
            (cnt != 0u64 && cnt <= bits) ==> (
                spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).0
                    == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f2).0
                && spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).1.df == f1.df
                && spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).1.cf
                    == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f2).1.cf
                && spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).1.pf
                    == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f2).1.pf
                && spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).1.af
                    == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f2).1.af
                && spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).1.zf
                    == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f2).1.zf
                && spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).1.sf
                    == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f2).1.sf
                && spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f1).1.of
                    == spec_compute_double_shift(left, w, dst_val, src_val, raw_count, f2).1.of
            )
        }),
{
    reveal(spec_compute_double_shift);
}

#[verifier::opaque]
pub open spec fn spec_compute_adcx_adox(a: u64, b: u64, carry_in: bool, w: Width) -> (u64, bool) {
    let cin: u128 = if carry_in { 1u128 } else { 0u128 };
    match w {
        Width::W32 => {
            let sum: u128 = ((a & 0xffff_ffffu64) as u128 + (b & 0xffff_ffffu64) as u128 + cin) as u128;
            ((sum & 0xffff_ffffu128) as u64, sum >= 0x1_0000_0000u128)
        }
        Width::W64 => {
            let sum: u128 = ((a as u128) + (b as u128) + cin) as u128;
            ((sum & 0xffff_ffff_ffff_ffffu128) as u64, sum > 0xffff_ffff_ffff_ffffu128)
        }
        _ => (0u64, false),
    }
}

pub fn compute_adcx_adox_exec(a: u64, b: u64, carry_in: bool, w: Width) -> (res: (u64, bool))
    requires
        matches!(w, Width::W32 | Width::W64),
    ensures
        res == spec_compute_adcx_adox(a, b, carry_in, w),
{
    proof { reveal(spec_compute_adcx_adox); }
    let cin: u128 = if carry_in { 1u128 } else { 0u128 };
    match w {
        Width::W32 => {
            let sum: u128 = ((a & 0xffff_ffffu64) as u128) + ((b & 0xffff_ffffu64) as u128) + cin;
            ((sum & 0xffff_ffffu128) as u64, sum >= 0x1_0000_0000u128)
        }
        _ => {
            let sum: u128 = (a as u128) + (b as u128) + cin;
            ((sum & 0xffff_ffff_ffff_ffffu128) as u64, sum > 0xffff_ffff_ffff_ffffu128)
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_compute_mul128(signed: bool, w: Width, a: u64, b: u64) -> (u64, u64, bool) {
    let mask = spec_width_mask(w);
    let ua = a & mask;
    let ub = b & mask;
    if !signed {
        let p: u128 = mul(ua as u128, ub as u128);
        match w {
            Width::W8 => {
                let lo = (p & 0xffffu128) as u64;
                let hi = ((p >> 8u128) & 0xffu128) as u64;
                (lo, hi, hi != 0u64)
            }
            Width::W16 => {
                let lo = (p & 0xffffu128) as u64;
                let hi = ((p >> 16u128) & 0xffffu128) as u64;
                (lo, hi, hi != 0u64)
            }
            Width::W32 => {
                let lo = (p & 0xffff_ffffu128) as u64;
                let hi = ((p >> 32u128) & 0xffff_ffffu128) as u64;
                (lo, hi, hi != 0u64)
            }
            Width::W64 => {
                let lo = (p & 0xffff_ffff_ffff_ffffu128) as u64;
                let hi = (p >> 64u128) as u64;
                (lo, hi, hi != 0u64)
            }
        }
    } else {
        let sa = spec_sign_extend(ua, w, Width::W64) as i64;
        let sb = spec_sign_extend(ub, w, Width::W64) as i64;
        let p: i128 = mul(sa as i128, sb as i128);
        let pu: u128 = p as u128;
        match w {
            Width::W8 => {
                let lo = (pu & 0xffffu128) as u64;
                let sext = (spec_sign_extend(lo & 0xffu64, Width::W8, Width::W16));
                (lo, (lo >> 8u64) & 0xffu64, lo != sext)
            }
            Width::W16 => {
                let lo = (pu & 0xffffu128) as u64;
                let hi = ((pu >> 16u128) & 0xffffu128) as u64;
                let full32 = lo | (hi << 16u64);
                let sext = spec_sign_extend(lo, Width::W16, Width::W32);
                (lo, hi, full32 != sext)
            }
            Width::W32 => {
                let lo = (pu & 0xffff_ffffu128) as u64;
                let hi = ((pu >> 32u128) & 0xffff_ffffu128) as u64;
                let full64 = lo | (hi << 32u64);
                let sext = spec_sign_extend(lo, Width::W32, Width::W64);
                (lo, hi, full64 != sext)
            }
            Width::W64 => {
                let lo = (pu & 0xffff_ffff_ffff_ffffu128) as u64;
                let hi = (pu >> 64u128) as u64;
                let sign_ext_hi = if (lo & 0x8000_0000_0000_0000u64) != 0u64 {
                    0xffff_ffff_ffff_ffffu64
                } else {
                    0u64
                };
                (lo, hi, hi != sign_ext_hi)
            }
        }
    }
}

pub fn compute_mul128(signed: bool, w: Width, a: u64, b: u64) -> (out: (u64, u64, bool))
    ensures
        out == spec_compute_mul128(signed, w, a, b),
{
    proof { reveal(spec_compute_mul128); }
    let mask = width_mask(w);
    let ua = a & mask;
    let ub = b & mask;
    if !signed {
        let p: u128 = (ua as u128).wrapping_mul(ub as u128);
        assert((ua as u128) * (ub as u128) <= 0xffff_ffff_ffff_ffffu128 * 0xffff_ffff_ffff_ffffu128)
            by (nonlinear_arith)
            requires ua <= 0xffff_ffff_ffff_ffffu64, ub <= 0xffff_ffff_ffff_ffffu64;
        match w {
            Width::W8 => {
                let lo = (p & 0xffff) as u64;
                let hi = ((p >> 8) & 0xff) as u64;
                (lo, hi, hi != 0)
            }
            Width::W16 => {
                let lo = (p & 0xffff) as u64;
                let hi = ((p >> 16) & 0xffff) as u64;
                (lo, hi, hi != 0)
            }
            Width::W32 => {
                let lo = (p & 0xffff_ffff) as u64;
                let hi = ((p >> 32) & 0xffff_ffff) as u64;
                (lo, hi, hi != 0)
            }
            Width::W64 => {
                let lo = (p & 0xffff_ffff_ffff_ffff) as u64;
                let hi = (p >> 64) as u64;
                (lo, hi, hi != 0)
            }
        }
    } else {
        let sa = sign_extend_val(ua, w, Width::W64) as i64;
        let sb = sign_extend_val(ub, w, Width::W64) as i64;
        assert(-0x4000_0000_0000_0000_0000_0000_0000_0000i128 <= (sa as i128) * (sb as i128)
            && (sa as i128) * (sb as i128) <= 0x4000_0000_0000_0000_0000_0000_0000_0000i128)
            by (nonlinear_arith)
            requires
                -0x8000_0000_0000_0000i128 <= (sa as i128) <= 0x7fff_ffff_ffff_ffffi128,
                -0x8000_0000_0000_0000i128 <= (sb as i128) <= 0x7fff_ffff_ffff_ffffi128;
        let p: i128 = (sa as i128).wrapping_mul(sb as i128);
        let pu: u128 = p as u128;
        match w {
            Width::W8 => {
                let lo = (pu & 0xffff) as u64;
                let sext = sign_extend_val(lo & 0xff, Width::W8, Width::W16);
                (lo, (lo >> 8) & 0xff, lo != sext)
            }
            Width::W16 => {
                let lo = (pu & 0xffff) as u64;
                let hi = ((pu >> 16) & 0xffff) as u64;
                let full32 = lo | (hi << 16);
                let sext = sign_extend_val(lo, Width::W16, Width::W32);
                (lo, hi, full32 != sext)
            }
            Width::W32 => {
                let lo = (pu & 0xffff_ffff) as u64;
                let hi = ((pu >> 32) & 0xffff_ffff) as u64;
                let full64 = lo | (hi << 32);
                let sext = sign_extend_val(lo, Width::W32, Width::W64);
                (lo, hi, full64 != sext)
            }
            Width::W64 => {
                let lo = (pu & 0xffff_ffff_ffff_ffff) as u64;
                let hi = (pu >> 64) as u64;
                let sign_ext_hi = if (lo & 0x8000_0000_0000_0000) != 0 {
                    0xffff_ffff_ffff_ffff
                } else {
                    0
                };
                (lo, hi, hi != sign_ext_hi)
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_compute_div(
    signed: bool,
    w: Width,
    lo: u64,
    hi: u64,
    divisor: u64,
) -> Option<(u64, u64)> {
    let mask = spec_width_mask(w);
    let d = divisor & mask;
    if d == 0u64 {
        None
    } else if !signed {
        let num: u128 = match w {
            Width::W8 => (lo & 0xffffu64) as u128,
            Width::W16 => ((lo & 0xffffu64) as u128) | (((hi & 0xffffu64) as u128) << 16u128),
            Width::W32 => ((lo & 0xffff_ffffu64) as u128) | (((hi & 0xffff_ffffu64) as u128) << 32u128),
            Width::W64 => (lo as u128) | ((hi as u128) << 64u128),
        };
        let q: u128 = num / (d as u128);
        let r: u128 = num % (d as u128);
        if q > (mask as u128) {
            None
        } else {
            Some((q as u64, r as u64))
        }
    } else {
        // Signed idiv: only allowed on non-overflowing public operands
        None
    }
}

pub fn compute_div(
    signed: bool,
    w: Width,
    lo: u64,
    hi: u64,
    divisor: u64,
) -> (out: Option<(u64, u64)>)
    ensures
        out == spec_compute_div(signed, w, lo, hi, divisor),
{
    proof { reveal(spec_compute_div); }
    let mask = width_mask(w);
    let d = divisor & mask;
    if d == 0 {
        None
    } else if !signed {
        let num: u128 = match w {
            Width::W8 => (lo & 0xffff) as u128,
            Width::W16 => ((lo & 0xffff) as u128) | (((hi & 0xffff) as u128) << 16),
            Width::W32 => ((lo & 0xffff_ffff) as u128) | (((hi & 0xffff_ffff) as u128) << 32),
            Width::W64 => (lo as u128) | ((hi as u128) << 64),
        };
        let q: u128 = num / (d as u128);
        let r: u128 = num % (d as u128);
        if q > (mask as u128) {
            None
        } else {
            Some((q as u64, r as u64))
        }
    } else {
        None
    }
}

// ============================================================================
// Formal Concrete Machine, Leakage Observation, & Relational Non-Interference
// ============================================================================

/// Port I/O leakage observation (`IN` exposes port + width; `OUT` exposes port + width + value,
/// capturing all `COM1` `0x3f8..=0x3fd` serial writes, PIC EOIs `0xa0`/`0x20`, CMOS, and Virtio Legacy I/O).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PortIoObs {
    In { port: u16, width: Width },
    Out { port: u16, width: Width, val: u32 },
}

/// Side-channel and external-sink leakage observation emitted by a single `x86_64` instruction step.
///
/// Two concrete executions are constant-time indistinguishable if and only if
/// they emit identical `SpecObs` events at every step of execution.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpecObs {
    pub rip: u64,
    pub next_rip: u64,
    pub mem_read: Option<(u64, u8)>,
    pub mem_write: Option<(u64, u8)>,
    pub dyn_shift: Option<u8>,
    pub var_time_operands: Option<(u64, u64, u64)>,
    pub rep_active: Option<(bool, bool)>,
    pub port_io: Option<PortIoObs>,
    pub sink_write: Option<(u8, u64)>,
}

/// Concrete `x86_64` architectural state (`16` 64-bit GPRs as `128` flat bytes,
/// `RFLAGS` + `IF`, `RIP`, interrupt vector target `irq_handler_rip`, byte-addressed
/// memory with read/write/sink/DMA maps, and private hardware RNG stream `rng_tape`).
pub struct SpecConcreteState {
    pub regs: Seq<u8>,
    /// 16 × 32-byte `YMM0..YMM15` vector registers (`512` bytes).
    pub ymm: Seq<u8>,
    pub flags: ArchFlags,
    pub if_flag: bool,
    pub rip: u64,
    pub irq_handler_rip: u64,
    pub mem_readable: Map<u64, bool>,
    pub mem_writable: Map<u64, bool>,
    pub mem_sink: Map<u64, bool>,
    pub mem_dma: Map<u64, bool>,
    pub mem: Map<u64, u8>,
    pub rng_tape: Map<nat, u64>,
    pub rng_pos: nat,
}

/// Public external hardware, Virtio DMA, interrupt, and Intel-SDM-undefined input
/// at a single execution step.
pub struct ExtStepInput {
    pub port_in_val: u32,
    pub cpuid_out: (u32, u32, u32, u32),
    pub rdtsc_val: u64,
    pub rng_ok: bool,
    pub irq_deliver: bool,
    pub dma_writes: Seq<(u64, u8)>,
    pub undef_flags: ArchFlags,
    pub undef_val: u64,
}

pub open spec fn spec_default_ext_input() -> ExtStepInput {
    ExtStepInput {
        port_in_val: 0u32,
        cpuid_out: (0u32, 0u32, 0u32, 0u32),
        rdtsc_val: 0u64,
        rng_ok: true,
        irq_deliver: false,
        dma_writes: Seq::empty(),
        undef_flags: ArchFlags {
            cf: false,
            pf: false,
            af: false,
            zf: false,
            sf: false,
            of: false,
            df: false,
        },
        undef_val: 0u64,
    }
}

/// Hardware-contract declassification boundary identifier (`RP-1`..`RP-10`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseId {
    Rp1,
    Rp2,
    Rp3,
    Rp4,
    Rp5,
    Rp6,
    Rp7,
    Rp8,
    Rp9,
    Rp10,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseValSource {
    Const(u64),
    Reg { reg: u8, width: Width },
    StackSlot { disp: u32, width: Width },
    /// Address of a stack-local buffer `rsp.wrapping_add(disp as u64)` (no memory load).
    StackAddr { disp: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseWhat {
    Reg { reg: u8, width: Width },
    MemSlice { ptr_src: ReleaseValSource, len_src: ReleaseValSource, max_len: u64 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReleasePointSpec {
    pub id: ReleaseId,
    pub rip: u64,
    pub what: ReleaseWhat,
}

pub struct ReleasedValue {
    pub id: ReleaseId,
    pub rip: u64,
    pub bytes: Seq<u8>,
}

/// Relational constant-time abstract machine state.
pub struct SpecRelState {
    pub regs: Seq<SecByte>,
    /// Optional 16 × 32-byte relational `YMM0..YMM15` bank (`None` for scalar functions).
    pub ymm: Option<Seq<SecByte>>,
    pub flags: RelFlags,
    pub if_flag: SecBit,
    pub rip: u64,
    pub irq_handler_rip: Option<u64>,
    pub mem_readable: Map<u64, bool>,
    pub mem_writable: Map<u64, bool>,
    pub mem_sink: Map<u64, bool>,
    pub mem_dma: Map<u64, bool>,
    pub mem: Map<u64, SecByte>,
}

pub open spec fn sec_bit_matches(rb: SecBit, cb: bool) -> bool {
    match rb {
        SecBit::Public(b) => cb == b,
        SecBit::Secret => true,
    }
}

pub open spec fn flags_match(rf: RelFlags, cf: ArchFlags) -> bool {
    sec_bit_matches(rf.cf, cf.cf)
        && sec_bit_matches(rf.pf, cf.pf)
        && sec_bit_matches(rf.af, cf.af)
        && sec_bit_matches(rf.zf, cf.zf)
        && sec_bit_matches(rf.sf, cf.sf)
        && sec_bit_matches(rf.of, cf.of)
        && sec_bit_matches(rf.df, cf.df)
}

pub open spec fn sec_byte_matches(sb: SecByte, env: Seq<u8>, cb: u8) -> bool {
    match sb {
        SecByte::Public(v) => cb == v,
        SecByte::Param(slot) => (slot as int) < env.len() && cb == env[slot as int],
        SecByte::CallerXmm(slot) => (slot as int) < 160 && ((slot as int) + 128) < env.len() && cb == env[(slot as int) + 128],
        SecByte::Secret => true,
    }
}

/// Relational state matching invariant connecting abstract `SpecRelState` to
/// any concrete `x86_64` machine state `s` under caller environment `env`.
pub open spec fn rel_matches(rel: SpecRelState, env: Seq<u8>, s: SpecConcreteState) -> bool {
    rel.regs.len() == 128
        && s.regs.len() == 128
        && s.ymm.len() == 512
        && env.len() >= 64
        && s.rip == rel.rip
        && flags_match(rel.flags, s.flags)
        && sec_bit_matches(rel.if_flag, s.if_flag)
        && (match rel.irq_handler_rip {
            None => true,
            Some(h) => s.irq_handler_rip == h,
        })
        && s.mem_readable == rel.mem_readable
        && s.mem_writable == rel.mem_writable
        && s.mem_sink == rel.mem_sink
        && (forall|a: u64| #[trigger] rel.mem_readable[a] ==> (s.mem_dma[a] == rel.mem_dma[a]))
        && (forall|i: int| 0 <= i < 128 ==> sec_byte_matches(#[trigger] rel.regs[i], env, s.regs[i]))
        && crate::isa::simd::spec_rel_matches_ymm(rel.ymm, s.ymm, env)
        && (forall|a: u64| #[trigger] rel.mem_readable[a] ==> sec_byte_matches(rel.mem[a], env, s.mem[a]))
}

/// Permission-superset relational state matching invariant: identical to `rel_matches`
/// except `s` may map additional readable/writable memory beyond `rel`'s regions
/// (such as the 128 B ISR stack headroom below `regions[0]` and hardware-writable stack
/// pages covering read-only `StackRetAddr` regions), while agreeing with `rel.mem_sink`
/// and `rel.mem_dma` on every address readable in `rel`.
pub open spec fn rel_matches_perm_superset(rel: SpecRelState, env: Seq<u8>, s: SpecConcreteState) -> bool {
    rel.regs.len() == 128
        && s.regs.len() == 128
        && s.ymm.len() == 512
        && env.len() >= 64
        && s.rip == rel.rip
        && flags_match(rel.flags, s.flags)
        && sec_bit_matches(rel.if_flag, s.if_flag)
        && (match rel.irq_handler_rip {
            None => true,
            Some(h) => s.irq_handler_rip == h,
        })
        && (forall|a: u64| #[trigger] rel.mem_readable[a] ==> s.mem_readable[a])
        && (forall|a: u64| #[trigger] rel.mem_writable[a] ==> s.mem_writable[a])
        && (forall|a: u64| #[trigger] rel.mem_readable[a] ==> (s.mem_sink[a] == rel.mem_sink[a]))
        && (forall|a: u64| #[trigger] rel.mem_readable[a] ==> (s.mem_dma[a] == rel.mem_dma[a]))
        && (forall|i: int| 0 <= i < 128 ==> sec_byte_matches(#[trigger] rel.regs[i], env, s.regs[i]))
        && crate::isa::simd::spec_rel_matches_ymm(rel.ymm, s.ymm, env)
        && (forall|a: u64| #[trigger] rel.mem_readable[a] ==> sec_byte_matches(rel.mem[a], env, s.mem[a]))
}

pub proof fn lemma_eval_cond_ct_sound(rf: RelFlags, cf: ArchFlags, cc: u8, b: bool)
    requires
        flags_match(rf, cf),
        spec_eval_cond_ct(rf, cc) == SecBit::Public(b),
    ensures
        spec_eval_cond(cf, cc) == b,
{
}

// ============================================================================
// Register & Memory Word Access Specs (Concrete & Relational)
// ============================================================================

pub open spec fn spec_reg_byte_index(reg: u8, w: Width, has_rex: bool, k: int) -> int {
    if w == Width::W8 && !has_rex && 4u8 <= reg && reg < 8u8 {
        ((reg - 4u8) as int) * 8 + 1
    } else {
        (reg as int) * 8 + k
    }
}

#[verifier::opaque]
pub open spec fn spec_read_reg_concrete(regs: Seq<u8>, reg: u8, w: Width, has_rex: bool) -> u64 {
    let b0 = regs[spec_reg_byte_index(reg, w, has_rex, 0)];
    let b1 = if w.spec_bytes() >= 2 { regs[(reg as int) * 8 + 1] } else { 0u8 };
    let b2 = if w.spec_bytes() >= 4 { regs[(reg as int) * 8 + 2] } else { 0u8 };
    let b3 = if w.spec_bytes() >= 4 { regs[(reg as int) * 8 + 3] } else { 0u8 };
    let b4 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 4] } else { 0u8 };
    let b5 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 5] } else { 0u8 };
    let b6 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 6] } else { 0u8 };
    let b7 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 7] } else { 0u8 };
    spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)
}

#[verifier::opaque]
pub open spec fn spec_read_reg_rel(regs: Seq<SecByte>, reg: u8, w: Width, has_rex: bool) -> SecWord {
    let b0 = regs[spec_reg_byte_index(reg, w, has_rex, 0)];
    let b1 = if w.spec_bytes() >= 2 { regs[(reg as int) * 8 + 1] } else { SecByte::Public(0) };
    let b2 = if w.spec_bytes() >= 4 { regs[(reg as int) * 8 + 2] } else { SecByte::Public(0) };
    let b3 = if w.spec_bytes() >= 4 { regs[(reg as int) * 8 + 3] } else { SecByte::Public(0) };
    let b4 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 4] } else { SecByte::Public(0) };
    let b5 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 5] } else { SecByte::Public(0) };
    let b6 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 6] } else { SecByte::Public(0) };
    let b7 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 7] } else { SecByte::Public(0) };
    SecWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] }
}

#[verifier::opaque]
pub open spec fn spec_write_reg_concrete(regs: Seq<u8>, reg: u8, w: Width, has_rex: bool, val: u64) -> Seq<u8> {
    let base = (reg as int) * 8;
    match w {
        Width::W8 => regs.update(spec_reg_byte_index(reg, Width::W8, has_rex, 0), spec_extract_byte(val, 0)),
        Width::W16 => regs
            .update(base + 0, spec_extract_byte(val, 0))
            .update(base + 1, spec_extract_byte(val, 1)),
        Width::W32 => regs
            .update(base + 0, spec_extract_byte(val, 0))
            .update(base + 1, spec_extract_byte(val, 1))
            .update(base + 2, spec_extract_byte(val, 2))
            .update(base + 3, spec_extract_byte(val, 3))
            .update(base + 4, 0u8)
            .update(base + 5, 0u8)
            .update(base + 6, 0u8)
            .update(base + 7, 0u8),
        Width::W64 => regs
            .update(base + 0, spec_extract_byte(val, 0))
            .update(base + 1, spec_extract_byte(val, 1))
            .update(base + 2, spec_extract_byte(val, 2))
            .update(base + 3, spec_extract_byte(val, 3))
            .update(base + 4, spec_extract_byte(val, 4))
            .update(base + 5, spec_extract_byte(val, 5))
            .update(base + 6, spec_extract_byte(val, 6))
            .update(base + 7, spec_extract_byte(val, 7)),
    }
}

#[verifier::opaque]
pub open spec fn spec_write_reg_rel(regs: Seq<SecByte>, reg: u8, w: Width, has_rex: bool, sw: SecWord) -> Seq<SecByte> {
    let base = (reg as int) * 8;
    match w {
        Width::W8 => regs.update(spec_reg_byte_index(reg, Width::W8, has_rex, 0), sw.bytes[0]),
        Width::W16 => regs
            .update(base + 0, sw.bytes[0])
            .update(base + 1, sw.bytes[1]),
        Width::W32 => regs
            .update(base + 0, sw.bytes[0])
            .update(base + 1, sw.bytes[1])
            .update(base + 2, sw.bytes[2])
            .update(base + 3, sw.bytes[3])
            .update(base + 4, SecByte::Public(0))
            .update(base + 5, SecByte::Public(0))
            .update(base + 6, SecByte::Public(0))
            .update(base + 7, SecByte::Public(0)),
        Width::W64 => regs
            .update(base + 0, sw.bytes[0])
            .update(base + 1, sw.bytes[1])
            .update(base + 2, sw.bytes[2])
            .update(base + 3, sw.bytes[3])
            .update(base + 4, sw.bytes[4])
            .update(base + 5, sw.bytes[5])
            .update(base + 6, sw.bytes[6])
            .update(base + 7, sw.bytes[7]),
    }
}

pub open spec fn spec_word_from_public(v: u64) -> SecWord {
    SecWord {
        bytes: [
            SecByte::Public(spec_extract_byte(v, 0)),
            SecByte::Public(spec_extract_byte(v, 1)),
            SecByte::Public(spec_extract_byte(v, 2)),
            SecByte::Public(spec_extract_byte(v, 3)),
            SecByte::Public(spec_extract_byte(v, 4)),
            SecByte::Public(spec_extract_byte(v, 5)),
            SecByte::Public(spec_extract_byte(v, 6)),
            SecByte::Public(spec_extract_byte(v, 7)),
        ],
    }
}

pub open spec fn spec_word_secret() -> SecWord {
    SecWord {
        bytes: [
            SecByte::Secret, SecByte::Secret, SecByte::Secret, SecByte::Secret,
            SecByte::Secret, SecByte::Secret, SecByte::Secret, SecByte::Secret,
        ],
    }
}

#[verifier::opaque]
pub open spec fn spec_word_to_public(sw: SecWord, w: Width) -> Option<u64> {
    match w {
        Width::W8 => match sw.bytes[0] {
            SecByte::Public(b0) => Some(spec_pack_u64(b0, 0, 0, 0, 0, 0, 0, 0)),
            _ => None,
        },
        Width::W16 => match (sw.bytes[0], sw.bytes[1]) {
            (SecByte::Public(b0), SecByte::Public(b1)) => Some(spec_pack_u64(b0, b1, 0, 0, 0, 0, 0, 0)),
            _ => None,
        },
        Width::W32 => match (sw.bytes[0], sw.bytes[1], sw.bytes[2], sw.bytes[3]) {
            (SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3)) =>
                Some(spec_pack_u64(b0, b1, b2, b3, 0, 0, 0, 0)),
            _ => None,
        },
        Width::W64 => match (
            sw.bytes[0], sw.bytes[1], sw.bytes[2], sw.bytes[3],
            sw.bytes[4], sw.bytes[5], sw.bytes[6], sw.bytes[7],
        ) {
            (
                SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3),
                SecByte::Public(b4), SecByte::Public(b5), SecByte::Public(b6), SecByte::Public(b7),
            ) => Some(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)),
            _ => None,
        },
    }
}

pub proof fn lemma_word_to_public_w8(sw: SecWord, c: u8)
    requires
        sw.bytes[0] == SecByte::Public(c),
    ensures
        spec_word_to_public(sw, Width::W8) == Some(spec_pack_u64(c, 0, 0, 0, 0, 0, 0, 0)),
{
    reveal(spec_word_to_public);
}

pub open spec fn spec_word_matches_concrete(sw: SecWord, env: Seq<u8>, val: u64, w: Width) -> bool {
    forall|k: int| 0 <= k < w.spec_bytes() ==>
        sec_byte_matches(#[trigger] sw.bytes[k], env, spec_extract_byte(val, k))
}

pub proof fn lemma_pack_extract_roundtrip(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
)
    ensures
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 0) == b0,
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 1) == b1,
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 2) == b2,
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 3) == b3,
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 4) == b4,
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 5) == b5,
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 6) == b6,
        spec_extract_byte(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7), 7) == b7,
{
    let v = spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7);
    assert(
        ((v & 0xffu64) as u8) == b0
        && (((v >> 8u64) & 0xffu64) as u8) == b1
        && (((v >> 16u64) & 0xffu64) as u8) == b2
        && (((v >> 24u64) & 0xffu64) as u8) == b3
        && (((v >> 32u64) & 0xffu64) as u8) == b4
        && (((v >> 40u64) & 0xffu64) as u8) == b5
        && (((v >> 48u64) & 0xffu64) as u8) == b6
        && (((v >> 56u64) & 0xffu64) as u8) == b7
    ) by (bit_vector)
        requires v == (
            (b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64)
        );
}

pub open spec fn spec_mem_range_ok(perm: Map<u64, bool>, addr: u64, w: Width) -> bool {
    (addr as int) + w.spec_bytes() <= (u64::MAX as int) + 1
        && (forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] perm[(addr + k) as u64])
}

#[verifier::opaque]
pub open spec fn spec_read_mem_concrete(s: SpecConcreteState, addr: u64, w: Width) -> Option<u64> {
    if !spec_mem_range_ok(s.mem_readable, addr, w) {
        None
    } else {
        let b0 = s.mem[addr];
        let b1 = if w.spec_bytes() >= 2 { s.mem[(addr + 1) as u64] } else { 0u8 };
        let b2 = if w.spec_bytes() >= 4 { s.mem[(addr + 2) as u64] } else { 0u8 };
        let b3 = if w.spec_bytes() >= 4 { s.mem[(addr + 3) as u64] } else { 0u8 };
        let b4 = if w.spec_bytes() >= 8 { s.mem[(addr + 4) as u64] } else { 0u8 };
        let b5 = if w.spec_bytes() >= 8 { s.mem[(addr + 5) as u64] } else { 0u8 };
        let b6 = if w.spec_bytes() >= 8 { s.mem[(addr + 6) as u64] } else { 0u8 };
        let b7 = if w.spec_bytes() >= 8 { s.mem[(addr + 7) as u64] } else { 0u8 };
        Some(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7))
    }
}

#[verifier::opaque]
pub open spec fn spec_read_mem_rel(rel: SpecRelState, addr: u64, w: Width) -> Option<SecWord> {
    if !spec_mem_range_ok(rel.mem_readable, addr, w) {
        None
    } else {
        let b0 = rel.mem[addr];
        let b1 = if w.spec_bytes() >= 2 { rel.mem[(addr + 1) as u64] } else { SecByte::Public(0) };
        let b2 = if w.spec_bytes() >= 4 { rel.mem[(addr + 2) as u64] } else { SecByte::Public(0) };
        let b3 = if w.spec_bytes() >= 4 { rel.mem[(addr + 3) as u64] } else { SecByte::Public(0) };
        let b4 = if w.spec_bytes() >= 8 { rel.mem[(addr + 4) as u64] } else { SecByte::Public(0) };
        let b5 = if w.spec_bytes() >= 8 { rel.mem[(addr + 5) as u64] } else { SecByte::Public(0) };
        let b6 = if w.spec_bytes() >= 8 { rel.mem[(addr + 6) as u64] } else { SecByte::Public(0) };
        let b7 = if w.spec_bytes() >= 8 { rel.mem[(addr + 7) as u64] } else { SecByte::Public(0) };
        Some(SecWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] })
    }
}

#[verifier::opaque]
pub open spec fn spec_write_mem_concrete(s: SpecConcreteState, addr: u64, w: Width, val: u64) -> Option<Map<u64, u8>> {
    if !spec_mem_range_ok(s.mem_writable, addr, w) {
        None
    } else {
        let m0 = s.mem.insert(addr, spec_extract_byte(val, 0));
        match w {
            Width::W8 => Some(m0),
            Width::W16 => Some(m0.insert((addr + 1) as u64, spec_extract_byte(val, 1))),
            Width::W32 => Some(
                m0.insert((addr + 1) as u64, spec_extract_byte(val, 1))
                    .insert((addr + 2) as u64, spec_extract_byte(val, 2))
                    .insert((addr + 3) as u64, spec_extract_byte(val, 3))
            ),
            Width::W64 => Some(
                m0.insert((addr + 1) as u64, spec_extract_byte(val, 1))
                    .insert((addr + 2) as u64, spec_extract_byte(val, 2))
                    .insert((addr + 3) as u64, spec_extract_byte(val, 3))
                    .insert((addr + 4) as u64, spec_extract_byte(val, 4))
                    .insert((addr + 5) as u64, spec_extract_byte(val, 5))
                    .insert((addr + 6) as u64, spec_extract_byte(val, 6))
                    .insert((addr + 7) as u64, spec_extract_byte(val, 7))
            ),
        }
    }
}

pub open spec fn spec_sink_bytes_public(
    mem_sink: Map<u64, bool>,
    addr: u64,
    w: Width,
    sw: SecWord,
) -> bool {
    forall|k: int| 0 <= k < w.spec_bytes() && #[trigger] mem_sink[(addr + k) as u64]
        ==> match sw.bytes[k] { SecByte::Public(_) => true, _ => false }
}

#[verifier::opaque]
pub open spec fn spec_sink_write_obs(
    mem_sink: Map<u64, bool>,
    addr: u64,
    w: Width,
    val: u64,
) -> Option<(u8, u64)> {
    let nb = w.spec_bytes();
    let s0 = mem_sink[addr];
    let s1 = nb >= 2 && mem_sink[(addr + 1) as u64];
    let s2 = nb >= 4 && mem_sink[(addr + 2) as u64];
    let s3 = nb >= 4 && mem_sink[(addr + 3) as u64];
    let s4 = nb >= 8 && mem_sink[(addr + 4) as u64];
    let s5 = nb >= 8 && mem_sink[(addr + 5) as u64];
    let s6 = nb >= 8 && mem_sink[(addr + 6) as u64];
    let s7 = nb >= 8 && mem_sink[(addr + 7) as u64];
    let mask: u8 = (if s0 { 1u8 } else { 0u8 })
        | (if s1 { 2u8 } else { 0u8 })
        | (if s2 { 4u8 } else { 0u8 })
        | (if s3 { 8u8 } else { 0u8 })
        | (if s4 { 16u8 } else { 0u8 })
        | (if s5 { 32u8 } else { 0u8 })
        | (if s6 { 64u8 } else { 0u8 })
        | (if s7 { 128u8 } else { 0u8 });
    if mask == 0u8 {
        None
    } else {
        let b0 = if s0 { spec_extract_byte(val, 0) } else { 0u8 };
        let b1 = if s1 { spec_extract_byte(val, 1) } else { 0u8 };
        let b2 = if s2 { spec_extract_byte(val, 2) } else { 0u8 };
        let b3 = if s3 { spec_extract_byte(val, 3) } else { 0u8 };
        let b4 = if s4 { spec_extract_byte(val, 4) } else { 0u8 };
        let b5 = if s5 { spec_extract_byte(val, 5) } else { 0u8 };
        let b6 = if s6 { spec_extract_byte(val, 6) } else { 0u8 };
        let b7 = if s7 { spec_extract_byte(val, 7) } else { 0u8 };
        Some((mask, spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)))
    }
}

pub open spec fn spec_pub_byte_or_zero(sb: SecByte) -> u8 {
    match sb {
        SecByte::Public(v) => v,
        _ => 0u8,
    }
}

#[verifier::opaque]
pub open spec fn spec_sink_write_obs_rel(
    mem_sink: Map<u64, bool>,
    addr: u64,
    w: Width,
    sw: SecWord,
) -> Option<(u8, u64)> {
    let nb = w.spec_bytes();
    let s0 = mem_sink[addr];
    let s1 = nb >= 2 && mem_sink[(addr + 1) as u64];
    let s2 = nb >= 4 && mem_sink[(addr + 2) as u64];
    let s3 = nb >= 4 && mem_sink[(addr + 3) as u64];
    let s4 = nb >= 8 && mem_sink[(addr + 4) as u64];
    let s5 = nb >= 8 && mem_sink[(addr + 5) as u64];
    let s6 = nb >= 8 && mem_sink[(addr + 6) as u64];
    let s7 = nb >= 8 && mem_sink[(addr + 7) as u64];
    let mask: u8 = (if s0 { 1u8 } else { 0u8 })
        | (if s1 { 2u8 } else { 0u8 })
        | (if s2 { 4u8 } else { 0u8 })
        | (if s3 { 8u8 } else { 0u8 })
        | (if s4 { 16u8 } else { 0u8 })
        | (if s5 { 32u8 } else { 0u8 })
        | (if s6 { 64u8 } else { 0u8 })
        | (if s7 { 128u8 } else { 0u8 });
    if mask == 0u8 {
        None
    } else {
        let b0 = if s0 { spec_pub_byte_or_zero(sw.bytes[0]) } else { 0u8 };
        let b1 = if s1 { spec_pub_byte_or_zero(sw.bytes[1]) } else { 0u8 };
        let b2 = if s2 { spec_pub_byte_or_zero(sw.bytes[2]) } else { 0u8 };
        let b3 = if s3 { spec_pub_byte_or_zero(sw.bytes[3]) } else { 0u8 };
        let b4 = if s4 { spec_pub_byte_or_zero(sw.bytes[4]) } else { 0u8 };
        let b5 = if s5 { spec_pub_byte_or_zero(sw.bytes[5]) } else { 0u8 };
        let b6 = if s6 { spec_pub_byte_or_zero(sw.bytes[6]) } else { 0u8 };
        let b7 = if s7 { spec_pub_byte_or_zero(sw.bytes[7]) } else { 0u8 };
        Some((mask, spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)))
    }
}

#[verifier::opaque]
pub open spec fn spec_write_mem_rel(rel: SpecRelState, addr: u64, w: Width, sw: SecWord) -> Option<Map<u64, SecByte>> {
    if !spec_mem_range_ok(rel.mem_writable, addr, w)
        || !spec_sink_bytes_public(rel.mem_sink, addr, w, sw)
    {
        None
    } else {
        let m0 = rel.mem.insert(addr, sw.bytes[0]);
        match w {
            Width::W8 => Some(m0),
            Width::W16 => Some(m0.insert((addr + 1) as u64, sw.bytes[1])),
            Width::W32 => Some(
                m0.insert((addr + 1) as u64, sw.bytes[1])
                    .insert((addr + 2) as u64, sw.bytes[2])
                    .insert((addr + 3) as u64, sw.bytes[3])
            ),
            Width::W64 => Some(
                m0.insert((addr + 1) as u64, sw.bytes[1])
                    .insert((addr + 2) as u64, sw.bytes[2])
                    .insert((addr + 3) as u64, sw.bytes[3])
                    .insert((addr + 4) as u64, sw.bytes[4])
                    .insert((addr + 5) as u64, sw.bytes[5])
                    .insert((addr + 6) as u64, sw.bytes[6])
                    .insert((addr + 7) as u64, sw.bytes[7])
            ),
        }
    }
}

pub open spec fn spec_eval_addr_concrete(s: SpecConcreteState, addr: MemAddr, next_rip: u64) -> Option<u64> {
    let disp_u64 = addr.disp as u64;
    if addr.rip_rel {
        Some(next_rip.wrapping_add(disp_u64))
    } else {
        let base_val: Option<u64> = match addr.base {
            None => Some(0u64),
            Some(b) => if b < 16u8 { Some(spec_read_reg_concrete(s.regs, b, Width::W64, true)) } else { None },
        };
        let idx_val: Option<u64> = match addr.index {
            None => Some(0u64),
            Some((ix, sc)) => if ix < 16u8 && (sc == 1u8 || sc == 2u8 || sc == 4u8 || sc == 8u8) {
                Some(spec_read_reg_concrete(s.regs, ix, Width::W64, true).wrapping_mul(sc as u64))
            } else {
                None
            },
        };
        match (base_val, idx_val) {
            (Some(bv), Some(iv)) => Some(bv.wrapping_add(iv).wrapping_add(disp_u64)),
            _ => None,
        }
    }
}

pub open spec fn spec_eval_addr_ct(rel: SpecRelState, addr: MemAddr, next_rip: u64) -> Option<u64> {
    let disp_u64 = addr.disp as u64;
    if addr.rip_rel {
        Some(next_rip.wrapping_add(disp_u64))
    } else {
        let base_val: Option<u64> = match addr.base {
            None => Some(0u64),
            Some(b) => if b < 16u8 {
                spec_word_to_public(spec_read_reg_rel(rel.regs, b, Width::W64, true), Width::W64)
            } else {
                None
            },
        };
        let idx_val: Option<u64> = match addr.index {
            None => Some(0u64),
            Some((ix, sc)) => if ix < 16u8 && (sc == 1u8 || sc == 2u8 || sc == 4u8 || sc == 8u8) {
                match spec_word_to_public(spec_read_reg_rel(rel.regs, ix, Width::W64, true), Width::W64) {
                    Some(v) => Some(v.wrapping_mul(sc as u64)),
                    None => None,
                }
            } else {
                None
            },
        };
        match (base_val, idx_val) {
            (Some(bv), Some(iv)) => Some(bv.wrapping_add(iv).wrapping_add(disp_u64)),
            _ => None,
        }
    }
}

pub proof fn lemma_read_reg_rel_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    reg: u8,
    w: Width,
    has_rex: bool,
)
    requires
        rel_matches(rel, env, s),
        reg < 16u8,
    ensures
        spec_word_matches_concrete(
            spec_read_reg_rel(rel.regs, reg, w, has_rex),
            env,
            spec_read_reg_concrete(s.regs, reg, w, has_rex),
            w,
        ),
        spec_word_to_public(spec_read_reg_rel(rel.regs, reg, w, has_rex), w).is_some()
            ==> spec_read_reg_concrete(s.regs, reg, w, has_rex)
                == spec_word_to_public(spec_read_reg_rel(rel.regs, reg, w, has_rex), w).unwrap(),
{
    reveal(spec_read_reg_concrete);
    reveal(spec_read_reg_rel);
    reveal(spec_word_to_public);
    let b0 = s.regs[spec_reg_byte_index(reg, w, has_rex, 0)];
    let b1 = if w.spec_bytes() >= 2 { s.regs[(reg as int) * 8 + 1] } else { 0u8 };
    let b2 = if w.spec_bytes() >= 4 { s.regs[(reg as int) * 8 + 2] } else { 0u8 };
    let b3 = if w.spec_bytes() >= 4 { s.regs[(reg as int) * 8 + 3] } else { 0u8 };
    let b4 = if w.spec_bytes() >= 8 { s.regs[(reg as int) * 8 + 4] } else { 0u8 };
    let b5 = if w.spec_bytes() >= 8 { s.regs[(reg as int) * 8 + 5] } else { 0u8 };
    let b6 = if w.spec_bytes() >= 8 { s.regs[(reg as int) * 8 + 6] } else { 0u8 };
    let b7 = if w.spec_bytes() >= 8 { s.regs[(reg as int) * 8 + 7] } else { 0u8 };
    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);

    let idx0 = spec_reg_byte_index(reg, w, has_rex, 0);
    assert(0 <= idx0 < 128);
    assert(sec_byte_matches(rel.regs[idx0], env, s.regs[idx0]));
    if w.spec_bytes() >= 2 {
        assert(sec_byte_matches(rel.regs[(reg as int) * 8 + 1], env, s.regs[(reg as int) * 8 + 1]));
    }
    if w.spec_bytes() >= 4 {
        assert(sec_byte_matches(rel.regs[(reg as int) * 8 + 2], env, s.regs[(reg as int) * 8 + 2]));
        assert(sec_byte_matches(rel.regs[(reg as int) * 8 + 3], env, s.regs[(reg as int) * 8 + 3]));
    }
    if w.spec_bytes() >= 8 {
        assert(sec_byte_matches(rel.regs[(reg as int) * 8 + 4], env, s.regs[(reg as int) * 8 + 4]));
        assert(sec_byte_matches(rel.regs[(reg as int) * 8 + 5], env, s.regs[(reg as int) * 8 + 5]));
        assert(sec_byte_matches(rel.regs[(reg as int) * 8 + 6], env, s.regs[(reg as int) * 8 + 6]));
        assert(sec_byte_matches(rel.regs[(reg as int) * 8 + 7], env, s.regs[(reg as int) * 8 + 7]));
    }
}

pub proof fn lemma_eval_addr_ct_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    addr: MemAddr,
    next_rip: u64,
    ea: u64,
)
    requires
        rel_matches(rel, env, s),
        spec_eval_addr_ct(rel, addr, next_rip) == Some(ea),
    ensures
        spec_eval_addr_concrete(s, addr, next_rip) == Some(ea),
{
    if !addr.rip_rel {
        if let Some(b) = addr.base {
            lemma_read_reg_rel_sound(rel, env, s, b, Width::W64, true);
        }
        if let Some((ix, _sc)) = addr.index {
            lemma_read_reg_rel_sound(rel, env, s, ix, Width::W64, true);
        }
    }
}

pub proof fn lemma_read_mem_rel_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    addr: u64,
    w: Width,
    sw: SecWord,
)
    requires
        rel_matches(rel, env, s),
        spec_read_mem_rel(rel, addr, w) == Some(sw),
    ensures
        spec_read_mem_concrete(s, addr, w).is_some(),
        spec_word_matches_concrete(sw, env, spec_read_mem_concrete(s, addr, w).unwrap(), w),
        spec_word_to_public(sw, w).is_some()
            ==> spec_read_mem_concrete(s, addr, w) == spec_word_to_public(sw, w),
{
    reveal(spec_read_mem_concrete);
    reveal(spec_read_mem_rel);
    reveal(spec_word_to_public);
    assert(rel.mem_readable[(addr + 0) as u64]);
    let b0 = s.mem[addr];
    let b1 = if w.spec_bytes() >= 2 { assert(rel.mem_readable[(addr + 1) as u64]); s.mem[(addr + 1) as u64] } else { 0u8 };
    let b2 = if w.spec_bytes() >= 4 { assert(rel.mem_readable[(addr + 2) as u64]); s.mem[(addr + 2) as u64] } else { 0u8 };
    let b3 = if w.spec_bytes() >= 4 { assert(rel.mem_readable[(addr + 3) as u64]); s.mem[(addr + 3) as u64] } else { 0u8 };
    let b4 = if w.spec_bytes() >= 8 { assert(rel.mem_readable[(addr + 4) as u64]); s.mem[(addr + 4) as u64] } else { 0u8 };
    let b5 = if w.spec_bytes() >= 8 { assert(rel.mem_readable[(addr + 5) as u64]); s.mem[(addr + 5) as u64] } else { 0u8 };
    let b6 = if w.spec_bytes() >= 8 { assert(rel.mem_readable[(addr + 6) as u64]); s.mem[(addr + 6) as u64] } else { 0u8 };
    let b7 = if w.spec_bytes() >= 8 { assert(rel.mem_readable[(addr + 7) as u64]); s.mem[(addr + 7) as u64] } else { 0u8 };
    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
}

pub proof fn lemma_write_reg_rel_sound(
    rel_regs: Seq<SecByte>,
    env: Seq<u8>,
    s_regs: Seq<u8>,
    reg: u8,
    w: Width,
    has_rex: bool,
    sw: SecWord,
    val: u64,
)
    requires
        rel_regs.len() == 128,
        s_regs.len() == 128,
        env.len() >= 64,
        reg < 16u8,
        forall|i: int| 0 <= i < 128 ==> sec_byte_matches(#[trigger] rel_regs[i], env, s_regs[i]),
        spec_word_matches_concrete(sw, env, val, w),
    ensures
        spec_write_reg_rel(rel_regs, reg, w, has_rex, sw).len() == 128,
        spec_write_reg_concrete(s_regs, reg, w, has_rex, val).len() == 128,
        forall|i: int| 0 <= i < 128 ==> sec_byte_matches(
            #[trigger] spec_write_reg_rel(rel_regs, reg, w, has_rex, sw)[i],
            env,
            spec_write_reg_concrete(s_regs, reg, w, has_rex, val)[i],
        ),
{
    reveal(spec_write_reg_concrete);
    reveal(spec_write_reg_rel);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        sec_byte_matches(#[trigger] sw.bytes[k], env, spec_extract_byte(val, k))
    by {};
}

pub proof fn lemma_write_mem_rel_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    addr: u64,
    w: Width,
    sw: SecWord,
    val: u64,
    new_rel_mem: Map<u64, SecByte>,
)
    requires
        rel_matches(rel, env, s),
        spec_word_matches_concrete(sw, env, val, w),
        spec_write_mem_rel(rel, addr, w, sw) == Some(new_rel_mem),
    ensures
        spec_write_mem_concrete(s, addr, w, val).is_some(),
        spec_sink_write_obs(s.mem_sink, addr, w, val)
            == spec_sink_write_obs_rel(rel.mem_sink, addr, w, sw),
        forall|a: u64| #[trigger] rel.mem_readable[a] ==> sec_byte_matches(
            new_rel_mem[a],
            env,
            spec_write_mem_concrete(s, addr, w, val).unwrap()[a],
        ),
{
    reveal(spec_write_mem_concrete);
    reveal(spec_write_mem_rel);
    reveal(spec_sink_write_obs);
    reveal(spec_sink_write_obs_rel);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        sec_byte_matches(#[trigger] sw.bytes[k], env, spec_extract_byte(val, k))
    by {};
    assert((addr + 0) as u64 == addr);
    if rel.mem_sink[(addr + 0) as u64] {
        assert(match sw.bytes[0] { SecByte::Public(_) => true, _ => false });
        assert(sec_byte_matches(sw.bytes[0], env, spec_extract_byte(val, 0)));
    }
    if w.spec_bytes() >= 2 && rel.mem_sink[(addr + 1) as u64] {
        assert(match sw.bytes[1] { SecByte::Public(_) => true, _ => false });
        assert(sec_byte_matches(sw.bytes[1], env, spec_extract_byte(val, 1)));
    }
    if w.spec_bytes() >= 4 {
        if rel.mem_sink[(addr + 2) as u64] {
            assert(match sw.bytes[2] { SecByte::Public(_) => true, _ => false });
            assert(sec_byte_matches(sw.bytes[2], env, spec_extract_byte(val, 2)));
        }
        if rel.mem_sink[(addr + 3) as u64] {
            assert(match sw.bytes[3] { SecByte::Public(_) => true, _ => false });
            assert(sec_byte_matches(sw.bytes[3], env, spec_extract_byte(val, 3)));
        }
    }
    if w.spec_bytes() >= 8 {
        if rel.mem_sink[(addr + 4) as u64] {
            assert(match sw.bytes[4] { SecByte::Public(_) => true, _ => false });
            assert(sec_byte_matches(sw.bytes[4], env, spec_extract_byte(val, 4)));
        }
        if rel.mem_sink[(addr + 5) as u64] {
            assert(match sw.bytes[5] { SecByte::Public(_) => true, _ => false });
            assert(sec_byte_matches(sw.bytes[5], env, spec_extract_byte(val, 5)));
        }
        if rel.mem_sink[(addr + 6) as u64] {
            assert(match sw.bytes[6] { SecByte::Public(_) => true, _ => false });
            assert(sec_byte_matches(sw.bytes[6], env, spec_extract_byte(val, 6)));
        }
        if rel.mem_sink[(addr + 7) as u64] {
            assert(match sw.bytes[7] { SecByte::Public(_) => true, _ => false });
            assert(sec_byte_matches(sw.bytes[7], env, spec_extract_byte(val, 7)));
        }
    }
}

// ============================================================================
// Virtio DMA Updates, RFLAGS Packing, Interrupt Frames, & Release Extraction
// ============================================================================

pub const KERNEL_CS_SEL: u64 = 0x08;
pub const KERNEL_SS_SEL: u64 = 0x10;

pub open spec fn spec_apply_dma_mem(
    mem_dma: Map<u64, bool>,
    mem: Map<u64, u8>,
    dma_writes: Seq<(u64, u8)>,
) -> Map<u64, u8>
    decreases dma_writes.len(),
{
    if dma_writes.len() == 0 {
        mem
    } else {
        let m_prev = spec_apply_dma_mem(mem_dma, mem, dma_writes.drop_last());
        let (addr, b) = dma_writes[dma_writes.len() - 1];
        if mem_dma[addr] {
            m_prev.insert(addr, b)
        } else {
            m_prev
        }
    }
}

pub open spec fn spec_apply_dma(
    s: SpecConcreteState,
    dma_writes: Seq<(u64, u8)>,
) -> SpecConcreteState {
    SpecConcreteState {
        mem: spec_apply_dma_mem(s.mem_dma, s.mem, dma_writes),
        ..s
    }
}

pub proof fn lemma_apply_dma_preserves_non_dma(
    mem_dma: Map<u64, bool>,
    mem: Map<u64, u8>,
    dma_writes: Seq<(u64, u8)>,
    a: u64,
)
    requires
        !mem_dma[a],
    ensures
        spec_apply_dma_mem(mem_dma, mem, dma_writes)[a] == mem[a],
    decreases dma_writes.len(),
{
    if dma_writes.len() > 0 {
        lemma_apply_dma_preserves_non_dma(mem_dma, mem, dma_writes.drop_last(), a);
    }
}

pub proof fn lemma_apply_dma_empty_map_identity(
    s: SpecConcreteState,
    dma_writes: Seq<(u64, u8)>,
)
    requires
        forall|a: u64| !#[trigger] s.mem_dma[a],
    ensures
        spec_apply_dma(s, dma_writes) == s,
    decreases dma_writes.len(),
{
    if dma_writes.len() > 0 {
        lemma_apply_dma_empty_map_identity(s, dma_writes.drop_last());
        let (addr, _b) = dma_writes[dma_writes.len() - 1];
        assert(!s.mem_dma[addr]);
    }
}

pub open spec fn spec_pack_rflags(f: ArchFlags, if_flag: bool) -> u64 {
    0x0002u64
        | (if f.cf { 0x0001u64 } else { 0u64 })
        | (if f.pf { 0x0004u64 } else { 0u64 })
        | (if f.af { 0x0010u64 } else { 0u64 })
        | (if f.zf { 0x0040u64 } else { 0u64 })
        | (if f.sf { 0x0080u64 } else { 0u64 })
        | (if if_flag { 0x0200u64 } else { 0u64 })
        | (if f.df { 0x0400u64 } else { 0u64 })
        | (if f.of { 0x0800u64 } else { 0u64 })
}

pub open spec fn spec_unpack_rflags(rflags: u64) -> (ArchFlags, bool) {
    (
        ArchFlags {
            cf: (rflags & 0x0001u64) != 0u64,
            pf: (rflags & 0x0004u64) != 0u64,
            af: (rflags & 0x0010u64) != 0u64,
            zf: (rflags & 0x0040u64) != 0u64,
            sf: (rflags & 0x0080u64) != 0u64,
            of: (rflags & 0x0800u64) != 0u64,
            df: (rflags & 0x0400u64) != 0u64,
        },
        (rflags & 0x0200u64) != 0u64,
    )
}

pub proof fn lemma_pack_unpack_rflags_roundtrip(f: ArchFlags, if_flag: bool)
    ensures
        spec_unpack_rflags(spec_pack_rflags(f, if_flag)) == (f, if_flag),
{
    let r = spec_pack_rflags(f, if_flag);
    let c: u64 = if f.cf { 0x0001u64 } else { 0u64 };
    let p: u64 = if f.pf { 0x0004u64 } else { 0u64 };
    let a: u64 = if f.af { 0x0010u64 } else { 0u64 };
    let z: u64 = if f.zf { 0x0040u64 } else { 0u64 };
    let s: u64 = if f.sf { 0x0080u64 } else { 0u64 };
    let i: u64 = if if_flag { 0x0200u64 } else { 0u64 };
    let d: u64 = if f.df { 0x0400u64 } else { 0u64 };
    let o: u64 = if f.of { 0x0800u64 } else { 0u64 };
    assert(
        (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0001u64) != 0u64) == (c != 0u64)
        && (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0004u64) != 0u64) == (p != 0u64)
        && (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0010u64) != 0u64) == (a != 0u64)
        && (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0040u64) != 0u64) == (z != 0u64)
        && (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0080u64) != 0u64) == (s != 0u64)
        && (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0200u64) != 0u64) == (i != 0u64)
        && (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0400u64) != 0u64) == (d != 0u64)
        && (((0x0002u64 | c | p | a | z | s | i | d | o) & 0x0800u64) != 0u64) == (o != 0u64)
    ) by (bit_vector)
        requires
            c == 0u64 || c == 0x0001u64,
            p == 0u64 || p == 0x0004u64,
            a == 0u64 || a == 0x0010u64,
            z == 0u64 || z == 0x0040u64,
            s == 0u64 || s == 0x0080u64,
            i == 0u64 || i == 0x0200u64,
            d == 0u64 || d == 0x0400u64,
            o == 0u64 || o == 0x0800u64;
}

pub proof fn lemma_pack_rflags_if1_df0_mask(f: ArchFlags)
    requires
        !f.df,
    ensures
        (spec_pack_rflags(f, true) & 0x0600u64) == 0x0200u64,
{
    let c: u64 = if f.cf { 0x0001u64 } else { 0u64 };
    let p: u64 = if f.pf { 0x0004u64 } else { 0u64 };
    let a: u64 = if f.af { 0x0010u64 } else { 0u64 };
    let z: u64 = if f.zf { 0x0040u64 } else { 0u64 };
    let s: u64 = if f.sf { 0x0080u64 } else { 0u64 };
    let o: u64 = if f.of { 0x0800u64 } else { 0u64 };
    assert(((0x0002u64 | c | p | a | z | s | 0x0200u64 | 0u64 | o) & 0x0600u64) == 0x0200u64)
        by (bit_vector)
        requires
            c == 0u64 || c == 0x0001u64,
            p == 0u64 || p == 0x0004u64,
            a == 0u64 || a == 0x0010u64,
            z == 0u64 || z == 0x0040u64,
            s == 0u64 || s == 0x0080u64,
            o == 0u64 || o == 0x0800u64;
}

pub proof fn lemma_unpack_rflags_if1_df0_mask(rflags: u64)
    requires
        (rflags & 0x0600u64) == 0x0200u64,
    ensures
        !spec_unpack_rflags(rflags).0.df,
        spec_unpack_rflags(rflags).1,
{
    assert((rflags & 0x0400u64) == 0u64 && (rflags & 0x0200u64) != 0u64)
        by (bit_vector)
        requires
            (rflags & 0x0600u64) == 0x0200u64;
}

pub open spec fn spec_eval_release_val_source(
    s: SpecConcreteState,
    src: ReleaseValSource,
) -> Option<u64> {
    match src {
        ReleaseValSource::Const(v) => Some(v),
        ReleaseValSource::Reg { reg, width } => if reg < 16u8 {
            Some(spec_read_reg_concrete(s.regs, reg, width, true) & spec_width_mask(width))
        } else {
            None
        },
        ReleaseValSource::StackSlot { disp, width } => {
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            let slot_ea = rsp.wrapping_add(disp as u64);
            match spec_read_mem_concrete(s, slot_ea, width) {
                Some(v) => Some(v & spec_width_mask(width)),
                None => None,
            }
        }
        ReleaseValSource::StackAddr { disp } => {
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            Some(rsp.wrapping_add(disp as u64))
        }
    }
}

pub open spec fn spec_eval_one_release(
    s: SpecConcreteState,
    rp: ReleasePointSpec,
) -> Option<ReleasedValue> {
    match rp.what {
        ReleaseWhat::Reg { reg, width } => if reg < 16u8 {
            let v = spec_read_reg_concrete(s.regs, reg, width, true);
            Some(ReleasedValue {
                id: rp.id,
                rip: rp.rip,
                bytes: Seq::new(width.spec_bytes() as nat, |k: int| spec_extract_byte(v, k)),
            })
        } else {
            None
        },
        ReleaseWhat::MemSlice { ptr_src, len_src, max_len } => {
            match (
                spec_eval_release_val_source(s, ptr_src),
                spec_eval_release_val_source(s, len_src),
            ) {
                (Some(ptr), Some(len)) => {
                    if len <= max_len
                        && (ptr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(ptr + k) as u64])
                    {
                        Some(ReleasedValue {
                            id: rp.id,
                            rip: rp.rip,
                            bytes: Seq::new(len as nat, |k: int| s.mem[(ptr + k) as u64]),
                        })
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
    }
}

pub open spec fn spec_collect_releases_at_rip(
    rps: Seq<ReleasePointSpec>,
    s: SpecConcreteState,
) -> Option<Seq<ReleasedValue>>
    decreases rps.len(),
{
    if rps.len() == 0 {
        Some(Seq::empty())
    } else {
        match spec_collect_releases_at_rip(rps.drop_last(), s) {
            None => None,
            Some(prefix) => {
                let last = rps[rps.len() - 1];
                if last.rip == s.rip {
                    match spec_eval_one_release(s, last) {
                        Some(rv) => Some(prefix.push(rv)),
                        None => None,
                    }
                } else {
                    Some(prefix)
                }
            }
        }
    }
}


// ============================================================================
// Shared Address-Space & Register-Index Helpers
// ============================================================================

pub open spec fn spec_ranges_disjoint(b1: u64, l1: nat, b2: u64, l2: nat) -> bool {
    l1 == 0 || l2 == 0 || (b1 as int) + (l1 as int) <= (b2 as int) || (b2 as int) + (l2 as int) <= (b1 as int)
}

pub open spec fn spec_all_u64_seq() -> Seq<u64> {
    Seq::new((u64::MAX as nat) + 1, |i: int| i as u64)
}

pub open spec fn spec_all_u64_set() -> vstd::set::Set<u64> {
    spec_all_u64_seq().to_set()
}

pub proof fn lemma_all_u64_set_contains(a: u64)
    ensures
        spec_all_u64_set().contains(a),
{
    assert(spec_all_u64_seq()[a as int] == a);
}

pub fn reg_byte_index_exec(reg: u8, w: Width, has_rex: bool, k: usize) -> (idx: usize)
    requires
        reg < 16,
        k < 8,
    ensures
        idx < 128,
        idx as int == spec_reg_byte_index(reg, w, has_rex, k as int),
{
    if matches!(w, Width::W8) && !has_rex && 4 <= reg && reg < 8 {
        ((reg - 4) as usize) * 8 + 1
    } else {
        (reg as usize) * 8 + k
    }
}

} // verus!
