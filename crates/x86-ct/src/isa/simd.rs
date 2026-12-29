//! VEX-encoded 128/256-bit SIMD + legacy SSE2 `PXOR` ISA definitions, byte-exact
//! concrete semantics (including FIPS 197 AES and GF(2) `VPCLMULQDQ`), and
//! relational constant-time non-interference proofs.

use crate::isa::model::*;
use vstd::prelude::*;

verus! {

/// Element width for packed integer/broadcast SIMD operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimdElemWidth {
    B8,
    W16,
    D32,
    Q64,
}

/// 2-source (or 1-source + reg) packed SIMD ALU / permute / crypto ops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimdAluOp {
    Vpxor,
    Vpand,
    Vpandn,
    Vpor,
    Vpaddb,
    Vpaddw,
    Vpaddd,
    Vpaddq,
    Vpsubb,
    Vpsubw,
    Vpsubd,
    Vpsubq,
    Vpmullw,
    Vpmulhw,
    Vpmulhuw,
    Vpmuludq,
    Vpcmpgtw,
    Vpcmpeqb,
    Vpcmpeqw,
    Vpcmpeqd,
    Vpshufb,
    Vpunpcklbw,
    Vpunpcklwd,
    Vpunpckldq,
    Vpunpcklqdq,
    Vpunpckhbw,
    Vpunpckhwd,
    Vpunpckhdq,
    Vpunpckhqdq,
    Vpermd,
    Vaesenc,
    Vaesenclast,
}

/// Immediate-count packed shift ops (`VPSLL*`, `VPSRL*`, `VPSRA*`, `VPSLLDQ`, `VPSRLDQ`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimdShiftImmOp {
    Vpsllw,
    Vpslld,
    Vpsllq,
    Vpsrlw,
    Vpsrld,
    Vpsrlq,
    Vpsraw,
    Vpsrad,
    Vpslldq,
    Vpsrldq,
}

/// Single-source immediate shuffle / permute / AES keygen ops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimdShuffleImmOp {
    Vpshufd,
    Vpshuflw,
    Vpshufhw,
    Vpermq,
    Vaeskeygenassist,
}

/// Two-source immediate align / permute / insert / blend / carryless-mul ops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimdBinImmOp {
    Vpalignr,
    Vperm2i128,
    Vinserti128,
    Vpblendd,
    Vpblendw,
    Vpclmulqdq,
}

/// Decoded SIMD instruction (VEX 128/256-bit subset + legacy SSE2 `PXOR` reg-reg).
#[allow(inconsistent_fields)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimdInst {
    VmovdquLoad { is_256: bool, dst: u8, src: MemAddr },
    VmovdquStore { is_256: bool, dst: MemAddr, src: u8 },
    VmovdquReg { is_256: bool, dst: u8, src: u8 },
    VmovdqaLoad { is_256: bool, dst: u8, src: MemAddr },
    VmovdqaStore { is_256: bool, dst: MemAddr, src: u8 },
    VmovdqaReg { is_256: bool, dst: u8, src: u8 },
    VmovdToXmm { dst: u8, src: RegOrMem },
    VmovqToXmm { dst: u8, src: RegOrMem },
    VmovdFromXmm { dst: RegOrMem, src: u8 },
    VmovqFromXmm { dst: RegOrMem, src: u8 },
    Vpbroadcast {
        is_256: bool,
        elem: SimdElemWidth,
        dst: u8,
        src_is_mem: bool,
        src_reg: u8,
        src_mem: MemAddr,
    },
    Vbroadcasti128 { dst: u8, src: MemAddr },
    SimdBin {
        op: SimdAluOp,
        is_256: bool,
        dst: u8,
        src1: u8,
        src2_is_mem: bool,
        src2_reg: u8,
        src2_mem: MemAddr,
    },
    PxorSse { dst: u8, src: u8 },
    SimdShiftImm {
        op: SimdShiftImmOp,
        is_256: bool,
        dst: u8,
        src: u8,
        imm: u8,
    },
    SimdShuffleImm {
        op: SimdShuffleImmOp,
        is_256: bool,
        dst: u8,
        src_is_mem: bool,
        src_reg: u8,
        src_mem: MemAddr,
        imm: u8,
    },
    SimdBinImm {
        op: SimdBinImmOp,
        is_256: bool,
        dst: u8,
        src1: u8,
        src2_is_mem: bool,
        src2_reg: u8,
        src2_mem: MemAddr,
        imm: u8,
    },
    Vextracti128 {
        dst_is_mem: bool,
        dst_reg: u8,
        dst_mem: MemAddr,
        src: u8,
        imm: u8,
    },
    Vzeroupper,
    Vzeroall,
}

// ============================================================================
// Shared Architectural Helpers for YMM (`Seq<u8>` / `Seq<SecByte>`, len 512)
// ============================================================================

pub const YMM_TOTAL_BYTES: usize = 512;
pub const NV_XMM_TOTAL_BYTES: usize = 160;

/// Read the 32-byte `YMM[reg]` slice from a 512-byte architectural vector bank.
pub open spec fn spec_read_ymm_concrete(ymm: Seq<u8>, reg: u8) -> Seq<u8> {
    let base = (reg as int) * 32;
    Seq::new(32, |i: int| ymm[base + i])
}

/// Write 32 bytes into `YMM[reg]` (when `!is_256`, callers pass zeroes in `[16..32]`).
pub open spec fn spec_write_ymm_concrete(ymm: Seq<u8>, reg: u8, val: Seq<u8>) -> Seq<u8> {
    let base = (reg as int) * 32;
    Seq::new(512, |i: int|
        if base <= i && i < base + 32 {
            val[i - base]
        } else {
            ymm[i]
        }
    )
}

/// Write low 16 bytes into `XMM[reg]` while preserving `YMM[reg][255:128]` (legacy SSE2).
pub open spec fn spec_write_xmm_preserve_upper_concrete(ymm: Seq<u8>, reg: u8, val16: Seq<u8>) -> Seq<u8> {
    let base = (reg as int) * 32;
    Seq::new(512, |i: int|
        if base <= i && i < base + 16 {
            val16[i - base]
        } else {
            ymm[i]
        }
    )
}

/// Zero `YMM[reg][255:128]` for every `reg in 0..16` (`VZEROUPPER`).
pub open spec fn spec_vzeroupper_concrete(ymm: Seq<u8>) -> Seq<u8> {
    Seq::new(512, |i: int|
        if (i % 32) >= 16 { 0u8 } else { ymm[i] }
    )
}

/// Zero all 512 bytes (`VZEROALL`).
pub open spec fn spec_vzeroall_concrete() -> Seq<u8> {
    Seq::new(512, |_i: int| 0u8)
}

/// Read the 32-byte relational `YMM[reg]` slice.
pub open spec fn spec_read_ymm_rel(ymm: Seq<SecByte>, reg: u8) -> Seq<SecByte> {
    let base = (reg as int) * 32;
    Seq::new(32, |i: int| ymm[base + i])
}

/// Write 32 relational bytes into `YMM[reg]`.
pub open spec fn spec_write_ymm_rel(ymm: Seq<SecByte>, reg: u8, val: Seq<SecByte>) -> Seq<SecByte> {
    let base = (reg as int) * 32;
    Seq::new(512, |i: int|
        if base <= i && i < base + 32 {
            val[i - base]
        } else {
            ymm[i]
        }
    )
}

/// Write low 16 relational bytes into `XMM[reg]` while preserving upper 128 bits (legacy SSE2).
pub open spec fn spec_write_xmm_preserve_upper_rel(ymm: Seq<SecByte>, reg: u8, val16: Seq<SecByte>) -> Seq<SecByte> {
    let base = (reg as int) * 32;
    Seq::new(512, |i: int|
        if base <= i && i < base + 16 {
            val16[i - base]
        } else {
            ymm[i]
        }
    )
}

/// Zero upper 128 bits of all 16 YMM registers (`VZEROUPPER`).
pub open spec fn spec_vzeroupper_rel(ymm: Seq<SecByte>) -> Seq<SecByte> {
    Seq::new(512, |i: int|
        if (i % 32) >= 16 { SecByte::Public(0u8) } else { ymm[i] }
    )
}

/// Zero all 512 relational bytes (`VZEROALL`).
pub open spec fn spec_vzeroall_rel() -> Seq<SecByte> {
    Seq::new(512, |_i: int| SecByte::Public(0u8))
}

/// Extract the 160 MS x64 non-volatile `XMM6..XMM15[127:0]` bytes from a 512-byte YMM bank.
pub open spec fn spec_nv_xmm_bytes(ymm: Seq<u8>) -> Seq<u8> {
    Seq::new(160, |i: int| {
        let reg = 6 + (i / 16);
        let b = i % 16;
        ymm[reg * 32 + b]
    })
}

/// Extracts MS x64 non-volatile `XMM6..XMM15[127:0]` (`160` bytes) in `CallerXmm` slot order.
pub open spec fn spec_xmm6_15_bytes(ymm: Seq<u8>) -> Seq<u8> {
    Seq::new(160, |slot: int| {
        let r = slot / 16 + 6;
        let b = slot % 16;
        ymm[r * 32 + b]
    })
}

/// Entry relational vector state for a `uses_simd == true` leaf function:
/// - `XMM6..XMM15[127:0]` bound to `SecByte::CallerXmm((reg - 6) * 16 + b)`
/// - `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` bound to `SecByte::Secret`
pub open spec fn spec_simd_entry_ymm_rel() -> Seq<SecByte> {
    Seq::new(512, |i: int| {
        let reg = i / 32;
        let b = i % 32;
        if reg >= 6 && b < 16 {
            SecByte::CallerXmm(((reg - 6) * 16 + b) as u8)
        } else {
            SecByte::Secret
        }
    })
}

/// Zero-residue exit relational vector state for a `uses_simd == true` leaf function:
/// - `XMM6..XMM15[127:0]` equal to `SecByte::CallerXmm((reg - 6) * 16 + b)`
/// - `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` equal to `SecByte::Public(0u8)`
pub open spec fn spec_simd_exit_ymm_rel() -> Seq<SecByte> {
    Seq::new(512, |i: int| {
        let reg = i / 32;
        let b = i % 32;
        if reg >= 6 && b < 16 {
            SecByte::CallerXmm(((reg - 6) * 16 + b) as u8)
        } else {
            SecByte::Public(0u8)
        }
    })
}

/// Check optional relational vector bank equality against concrete `ymm`.
pub open spec fn spec_rel_matches_ymm(
    rel_ymm: Option<Seq<SecByte>>,
    s_ymm: Seq<u8>,
    env: Seq<u8>,
) -> bool {
    match rel_ymm {
        None => true,
        Some(ry) => ry.len() == 512 && s_ymm.len() == 512
            && (forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, s_ymm[i])),
    }
}

/// Helper: pack 32 zero-padded bytes from `v` (`len` is 16 or 32).
pub open spec fn spec_zero_upper_32(v: Seq<u8>, is_256: bool) -> Seq<u8> {
    Seq::new(32, |i: int| if is_256 || i < 16 { v[i] } else { 0u8 })
}

pub open spec fn spec_zero_upper_32_rel(v: Seq<SecByte>, is_256: bool) -> Seq<SecByte> {
    Seq::new(32, |i: int| if is_256 || i < 16 { v[i] } else { SecByte::Public(0u8) })
}

pub open spec fn spec_all_pub_32(v: Seq<SecByte>, n: int) -> Option<Seq<u8>> {
    if forall|i: int| 0 <= i < n ==> v[i] is Public {
        Some(Seq::new(32, |i: int|
            if i < n {
                match v[i] {
                    SecByte::Public(b) => b,
                    _ => 0u8,
                }
            } else {
                0u8
            }
        ))
    } else {
        None
    }
}

pub open spec fn spec_vec_from_pub_32(v: Seq<u8>, is_256: bool) -> Seq<SecByte> {
    Seq::new(32, |i: int| if is_256 || i < 16 { SecByte::Public(v[i]) } else { SecByte::Public(0u8) })
}

pub open spec fn spec_vec_secret_32(is_256: bool) -> Seq<SecByte> {
    Seq::new(32, |i: int| if is_256 || i < 16 { SecByte::Secret } else { SecByte::Public(0u8) })
}

pub open spec fn spec_vec_zero_32() -> Seq<SecByte> {
    Seq::new(32, |_i: int| SecByte::Public(0u8))
}

// ============================================================================
// Pure Byte-Slice Memory Helpers (16 B / 32 B)
// ============================================================================

pub open spec fn spec_mem_bytes_readable(m: Map<u64, bool>, ea: u64, n: nat) -> bool {
    (ea as int) + (n as int) <= (u64::MAX as int) + 1
        && (forall|k: int| 0 <= k < n ==> #[trigger] m[(ea as int + k) as u64])
}

pub open spec fn spec_mem_bytes_writable(m: Map<u64, bool>, ea: u64, n: nat) -> bool {
    (ea as int) + (n as int) <= (u64::MAX as int) + 1
        && (forall|k: int| 0 <= k < n ==> #[trigger] m[(ea as int + k) as u64])
}

pub open spec fn spec_mem_bytes_no_sink(m: Map<u64, bool>, ea: u64, n: nat) -> bool {
    (ea as int) + (n as int) <= (u64::MAX as int) + 1
        && (forall|k: int| 0 <= k < n ==> !(#[trigger] m[(ea as int + k) as u64]))
}

pub open spec fn spec_read_vec_mem_concrete(s: SpecConcreteState, ea: u64, n: nat) -> Option<Seq<u8>> {
    if spec_mem_bytes_readable(s.mem_readable, ea, n) {
        Some(Seq::new(32, |i: int| if i < (n as int) { s.mem[(ea as int + i) as u64] } else { 0u8 }))
    } else {
        None
    }
}

pub open spec fn spec_read_vec_mem_rel(rel: SpecRelState, ea: u64, n: nat) -> Option<Seq<SecByte>> {
    if spec_mem_bytes_readable(rel.mem_readable, ea, n) {
        Some(Seq::new(32, |i: int| if i < (n as int) { rel.mem[(ea as int + i) as u64] } else { SecByte::Public(0u8) }))
    } else {
        None
    }
}

pub open spec fn spec_write_vec_mem_concrete(s: SpecConcreteState, ea: u64, n: nat, val: Seq<u8>) -> Option<Map<u64, u8>> {
    if spec_mem_bytes_writable(s.mem_writable, ea, n) && spec_mem_bytes_no_sink(s.mem_sink, ea, n) {
        Some(Map::new(
            spec_all_u64_set(),
            |a: u64| if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                val[(a as int) - (ea as int)]
            } else {
                s.mem[a]
            },
        ))
    } else {
        None
    }
}

pub open spec fn spec_write_vec_mem_rel(rel: SpecRelState, ea: u64, n: nat, val: Seq<SecByte>) -> Option<Map<u64, SecByte>> {
    if spec_mem_bytes_writable(rel.mem_writable, ea, n) && spec_mem_bytes_no_sink(rel.mem_sink, ea, n) {
        Some(Map::new(
            spec_all_u64_set(),
            |a: u64| if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                val[(a as int) - (ea as int)]
            } else {
                rel.mem[a]
            },
        ))
    } else {
        None
    }
}

pub open spec fn spec_elem_width(e: SimdElemWidth) -> Width {
    match e {
        SimdElemWidth::B8 => Width::W8,
        SimdElemWidth::W16 => Width::W16,
        SimdElemWidth::D32 => Width::W32,
        SimdElemWidth::Q64 => Width::W64,
    }
}

pub fn elem_width_exec(e: SimdElemWidth) -> (w: Width)
    ensures w == spec_elem_width(e),
{
    match e {
        SimdElemWidth::B8 => Width::W8,
        SimdElemWidth::W16 => Width::W16,
        SimdElemWidth::D32 => Width::W32,
        SimdElemWidth::Q64 => Width::W64,
    }
}

// ============================================================================
// FIPS 197 GF(2^8) AES Primitives & GF(2) 64x64->128 Carryless Multiply
// ============================================================================

/// Multiplication in GF(2^8) modulo `x^8 + x^4 + x^3 + x + 1` (`0x11b`).
pub open spec fn spec_gf256_xtime(a: u8) -> u8 {
    let hi = (a & 0x80u8) != 0u8;
    let sh = (a << 1u8) as u8;
    if hi { sh ^ 0x1bu8 } else { sh }
}

pub fn gf256_xtime(a: u8) -> (r: u8)
    ensures r == spec_gf256_xtime(a),
{
    let hi = (a & 0x80u8) != 0u8;
    let sh = a << 1u8;
    if hi { sh ^ 0x1bu8 } else { sh }
}

pub open spec fn spec_gf256_mul_iter(a: u8, b: u8, acc: u8, steps: nat) -> u8
    decreases steps,
{
    if steps == 0 {
        acc
    } else {
        let acc2 = if (b & 1u8) != 0u8 { acc ^ a } else { acc };
        spec_gf256_mul_iter(spec_gf256_xtime(a), b >> 1u8, acc2, (steps - 1) as nat)
    }
}

pub open spec fn spec_gf256_mul(a: u8, b: u8) -> u8 {
    spec_gf256_mul_iter(a, b, 0u8, 8)
}

#[allow(clippy::assign_op_pattern)]
pub fn gf256_mul(a: u8, b: u8) -> (r: u8)
    ensures r == spec_gf256_mul(a, b),
{
    let mut aa = a;
    let mut bb = b;
    let mut acc = 0u8;
    let mut k: usize = 0;
    while k < 8
        invariant
            k <= 8,
            spec_gf256_mul_iter(aa, bb, acc, (8 - k) as nat) == spec_gf256_mul(a, b),
        decreases 8 - k,
    {
        if (bb & 1u8) != 0u8 {
            acc = acc ^ aa;
        }
        aa = gf256_xtime(aa);
        bb = bb >> 1u8;
        k += 1;
    }
    acc
}

/// Multiplicative inverse in GF(2^8) via `a^254` (0 maps to 0, per FIPS 197 §5.1.1).
pub open spec fn spec_gf256_pow_iter(base: u8, exp: u8, acc: u8, steps: nat) -> u8
    decreases steps,
{
    if steps == 0 {
        acc
    } else {
        let acc2 = if (exp & 1u8) != 0u8 { spec_gf256_mul(acc, base) } else { acc };
        spec_gf256_pow_iter(spec_gf256_mul(base, base), exp >> 1u8, acc2, (steps - 1) as nat)
    }
}

pub open spec fn spec_gf256_inv(a: u8) -> u8 {
    spec_gf256_pow_iter(a, 254u8, 1u8, 8)
}

#[allow(clippy::assign_op_pattern)]
pub fn gf256_inv(a: u8) -> (r: u8)
    ensures r == spec_gf256_inv(a),
{
    let mut base = a;
    let mut exp = 254u8;
    let mut acc = 1u8;
    let mut k: usize = 0;
    while k < 8
        invariant
            k <= 8,
            spec_gf256_pow_iter(base, exp, acc, (8 - k) as nat) == spec_gf256_inv(a),
        decreases 8 - k,
    {
        if (exp & 1u8) != 0u8 {
            acc = gf256_mul(acc, base);
        }
        base = gf256_mul(base, base);
        exp = exp >> 1u8;
        k += 1;
    }
    acc
}

pub open spec fn spec_rotl8(x: u8, n: u8) -> u8 {
    ((x << n) | (x >> (8u8 - n))) as u8
}

/// Exact FIPS 197 forward AES S-box byte substitution (`SubBytes`).
pub open spec fn spec_aes_sbox(x: u8) -> u8 {
    let s = spec_gf256_inv(x);
    s ^ spec_rotl8(s, 1u8) ^ spec_rotl8(s, 2u8) ^ spec_rotl8(s, 3u8) ^ spec_rotl8(s, 4u8) ^ 0x63u8
}

#[allow(clippy::manual_rotate)]
pub fn aes_sbox(x: u8) -> (r: u8)
    ensures r == spec_aes_sbox(x),
{
    let s = gf256_inv(x);
    let r1 = (s << 1u8) | (s >> 7u8);
    let r2 = (s << 2u8) | (s >> 6u8);
    let r3 = (s << 3u8) | (s >> 5u8);
    let r4 = (s << 4u8) | (s >> 4u8);
    s ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63u8
}

/// `ShiftRows` index map: output byte `i` reads from input byte `spec_aes_shift_src(i)`.
pub open spec fn spec_aes_shift_src(i: int) -> int {
    let col = i / 4;
    let row = i % 4;
    ((col + row) % 4) * 4 + row
}

/// `ShiftRows(SubBytes(state))` on a 16-byte lane.
pub open spec fn spec_aes_sub_shift_byte(st: Seq<u8>, i: int) -> u8 {
    spec_aes_sbox(st[spec_aes_shift_src(i)])
}

/// `MixColumns(ShiftRows(SubBytes(state))) ^ key` (`VAESENC`).
pub open spec fn spec_aes_enc_byte(st: Seq<u8>, rk: Seq<u8>, i: int) -> u8 {
    let col = i / 4;
    let row = i % 4;
    let c0 = spec_aes_sub_shift_byte(st, col * 4);
    let c1 = spec_aes_sub_shift_byte(st, col * 4 + 1);
    let c2 = spec_aes_sub_shift_byte(st, col * 4 + 2);
    let c3 = spec_aes_sub_shift_byte(st, col * 4 + 3);
    let mc = if row == 0 {
        spec_gf256_xtime(c0) ^ spec_gf256_xtime(c1) ^ c1 ^ c2 ^ c3
    } else if row == 1 {
        c0 ^ spec_gf256_xtime(c1) ^ spec_gf256_xtime(c2) ^ c2 ^ c3
    } else if row == 2 {
        c0 ^ c1 ^ spec_gf256_xtime(c2) ^ spec_gf256_xtime(c3) ^ c3
    } else {
        spec_gf256_xtime(c0) ^ c0 ^ c1 ^ c2 ^ spec_gf256_xtime(c3)
    };
    mc ^ rk[i]
}

/// `ShiftRows(SubBytes(state)) ^ key` (`VAESENCLAST`).
pub open spec fn spec_aes_enclast_byte(st: Seq<u8>, rk: Seq<u8>, i: int) -> u8 {
    spec_aes_sub_shift_byte(st, i) ^ rk[i]
}

/// `VAESKEYGENASSIST xmm1, xmm2/m128, imm8` (`X3..X0` per Intel SDM Vol. 2C).
pub open spec fn spec_aes_keygen_assist_16(src: Seq<u8>, rcon: u8) -> Seq<u8> {
    let x1_0 = spec_aes_sbox(src[4]);
    let x1_1 = spec_aes_sbox(src[5]);
    let x1_2 = spec_aes_sbox(src[6]);
    let x1_3 = spec_aes_sbox(src[7]);
    let x3_0 = spec_aes_sbox(src[12]);
    let x3_1 = spec_aes_sbox(src[13]);
    let x3_2 = spec_aes_sbox(src[14]);
    let x3_3 = spec_aes_sbox(src[15]);
    Seq::new(16, |i: int|
        if i == 0 { x1_0 }
        else if i == 1 { x1_1 }
        else if i == 2 { x1_2 }
        else if i == 3 { x1_3 }
        else if i == 4 { x1_1 ^ rcon }
        else if i == 5 { x1_2 }
        else if i == 6 { x1_3 }
        else if i == 7 { x1_0 }
        else if i == 8 { x3_0 }
        else if i == 9 { x3_1 }
        else if i == 10 { x3_2 }
        else if i == 11 { x3_3 }
        else if i == 12 { x3_1 ^ rcon }
        else if i == 13 { x3_2 }
        else if i == 14 { x3_3 }
        else { x3_0 }
    )
}

/// Exact 64x64 -> 128 carryless polynomial multiplication over GF(2) (`VPCLMULQDQ`).
pub open spec fn spec_clmul64_iter(
    a: u64,
    b: u64,
    lo: u64,
    hi: u64,
    bit: nat,
) -> (u64, u64)
    decreases 64 - bit,
{
    if bit >= 64 {
        (lo, hi)
    } else {
        let take = ((b >> (bit as u64)) & 1u64) != 0u64;
        let lo2 = if take { lo ^ (a << (bit as u64)) } else { lo };
        let hi2 = if take && bit > 0 { hi ^ (a >> ((64 - bit) as u64)) } else { hi };
        spec_clmul64_iter(a, b, lo2, hi2, bit + 1)
    }
}

pub open spec fn spec_clmul64(a: u64, b: u64) -> (u64, u64) {
    spec_clmul64_iter(a, b, 0u64, 0u64, 0)
}

#[allow(clippy::assign_op_pattern)]
pub fn clmul64(a: u64, b: u64) -> (res: (u64, u64))
    ensures res == spec_clmul64(a, b),
{
    let mut lo = 0u64;
    let mut hi = 0u64;
    let mut bit: u64 = 0;
    while bit < 64
        invariant
            bit <= 64,
            spec_clmul64_iter(a, b, lo, hi, bit as nat) == spec_clmul64(a, b),
        decreases 64 - bit,
    {
        if ((b >> bit) & 1u64) != 0u64 {
            lo = lo ^ (a << bit);
            if bit > 0 {
                hi = hi ^ (a >> (64u64 - bit));
            }
        }
        bit += 1;
    }
    (lo, hi)
}

// ============================================================================
// Pure Lane / Pack / Unpack Helpers (Concrete `Seq<u8>` & Relational `Seq<SecByte>`)
// ============================================================================

pub open spec fn spec_get_u16_le(v: Seq<u8>, byte_off: int) -> u16 {
    (v[byte_off] as u16) | ((v[byte_off + 1] as u16) << 8u16)
}

pub open spec fn spec_get_u32_le(v: Seq<u8>, byte_off: int) -> u32 {
    (v[byte_off] as u32)
        | ((v[byte_off + 1] as u32) << 8u32)
        | ((v[byte_off + 2] as u32) << 16u32)
        | ((v[byte_off + 3] as u32) << 24u32)
}

pub open spec fn spec_get_u64_le(v: Seq<u8>, byte_off: int) -> u64 {
    spec_pack_u64(
        v[byte_off],
        v[byte_off + 1],
        v[byte_off + 2],
        v[byte_off + 3],
        v[byte_off + 4],
        v[byte_off + 5],
        v[byte_off + 6],
        v[byte_off + 7],
    )
}

pub open spec fn spec_u16_byte(x: u16, idx: int) -> u8 {
    ((x >> ((idx * 8) as u16)) & 0xffu16) as u8
}

pub open spec fn spec_u32_byte(x: u32, idx: int) -> u8 {
    ((x >> ((idx * 8) as u32)) & 0xffu32) as u8
}

pub open spec fn spec_u64_byte(x: u64, idx: int) -> u8 {
    spec_extract_byte(x, idx)
}

/// Evaluate any `SimdAluOp` on 32-byte inputs `a`, `b` (output is 32 bytes; caller zeroes `[16..32]` if `!is_256`).
pub open spec fn spec_eval_simd_bin_byte(op: SimdAluOp, a: Seq<u8>, b: Seq<u8>, i: int) -> u8 {
    let lane = (i / 16) * 16;
    let lo = i % 16;
    match op {
            SimdAluOp::Vpxor => a[i] ^ b[i],
            SimdAluOp::Vpand => a[i] & b[i],
            SimdAluOp::Vpandn => (!a[i]) & b[i],
            SimdAluOp::Vpor => a[i] | b[i],
            SimdAluOp::Vpaddb => a[i].wrapping_add(b[i]),
            SimdAluOp::Vpaddw => {
                let off = (i / 2) * 2;
                spec_u16_byte(spec_get_u16_le(a, off).wrapping_add(spec_get_u16_le(b, off)), i % 2)
            }
            SimdAluOp::Vpaddd => {
                let off = (i / 4) * 4;
                spec_u32_byte(spec_get_u32_le(a, off).wrapping_add(spec_get_u32_le(b, off)), i % 4)
            }
            SimdAluOp::Vpaddq => {
                let off = (i / 8) * 8;
                spec_u64_byte(spec_get_u64_le(a, off).wrapping_add(spec_get_u64_le(b, off)), i % 8)
            }
            SimdAluOp::Vpsubb => a[i].wrapping_sub(b[i]),
            SimdAluOp::Vpsubw => {
                let off = (i / 2) * 2;
                spec_u16_byte(spec_get_u16_le(a, off).wrapping_sub(spec_get_u16_le(b, off)), i % 2)
            }
            SimdAluOp::Vpsubd => {
                let off = (i / 4) * 4;
                spec_u32_byte(spec_get_u32_le(a, off).wrapping_sub(spec_get_u32_le(b, off)), i % 4)
            }
            SimdAluOp::Vpsubq => {
                let off = (i / 8) * 8;
                spec_u64_byte(spec_get_u64_le(a, off).wrapping_sub(spec_get_u64_le(b, off)), i % 8)
            }
            SimdAluOp::Vpmullw => {
                let off = (i / 2) * 2;
                let p = spec_get_u16_le(a, off).wrapping_mul(spec_get_u16_le(b, off));
                spec_u16_byte(p, i % 2)
            }
            SimdAluOp::Vpmulhw => {
                let off = (i / 2) * 2;
                let x = (spec_get_u16_le(a, off) as i16) as i32;
                let y = (spec_get_u16_le(b, off) as i16) as i32;
                let hi = ((((x * y) as i32) >> 16i32) & 0xffffi32) as u16;
                spec_u16_byte(hi, i % 2)
            }
            SimdAluOp::Vpmulhuw => {
                let off = (i / 2) * 2;
                let x = spec_get_u16_le(a, off) as u32;
                let y = spec_get_u16_le(b, off) as u32;
                let hi = (((x * y) as u32) >> 16u32) as u16;
                spec_u16_byte(hi, i % 2)
            }
            SimdAluOp::Vpmuludq => {
                let off = (i / 8) * 8;
                let x = spec_get_u32_le(a, off) as u64;
                let y = spec_get_u32_le(b, off) as u64;
                spec_u64_byte(x.wrapping_mul(y), i % 8)
            }
            SimdAluOp::Vpcmpgtw => {
                let off = (i / 2) * 2;
                let x = spec_get_u16_le(a, off) as i16;
                let y = spec_get_u16_le(b, off) as i16;
                if x > y { 0xffu8 } else { 0u8 }
            }
            SimdAluOp::Vpcmpeqb => if a[i] == b[i] { 0xffu8 } else { 0u8 },
            SimdAluOp::Vpcmpeqw => {
                let off = (i / 2) * 2;
                if spec_get_u16_le(a, off) == spec_get_u16_le(b, off) { 0xffu8 } else { 0u8 }
            }
            SimdAluOp::Vpcmpeqd => {
                let off = (i / 4) * 4;
                if spec_get_u32_le(a, off) == spec_get_u32_le(b, off) { 0xffu8 } else { 0u8 }
            }
            SimdAluOp::Vpshufb => {
                let ctrl = b[i];
                if (ctrl & 0x80u8) != 0u8 {
                    0u8
                } else {
                    a[lane + ((ctrl & 0x0fu8) as int)]
                }
            }
            SimdAluOp::Vpunpcklbw => {
                let pair = lo / 2;
                if lo % 2 == 0 { a[lane + pair] } else { b[lane + pair] }
            }
            SimdAluOp::Vpunpcklwd => {
                let elem = lo / 2;
                let src_e = elem / 2;
                let bi = lo % 2;
                if elem % 2 == 0 { a[lane + src_e * 2 + bi] } else { b[lane + src_e * 2 + bi] }
            }
            SimdAluOp::Vpunpckldq => {
                let elem = lo / 4;
                let src_e = elem / 2;
                let bi = lo % 4;
                if elem % 2 == 0 { a[lane + src_e * 4 + bi] } else { b[lane + src_e * 4 + bi] }
            }
            SimdAluOp::Vpunpcklqdq => {
                let bi = lo % 8;
                if lo < 8 { a[lane + bi] } else { b[lane + bi] }
            }
            SimdAluOp::Vpunpckhbw => {
                let pair = lo / 2;
                if lo % 2 == 0 { a[lane + 8 + pair] } else { b[lane + 8 + pair] }
            }
            SimdAluOp::Vpunpckhwd => {
                let elem = lo / 2;
                let src_e = elem / 2;
                let bi = lo % 2;
                if elem % 2 == 0 { a[lane + 8 + src_e * 2 + bi] } else { b[lane + 8 + src_e * 2 + bi] }
            }
            SimdAluOp::Vpunpckhdq => {
                let elem = lo / 4;
                let src_e = elem / 2;
                let bi = lo % 4;
                if elem % 2 == 0 { a[lane + 8 + src_e * 4 + bi] } else { b[lane + 8 + src_e * 4 + bi] }
            }
            SimdAluOp::Vpunpckhqdq => {
                let bi = lo % 8;
                if lo < 8 { a[lane + 8 + bi] } else { b[lane + 8 + bi] }
            }
            SimdAluOp::Vpermd => {
                let d_idx = i / 4;
                let bi = i % 4;
                let sel = (spec_get_u32_le(a, d_idx * 4) & 7u32) as int;
                b[sel * 4 + bi]
            }
            SimdAluOp::Vaesenc => {
                let st = Seq::new(16, |k: int| a[lane + k]);
                let rk = Seq::new(16, |k: int| b[lane + k]);
                spec_aes_enc_byte(st, rk, lo)
            }
            SimdAluOp::Vaesenclast => {
                let st = Seq::new(16, |k: int| a[lane + k]);
                let rk = Seq::new(16, |k: int| b[lane + k]);
                spec_aes_enclast_byte(st, rk, lo)
            }
    }
}

pub open spec fn spec_eval_simd_bin(op: SimdAluOp, a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(32, |i: int| spec_eval_simd_bin_byte(op, a, b, i))
}

/// Evaluate immediate-count shift operations (`VPSLL*`, `VPSRL*`, `VPSRA*`, `VPSLLDQ`, `VPSRLDQ`).
pub open spec fn spec_eval_simd_shift_imm_byte(op: SimdShiftImmOp, src: Seq<u8>, imm: u8, i: int) -> u8 {
    let lane = (i / 16) * 16;
    let lo = i % 16;
    match op {
            SimdShiftImmOp::Vpsllw => {
                let off = (i / 2) * 2;
                let v = if imm >= 16u8 { 0u16 } else { (spec_get_u16_le(src, off) << (imm as u16)) as u16 };
                spec_u16_byte(v, i % 2)
            }
            SimdShiftImmOp::Vpslld => {
                let off = (i / 4) * 4;
                let v = if imm >= 32u8 { 0u32 } else { (spec_get_u32_le(src, off) << (imm as u32)) as u32 };
                spec_u32_byte(v, i % 4)
            }
            SimdShiftImmOp::Vpsllq => {
                let off = (i / 8) * 8;
                let v = if imm >= 64u8 { 0u64 } else { (spec_get_u64_le(src, off) << (imm as u64)) as u64 };
                spec_u64_byte(v, i % 8)
            }
            SimdShiftImmOp::Vpsrlw => {
                let off = (i / 2) * 2;
                let v = if imm >= 16u8 { 0u16 } else { spec_get_u16_le(src, off) >> (imm as u16) };
                spec_u16_byte(v, i % 2)
            }
            SimdShiftImmOp::Vpsrld => {
                let off = (i / 4) * 4;
                let v = if imm >= 32u8 { 0u32 } else { spec_get_u32_le(src, off) >> (imm as u32) };
                spec_u32_byte(v, i % 4)
            }
            SimdShiftImmOp::Vpsrlq => {
                let off = (i / 8) * 8;
                let v = if imm >= 64u8 { 0u64 } else { spec_get_u64_le(src, off) >> (imm as u64) };
                spec_u64_byte(v, i % 8)
            }
            SimdShiftImmOp::Vpsraw => {
                let off = (i / 2) * 2;
                let sh = if imm >= 16u8 { 15u16 } else { imm as u16 };
                let v = ((spec_get_u16_le(src, off) as i16) >> (sh as i16)) as u16;
                spec_u16_byte(v, i % 2)
            }
            SimdShiftImmOp::Vpsrad => {
                let off = (i / 4) * 4;
                let sh = if imm >= 32u8 { 31u32 } else { imm as u32 };
                let v = ((spec_get_u32_le(src, off) as i32) >> (sh as i32)) as u32;
                spec_u32_byte(v, i % 4)
            }
            SimdShiftImmOp::Vpslldq => {
                if (imm as int) >= 16 || lo < (imm as int) { 0u8 } else { src[lane + lo - (imm as int)] }
            }
            SimdShiftImmOp::Vpsrldq => {
                if (imm as int) >= 16 || lo + (imm as int) >= 16 { 0u8 } else { src[lane + lo + (imm as int)] }
            }
    }
}

pub open spec fn spec_eval_simd_shift_imm(op: SimdShiftImmOp, src: Seq<u8>, imm: u8) -> Seq<u8> {
    Seq::new(32, |i: int| spec_eval_simd_shift_imm_byte(op, src, imm, i))
}

/// Evaluate single-source immediate shuffle / permute / AES keygen assist.
pub open spec fn spec_eval_simd_shuffle_imm_byte(op: SimdShuffleImmOp, src: Seq<u8>, imm: u8, i: int) -> u8 {
    let lane = (i / 16) * 16;
    let lo = i % 16;
    match op {
            SimdShuffleImmOp::Vpshufd => {
                let d_idx = lo / 4;
                let sel = ((imm >> ((d_idx * 2) as u8)) & 3u8) as int;
                src[lane + sel * 4 + (lo % 4)]
            }
            SimdShuffleImmOp::Vpshuflw => {
                if lo < 8 {
                    let w_idx = lo / 2;
                    let sel = ((imm >> ((w_idx * 2) as u8)) & 3u8) as int;
                    src[lane + sel * 2 + (lo % 2)]
                } else {
                    src[lane + lo]
                }
            }
            SimdShuffleImmOp::Vpshufhw => {
                if lo >= 8 {
                    let w_idx = (lo - 8) / 2;
                    let sel = ((imm >> ((w_idx * 2) as u8)) & 3u8) as int;
                    src[lane + 8 + sel * 2 + (lo % 2)]
                } else {
                    src[lane + lo]
                }
            }
            SimdShuffleImmOp::Vpermq => {
                let q_idx = i / 8;
                let sel = ((imm >> ((q_idx * 2) as u8)) & 3u8) as int;
                src[sel * 8 + (i % 8)]
            }
            SimdShuffleImmOp::Vaeskeygenassist => {
                if i < 16 {
                    spec_aes_keygen_assist_16(Seq::new(16, |k: int| src[k]), imm)[i]
                } else {
                    0u8
                }
            }
    }
}

pub open spec fn spec_eval_simd_shuffle_imm(op: SimdShuffleImmOp, src: Seq<u8>, imm: u8) -> Seq<u8> {
    Seq::new(32, |i: int| spec_eval_simd_shuffle_imm_byte(op, src, imm, i))
}

/// Evaluate two-source immediate align / perm2i128 / inserti128 / blend / pclmulqdq.
pub open spec fn spec_eval_simd_bin_imm_byte(op: SimdBinImmOp, a: Seq<u8>, b: Seq<u8>, imm: u8, i: int) -> u8 {
    let lane = (i / 16) * 16;
    let lo = i % 16;
    match op {
            SimdBinImmOp::Vpalignr => {
                let idx = lo + (imm as int);
                if idx < 16 {
                    b[lane + idx]
                } else if idx < 32 {
                    a[lane + idx - 16]
                } else {
                    0u8
                }
            }
            SimdBinImmOp::Vperm2i128 => {
                let sel = if i < 16 { imm & 0x0fu8 } else { (imm >> 4u8) & 0x0fu8 };
                if (sel & 0x08u8) != 0u8 {
                    0u8
                } else {
                    let s2 = sel & 3u8;
                    if s2 == 0u8 { a[lo] }
                    else if s2 == 1u8 { a[16 + lo] }
                    else if s2 == 2u8 { b[lo] }
                    else { b[16 + lo] }
                }
            }
            SimdBinImmOp::Vinserti128 => {
                let hi = (imm & 1u8) != 0u8;
                if hi {
                    if i < 16 { a[i] } else { b[i - 16] }
                } else {
                    if i < 16 { b[i] } else { a[i] }
                }
            }
            SimdBinImmOp::Vpblendd => {
                let d_idx = i / 4;
                if ((imm >> (d_idx as u8)) & 1u8) != 0u8 { b[i] } else { a[i] }
            }
            SimdBinImmOp::Vpblendw => {
                let w_idx = lo / 2;
                if ((imm >> (w_idx as u8)) & 1u8) != 0u8 { b[i] } else { a[i] }
            }
            SimdBinImmOp::Vpclmulqdq => {
                if i < 16 {
                    let a_off = if (imm & 0x01u8) != 0u8 { 8 } else { 0 };
                    let b_off = if (imm & 0x10u8) != 0u8 { 8 } else { 0 };
                    let (lo_p, hi_p) = spec_clmul64(spec_get_u64_le(a, a_off), spec_get_u64_le(b, b_off));
                    if i < 8 { spec_u64_byte(lo_p, i) } else { spec_u64_byte(hi_p, i - 8) }
                } else {
                    0u8
                }
            }
    }
}

pub open spec fn spec_eval_simd_bin_imm(op: SimdBinImmOp, a: Seq<u8>, b: Seq<u8>, imm: u8) -> Seq<u8> {
    Seq::new(32, |i: int| spec_eval_simd_bin_imm_byte(op, a, b, imm, i))
}

/// Broadcast element `0` (of `elem` width) from `src` across 16 or 32 bytes.
pub open spec fn spec_eval_broadcast_concrete(elem: SimdElemWidth, is_256: bool, src: Seq<u8>) -> Seq<u8> {
    let eb = match elem {
        SimdElemWidth::B8 => 1,
        SimdElemWidth::W16 => 2,
        SimdElemWidth::D32 => 4,
        SimdElemWidth::Q64 => 8,
    };
    Seq::new(32, |i: int| if is_256 || i < 16 { src[i % eb] } else { 0u8 })
}

pub open spec fn spec_eval_broadcast_rel(elem: SimdElemWidth, is_256: bool, src: Seq<SecByte>) -> Seq<SecByte> {
    let eb = match elem {
        SimdElemWidth::B8 => 1,
        SimdElemWidth::W16 => 2,
        SimdElemWidth::D32 => 4,
        SimdElemWidth::Q64 => 8,
    };
    Seq::new(32, |i: int| if is_256 || i < 16 { src[i % eb] } else { SecByte::Public(0u8) })
}

/// Is this `SimdAluOp` a pure byte-copy/shuffle or zero-idiom-capable op?
pub open spec fn spec_is_simd_zero_idiom(op: SimdAluOp, src1: u8, src2_is_mem: bool, src2_reg: u8) -> bool {
    !src2_is_mem && src1 == src2_reg && match op {
        SimdAluOp::Vpxor
        | SimdAluOp::Vpandn
        | SimdAluOp::Vpsubb
        | SimdAluOp::Vpsubw
        | SimdAluOp::Vpsubd
        | SimdAluOp::Vpsubq => true,
        _ => false,
    }
}

/// Pure relational byte shuffle helper for `SimdAluOp` that preserves `SecByte::Param` /
/// `CallerXmm` identity through register/byte moves (`Vpunpck*`, `Vpor` when equal, etc.).
pub open spec fn spec_eval_simd_bin_rel(
    op: SimdAluOp,
    is_256: bool,
    src1: u8,
    src2_is_mem: bool,
    src2_reg: u8,
    a: Seq<SecByte>,
    b: Seq<SecByte>,
) -> Seq<SecByte> {
    let n: int = if is_256 { 32 } else { 16 };
    if spec_is_simd_zero_idiom(op, src1, src2_is_mem, src2_reg) {
        spec_vec_zero_32()
    } else {
        match (spec_all_pub_32(a, n), spec_all_pub_32(b, n)) {
            (Some(pa), Some(pb)) => spec_vec_from_pub_32(spec_eval_simd_bin(op, pa, pb), is_256),
            _ => match op {
                SimdAluOp::Vpunpcklbw
                | SimdAluOp::Vpunpcklwd
                | SimdAluOp::Vpunpckldq
                | SimdAluOp::Vpunpcklqdq
                | SimdAluOp::Vpunpckhbw
                | SimdAluOp::Vpunpckhwd
                | SimdAluOp::Vpunpckhdq
                | SimdAluOp::Vpunpckhqdq => Seq::new(32, |i: int| {
                    if !is_256 && i >= 16 {
                        SecByte::Public(0u8)
                    } else {
                        let lane = (i / 16) * 16;
                        let lo = i % 16;
                        match op {
                            SimdAluOp::Vpunpcklbw => {
                                let pair = lo / 2;
                                if lo % 2 == 0 { a[lane + pair] } else { b[lane + pair] }
                            }
                            SimdAluOp::Vpunpcklwd => {
                                let elem = lo / 2;
                                let src_e = elem / 2;
                                let bi = lo % 2;
                                if elem % 2 == 0 { a[lane + src_e * 2 + bi] } else { b[lane + src_e * 2 + bi] }
                            }
                            SimdAluOp::Vpunpckldq => {
                                let elem = lo / 4;
                                let src_e = elem / 2;
                                let bi = lo % 4;
                                if elem % 2 == 0 { a[lane + src_e * 4 + bi] } else { b[lane + src_e * 4 + bi] }
                            }
                            SimdAluOp::Vpunpcklqdq => {
                                let bi = lo % 8;
                                if lo < 8 { a[lane + bi] } else { b[lane + bi] }
                            }
                            SimdAluOp::Vpunpckhbw => {
                                let pair = lo / 2;
                                if lo % 2 == 0 { a[lane + 8 + pair] } else { b[lane + 8 + pair] }
                            }
                            SimdAluOp::Vpunpckhwd => {
                                let elem = lo / 2;
                                let src_e = elem / 2;
                                let bi = lo % 2;
                                if elem % 2 == 0 { a[lane + 8 + src_e * 2 + bi] } else { b[lane + 8 + src_e * 2 + bi] }
                            }
                            SimdAluOp::Vpunpckhdq => {
                                let elem = lo / 4;
                                let src_e = elem / 2;
                                let bi = lo % 4;
                                if elem % 2 == 0 { a[lane + 8 + src_e * 4 + bi] } else { b[lane + 8 + src_e * 4 + bi] }
                            }
                            _ => {
                                let bi = lo % 8;
                                if lo < 8 { a[lane + 8 + bi] } else { b[lane + 8 + bi] }
                            }
                        }
                    }
                }),
                SimdAluOp::Vpor if !src2_is_mem && src1 == src2_reg =>
                    spec_zero_upper_32_rel(a, is_256),
                SimdAluOp::Vpand if !src2_is_mem && src1 == src2_reg =>
                    spec_zero_upper_32_rel(a, is_256),
                SimdAluOp::Vpxor => Seq::new(32, |i: int|
                    if !is_256 && i >= 16 {
                        SecByte::Public(0u8)
                    } else if a[i] == SecByte::Public(0u8) {
                        b[i]
                    } else if b[i] == SecByte::Public(0u8) {
                        a[i]
                    } else {
                        SecByte::Secret
                    }
                ),
                SimdAluOp::Vpor => Seq::new(32, |i: int|
                    if !is_256 && i >= 16 {
                        SecByte::Public(0u8)
                    } else if a[i] == SecByte::Public(0u8) {
                        b[i]
                    } else if b[i] == SecByte::Public(0u8) {
                        a[i]
                    } else {
                        SecByte::Secret
                    }
                ),
                SimdAluOp::Vpand => Seq::new(32, |i: int|
                    if !is_256 && i >= 16 {
                        SecByte::Public(0u8)
                    } else if a[i] == SecByte::Public(0u8) || b[i] == SecByte::Public(0u8) {
                        SecByte::Public(0u8)
                    } else if a[i] == SecByte::Public(0xffu8) {
                        b[i]
                    } else if b[i] == SecByte::Public(0xffu8) {
                        a[i]
                    } else {
                        SecByte::Secret
                    }
                ),
                _ => spec_vec_secret_32(is_256),
            },
        }
    }
}

pub open spec fn spec_eval_simd_shift_imm_rel(
    op: SimdShiftImmOp,
    is_256: bool,
    src: Seq<SecByte>,
    imm: u8,
) -> Seq<SecByte> {
    let n: int = if is_256 { 32 } else { 16 };
    match spec_all_pub_32(src, n) {
        Some(ps) => spec_vec_from_pub_32(spec_eval_simd_shift_imm(op, ps, imm), is_256),
        None => match op {
            SimdShiftImmOp::Vpslldq => Seq::new(32, |i: int| {
                if !is_256 && i >= 16 {
                    SecByte::Public(0u8)
                } else {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    if (imm as int) >= 16 || lo < (imm as int) { SecByte::Public(0u8) } else { src[lane + lo - (imm as int)] }
                }
            }),
            SimdShiftImmOp::Vpsrldq => Seq::new(32, |i: int| {
                if !is_256 && i >= 16 {
                    SecByte::Public(0u8)
                } else {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    if (imm as int) >= 16 || lo + (imm as int) >= 16 { SecByte::Public(0u8) } else { src[lane + lo + (imm as int)] }
                }
            }),
            _ => spec_vec_secret_32(is_256),
        },
    }
}

pub open spec fn spec_eval_simd_shuffle_imm_rel(
    op: SimdShuffleImmOp,
    is_256: bool,
    src: Seq<SecByte>,
    imm: u8,
) -> Seq<SecByte> {
    let n: int = if is_256 { 32 } else { 16 };
    match op {
        SimdShuffleImmOp::Vaeskeygenassist => match spec_all_pub_32(src, 16) {
            Some(ps) => spec_vec_from_pub_32(spec_eval_simd_shuffle_imm(op, ps, imm), false),
            None => spec_vec_secret_32(false),
        },
        SimdShuffleImmOp::Vpshufd => Seq::new(32, |i: int| {
            if !is_256 && i >= 16 {
                SecByte::Public(0u8)
            } else {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                let d_idx = lo / 4;
                let sel = ((imm >> ((d_idx * 2) as u8)) & 3u8) as int;
                src[lane + sel * 4 + (lo % 4)]
            }
        }),
        SimdShuffleImmOp::Vpshuflw => Seq::new(32, |i: int| {
            if !is_256 && i >= 16 {
                SecByte::Public(0u8)
            } else {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                if lo < 8 {
                    let w_idx = lo / 2;
                    let sel = ((imm >> ((w_idx * 2) as u8)) & 3u8) as int;
                    src[lane + sel * 2 + (lo % 2)]
                } else {
                    src[lane + lo]
                }
            }
        }),
        SimdShuffleImmOp::Vpshufhw => Seq::new(32, |i: int| {
            if !is_256 && i >= 16 {
                SecByte::Public(0u8)
            } else {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                if lo >= 8 {
                    let w_idx = (lo - 8) / 2;
                    let sel = ((imm >> ((w_idx * 2) as u8)) & 3u8) as int;
                    src[lane + 8 + sel * 2 + (lo % 2)]
                } else {
                    src[lane + lo]
                }
            }
        }),
        SimdShuffleImmOp::Vpermq => Seq::new(32, |i: int| {
            let q_idx = i / 8;
            let sel = ((imm >> ((q_idx * 2) as u8)) & 3u8) as int;
            src[sel * 8 + (i % 8)]
        }),
    }
}

pub open spec fn spec_eval_simd_bin_imm_rel(
    op: SimdBinImmOp,
    is_256: bool,
    a: Seq<SecByte>,
    b: Seq<SecByte>,
    imm: u8,
) -> Seq<SecByte> {
    match op {
        SimdBinImmOp::Vpclmulqdq => match (spec_all_pub_32(a, 16), spec_all_pub_32(b, 16)) {
            (Some(pa), Some(pb)) => spec_vec_from_pub_32(spec_eval_simd_bin_imm(op, pa, pb, imm), false),
            _ => spec_vec_secret_32(false),
        },
        SimdBinImmOp::Vpalignr => Seq::new(32, |i: int| {
            if !is_256 && i >= 16 {
                SecByte::Public(0u8)
            } else {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                let idx = lo + (imm as int);
                if idx < 16 { b[lane + idx] }
                else if idx < 32 { a[lane + idx - 16] }
                else { SecByte::Public(0u8) }
            }
        }),
        SimdBinImmOp::Vperm2i128 => Seq::new(32, |i: int| {
            let lo = i % 16;
            let sel = if i < 16 { imm & 0x0fu8 } else { (imm >> 4u8) & 0x0fu8 };
            if (sel & 0x08u8) != 0u8 {
                SecByte::Public(0u8)
            } else {
                let s2 = sel & 3u8;
                if s2 == 0u8 { a[lo] }
                else if s2 == 1u8 { a[16 + lo] }
                else if s2 == 2u8 { b[lo] }
                else { b[16 + lo] }
            }
        }),
        SimdBinImmOp::Vinserti128 => Seq::new(32, |i: int| {
            if (imm & 1u8) != 0u8 {
                if i < 16 { a[i] } else { b[i - 16] }
            } else {
                if i < 16 { b[i] } else { a[i] }
            }
        }),
        SimdBinImmOp::Vpblendd => Seq::new(32, |i: int| {
            if !is_256 && i >= 16 {
                SecByte::Public(0u8)
            } else {
                let d_idx = i / 4;
                if ((imm >> (d_idx as u8)) & 1u8) != 0u8 { b[i] } else { a[i] }
            }
        }),
        SimdBinImmOp::Vpblendw => Seq::new(32, |i: int| {
            if !is_256 && i >= 16 {
                SecByte::Public(0u8)
            } else {
                let lo = i % 16;
                let w_idx = lo / 2;
                if ((imm >> (w_idx as u8)) & 1u8) != 0u8 { b[i] } else { a[i] }
            }
        }),
    }
}

// ============================================================================
// Concrete & Relational Step Functions for `SimdInst`
// ============================================================================

#[verifier::opaque]
pub open spec fn eval_simd_inst_spec(
    si: SimdInst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    if s.ymm.len() != 512 {
        None
    } else {
        match si {
            SimdInst::Vzeroupper => Some((
                SpecConcreteState { ymm: spec_vzeroupper_concrete(s.ymm), rip: fallthrough, ..s },
                crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
            )),
            SimdInst::Vzeroall => Some((
                SpecConcreteState { ymm: spec_vzeroall_concrete(), rip: fallthrough, ..s },
                crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
            )),
            SimdInst::PxorSse { dst, src } => {
                if dst >= 16u8 || src >= 16u8 {
                    None
                } else {
                    let a = spec_read_ymm_concrete(s.ymm, dst);
                    let b = spec_read_ymm_concrete(s.ymm, src);
                    let out16 = Seq::new(16, |i: int| a[i] ^ b[i]);
                    Some((
                        SpecConcreteState {
                            ymm: spec_write_xmm_preserve_upper_concrete(s.ymm, dst, out16),
                            rip: fallthrough,
                            ..s
                        },
                        crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                    ))
                }
            }
            SimdInst::VmovdquReg { is_256, dst, src } | SimdInst::VmovdqaReg { is_256, dst, src } => {
                if dst >= 16u8 || src >= 16u8 {
                    None
                } else {
                    let v = spec_zero_upper_32(spec_read_ymm_concrete(s.ymm, src), is_256);
                    Some((
                        SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, v), rip: fallthrough, ..s },
                        crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                    ))
                }
            }
            SimdInst::VmovdquLoad { is_256, dst, src } => {
                let n: nat = if is_256 { 32 } else { 16 };
                if dst >= 16u8 {
                    None
                } else {
                    match spec_eval_addr_concrete(s, src, fallthrough) {
                        Some(ea) => match spec_read_vec_mem_concrete(s, ea, n) {
                            Some(v) => Some((
                                SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, v), rip: fallthrough, ..s },
                                SpecObs { mem_read: Some((ea, n as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                            )),
                            None => None,
                        },
                        None => None,
                    }
                }
            }
            SimdInst::VmovdqaLoad { is_256, dst, src } => {
                let n: nat = if is_256 { 32 } else { 16 };
                let align_mask: u64 = if is_256 { 31u64 } else { 15u64 };
                if dst >= 16u8 {
                    None
                } else {
                    match spec_eval_addr_concrete(s, src, fallthrough) {
                        Some(ea) if (ea & align_mask) == 0u64 => match spec_read_vec_mem_concrete(s, ea, n) {
                            Some(v) => Some((
                                SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, v), rip: fallthrough, ..s },
                                SpecObs { mem_read: Some((ea, n as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                            )),
                            None => None,
                        },
                        _ => None,
                    }
                }
            }
            SimdInst::VmovdquStore { is_256, dst, src } => {
                let n: nat = if is_256 { 32 } else { 16 };
                if src >= 16u8 {
                    None
                } else {
                    match spec_eval_addr_concrete(s, dst, fallthrough) {
                        Some(ea) => match spec_write_vec_mem_concrete(s, ea, n, spec_read_ymm_concrete(s.ymm, src)) {
                            Some(m) => Some((
                                SpecConcreteState { mem: m, rip: fallthrough, ..s },
                                SpecObs { mem_write: Some((ea, n as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                            )),
                            None => None,
                        },
                        None => None,
                    }
                }
            }
            SimdInst::VmovdqaStore { is_256, dst, src } => {
                let n: nat = if is_256 { 32 } else { 16 };
                let align_mask: u64 = if is_256 { 31u64 } else { 15u64 };
                if src >= 16u8 {
                    None
                } else {
                    match spec_eval_addr_concrete(s, dst, fallthrough) {
                        Some(ea) if (ea & align_mask) == 0u64 =>
                            match spec_write_vec_mem_concrete(s, ea, n, spec_read_ymm_concrete(s.ymm, src)) {
                                Some(m) => Some((
                                    SpecConcreteState { mem: m, rip: fallthrough, ..s },
                                    SpecObs { mem_write: Some((ea, n as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                )),
                                None => None,
                            },
                        _ => None,
                    }
                }
            }
            SimdInst::VmovdToXmm { dst, src } => {
                if dst >= 16u8 {
                    None
                } else {
                    match src {
                        RegOrMem::Reg(r) if r < 16u8 => {
                            let v = spec_read_reg_concrete(s.regs, r, Width::W32, true);
                            let out = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(v, i) } else { 0u8 });
                            Some((
                                SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                            ))
                        }
                        RegOrMem::Mem(addr) => match spec_eval_addr_concrete(s, addr, fallthrough) {
                            Some(ea) => match spec_read_mem_concrete(s, ea, Width::W32) {
                                Some(v) => {
                                    let out = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(v, i) } else { 0u8 });
                                    Some((
                                        SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                        SpecObs { mem_read: Some((ea, 4u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                    ))
                                }
                                None => None,
                            },
                            None => None,
                        },
                        _ => None,
                    }
                }
            }
            SimdInst::VmovqToXmm { dst, src } => {
                if dst >= 16u8 {
                    None
                } else {
                    match src {
                        RegOrMem::Reg(r) if r < 16u8 => {
                            let v = spec_read_reg_concrete(s.regs, r, Width::W64, true);
                            let out = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
                            Some((
                                SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                            ))
                        }
                        RegOrMem::Mem(addr) => match spec_eval_addr_concrete(s, addr, fallthrough) {
                            Some(ea) => match spec_read_mem_concrete(s, ea, Width::W64) {
                                Some(v) => {
                                    let out = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
                                    Some((
                                        SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                        SpecObs { mem_read: Some((ea, 8u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                    ))
                                }
                                None => None,
                            },
                            None => None,
                        },
                        _ => None,
                    }
                }
            }
            SimdInst::VmovdFromXmm { dst, src } => {
                if src >= 16u8 {
                    None
                } else {
                    let y = spec_read_ymm_concrete(s.ymm, src);
                    let v = spec_pack_u64(y[0], y[1], y[2], y[3], 0u8, 0u8, 0u8, 0u8);
                    match dst {
                        RegOrMem::Reg(r) if r < 16u8 => Some((
                            SpecConcreteState { regs: spec_write_reg_concrete(s.regs, r, Width::W32, true, v), rip: fallthrough, ..s },
                            crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                        )),
                        RegOrMem::Mem(addr) => match spec_eval_addr_concrete(s, addr, fallthrough) {
                            Some(ea) => match spec_write_mem_concrete(s, ea, Width::W32, v) {
                                Some(m) => Some((
                                    SpecConcreteState { mem: m, rip: fallthrough, ..s },
                                    SpecObs { mem_write: Some((ea, 4u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                )),
                                None => None,
                            },
                            None => None,
                        },
                        _ => None,
                    }
                }
            }
            SimdInst::VmovqFromXmm { dst, src } => {
                if src >= 16u8 {
                    None
                } else {
                    let y = spec_read_ymm_concrete(s.ymm, src);
                    let v = spec_get_u64_le(y, 0);
                    match dst {
                        RegOrMem::Reg(r) if r < 16u8 => Some((
                            SpecConcreteState { regs: spec_write_reg_concrete(s.regs, r, Width::W64, true, v), rip: fallthrough, ..s },
                            crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                        )),
                        RegOrMem::Mem(addr) => match spec_eval_addr_concrete(s, addr, fallthrough) {
                            Some(ea) => match spec_write_mem_concrete(s, ea, Width::W64, v) {
                                Some(m) => Some((
                                    SpecConcreteState { mem: m, rip: fallthrough, ..s },
                                    SpecObs { mem_write: Some((ea, 8u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                )),
                                None => None,
                            },
                            None => None,
                        },
                        _ => None,
                    }
                }
            }
            SimdInst::Vpbroadcast { is_256, elem, dst, src_is_mem, src_reg, src_mem } => {
                if dst >= 16u8 {
                    None
                } else if !src_is_mem {
                    if src_reg >= 16u8 {
                        None
                    } else {
                        let out = spec_eval_broadcast_concrete(elem, is_256, spec_read_ymm_concrete(s.ymm, src_reg));
                        Some((
                            SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                            crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                        ))
                    }
                } else {
                    let w = spec_elem_width(elem);
                    match spec_eval_addr_concrete(s, src_mem, fallthrough) {
                        Some(ea) => match spec_read_mem_concrete(s, ea, w) {
                            Some(v) => {
                                let bs = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
                                let out = spec_eval_broadcast_concrete(elem, is_256, bs);
                                Some((
                                    SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                    SpecObs { mem_read: Some((ea, w.spec_bytes() as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                            None => None,
                        },
                        None => None,
                    }
                }
            }
            SimdInst::Vbroadcasti128 { dst, src } => {
                if dst >= 16u8 {
                    None
                } else {
                    match spec_eval_addr_concrete(s, src, fallthrough) {
                        Some(ea) => match spec_read_vec_mem_concrete(s, ea, 16) {
                            Some(v) => {
                                let out = Seq::new(32, |i: int| v[i % 16]);
                                Some((
                                    SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                    SpecObs { mem_read: Some((ea, 16u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                            None => None,
                        },
                        None => None,
                    }
                }
            }
            SimdInst::SimdBin { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem } => {
                let n: nat = if is_256 { 32 } else { 16 };
                if dst >= 16u8 || src1 >= 16u8 || (matches!(op, SimdAluOp::Vpermd) && !is_256) {
                    None
                } else if !src2_is_mem {
                    if src2_reg >= 16u8 {
                        None
                    } else {
                        let out = spec_zero_upper_32(
                            spec_eval_simd_bin(op, spec_read_ymm_concrete(s.ymm, src1), spec_read_ymm_concrete(s.ymm, src2_reg)),
                            is_256,
                        );
                        Some((
                            SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                            crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                        ))
                    }
                } else {
                    match spec_eval_addr_concrete(s, src2_mem, fallthrough) {
                        Some(ea) => match spec_read_vec_mem_concrete(s, ea, n) {
                            Some(v) => {
                                let out = spec_zero_upper_32(
                                    spec_eval_simd_bin(op, spec_read_ymm_concrete(s.ymm, src1), v),
                                    is_256,
                                );
                                Some((
                                    SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                    SpecObs { mem_read: Some((ea, n as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                            None => None,
                        },
                        None => None,
                    }
                }
            }
            SimdInst::SimdShiftImm { op, is_256, dst, src, imm } => {
                if dst >= 16u8 || src >= 16u8 {
                    None
                } else {
                    let out = spec_zero_upper_32(
                        spec_eval_simd_shift_imm(op, spec_read_ymm_concrete(s.ymm, src), imm),
                        is_256,
                    );
                    Some((
                        SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                        crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                    ))
                }
            }
            SimdInst::SimdShuffleImm { op, is_256, dst, src_is_mem, src_reg, src_mem, imm } => {
                let n: nat = if is_256 { 32 } else { 16 };
                if dst >= 16u8 {
                    None
                } else if !src_is_mem {
                    if src_reg >= 16u8 {
                        None
                    } else {
                        let out = spec_zero_upper_32(
                            spec_eval_simd_shuffle_imm(op, spec_read_ymm_concrete(s.ymm, src_reg), imm),
                            is_256,
                        );
                        Some((
                            SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                            crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                        ))
                    }
                } else {
                    match spec_eval_addr_concrete(s, src_mem, fallthrough) {
                        Some(ea) => match spec_read_vec_mem_concrete(s, ea, n) {
                            Some(v) => {
                                let out = spec_zero_upper_32(
                                    spec_eval_simd_shuffle_imm(op, v, imm),
                                    is_256,
                                );
                                Some((
                                    SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                    SpecObs { mem_read: Some((ea, n as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                            None => None,
                        },
                        None => None,
                    }
                }
            }
            SimdInst::SimdBinImm { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem, imm } => {
                let n: nat = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
                if dst >= 16u8 || src1 >= 16u8 || (matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128) && !is_256) {
                    None
                } else if !src2_is_mem {
                    if src2_reg >= 16u8 {
                        None
                    } else {
                        let out = spec_zero_upper_32(
                            spec_eval_simd_bin_imm(op, spec_read_ymm_concrete(s.ymm, src1), spec_read_ymm_concrete(s.ymm, src2_reg), imm),
                            is_256,
                        );
                        Some((
                            SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                            crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                        ))
                    }
                } else {
                    match spec_eval_addr_concrete(s, src2_mem, fallthrough) {
                        Some(ea) => match spec_read_vec_mem_concrete(s, ea, n) {
                            Some(v) => {
                                let out = spec_zero_upper_32(
                                    spec_eval_simd_bin_imm(op, spec_read_ymm_concrete(s.ymm, src1), v, imm),
                                    is_256,
                                );
                                Some((
                                    SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, out), rip: fallthrough, ..s },
                                    SpecObs { mem_read: Some((ea, n as u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                            None => None,
                        },
                        None => None,
                    }
                }
            }
            SimdInst::Vextracti128 { dst_is_mem, dst_reg, dst_mem, src, imm } => {
                if src >= 16u8 {
                    None
                } else {
                    let y = spec_read_ymm_concrete(s.ymm, src);
                    let off: int = if (imm & 1u8) != 0u8 { 16 } else { 0 };
                    let out = Seq::new(32, |i: int| if i < 16 { y[off + i] } else { 0u8 });
                    if !dst_is_mem {
                        if dst_reg >= 16u8 {
                            None
                        } else {
                            Some((
                                SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst_reg, out), rip: fallthrough, ..s },
                                crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
                            ))
                        }
                    } else {
                        match spec_eval_addr_concrete(s, dst_mem, fallthrough) {
                            Some(ea) => match spec_write_vec_mem_concrete(s, ea, 16, out) {
                                Some(m) => Some((
                                    SpecConcreteState { mem: m, rip: fallthrough, ..s },
                                    SpecObs { mem_write: Some((ea, 16u8)), ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough) },
                                )),
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_step_simd_obs_ct(
    si: SimdInst,
    inst_len: u64,
    rel: SpecRelState,
) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdquLoad { is_256, src, .. } | SimdInst::VmovdqaLoad { is_256, src, .. } => {
            let n: u8 = if is_256 { 32u8 } else { 16u8 };
            SpecObs {
                mem_read: match spec_eval_addr_ct(rel, src, fallthrough) { Some(ea) => Some((ea, n)), None => None },
                ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
            }
        }
        SimdInst::VmovdquStore { is_256, dst, .. } | SimdInst::VmovdqaStore { is_256, dst, .. } => {
            let n: u8 = if is_256 { 32u8 } else { 16u8 };
            SpecObs {
                mem_write: match spec_eval_addr_ct(rel, dst, fallthrough) { Some(ea) => Some((ea, n)), None => None },
                ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
            }
        }
        SimdInst::VmovdToXmm { src: RegOrMem::Mem(addr), .. } => SpecObs {
            mem_read: match spec_eval_addr_ct(rel, addr, fallthrough) { Some(ea) => Some((ea, 4u8)), None => None },
            ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
        },
        SimdInst::VmovqToXmm { src: RegOrMem::Mem(addr), .. } => SpecObs {
            mem_read: match spec_eval_addr_ct(rel, addr, fallthrough) { Some(ea) => Some((ea, 8u8)), None => None },
            ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
        },
        SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(addr), .. } => SpecObs {
            mem_write: match spec_eval_addr_ct(rel, addr, fallthrough) { Some(ea) => Some((ea, 4u8)), None => None },
            ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
        },
        SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(addr), .. } => SpecObs {
            mem_write: match spec_eval_addr_ct(rel, addr, fallthrough) { Some(ea) => Some((ea, 8u8)), None => None },
            ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
        },
        SimdInst::Vpbroadcast { elem, src_is_mem: true, src_mem, .. } => SpecObs {
            mem_read: match spec_eval_addr_ct(rel, src_mem, fallthrough) { Some(ea) => Some((ea, spec_elem_width(elem).spec_bytes() as u8)), None => None },
            ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
        },
        SimdInst::Vbroadcasti128 { src, .. } => SpecObs {
            mem_read: match spec_eval_addr_ct(rel, src, fallthrough) { Some(ea) => Some((ea, 16u8)), None => None },
            ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
        },
        SimdInst::SimdBin { is_256, src2_is_mem: true, src2_mem, .. } => {
            let n: u8 = if is_256 { 32u8 } else { 16u8 };
            SpecObs {
                mem_read: match spec_eval_addr_ct(rel, src2_mem, fallthrough) { Some(ea) => Some((ea, n)), None => None },
                ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
            }
        }
        SimdInst::SimdShuffleImm { is_256, src_is_mem: true, src_mem, .. } => {
            let n: u8 = if is_256 { 32u8 } else { 16u8 };
            SpecObs {
                mem_read: match spec_eval_addr_ct(rel, src_mem, fallthrough) { Some(ea) => Some((ea, n)), None => None },
                ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
            }
        }
        SimdInst::SimdBinImm { op, is_256, src2_is_mem: true, src2_mem, .. } => {
            let n: u8 = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 { 16u8 } else { 32u8 };
            SpecObs {
                mem_read: match spec_eval_addr_ct(rel, src2_mem, fallthrough) { Some(ea) => Some((ea, n)), None => None },
                ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
            }
        }
        SimdInst::Vextracti128 { dst_is_mem: true, dst_mem, .. } => SpecObs {
            mem_write: match spec_eval_addr_ct(rel, dst_mem, fallthrough) { Some(ea) => Some((ea, 16u8)), None => None },
            ..crate::isa::semantics::spec_obs_base(curr_rip, fallthrough)
        },
        _ => crate::isa::semantics::spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_simd_ct(
    si: SimdInst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match rel.ymm {
        None => None,
        Some(ry) => if ry.len() != 512 {
            None
        } else {
            match si {
                SimdInst::Vzeroupper => Some(SpecRelState {
                    ymm: Some(spec_vzeroupper_rel(ry)),
                    rip: fallthrough,
                    ..rel
                }),
                SimdInst::Vzeroall => Some(SpecRelState {
                    ymm: Some(spec_vzeroall_rel()),
                    rip: fallthrough,
                    ..rel
                }),
                SimdInst::PxorSse { dst, src } => {
                    if dst >= 16u8 || src >= 16u8 {
                        None
                    } else {
                        let a = spec_read_ymm_rel(ry, dst);
                        let b = spec_read_ymm_rel(ry, src);
                        let out16 = if dst == src {
                            Seq::new(16, |_i: int| SecByte::Public(0u8))
                        } else {
                            match (spec_all_pub_32(a, 16), spec_all_pub_32(b, 16)) {
                                (Some(pa), Some(pb)) => Seq::new(16, |i: int| SecByte::Public(pa[i] ^ pb[i])),
                                _ => Seq::new(16, |_i: int| SecByte::Secret),
                            }
                        };
                        Some(SpecRelState {
                            ymm: Some(spec_write_xmm_preserve_upper_rel(ry, dst, out16)),
                            rip: fallthrough,
                            ..rel
                        })
                    }
                }
                SimdInst::VmovdquReg { is_256, dst, src } | SimdInst::VmovdqaReg { is_256, dst, src } => {
                    if dst >= 16u8 || src >= 16u8 {
                        None
                    } else {
                        let v = spec_zero_upper_32_rel(spec_read_ymm_rel(ry, src), is_256);
                        Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, v)), rip: fallthrough, ..rel })
                    }
                }
                SimdInst::VmovdquLoad { is_256, dst, src } => {
                    let n: nat = if is_256 { 32 } else { 16 };
                    if dst >= 16u8 {
                        None
                    } else {
                        match spec_eval_addr_ct(rel, src, fallthrough) {
                            Some(ea) => match spec_read_vec_mem_rel(rel, ea, n) {
                                Some(v) => Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, v)), rip: fallthrough, ..rel }),
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
                SimdInst::VmovdqaLoad { is_256, dst, src } => {
                    let n: nat = if is_256 { 32 } else { 16 };
                    let align_mask: u64 = if is_256 { 31u64 } else { 15u64 };
                    if dst >= 16u8 {
                        None
                    } else {
                        match spec_eval_addr_ct(rel, src, fallthrough) {
                            Some(ea) if (ea & align_mask) == 0u64 => match spec_read_vec_mem_rel(rel, ea, n) {
                                Some(v) => Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, v)), rip: fallthrough, ..rel }),
                                None => None,
                            },
                            _ => None,
                        }
                    }
                }
                SimdInst::VmovdquStore { is_256, dst, src } => {
                    let n: nat = if is_256 { 32 } else { 16 };
                    if src >= 16u8 {
                        None
                    } else {
                        match spec_eval_addr_ct(rel, dst, fallthrough) {
                            Some(ea) => match spec_write_vec_mem_rel(rel, ea, n, spec_read_ymm_rel(ry, src)) {
                                Some(m) => Some(SpecRelState { mem: m, rip: fallthrough, ..rel }),
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
                SimdInst::VmovdqaStore { is_256, dst, src } => {
                    let n: nat = if is_256 { 32 } else { 16 };
                    let align_mask: u64 = if is_256 { 31u64 } else { 15u64 };
                    if src >= 16u8 {
                        None
                    } else {
                        match spec_eval_addr_ct(rel, dst, fallthrough) {
                            Some(ea) if (ea & align_mask) == 0u64 =>
                                match spec_write_vec_mem_rel(rel, ea, n, spec_read_ymm_rel(ry, src)) {
                                    Some(m) => Some(SpecRelState { mem: m, rip: fallthrough, ..rel }),
                                    None => None,
                                },
                            _ => None,
                        }
                    }
                }
                SimdInst::VmovdToXmm { dst, src } => {
                    if dst >= 16u8 {
                        None
                    } else {
                        match src {
                            RegOrMem::Reg(r) if r < 16u8 => {
                                let sw = spec_read_reg_rel(rel.regs, r, Width::W32, true);
                                let out = Seq::new(32, |i: int| if i < 4 { sw.bytes[i] } else { SecByte::Public(0u8) });
                                Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                            }
                            RegOrMem::Mem(addr) => match spec_eval_addr_ct(rel, addr, fallthrough) {
                                Some(ea) => match spec_read_mem_rel(rel, ea, Width::W32) {
                                    Some(sw) => {
                                        let out = Seq::new(32, |i: int| if i < 4 { sw.bytes[i] } else { SecByte::Public(0u8) });
                                        Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                                    }
                                    None => None,
                                },
                                None => None,
                            },
                            _ => None,
                        }
                    }
                }
                SimdInst::VmovqToXmm { dst, src } => {
                    if dst >= 16u8 {
                        None
                    } else {
                        match src {
                            RegOrMem::Reg(r) if r < 16u8 => {
                                let sw = spec_read_reg_rel(rel.regs, r, Width::W64, true);
                                let out = Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) });
                                Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                            }
                            RegOrMem::Mem(addr) => match spec_eval_addr_ct(rel, addr, fallthrough) {
                                Some(ea) => match spec_read_mem_rel(rel, ea, Width::W64) {
                                    Some(sw) => {
                                        let out = Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) });
                                        Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                                    }
                                    None => None,
                                },
                                None => None,
                            },
                            _ => None,
                        }
                    }
                }
                SimdInst::VmovdFromXmm { dst, src } => {
                    if src >= 16u8 {
                        None
                    } else {
                        let y = spec_read_ymm_rel(ry, src);
                        let sw = SecWord {
                            bytes: [
                                y[0], y[1], y[2], y[3],
                                SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8),
                            ],
                        };
                        match dst {
                            RegOrMem::Reg(r) if r < 16u8 => Some(SpecRelState {
                                regs: spec_write_reg_rel(rel.regs, r, Width::W32, true, sw),
                                rip: fallthrough,
                                ..rel
                            }),
                            RegOrMem::Mem(addr) => match spec_eval_addr_ct(rel, addr, fallthrough) {
                                Some(ea) => match spec_write_mem_rel(rel, ea, Width::W32, sw) {
                                    Some(m) => Some(SpecRelState { mem: m, rip: fallthrough, ..rel }),
                                    None => None,
                                },
                                None => None,
                            },
                            _ => None,
                        }
                    }
                }
                SimdInst::VmovqFromXmm { dst, src } => {
                    if src >= 16u8 {
                        None
                    } else {
                        let y = spec_read_ymm_rel(ry, src);
                        let sw = SecWord {
                            bytes: [y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7]],
                        };
                        match dst {
                            RegOrMem::Reg(r) if r < 16u8 => Some(SpecRelState {
                                regs: spec_write_reg_rel(rel.regs, r, Width::W64, true, sw),
                                rip: fallthrough,
                                ..rel
                            }),
                            RegOrMem::Mem(addr) => match spec_eval_addr_ct(rel, addr, fallthrough) {
                                Some(ea) => match spec_write_mem_rel(rel, ea, Width::W64, sw) {
                                    Some(m) => Some(SpecRelState { mem: m, rip: fallthrough, ..rel }),
                                    None => None,
                                },
                                None => None,
                            },
                            _ => None,
                        }
                    }
                }
                SimdInst::Vpbroadcast { is_256, elem, dst, src_is_mem, src_reg, src_mem } => {
                    if dst >= 16u8 {
                        None
                    } else if !src_is_mem {
                        if src_reg >= 16u8 {
                            None
                        } else {
                            let out = spec_eval_broadcast_rel(elem, is_256, spec_read_ymm_rel(ry, src_reg));
                            Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                        }
                    } else {
                        let w = spec_elem_width(elem);
                        match spec_eval_addr_ct(rel, src_mem, fallthrough) {
                            Some(ea) => match spec_read_mem_rel(rel, ea, w) {
                                Some(sw) => {
                                    let bs = Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) });
                                    let out = spec_eval_broadcast_rel(elem, is_256, bs);
                                    Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                                }
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
                SimdInst::Vbroadcasti128 { dst, src } => {
                    if dst >= 16u8 {
                        None
                    } else {
                        match spec_eval_addr_ct(rel, src, fallthrough) {
                            Some(ea) => match spec_read_vec_mem_rel(rel, ea, 16) {
                                Some(v) => {
                                    let out = Seq::new(32, |i: int| v[i % 16]);
                                    Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                                }
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
                SimdInst::SimdBin { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem } => {
                    let n: nat = if is_256 { 32 } else { 16 };
                    if dst >= 16u8 || src1 >= 16u8 || (matches!(op, SimdAluOp::Vpermd) && !is_256) {
                        None
                    } else if !src2_is_mem {
                        if src2_reg >= 16u8 {
                            None
                        } else {
                            let out = spec_eval_simd_bin_rel(
                                op, is_256, src1, false, src2_reg,
                                spec_read_ymm_rel(ry, src1),
                                spec_read_ymm_rel(ry, src2_reg),
                            );
                            Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                        }
                    } else {
                        match spec_eval_addr_ct(rel, src2_mem, fallthrough) {
                            Some(ea) => match spec_read_vec_mem_rel(rel, ea, n) {
                                Some(v) => {
                                    let out = spec_eval_simd_bin_rel(
                                        op, is_256, src1, true, 0u8,
                                        spec_read_ymm_rel(ry, src1),
                                        v,
                                    );
                                    Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                                }
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
                SimdInst::SimdShiftImm { op, is_256, dst, src, imm } => {
                    if dst >= 16u8 || src >= 16u8 {
                        None
                    } else {
                        let out = spec_eval_simd_shift_imm_rel(op, is_256, spec_read_ymm_rel(ry, src), imm);
                        Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                    }
                }
                SimdInst::SimdShuffleImm { op, is_256, dst, src_is_mem, src_reg, src_mem, imm } => {
                    let n: nat = if is_256 { 32 } else { 16 };
                    if dst >= 16u8 || (matches!(op, SimdShuffleImmOp::Vpermq) && !is_256) {
                        None
                    } else if !src_is_mem {
                        if src_reg >= 16u8 {
                            None
                        } else {
                            let out = spec_eval_simd_shuffle_imm_rel(op, is_256, spec_read_ymm_rel(ry, src_reg), imm);
                            Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                        }
                    } else {
                        match spec_eval_addr_ct(rel, src_mem, fallthrough) {
                            Some(ea) => match spec_read_vec_mem_rel(rel, ea, n) {
                                Some(v) => {
                                    let out = spec_eval_simd_shuffle_imm_rel(op, is_256, v, imm);
                                    Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                                }
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
                SimdInst::SimdBinImm { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem, imm } => {
                    let n: nat = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
                    if dst >= 16u8 || src1 >= 16u8 || (matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128) && !is_256) {
                        None
                    } else if !src2_is_mem {
                        if src2_reg >= 16u8 {
                            None
                        } else {
                            let out = spec_eval_simd_bin_imm_rel(
                                op, is_256,
                                spec_read_ymm_rel(ry, src1),
                                spec_read_ymm_rel(ry, src2_reg),
                                imm,
                            );
                            Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                        }
                    } else {
                        match spec_eval_addr_ct(rel, src2_mem, fallthrough) {
                            Some(ea) => match spec_read_vec_mem_rel(rel, ea, n) {
                                Some(v) => {
                                    let out = spec_eval_simd_bin_imm_rel(
                                        op, is_256,
                                        spec_read_ymm_rel(ry, src1),
                                        v,
                                        imm,
                                    );
                                    Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst, out)), rip: fallthrough, ..rel })
                                }
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
                SimdInst::Vextracti128 { dst_is_mem, dst_reg, dst_mem, src, imm } => {
                    if src >= 16u8 {
                        None
                    } else {
                        let y = spec_read_ymm_rel(ry, src);
                        let off: int = if (imm & 1u8) != 0u8 { 16 } else { 0 };
                        let out = Seq::new(32, |i: int| if i < 16 { y[off + i] } else { SecByte::Public(0u8) });
                        if !dst_is_mem {
                            if dst_reg >= 16u8 {
                                None
                            } else {
                                Some(SpecRelState { ymm: Some(spec_write_ymm_rel(ry, dst_reg, out)), rip: fallthrough, ..rel })
                            }
                        } else {
                            match spec_eval_addr_ct(rel, dst_mem, fallthrough) {
                                Some(ea) => match spec_write_vec_mem_rel(rel, ea, 16, out) {
                                    Some(m) => Some(SpecRelState { mem: m, rip: fallthrough, ..rel }),
                                    None => None,
                                },
                                None => None,
                            }
                        }
                    }
                }
            }
        },
    }
}

// ============================================================================
// Executable SIMD Helpers (for Concrete Verifier & Differential Checks)
// ============================================================================

#[verifier::spinoff_prover]
#[verifier::rlimit(320)]
pub fn eval_simd_bin_exec(op: SimdAluOp, a: &[u8; 32], b: &[u8; 32], is_256: bool) -> (out: [u8; 32])
    ensures
        out@ == spec_zero_upper_32(spec_eval_simd_bin(op, a@, b@), is_256),
{
    let n: usize = if is_256 { 32 } else { 16 };
    let mut out = [0u8; 32];
    match op {
        SimdAluOp::Vpxor => {
            let mut i = 0usize;
            while i < n invariant i <= n, n == 16 || n == 32, forall|k: int| 0 <= k < i ==> out@[k] == (a@[k] ^ b@[k]), forall|k: int| i <= k < 32 ==> out@[k] == 0u8 decreases n - i {
                out[i] = a[i] ^ b[i];
                i += 1;
            }
        }
        SimdAluOp::Vpand => {
            let mut i = 0usize;
            while i < n invariant i <= n, n == 16 || n == 32, forall|k: int| 0 <= k < i ==> out@[k] == (a@[k] & b@[k]), forall|k: int| i <= k < 32 ==> out@[k] == 0u8 decreases n - i {
                out[i] = a[i] & b[i];
                i += 1;
            }
        }
        SimdAluOp::Vpandn => {
            let mut i = 0usize;
            while i < n invariant i <= n, n == 16 || n == 32, forall|k: int| 0 <= k < i ==> out@[k] == ((!a@[k]) & b@[k]), forall|k: int| i <= k < 32 ==> out@[k] == 0u8 decreases n - i {
                out[i] = (!a[i]) & b[i];
                i += 1;
            }
        }
        SimdAluOp::Vpor => {
            let mut i = 0usize;
            while i < n invariant i <= n, n == 16 || n == 32, forall|k: int| 0 <= k < i ==> out@[k] == (a@[k] | b@[k]), forall|k: int| i <= k < 32 ==> out@[k] == 0u8 decreases n - i {
                out[i] = a[i] | b[i];
                i += 1;
            }
        }
        SimdAluOp::Vpaddb => {
            let mut i = 0usize;
            while i < n invariant i <= n, n == 16 || n == 32, forall|k: int| 0 <= k < i ==> out@[k] == a@[k].wrapping_add(b@[k]), forall|k: int| i <= k < 32 ==> out@[k] == 0u8 decreases n - i {
                out[i] = a[i].wrapping_add(b[i]);
                i += 1;
            }
        }
        SimdAluOp::Vpsubb => {
            let mut i = 0usize;
            while i < n invariant i <= n, n == 16 || n == 32, forall|k: int| 0 <= k < i ==> out@[k] == a@[k].wrapping_sub(b@[k]), forall|k: int| i <= k < 32 ==> out@[k] == 0u8 decreases n - i {
                out[i] = a[i].wrapping_sub(b[i]);
                i += 1;
            }
        }
        SimdAluOp::Vpcmpeqb => {
            let mut i = 0usize;
            while i < n invariant i <= n, n == 16 || n == 32, forall|k: int| 0 <= k < i ==> out@[k] == (if a@[k] == b@[k] { 0xffu8 } else { 0u8 }), forall|k: int| i <= k < 32 ==> out@[k] == 0u8 decreases n - i {
                out[i] = if a[i] == b[i] { 0xff } else { 0 };
                i += 1;
            }
        }
        SimdAluOp::Vpaddw | SimdAluOp::Vpsubw | SimdAluOp::Vpmullw | SimdAluOp::Vpmulhw | SimdAluOp::Vpmulhuw | SimdAluOp::Vpcmpgtw | SimdAluOp::Vpcmpeqw => {
            let num_w = n / 2;
            let mut wi = 0usize;
            while wi < num_w
                invariant
                    wi <= num_w,
                    num_w == n / 2,
                    n == 16 || n == 32,
                    matches!(op, SimdAluOp::Vpaddw | SimdAluOp::Vpsubw | SimdAluOp::Vpmullw | SimdAluOp::Vpmulhw | SimdAluOp::Vpmulhuw | SimdAluOp::Vpcmpgtw | SimdAluOp::Vpcmpeqw),
                    forall|k: int| 0 <= k < (wi * 2) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                    forall|k: int| (wi * 2) as int <= k < 32 ==> out@[k] == 0u8,
                decreases num_w - wi,
            {
                let off = wi * 2;
                let x = (a[off] as u16) | ((a[off + 1] as u16) << 8u16);
                let y = (b[off] as u16) | ((b[off + 1] as u16) << 8u16);
                let r: u16 = match op {
                    SimdAluOp::Vpaddw => x.wrapping_add(y),
                    SimdAluOp::Vpsubw => x.wrapping_sub(y),
                    SimdAluOp::Vpmullw => x.wrapping_mul(y),
                    SimdAluOp::Vpmulhw => {
                        let sx = (x as i16) as i32;
                        let sy = (y as i16) as i32;
                        proof {
                            assert(-32768i32 <= sx && sx <= 32767i32 && -32768i32 <= sy && sy <= 32767i32);
                            assert(-1073741824i32 <= sx * sy && sx * sy <= 1073741824i32) by (nonlinear_arith)
                                requires -32768i32 <= sx && sx <= 32767i32 && -32768i32 <= sy && sy <= 32767i32;
                        }
                        (((sx * sy) >> 16i32) & 0xffffi32) as u16
                    }
                    SimdAluOp::Vpmulhuw => {
                        let ux = x as u32;
                        let uy = y as u32;
                        proof {
                            assert(ux <= 65535u32 && uy <= 65535u32);
                            assert(ux * uy <= 4294836225u32) by (nonlinear_arith)
                                requires ux <= 65535u32 && uy <= 65535u32;
                        }
                        ((ux * uy) >> 16u32) as u16
                    }
                    SimdAluOp::Vpcmpgtw => if (x as i16) > (y as i16) { 0xffffu16 } else { 0u16 },
                    _ => if x == y { 0xffffu16 } else { 0u16 },
                };
                out[off] = (r & 0xffu16) as u8;
                out[off + 1] = ((r >> 8u16) & 0xffu16) as u8;
                proof {
                    if matches!(op, SimdAluOp::Vpcmpgtw | SimdAluOp::Vpcmpeqw) {
                        assert(((0xffffu16 & 0xffu16) as u8) == 0xffu8 && (((0xffffu16 >> 8u16) & 0xffu16) as u8) == 0xffu8) by (bit_vector);
                        assert(((0u16 & 0xffu16) as u8) == 0u8 && (((0u16 >> 8u16) & 0xffu16) as u8) == 0u8) by (bit_vector);
                    }
                    assert(spec_get_u16_le(a@, off as int) == x);
                    assert(spec_get_u16_le(b@, off as int) == y);
                    assert(((r >> 0u16) & 0xffu16) as u8 == (r & 0xffu16) as u8) by (bit_vector);
                    assert(((off as int) / 2) * 2 == off as int && (off as int) % 2 == 0);
                    assert((((off + 1) as int) / 2) * 2 == off as int && ((off + 1) as int) % 2 == 1);
                    assert(out@[off as int] == spec_eval_simd_bin_byte(op, a@, b@, off as int));
                    assert(out@[(off + 1) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + 1) as int));
                }
                wi += 1;
            }
        }
        SimdAluOp::Vpaddd | SimdAluOp::Vpsubd | SimdAluOp::Vpcmpeqd => {
            let num_d = n / 4;
            let mut di = 0usize;
            while di < num_d
                invariant
                    di <= num_d,
                    num_d == n / 4,
                    n == 16 || n == 32,
                    matches!(op, SimdAluOp::Vpaddd | SimdAluOp::Vpsubd | SimdAluOp::Vpcmpeqd),
                    forall|k: int| 0 <= k < (di * 4) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                    forall|k: int| (di * 4) as int <= k < 32 ==> out@[k] == 0u8,
                decreases num_d - di,
            {
                let off = di * 4;
                let x = (a[off] as u32) | ((a[off + 1] as u32) << 8u32) | ((a[off + 2] as u32) << 16u32) | ((a[off + 3] as u32) << 24u32);
                let y = (b[off] as u32) | ((b[off + 1] as u32) << 8u32) | ((b[off + 2] as u32) << 16u32) | ((b[off + 3] as u32) << 24u32);
                let r: u32 = match op {
                    SimdAluOp::Vpaddd => x.wrapping_add(y),
                    SimdAluOp::Vpsubd => x.wrapping_sub(y),
                    _ => if x == y { 0xffff_ffffu32 } else { 0u32 },
                };
                out[off] = (r & 0xffu32) as u8;
                out[off + 1] = ((r >> 8u32) & 0xffu32) as u8;
                out[off + 2] = ((r >> 16u32) & 0xffu32) as u8;
                out[off + 3] = ((r >> 24u32) & 0xffu32) as u8;
                proof {
                    if matches!(op, SimdAluOp::Vpcmpeqd) {
                        assert(((0xffff_ffffu32 & 0xffu32) as u8) == 0xffu8
                            && (((0xffff_ffffu32 >> 8u32) & 0xffu32) as u8) == 0xffu8
                            && (((0xffff_ffffu32 >> 16u32) & 0xffu32) as u8) == 0xffu8
                            && (((0xffff_ffffu32 >> 24u32) & 0xffu32) as u8) == 0xffu8) by (bit_vector);
                        assert(((0u32 & 0xffu32) as u8) == 0u8
                            && (((0u32 >> 8u32) & 0xffu32) as u8) == 0u8
                            && (((0u32 >> 16u32) & 0xffu32) as u8) == 0u8
                            && (((0u32 >> 24u32) & 0xffu32) as u8) == 0u8) by (bit_vector);
                    }
                    assert(spec_get_u32_le(a@, off as int) == x);
                    assert(spec_get_u32_le(b@, off as int) == y);
                    assert(((r >> 0u32) & 0xffu32) as u8 == (r & 0xffu32) as u8) by (bit_vector);
                    assert(((off as int) / 4) * 4 == off as int && (off as int) % 4 == 0);
                    assert((((off + 1) as int) / 4) * 4 == off as int && ((off + 1) as int) % 4 == 1);
                    assert((((off + 2) as int) / 4) * 4 == off as int && ((off + 2) as int) % 4 == 2);
                    assert((((off + 3) as int) / 4) * 4 == off as int && ((off + 3) as int) % 4 == 3);
                    assert(out@[off as int] == spec_eval_simd_bin_byte(op, a@, b@, off as int));
                    assert(out@[(off + 1) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + 1) as int));
                    assert(out@[(off + 2) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + 2) as int));
                    assert(out@[(off + 3) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + 3) as int));
                }
                di += 1;
            }
        }
        SimdAluOp::Vpaddq | SimdAluOp::Vpsubq | SimdAluOp::Vpmuludq => {
            let num_q = n / 8;
            let mut qi = 0usize;
            while qi < num_q
                invariant
                    qi <= num_q,
                    num_q == n / 8,
                    n == 16 || n == 32,
                    matches!(op, SimdAluOp::Vpaddq | SimdAluOp::Vpsubq | SimdAluOp::Vpmuludq),
                    forall|k: int| 0 <= k < (qi * 8) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                    forall|k: int| (qi * 8) as int <= k < 32 ==> out@[k] == 0u8,
                decreases num_q - qi,
            {
                let off = qi * 8;
                let r: u64 = if matches!(op, SimdAluOp::Vpmuludq) {
                    let x = ((a[off] as u32) | ((a[off + 1] as u32) << 8u32) | ((a[off + 2] as u32) << 16u32) | ((a[off + 3] as u32) << 24u32)) as u64;
                    let y = ((b[off] as u32) | ((b[off + 1] as u32) << 8u32) | ((b[off + 2] as u32) << 16u32) | ((b[off + 3] as u32) << 24u32)) as u64;
                    x.wrapping_mul(y)
                } else {
                    let x = pack_u64(a[off], a[off + 1], a[off + 2], a[off + 3], a[off + 4], a[off + 5], a[off + 6], a[off + 7]);
                    let y = pack_u64(b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7]);
                    if matches!(op, SimdAluOp::Vpaddq) { x.wrapping_add(y) } else { x.wrapping_sub(y) }
                };
                let mut bi = 0usize;
                while bi < 8
                    invariant
                        bi <= 8,
                        off == qi * 8,
                        off + 8 <= n,
                        n == 16 || n == 32,
                        matches!(op, SimdAluOp::Vpaddq | SimdAluOp::Vpsubq | SimdAluOp::Vpmuludq),
                        r == (if matches!(op, SimdAluOp::Vpmuludq) {
                            (spec_get_u32_le(a@, off as int) as u64).wrapping_mul(spec_get_u32_le(b@, off as int) as u64)
                        } else if matches!(op, SimdAluOp::Vpaddq) {
                            spec_get_u64_le(a@, off as int).wrapping_add(spec_get_u64_le(b@, off as int))
                        } else {
                            spec_get_u64_le(a@, off as int).wrapping_sub(spec_get_u64_le(b@, off as int))
                        }),
                        forall|k: int| 0 <= k < (off + bi) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                        forall|k: int| (off + bi) as int <= k < 32 ==> out@[k] == 0u8,
                    decreases 8 - bi,
                {
                    out[off + bi] = extract_byte(r, bi);
                    proof {
                        assert((((off + bi) as int) / 8) * 8 == off as int);
                        assert(((off + bi) as int) % 8 == bi as int);
                        assert(out@[(off + bi) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + bi) as int));
                    }
                    bi += 1;
                }
                qi += 1;
            }
        }
        SimdAluOp::Vpshufb => {
            let mut i = 0usize;
            while i < n
                invariant
                    i <= n,
                    n == 16 || n == 32,
                    op == SimdAluOp::Vpshufb,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let ctrl = b[i];
                let ctrl_lo = ctrl & 0x0fu8;
                proof { assert((ctrl & 0x0fu8) < 16u8) by (bit_vector); }
                out[i] = if (ctrl & 0x80u8) != 0u8 { 0 } else { a[lane + (ctrl_lo as usize)] };
                proof {
                    assert(out@[i as int] == spec_eval_simd_bin_byte(op, a@, b@, i as int));
                }
                i += 1;
            }
        }
        SimdAluOp::Vpunpcklbw | SimdAluOp::Vpunpcklwd | SimdAluOp::Vpunpckldq | SimdAluOp::Vpunpcklqdq
        | SimdAluOp::Vpunpckhbw | SimdAluOp::Vpunpckhwd | SimdAluOp::Vpunpckhdq | SimdAluOp::Vpunpckhqdq => {
            let mut i = 0usize;
            while i < n
                invariant
                    i <= n,
                    n == 16 || n == 32,
                    matches!(op, SimdAluOp::Vpunpcklbw | SimdAluOp::Vpunpcklwd | SimdAluOp::Vpunpckldq | SimdAluOp::Vpunpcklqdq
                        | SimdAluOp::Vpunpckhbw | SimdAluOp::Vpunpckhwd | SimdAluOp::Vpunpckhdq | SimdAluOp::Vpunpckhqdq),
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                out[i] = match op {
                    SimdAluOp::Vpunpcklbw => if lo % 2 == 0 { a[lane + lo / 2] } else { b[lane + lo / 2] },
                    SimdAluOp::Vpunpcklwd => if (lo / 2) % 2 == 0 { a[lane + (lo / 4) * 2 + (lo % 2)] } else { b[lane + (lo / 4) * 2 + (lo % 2)] },
                    SimdAluOp::Vpunpckldq => if (lo / 4) % 2 == 0 { a[lane + (lo / 8) * 4 + (lo % 4)] } else { b[lane + (lo / 8) * 4 + (lo % 4)] },
                    SimdAluOp::Vpunpcklqdq => if lo < 8 { a[lane + (lo % 8)] } else { b[lane + (lo % 8)] },
                    SimdAluOp::Vpunpckhbw => if lo % 2 == 0 { a[lane + 8 + lo / 2] } else { b[lane + 8 + lo / 2] },
                    SimdAluOp::Vpunpckhwd => if (lo / 2) % 2 == 0 { a[lane + 8 + (lo / 4) * 2 + (lo % 2)] } else { b[lane + 8 + (lo / 4) * 2 + (lo % 2)] },
                    SimdAluOp::Vpunpckhdq => if (lo / 4) % 2 == 0 { a[lane + 8 + (lo / 8) * 4 + (lo % 4)] } else { b[lane + 8 + (lo / 8) * 4 + (lo % 4)] },
                    _ => if lo < 8 { a[lane + 8 + (lo % 8)] } else { b[lane + 8 + (lo % 8)] },
                };
                proof {
                    assert(out@[i as int] == spec_eval_simd_bin_byte(op, a@, b@, i as int));
                }
                i += 1;
            }
        }
        SimdAluOp::Vpermd => {
            let mut di = 0usize;
            while di < 8
                invariant
                    di <= 8,
                    op == SimdAluOp::Vpermd,
                    forall|k: int| 0 <= k < (di * 4) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                    forall|k: int| (di * 4) as int <= k < 32 ==> out@[k] == 0u8,
                decreases 8 - di,
            {
                let off = di * 4;
                let idx_w = (a[off] as u32) | ((a[off + 1] as u32) << 8u32) | ((a[off + 2] as u32) << 16u32) | ((a[off + 3] as u32) << 24u32);
                let raw_sel = idx_w & 7u32;
                proof { assert((idx_w & 7u32) < 8u32) by (bit_vector); }
                let sel = raw_sel as usize;
                out[off] = b[sel * 4];
                out[off + 1] = b[sel * 4 + 1];
                out[off + 2] = b[sel * 4 + 2];
                out[off + 3] = b[sel * 4 + 3];
                proof {
                    assert(spec_get_u32_le(a@, off as int) == idx_w);
                    assert(out@[off as int] == spec_eval_simd_bin_byte(op, a@, b@, off as int));
                    assert(out@[(off + 1) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + 1) as int));
                    assert(out@[(off + 2) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + 2) as int));
                    assert(out@[(off + 3) as int] == spec_eval_simd_bin_byte(op, a@, b@, (off + 3) as int));
                }
                di += 1;
            }
            if !is_256 {
                out[16] = 0; out[17] = 0; out[18] = 0; out[19] = 0;
                out[20] = 0; out[21] = 0; out[22] = 0; out[23] = 0;
                out[24] = 0; out[25] = 0; out[26] = 0; out[27] = 0;
                out[28] = 0; out[29] = 0; out[30] = 0; out[31] = 0;
            }
        }
        SimdAluOp::Vaesenc | SimdAluOp::Vaesenclast => {
            let lanes: usize = if is_256 { 2 } else { 1 };
            let mut ln = 0usize;
            while ln < lanes
                invariant
                    ln <= lanes,
                    lanes == (if is_256 { 2usize } else { 1usize }),
                    matches!(op, SimdAluOp::Vaesenc | SimdAluOp::Vaesenclast),
                    forall|k: int| 0 <= k < (ln * 16) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                    forall|k: int| (ln * 16) as int <= k < 32 ==> out@[k] == 0u8,
                decreases lanes - ln,
            {
                let base = ln * 16;
                let mut ss = [0u8; 16];
                let mut i = 0usize;
                while i < 16
                    invariant
                        i <= 16,
                        base == ln * 16,
                        ln < 2,
                        forall|k: int| 0 <= k < i ==> ss@[k] == spec_aes_sub_shift_byte(Seq::new(16, |j: int| a@[base as int + j]), k),
                    decreases 16 - i,
                {
                    let col = i / 4;
                    let row = i % 4;
                    let src_idx = ((col + row) % 4) * 4 + row;
                    ss[i] = aes_sbox(a[base + src_idx]);
                    i += 1;
                }
                if matches!(op, SimdAluOp::Vaesenclast) {
                    let mut j = 0usize;
                    while j < 16
                        invariant
                            j <= 16,
                            base == ln * 16,
                            ln < 2,
                            op == SimdAluOp::Vaesenclast,
                            forall|k: int| 0 <= k < 16 ==> ss@[k] == spec_aes_sub_shift_byte(Seq::new(16, |m: int| a@[base as int + m]), k),
                            forall|k: int| 0 <= k < (base as int) ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                            forall|k: int| (base as int) <= k < (base + j) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                            forall|k: int| (base + j) as int <= k < 32 ==> out@[k] == 0u8,
                        decreases 16 - j,
                    {
                        out[base + j] = ss[j] ^ b[base + j];
                        proof {
                            assert(out@[(base + j) as int] == spec_eval_simd_bin_byte(op, a@, b@, (base + j) as int));
                        }
                        j += 1;
                    }
                } else {
                    let mut c = 0usize;
                    while c < 4
                        invariant
                            c <= 4,
                            base == ln * 16,
                            ln < 2,
                            op == SimdAluOp::Vaesenc,
                            forall|k: int| 0 <= k < 16 ==> ss@[k] == spec_aes_sub_shift_byte(Seq::new(16, |m: int| a@[base as int + m]), k),
                            forall|k: int| 0 <= k < (base as int) ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                            forall|k: int| (base as int) <= k < (base + c * 4) as int ==> out@[k] == spec_eval_simd_bin_byte(op, a@, b@, k),
                            forall|k: int| (base + c * 4) as int <= k < 32 ==> out@[k] == 0u8,
                        decreases 4 - c,
                    {
                        let co = c * 4;
                        let c0 = ss[co];
                        let c1 = ss[co + 1];
                        let c2 = ss[co + 2];
                        let c3 = ss[co + 3];
                        out[base + co] = (gf256_xtime(c0) ^ gf256_xtime(c1) ^ c1 ^ c2 ^ c3) ^ b[base + co];
                        out[base + co + 1] = (c0 ^ gf256_xtime(c1) ^ gf256_xtime(c2) ^ c2 ^ c3) ^ b[base + co + 1];
                        out[base + co + 2] = (c0 ^ c1 ^ gf256_xtime(c2) ^ gf256_xtime(c3) ^ c3) ^ b[base + co + 2];
                        out[base + co + 3] = (gf256_xtime(c0) ^ c0 ^ c1 ^ c2 ^ gf256_xtime(c3)) ^ b[base + co + 3];
                        c += 1;
                    }
                }
                ln += 1;
            }
        }
    }
    proof {
        assert(out@ =~= spec_zero_upper_32(spec_eval_simd_bin(op, a@, b@), is_256));
    }
    out
}

pub fn eval_simd_shift_imm_exec(op: SimdShiftImmOp, src: &[u8; 32], imm: u8, is_256: bool) -> (out: [u8; 32])
    ensures
        out@ == spec_zero_upper_32(spec_eval_simd_shift_imm(op, src@, imm), is_256),
{
    let n: usize = if is_256 { 32 } else { 16 };
    let mut out = [0u8; 32];
    match op {
        SimdShiftImmOp::Vpsllw | SimdShiftImmOp::Vpsrlw | SimdShiftImmOp::Vpsraw => {
            let num_w = n / 2;
            let mut wi = 0usize;
            while wi < num_w
                invariant
                    wi <= num_w,
                    num_w == n / 2,
                    n == 16 || n == 32,
                    matches!(op, SimdShiftImmOp::Vpsllw | SimdShiftImmOp::Vpsrlw | SimdShiftImmOp::Vpsraw),
                    forall|k: int| 0 <= k < (wi * 2) as int ==> out@[k] == spec_eval_simd_shift_imm_byte(op, src@, imm, k),
                    forall|k: int| (wi * 2) as int <= k < 32 ==> out@[k] == 0u8,
                decreases num_w - wi,
            {
                let off = wi * 2;
                let x = (src[off] as u16) | ((src[off + 1] as u16) << 8u16);
                let r: u16 = match op {
                    SimdShiftImmOp::Vpsllw => if imm >= 16 { 0 } else { x << (imm as u16) },
                    SimdShiftImmOp::Vpsrlw => if imm >= 16 { 0 } else { x >> (imm as u16) },
                    _ => {
                        let sh = if imm >= 16 { 15u16 } else { imm as u16 };
                        ((x as i16) >> (sh as i16)) as u16
                    }
                };
                out[off] = (r & 0xffu16) as u8;
                out[off + 1] = ((r >> 8u16) & 0xffu16) as u8;
                proof {
                    assert(spec_get_u16_le(src@, off as int) == x);
                    assert(((r >> 0u16) & 0xffu16) as u8 == (r & 0xffu16) as u8) by (bit_vector);
                    assert(((off as int) / 2) * 2 == off as int && (off as int) % 2 == 0);
                    assert((((off + 1) as int) / 2) * 2 == off as int && ((off + 1) as int) % 2 == 1);
                    assert(out@[off as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, off as int));
                    assert(out@[(off + 1) as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, (off + 1) as int));
                }
                wi += 1;
            }
        }
        SimdShiftImmOp::Vpslld | SimdShiftImmOp::Vpsrld | SimdShiftImmOp::Vpsrad => {
            let num_d = n / 4;
            let mut di = 0usize;
            while di < num_d
                invariant
                    di <= num_d,
                    num_d == n / 4,
                    n == 16 || n == 32,
                    matches!(op, SimdShiftImmOp::Vpslld | SimdShiftImmOp::Vpsrld | SimdShiftImmOp::Vpsrad),
                    forall|k: int| 0 <= k < (di * 4) as int ==> out@[k] == spec_eval_simd_shift_imm_byte(op, src@, imm, k),
                    forall|k: int| (di * 4) as int <= k < 32 ==> out@[k] == 0u8,
                decreases num_d - di,
            {
                let off = di * 4;
                let x = (src[off] as u32) | ((src[off + 1] as u32) << 8u32) | ((src[off + 2] as u32) << 16u32) | ((src[off + 3] as u32) << 24u32);
                let r: u32 = match op {
                    SimdShiftImmOp::Vpslld => if imm >= 32 { 0 } else { x << (imm as u32) },
                    SimdShiftImmOp::Vpsrld => if imm >= 32 { 0 } else { x >> (imm as u32) },
                    _ => {
                        let sh = if imm >= 32 { 31u32 } else { imm as u32 };
                        ((x as i32) >> (sh as i32)) as u32
                    }
                };
                out[off] = (r & 0xffu32) as u8;
                out[off + 1] = ((r >> 8u32) & 0xffu32) as u8;
                out[off + 2] = ((r >> 16u32) & 0xffu32) as u8;
                out[off + 3] = ((r >> 24u32) & 0xffu32) as u8;
                proof {
                    assert(spec_get_u32_le(src@, off as int) == x);
                    assert(((r >> 0u32) & 0xffu32) as u8 == (r & 0xffu32) as u8) by (bit_vector);
                    assert(((off as int) / 4) * 4 == off as int && (off as int) % 4 == 0);
                    assert((((off + 1) as int) / 4) * 4 == off as int && ((off + 1) as int) % 4 == 1);
                    assert((((off + 2) as int) / 4) * 4 == off as int && ((off + 2) as int) % 4 == 2);
                    assert((((off + 3) as int) / 4) * 4 == off as int && ((off + 3) as int) % 4 == 3);
                    assert(out@[off as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, off as int));
                    assert(out@[(off + 1) as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, (off + 1) as int));
                    assert(out@[(off + 2) as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, (off + 2) as int));
                    assert(out@[(off + 3) as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, (off + 3) as int));
                }
                di += 1;
            }
        }
        SimdShiftImmOp::Vpsllq | SimdShiftImmOp::Vpsrlq => {
            let num_q = n / 8;
            let mut qi = 0usize;
            while qi < num_q
                invariant
                    qi <= num_q,
                    num_q == n / 8,
                    n == 16 || n == 32,
                    matches!(op, SimdShiftImmOp::Vpsllq | SimdShiftImmOp::Vpsrlq),
                    forall|k: int| 0 <= k < (qi * 8) as int ==> out@[k] == spec_eval_simd_shift_imm_byte(op, src@, imm, k),
                    forall|k: int| (qi * 8) as int <= k < 32 ==> out@[k] == 0u8,
                decreases num_q - qi,
            {
                let off = qi * 8;
                let x = pack_u64(src[off], src[off + 1], src[off + 2], src[off + 3], src[off + 4], src[off + 5], src[off + 6], src[off + 7]);
                let r: u64 = if imm >= 64 {
                    0
                } else if matches!(op, SimdShiftImmOp::Vpsllq) {
                    x << (imm as u64)
                } else {
                    x >> (imm as u64)
                };
                proof {
                    assert(spec_get_u64_le(src@, off as int) == x);
                }
                let mut bi = 0usize;
                while bi < 8
                    invariant
                        bi <= 8,
                        off == qi * 8,
                        off + 8 <= n,
                        n == 16 || n == 32,
                        matches!(op, SimdShiftImmOp::Vpsllq | SimdShiftImmOp::Vpsrlq),
                        r == (if imm >= 64 {
                            0u64
                        } else if matches!(op, SimdShiftImmOp::Vpsllq) {
                            spec_get_u64_le(src@, off as int) << (imm as u64)
                        } else {
                            spec_get_u64_le(src@, off as int) >> (imm as u64)
                        }),
                        forall|k: int| 0 <= k < (off + bi) as int ==> out@[k] == spec_eval_simd_shift_imm_byte(op, src@, imm, k),
                        forall|k: int| (off + bi) as int <= k < 32 ==> out@[k] == 0u8,
                    decreases 8 - bi,
                {
                    out[off + bi] = extract_byte(r, bi);
                    proof {
                        assert((((off + bi) as int) / 8) * 8 == off as int);
                        assert(((off + bi) as int) % 8 == bi as int);
                        assert(out@[(off + bi) as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, (off + bi) as int));
                    }
                    bi += 1;
                }
                qi += 1;
            }
        }
        SimdShiftImmOp::Vpslldq => {
            let mut i = 0usize;
            while i < n
                invariant
                    i <= n,
                    n == 16 || n == 32,
                    op == SimdShiftImmOp::Vpslldq,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shift_imm_byte(op, src@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                out[i] = if (imm as usize) >= 16 || lo < (imm as usize) { 0 } else { src[lane + lo - (imm as usize)] };
                proof { assert(out@[i as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, i as int)); }
                i += 1;
            }
        }
        SimdShiftImmOp::Vpsrldq => {
            let mut i = 0usize;
            while i < n
                invariant
                    i <= n,
                    n == 16 || n == 32,
                    op == SimdShiftImmOp::Vpsrldq,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shift_imm_byte(op, src@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                out[i] = if (imm as usize) >= 16 || lo + (imm as usize) >= 16 { 0 } else { src[lane + lo + (imm as usize)] };
                proof { assert(out@[i as int] == spec_eval_simd_shift_imm_byte(op, src@, imm, i as int)); }
                i += 1;
            }
        }
    }
    proof {
        assert(out@ =~= spec_zero_upper_32(spec_eval_simd_shift_imm(op, src@, imm), is_256));
    }
    out
}

pub fn eval_simd_shuffle_imm_exec(op: SimdShuffleImmOp, src: &[u8; 32], imm: u8, is_256: bool) -> (out: [u8; 32])
    ensures
        out@ == spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, src@, imm), is_256),
{
    let n: usize = if is_256 { 32 } else { 16 };
    let mut out = [0u8; 32];
    match op {
        SimdShuffleImmOp::Vaeskeygenassist => {
            let x1_0 = aes_sbox(src[4]);
            let x1_1 = aes_sbox(src[5]);
            let x1_2 = aes_sbox(src[6]);
            let x1_3 = aes_sbox(src[7]);
            let x3_0 = aes_sbox(src[12]);
            let x3_1 = aes_sbox(src[13]);
            let x3_2 = aes_sbox(src[14]);
            let x3_3 = aes_sbox(src[15]);
            out[0] = x1_0; out[1] = x1_1; out[2] = x1_2; out[3] = x1_3;
            out[4] = x1_1 ^ imm; out[5] = x1_2; out[6] = x1_3; out[7] = x1_0;
            out[8] = x3_0; out[9] = x3_1; out[10] = x3_2; out[11] = x3_3;
            out[12] = x3_1 ^ imm; out[13] = x3_2; out[14] = x3_3; out[15] = x3_0;
        }
        SimdShuffleImmOp::Vpshufd => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdShuffleImmOp::Vpshufd,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                let sh = ((lo / 4) * 2) as u8;
                let raw_sel = (imm >> sh) & 3u8;
                proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                let sel = raw_sel as usize;
                out[i] = src[lane + sel * 4 + (lo % 4)];
                proof { assert(out@[i as int] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, i as int)); }
                i += 1;
            }
        }
        SimdShuffleImmOp::Vpshuflw => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdShuffleImmOp::Vpshuflw,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                if lo < 8 {
                    let sh = ((lo / 2) * 2) as u8;
                    let raw_sel = (imm >> sh) & 3u8;
                    proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                    let sel = raw_sel as usize;
                    out[i] = src[lane + sel * 2 + (lo % 2)];
                } else {
                    out[i] = src[lane + lo];
                }
                proof { assert(out@[i as int] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, i as int)); }
                i += 1;
            }
        }
        SimdShuffleImmOp::Vpshufhw => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdShuffleImmOp::Vpshufhw,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                if lo >= 8 {
                    let sh = (((lo - 8) / 2) * 2) as u8;
                    let raw_sel = (imm >> sh) & 3u8;
                    proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                    let sel = raw_sel as usize;
                    out[i] = src[lane + 8 + sel * 2 + (lo % 2)];
                } else {
                    out[i] = src[lane + lo];
                }
                proof { assert(out@[i as int] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, i as int)); }
                i += 1;
            }
        }
        SimdShuffleImmOp::Vpermq => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdShuffleImmOp::Vpermq,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let sh = ((i / 8) * 2) as u8;
                let raw_sel = (imm >> sh) & 3u8;
                proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                let sel = raw_sel as usize;
                out[i] = src[sel * 8 + (i % 8)];
                proof { assert(out@[i as int] == spec_eval_simd_shuffle_imm_byte(op, src@, imm, i as int)); }
                i += 1;
            }
        }
    }
    proof {
        assert(out@ =~= spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, src@, imm), is_256));
    }
    out
}

pub fn eval_simd_bin_imm_exec(op: SimdBinImmOp, a: &[u8; 32], b: &[u8; 32], imm: u8, is_256: bool) -> (out: [u8; 32])
    ensures
        out@ == spec_zero_upper_32(spec_eval_simd_bin_imm(op, a@, b@, imm), is_256),
{
    let n: usize = if is_256 { 32 } else { 16 };
    let mut out = [0u8; 32];
    match op {
        SimdBinImmOp::Vpclmulqdq => {
            let a_off: usize = if (imm & 0x01u8) != 0u8 { 8 } else { 0 };
            let b_off: usize = if (imm & 0x10u8) != 0u8 { 8 } else { 0 };
            let av = pack_u64(a[a_off], a[a_off + 1], a[a_off + 2], a[a_off + 3], a[a_off + 4], a[a_off + 5], a[a_off + 6], a[a_off + 7]);
            let bv = pack_u64(b[b_off], b[b_off + 1], b[b_off + 2], b[b_off + 3], b[b_off + 4], b[b_off + 5], b[b_off + 6], b[b_off + 7]);
            let (lo_p, hi_p) = clmul64(av, bv);
            let mut bi = 0usize;
            while bi < 8
                invariant
                    bi <= 8,
                    (lo_p, hi_p) == spec_clmul64(spec_get_u64_le(a@, a_off as int), spec_get_u64_le(b@, b_off as int)),
                    forall|k: int| 0 <= k < bi ==> out@[k] == spec_u64_byte(lo_p, k),
                    forall|k: int| bi <= k < 32 ==> out@[k] == 0u8,
                decreases 8 - bi,
            {
                out[bi] = extract_byte(lo_p, bi);
                bi += 1;
            }
            let mut hi_i = 0usize;
            while hi_i < 8
                invariant
                    hi_i <= 8,
                    (lo_p, hi_p) == spec_clmul64(spec_get_u64_le(a@, a_off as int), spec_get_u64_le(b@, b_off as int)),
                    forall|k: int| 0 <= k < 8 ==> out@[k] == spec_u64_byte(lo_p, k),
                    forall|k: int| 8 <= k < (8 + hi_i) as int ==> out@[k] == spec_u64_byte(hi_p, k - 8),
                    forall|k: int| (8 + hi_i) as int <= k < 32 ==> out@[k] == 0u8,
                decreases 8 - hi_i,
            {
                out[8 + hi_i] = extract_byte(hi_p, hi_i);
                hi_i += 1;
            }
        }
        SimdBinImmOp::Vpalignr => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdBinImmOp::Vpalignr,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lane = (i / 16) * 16;
                let lo = i % 16;
                let idx = lo + (imm as usize);
                out[i] = if idx < 16 { b[lane + idx] } else if idx < 32 { a[lane + idx - 16] } else { 0 };
                proof { assert(out@[i as int] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, i as int)); }
                i += 1;
            }
        }
        SimdBinImmOp::Vperm2i128 => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdBinImmOp::Vperm2i128,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lo = i % 16;
                let sel = if i < 16 { imm & 0x0fu8 } else { (imm >> 4u8) & 0x0fu8 };
                out[i] = if (sel & 0x08u8) != 0u8 {
                    0
                } else {
                    let s2 = sel & 3u8;
                    if s2 == 0 { a[lo] } else if s2 == 1 { a[16 + lo] } else if s2 == 2 { b[lo] } else { b[16 + lo] }
                };
                proof { assert(out@[i as int] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, i as int)); }
                i += 1;
            }
        }
        SimdBinImmOp::Vinserti128 => {
            let hi = (imm & 1u8) != 0u8;
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdBinImmOp::Vinserti128,
                    hi == ((imm & 1u8) != 0u8),
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                out[i] = if hi {
                    if i < 16 { a[i] } else { b[i - 16] }
                } else {
                    if i < 16 { b[i] } else { a[i] }
                };
                proof {
                    let expected = if hi {
                        if (i as int) < 16 { a@[i as int] } else { b@[(i as int) - 16] }
                    } else {
                        if (i as int) < 16 { b@[i as int] } else { a@[i as int] }
                    };
                    assert(out@[i as int] == expected);
                    assert(spec_eval_simd_bin_imm_byte(op, a@, b@, imm, i as int) == expected);
                }
                i += 1;
            }
        }
        SimdBinImmOp::Vpblendd => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdBinImmOp::Vpblendd,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let d_idx = i / 4;
                out[i] = if ((imm >> (d_idx as u8)) & 1u8) != 0u8 { b[i] } else { a[i] };
                proof { assert(out@[i as int] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, i as int)); }
                i += 1;
            }
        }
        SimdBinImmOp::Vpblendw => {
            let mut i = 0usize;
            while i < n
                invariant i <= n, n == 16 || n == 32,
                    op == SimdBinImmOp::Vpblendw,
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, k),
                    forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
                decreases n - i,
            {
                let lo = i % 16;
                let w_idx = lo / 2;
                out[i] = if ((imm >> (w_idx as u8)) & 1u8) != 0u8 { b[i] } else { a[i] };
                proof { assert(out@[i as int] == spec_eval_simd_bin_imm_byte(op, a@, b@, imm, i as int)); }
                i += 1;
            }
        }
    }
    proof {
        assert(out@ =~= spec_zero_upper_32(spec_eval_simd_bin_imm(op, a@, b@, imm), is_256));
    }
    out
}

// ============================================================================
// Constant-Time Non-Interference Proof (`lemma_simd_step_ct_noninterference`)
// ============================================================================

proof fn lemma_all_pub_32_matches(
    rv: Seq<SecByte>,
    cv: Seq<u8>,
    n: int,
    env: Seq<u8>,
)
    requires
        rv.len() == 32,
        cv.len() == 32,
        n == 16 || n == 32,
        spec_all_pub_32(rv, n).is_some(),
        forall|i: int| 0 <= i < n ==> sec_byte_matches(#[trigger] rv[i], env, cv[i]),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] spec_all_pub_32(rv, n).unwrap()[i] == cv[i],
{
    let pv = spec_all_pub_32(rv, n).unwrap();
    assert forall|i: int| 0 <= i < n implies #[trigger] pv[i] == cv[i] by {
        assert(rv[i] is Public);
        assert(sec_byte_matches(rv[i], env, cv[i]));
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_simd_bin_prefix_ext(op: SimdAluOp, a1: Seq<u8>, a2: Seq<u8>, b1: Seq<u8>, b2: Seq<u8>, is_256: bool)
    requires
        a1.len() == 32 && a2.len() == 32 && b1.len() == 32 && b2.len() == 32,
        is_256 || !matches!(op, SimdAluOp::Vpermd),
        forall|i: int| 0 <= i < (if is_256 { 32int } else { 16int }) ==> a1[i] == a2[i] && b1[i] == b2[i],
    ensures
        spec_zero_upper_32(spec_eval_simd_bin(op, a1, b1), is_256)
            == spec_zero_upper_32(spec_eval_simd_bin(op, a2, b2), is_256),
{
    let n: int = if is_256 { 32 } else { 16 };
    assert forall|i: int| 0 <= i < 32 implies
        spec_zero_upper_32(spec_eval_simd_bin(op, a1, b1), is_256)[i]
            == spec_zero_upper_32(spec_eval_simd_bin(op, a2, b2), is_256)[i]
    by {
        if i < n {
            match op {
                SimdAluOp::Vpermd => {
                    if is_256 {
                        assert(a1[(i / 4) * 4] == a2[(i / 4) * 4]);
                        assert(a1[(i / 4) * 4 + 1] == a2[(i / 4) * 4 + 1]);
                        assert(a1[(i / 4) * 4 + 2] == a2[(i / 4) * 4 + 2]);
                        assert(a1[(i / 4) * 4 + 3] == a2[(i / 4) * 4 + 3]);
                        let w0 = spec_get_u32_le(a1, (i / 4) * 4);
                        let raw_sel = w0 & 7u32;
                        assert((w0 & 7u32) < 8u32) by (bit_vector);
                        let sel = raw_sel as int;
                        assert(0 <= sel * 4 + (i % 4) && sel * 4 + (i % 4) < 32);
                        assert(spec_eval_simd_bin_byte(op, a1, b1, i) == spec_eval_simd_bin_byte(op, a2, b2, i));
                    }
                }
                SimdAluOp::Vaesenc | SimdAluOp::Vaesenclast => {
                    let lane = (i / 16) * 16;
                    let st1 = Seq::new(16, |k: int| a1[lane + k]);
                    let st2 = Seq::new(16, |k: int| a2[lane + k]);
                    let rk1 = Seq::new(16, |k: int| b1[lane + k]);
                    let rk2 = Seq::new(16, |k: int| b2[lane + k]);
                    assert(st1 =~= st2);
                    assert(rk1 =~= rk2);
                    assert(spec_eval_simd_bin_byte(op, a1, b1, i) == spec_eval_simd_bin_byte(op, a2, b2, i));
                }
                SimdAluOp::Vpshufb => {
                    let lane = (i / 16) * 16;
                    let c1 = b1[i];
                    assert((c1 & 0x0fu8) < 16u8) by (bit_vector);
                    assert(0 <= lane + ((c1 & 0x0fu8) as int) && lane + ((c1 & 0x0fu8) as int) < n);
                    assert(spec_eval_simd_bin_byte(op, a1, b1, i) == spec_eval_simd_bin_byte(op, a2, b2, i));
                }
                _ => {
                    assert(spec_eval_simd_bin_byte(op, a1, b1, i) == spec_eval_simd_bin_byte(op, a2, b2, i));
                }
            }
        }
    };
    assert(spec_zero_upper_32(spec_eval_simd_bin(op, a1, b1), is_256)
        =~= spec_zero_upper_32(spec_eval_simd_bin(op, a2, b2), is_256));
    assert(spec_zero_upper_32(spec_eval_simd_bin(op, a1, b1), is_256)
        =~= spec_zero_upper_32(spec_eval_simd_bin(op, a2, b2), is_256));
}

proof fn lemma_simd_write_ymm_matches(
    ry: Seq<SecByte>,
    cy: Seq<u8>,
    reg: u8,
    rv: Seq<SecByte>,
    cv: Seq<u8>,
    env: Seq<u8>,
)
    requires
        ry.len() == 512 && cy.len() == 512,
        rv.len() == 32 && cv.len() == 32,
        reg < 16u8,
        forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, cy[i]),
        forall|i: int| 0 <= i < 32 ==> sec_byte_matches(#[trigger] rv[i], env, cv[i]),
    ensures
        forall|i: int| 0 <= i < 512 ==>
            sec_byte_matches(#[trigger] spec_write_ymm_rel(ry, reg, rv)[i], env, spec_write_ymm_concrete(cy, reg, cv)[i]),
{
    let base = (reg as int) * 32;
    assert forall|i: int| 0 <= i < 512 implies
        sec_byte_matches(#[trigger] spec_write_ymm_rel(ry, reg, rv)[i], env, spec_write_ymm_concrete(cy, reg, cv)[i])
    by {
        if base <= i && i < base + 32 {
            assert(sec_byte_matches(rv[i - base], env, cv[i - base]));
        } else {
            assert(sec_byte_matches(ry[i], env, cy[i]));
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_simd_bin_ct_matches(
    op: SimdAluOp,
    is_256: bool,
    src1: u8,
    src2_is_mem: bool,
    src2_reg: u8,
    ra: Seq<SecByte>,
    rb: Seq<SecByte>,
    ca: Seq<u8>,
    cb: Seq<u8>,
    env: Seq<u8>,
)
    requires
        ra.len() == 32 && rb.len() == 32 && ca.len() == 32 && cb.len() == 32,
        is_256 || !matches!(op, SimdAluOp::Vpermd),
        !src2_is_mem && src1 == src2_reg ==> ra == rb && ca == cb,
        forall|i: int| 0 <= i < (if is_256 { 32int } else { 16int }) ==>
            sec_byte_matches(#[trigger] ra[i], env, ca[i]),
        forall|i: int| 0 <= i < (if is_256 { 32int } else { 16int }) ==>
            sec_byte_matches(#[trigger] rb[i], env, cb[i]),
    ensures
        forall|i: int| 0 <= i < 32 ==>
            sec_byte_matches(
                #[trigger] spec_eval_simd_bin_rel(op, is_256, src1, src2_is_mem, src2_reg, ra, rb)[i],
                env,
                spec_zero_upper_32(spec_eval_simd_bin(op, ca, cb), is_256)[i],
            ),
{
    let n: int = if is_256 { 32 } else { 16 };
    let rv = spec_eval_simd_bin_rel(op, is_256, src1, src2_is_mem, src2_reg, ra, rb);
    let cv = spec_zero_upper_32(spec_eval_simd_bin(op, ca, cb), is_256);
    if spec_is_simd_zero_idiom(op, src1, src2_is_mem, src2_reg) {
        assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {
            if i < n {
                assert(ca[i] == cb[i]);
                match op {
                    SimdAluOp::Vpxor => { let xb = ca[i]; assert((xb ^ xb) == 0u8) by (bit_vector); }
                    SimdAluOp::Vpandn => { let xb = ca[i]; assert(((!xb) & xb) == 0u8) by (bit_vector); }
                    SimdAluOp::Vpsubb => { let xb = ca[i]; assert(xb.wrapping_sub(xb) == 0u8) by (bit_vector); }
                    SimdAluOp::Vpsubw => {
                        let off = (i / 2) * 2;
                        let x = spec_get_u16_le(ca, off);
                        assert(x.wrapping_sub(x) == 0u16) by (bit_vector);
                        let bi = (i % 2) as int;
                        assert(bi == 0 || bi == 1);
                        assert(spec_u16_byte(0u16, bi) == 0u8) by {
                            assert(((0u16 >> 0u16) & 0xffu16) as u8 == 0u8 && ((0u16 >> 8u16) & 0xffu16) as u8 == 0u8) by (bit_vector);
                        };
                    }
                    SimdAluOp::Vpsubd => {
                        let off = (i / 4) * 4;
                        let x = spec_get_u32_le(ca, off);
                        assert(x.wrapping_sub(x) == 0u32) by (bit_vector);
                        let bi = (i % 4) as int;
                        assert(bi == 0 || bi == 1 || bi == 2 || bi == 3);
                        assert(spec_u32_byte(0u32, bi) == 0u8) by {
                            assert(((0u32 >> 0u32) & 0xffu32) as u8 == 0u8 && ((0u32 >> 8u32) & 0xffu32) as u8 == 0u8 && ((0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
                        };
                    }
                    _ => {
                        let off = (i / 8) * 8;
                        let x = spec_get_u64_le(ca, off);
                        assert(x.wrapping_sub(x) == 0u64) by (bit_vector);
                        let bi = (i % 8) as int;
                        assert(0 <= bi && bi < 8);
                        assert(spec_extract_byte(0u64, bi) == 0u8) by {
                            assert(((0u64 & 0xffu64) as u8) == 0u8
                                && (((0u64 >> 8u64) & 0xffu64) as u8) == 0u8
                                && (((0u64 >> 16u64) & 0xffu64) as u8) == 0u8
                                && (((0u64 >> 24u64) & 0xffu64) as u8) == 0u8
                                && (((0u64 >> 32u64) & 0xffu64) as u8) == 0u8
                                && (((0u64 >> 40u64) & 0xffu64) as u8) == 0u8
                                && (((0u64 >> 48u64) & 0xffu64) as u8) == 0u8
                                && (((0u64 >> 56u64) & 0xffu64) as u8) == 0u8) by (bit_vector);
                        };
                    }
                }
            }
        };
    } else if spec_all_pub_32(ra, n).is_some() && spec_all_pub_32(rb, n).is_some() {
        lemma_all_pub_32_matches(ra, ca, n, env);
        lemma_all_pub_32_matches(rb, cb, n, env);
        lemma_eval_simd_bin_prefix_ext(op, spec_all_pub_32(ra, n).unwrap(), ca, spec_all_pub_32(rb, n).unwrap(), cb, is_256);
    } else {
        assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {
            if i < n {
                match op {
                    SimdAluOp::Vpxor => {
                        if ra[i] == SecByte::Public(0u8) {
                            let xb = cb[i];
                            assert((0u8 ^ xb) == xb) by (bit_vector);
                        } else if rb[i] == SecByte::Public(0u8) {
                            let xa = ca[i];
                            assert((xa ^ 0u8) == xa) by (bit_vector);
                        }
                    }
                    SimdAluOp::Vpor => {
                        if !src2_is_mem && src1 == src2_reg {
                            let xa = ca[i];
                            assert((xa | xa) == xa) by (bit_vector);
                        } else if ra[i] == SecByte::Public(0u8) {
                            let xb = cb[i];
                            assert((0u8 | xb) == xb) by (bit_vector);
                        } else if rb[i] == SecByte::Public(0u8) {
                            let xa = ca[i];
                            assert((xa | 0u8) == xa) by (bit_vector);
                        }
                    }
                    SimdAluOp::Vpand => {
                        if !src2_is_mem && src1 == src2_reg {
                            let xa = ca[i];
                            assert((xa & xa) == xa) by (bit_vector);
                        } else if ra[i] == SecByte::Public(0u8) || rb[i] == SecByte::Public(0u8) {
                            let xa = ca[i];
                            let xb = cb[i];
                            assert((0u8 & xb) == 0u8 && (xa & 0u8) == 0u8) by (bit_vector);
                        } else if ra[i] == SecByte::Public(0xffu8) {
                            let xb = cb[i];
                            assert((0xffu8 & xb) == xb) by (bit_vector);
                        } else if rb[i] == SecByte::Public(0xffu8) {
                            let xa = ca[i];
                            assert((xa & 0xffu8) == xa) by (bit_vector);
                        }
                    }
                    _ => {}
                }
            }
        };
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_simd_bin_imm_ct_matches(
    op: SimdBinImmOp,
    is_256: bool,
    ra: Seq<SecByte>,
    rb: Seq<SecByte>,
    ca: Seq<u8>,
    cb: Seq<u8>,
    imm: u8,
    env: Seq<u8>,
)
    requires
        ra.len() == 32 && rb.len() == 32 && ca.len() == 32 && cb.len() == 32,
        is_256 || !matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128),
        forall|i: int| 0 <= i < 32 ==> sec_byte_matches(#[trigger] ra[i], env, ca[i]),
        forall|i: int| 0 <= i < (if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 { 16int } else { 32int }) ==>
            sec_byte_matches(#[trigger] rb[i], env, cb[i]),
    ensures
        forall|i: int| 0 <= i < 32 ==>
            sec_byte_matches(
                #[trigger] spec_eval_simd_bin_imm_rel(op, is_256, ra, rb, imm)[i],
                env,
                spec_zero_upper_32(spec_eval_simd_bin_imm(op, ca, cb, imm), is_256)[i],
            ),
{
    if matches!(op, SimdBinImmOp::Vpclmulqdq) && spec_all_pub_32(ra, 16).is_some() && spec_all_pub_32(rb, 16).is_some() {
        lemma_all_pub_32_matches(ra, ca, 16, env);
        lemma_all_pub_32_matches(rb, cb, 16, env);
        let pa = spec_all_pub_32(ra, 16).unwrap();
        let pb = spec_all_pub_32(rb, 16).unwrap();
        let a_off: int = if (imm & 0x01u8) != 0u8 { 8 } else { 0 };
        let b_off: int = if (imm & 0x10u8) != 0u8 { 8 } else { 0 };
        assert(pa[a_off + 0] == ca[a_off + 0] && pa[a_off + 1] == ca[a_off + 1]
            && pa[a_off + 2] == ca[a_off + 2] && pa[a_off + 3] == ca[a_off + 3]
            && pa[a_off + 4] == ca[a_off + 4] && pa[a_off + 5] == ca[a_off + 5]
            && pa[a_off + 6] == ca[a_off + 6] && pa[a_off + 7] == ca[a_off + 7]);
        assert(pb[b_off + 0] == cb[b_off + 0] && pb[b_off + 1] == cb[b_off + 1]
            && pb[b_off + 2] == cb[b_off + 2] && pb[b_off + 3] == cb[b_off + 3]
            && pb[b_off + 4] == cb[b_off + 4] && pb[b_off + 5] == cb[b_off + 5]
            && pb[b_off + 6] == cb[b_off + 6] && pb[b_off + 7] == cb[b_off + 7]);
        assert(spec_get_u64_le(pa, a_off) == spec_get_u64_le(ca, a_off));
        assert(spec_get_u64_le(pb, b_off) == spec_get_u64_le(cb, b_off));
    }
    assert forall|i: int| 0 <= i < 32 implies
        sec_byte_matches(
            #[trigger] spec_eval_simd_bin_imm_rel(op, is_256, ra, rb, imm)[i],
            env,
            spec_zero_upper_32(spec_eval_simd_bin_imm(op, ca, cb, imm), is_256)[i],
        )
    by {
        match op {
            SimdBinImmOp::Vpalignr => {
                if is_256 || i < 16 {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    let idx = lo + (imm as int);
                    if idx < 16 {
                        assert(sec_byte_matches(rb[lane + idx], env, cb[lane + idx]));
                    } else if idx < 32 {
                        assert(sec_byte_matches(ra[lane + idx - 16], env, ca[lane + idx - 16]));
                    }
                }
            }
            SimdBinImmOp::Vperm2i128 => {
                let lo = i % 16;
                let sel = if i < 16 { imm & 0x0fu8 } else { (imm >> 4u8) & 0x0fu8 };
                if (sel & 0x08u8) == 0u8 {
                    let s2 = sel & 3u8;
                    assert(is_256);
                    if s2 == 0u8 { assert(sec_byte_matches(ra[lo], env, ca[lo])); }
                    else if s2 == 1u8 { assert(sec_byte_matches(ra[16 + lo], env, ca[16 + lo])); }
                    else if s2 == 2u8 { assert(sec_byte_matches(rb[lo], env, cb[lo])); }
                    else { assert(sec_byte_matches(rb[16 + lo], env, cb[16 + lo])); }
                }
            }
            SimdBinImmOp::Vinserti128 => {
                assert(is_256);
                if (imm & 1u8) != 0u8 {
                    if i < 16 { assert(sec_byte_matches(ra[i], env, ca[i])); }
                    else { assert(sec_byte_matches(rb[i - 16], env, cb[i - 16])); }
                } else {
                    if i < 16 { assert(sec_byte_matches(rb[i], env, cb[i])); }
                    else { assert(sec_byte_matches(ra[i], env, ca[i])); }
                }
            }
            SimdBinImmOp::Vpblendd => {
                if is_256 || i < 16 {
                    let d_idx = i / 4;
                    if ((imm >> (d_idx as u8)) & 1u8) != 0u8 {
                        assert(sec_byte_matches(rb[i], env, cb[i]));
                    } else {
                        assert(sec_byte_matches(ra[i], env, ca[i]));
                    }
                }
            }
            SimdBinImmOp::Vpblendw => {
                if is_256 || i < 16 {
                    let lo = i % 16;
                    let w_idx = lo / 2;
                    if ((imm >> (w_idx as u8)) & 1u8) != 0u8 {
                        assert(sec_byte_matches(rb[i], env, cb[i]));
                    } else {
                        assert(sec_byte_matches(ra[i], env, ca[i]));
                    }
                }
            }
            SimdBinImmOp::Vpclmulqdq => {
                if i < 16 {
                    if spec_all_pub_32(ra, 16).is_some() && spec_all_pub_32(rb, 16).is_some() {
                        let pa = spec_all_pub_32(ra, 16).unwrap();
                        let pb = spec_all_pub_32(rb, 16).unwrap();
                        assert(spec_eval_simd_bin_imm(op, pa, pb, imm)[i]
                            == spec_eval_simd_bin_imm(op, ca, cb, imm)[i]);
                    }
                } else {
                    assert(spec_eval_simd_bin_imm(op, ca, cb, imm)[i] == 0u8);
                    assert(spec_zero_upper_32(spec_eval_simd_bin_imm(op, ca, cb, imm), is_256)[i] == 0u8);
                }
            }
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_simd_shift_imm_ct_matches(
    op: SimdShiftImmOp,
    is_256: bool,
    rs: Seq<SecByte>,
    cs: Seq<u8>,
    imm: u8,
    env: Seq<u8>,
)
    requires
        rs.len() == 32 && cs.len() == 32,
        forall|i: int| 0 <= i < (if is_256 { 32int } else { 16int }) ==>
            sec_byte_matches(#[trigger] rs[i], env, cs[i]),
    ensures
        forall|i: int| 0 <= i < 32 ==>
            sec_byte_matches(
                #[trigger] spec_eval_simd_shift_imm_rel(op, is_256, rs, imm)[i],
                env,
                spec_zero_upper_32(spec_eval_simd_shift_imm(op, cs, imm), is_256)[i],
            ),
{
    let n: int = if is_256 { 32 } else { 16 };
    if spec_all_pub_32(rs, n).is_some() {
        lemma_all_pub_32_matches(rs, cs, n, env);
        let ps = spec_all_pub_32(rs, n).unwrap();
        assert(spec_zero_upper_32(spec_eval_simd_shift_imm(op, ps, imm), is_256)
            =~= spec_zero_upper_32(spec_eval_simd_shift_imm(op, cs, imm), is_256));
    }
    assert forall|i: int| 0 <= i < 32 implies
        sec_byte_matches(
            #[trigger] spec_eval_simd_shift_imm_rel(op, is_256, rs, imm)[i],
            env,
            spec_zero_upper_32(spec_eval_simd_shift_imm(op, cs, imm), is_256)[i],
        )
    by {};
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_simd_shuffle_imm_ct_matches(
    op: SimdShuffleImmOp,
    is_256: bool,
    rs: Seq<SecByte>,
    cs: Seq<u8>,
    imm: u8,
    env: Seq<u8>,
)
    requires
        rs.len() == 32 && cs.len() == 32,
        is_256 || !matches!(op, SimdShuffleImmOp::Vpermq),
        forall|i: int| 0 <= i < (if is_256 { 32int } else { 16int }) ==>
            sec_byte_matches(#[trigger] rs[i], env, cs[i]),
    ensures
        forall|i: int| 0 <= i < 32 ==>
            sec_byte_matches(
                #[trigger] spec_eval_simd_shuffle_imm_rel(op, is_256, rs, imm)[i],
                env,
                spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, cs, imm), is_256)[i],
            ),
{
    if matches!(op, SimdShuffleImmOp::Vaeskeygenassist) && spec_all_pub_32(rs, 16).is_some() {
        lemma_all_pub_32_matches(rs, cs, 16, env);
        let ps = spec_all_pub_32(rs, 16).unwrap();
        assert(Seq::new(16, |k: int| ps[k]) =~= Seq::new(16, |k: int| cs[k]));
        assert(spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, ps, imm), false)
            =~= spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, cs, imm), false));
    }
    assert forall|i: int| 0 <= i < 32 implies
        sec_byte_matches(
            #[trigger] spec_eval_simd_shuffle_imm_rel(op, is_256, rs, imm)[i],
            env,
            spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, cs, imm), is_256)[i],
        )
    by {
        match op {
            SimdShuffleImmOp::Vpshufd => {
                if is_256 || i < 16 {
                    let lo = i % 16;
                    let sh = ((lo / 4) * 2) as u8;
                    assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
                }
            }
            SimdShuffleImmOp::Vpshuflw => {
                if (is_256 || i < 16) && (i % 16) < 8 {
                    let sh = (((i % 16) / 2) * 2) as u8;
                    assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
                }
            }
            SimdShuffleImmOp::Vpshufhw => {
                if (is_256 || i < 16) && (i % 16) >= 8 {
                    let sh = ((((i % 16) - 8) / 2) * 2) as u8;
                    assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
                }
            }
            SimdShuffleImmOp::Vpermq => {
                assert(is_256);
                let sh = ((i / 8) * 2) as u8;
                assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
            }
            SimdShuffleImmOp::Vaeskeygenassist => {}
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_simd_step_ct_moves(
    si: SimdInst,
    inst_len: u64,
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel, env, s),
        spec_step_simd_ct(si, inst_len, rel).is_some(),
        matches!(si,
            SimdInst::VmovdToXmm { .. }
            | SimdInst::VmovqToXmm { .. }
            | SimdInst::VmovdFromXmm { .. }
            | SimdInst::VmovqFromXmm { .. }
            | SimdInst::Vpbroadcast { .. }
            | SimdInst::Vbroadcasti128 { .. }
            | SimdInst::Vextracti128 { .. }
        ),
    ensures
        eval_simd_inst_spec(si, inst_len, s).is_some(),
        ({
            let (s_post, obs) = eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
            obs == spec_step_simd_obs_ct(si, inst_len, rel)
                && rel_matches(rel_post, env, s_post)
        }),
{
    reveal(eval_simd_inst_spec);
    reveal(spec_step_simd_ct);
    reveal(spec_step_simd_obs_ct);
    let ry = rel.ymm.unwrap();
    let cy = s.ymm;
    assert(ry.len() == 512 && cy.len() == 512);
    assert(forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, cy[i]));
    match si {
        SimdInst::VmovdToXmm { dst, src } => {
            let rv = match src {
                RegOrMem::Reg(r) => {
                    let sw = spec_read_reg_rel(rel.regs, r, Width::W32, true);
                    Seq::new(32, |i: int| if i < 4 { sw.bytes[i] } else { SecByte::Public(0u8) })
                }
                RegOrMem::Mem(addr) => {
                    let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                    let sw = spec_read_mem_rel(rel, ea, Width::W32).unwrap();
                    Seq::new(32, |i: int| if i < 4 { sw.bytes[i] } else { SecByte::Public(0u8) })
                }
            };
            if let RegOrMem::Mem(addr) = src {
                let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                lemma_eval_addr_ct_sound(rel, env, s, addr, rel.rip.wrapping_add(inst_len), ea);
                let sw = spec_read_mem_rel(rel, ea, Width::W32).unwrap();
                lemma_read_mem_rel_sound(rel, env, s, ea, Width::W32, sw);
            }
            let s_post = eval_simd_inst_spec(si, inst_len, s).unwrap().0;
            let base = (dst as int) * 32;
            assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, s_post.ymm[base + i]) by {
                if i < 4 {
                    match src {
                        RegOrMem::Reg(r) => {
                            let cw = spec_read_reg_concrete(s.regs, r, Width::W32, true);
                            lemma_read_reg_rel_sound(rel, env, s, r, Width::W32, true);
                            assert(s_post.ymm[base + i] == spec_extract_byte(cw, i));
                            assert(sec_byte_matches(rv[i], env, spec_extract_byte(cw, i)));
                        }
                        RegOrMem::Mem(addr) => {
                            let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                            lemma_eval_addr_ct_sound(rel, env, s, addr, rel.rip.wrapping_add(inst_len), ea);
                            let sw = spec_read_mem_rel(rel, ea, Width::W32).unwrap();
                            let cw = spec_read_mem_concrete(s, ea, Width::W32).unwrap();
                            lemma_read_mem_rel_sound(rel, env, s, ea, Width::W32, sw);
                            assert(s_post.ymm[base + i] == spec_extract_byte(cw, i));
                            assert(sec_byte_matches(rv[i], env, spec_extract_byte(cw, i)));
                        }
                    }
                } else {
                    assert(rv[i] == SecByte::Public(0u8));
                    assert(s_post.ymm[base + i] == 0u8);
                }
            };
            assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] spec_write_ymm_rel(ry, dst, rv)[i], env, s_post.ymm[i]) by {
                if base <= i && i < base + 32 {
                    assert(sec_byte_matches(rv[i - base], env, s_post.ymm[base + (i - base)]));
                } else {
                    assert(sec_byte_matches(ry[i], env, cy[i]));
                }
            };
        }
        SimdInst::VmovqToXmm { dst, src } => {
            let rv = match src {
                RegOrMem::Reg(r) => {
                    let sw = spec_read_reg_rel(rel.regs, r, Width::W64, true);
                    Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) })
                }
                RegOrMem::Mem(addr) => {
                    let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                    let sw = spec_read_mem_rel(rel, ea, Width::W64).unwrap();
                    Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) })
                }
            };
            if let RegOrMem::Mem(addr) = src {
                let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                lemma_eval_addr_ct_sound(rel, env, s, addr, rel.rip.wrapping_add(inst_len), ea);
                let sw = spec_read_mem_rel(rel, ea, Width::W64).unwrap();
                lemma_read_mem_rel_sound(rel, env, s, ea, Width::W64, sw);
            }
            let s_post = eval_simd_inst_spec(si, inst_len, s).unwrap().0;
            let base = (dst as int) * 32;
            assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, s_post.ymm[base + i]) by {
                if i < 8 {
                    match src {
                        RegOrMem::Reg(r) => {
                            let cw = spec_read_reg_concrete(s.regs, r, Width::W64, true);
                            lemma_read_reg_rel_sound(rel, env, s, r, Width::W64, true);
                            assert(s_post.ymm[base + i] == spec_extract_byte(cw, i));
                            assert(sec_byte_matches(rv[i], env, spec_extract_byte(cw, i)));
                        }
                        RegOrMem::Mem(addr) => {
                            let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                            lemma_eval_addr_ct_sound(rel, env, s, addr, rel.rip.wrapping_add(inst_len), ea);
                            let sw = spec_read_mem_rel(rel, ea, Width::W64).unwrap();
                            let cw = spec_read_mem_concrete(s, ea, Width::W64).unwrap();
                            lemma_read_mem_rel_sound(rel, env, s, ea, Width::W64, sw);
                            assert(s_post.ymm[base + i] == spec_extract_byte(cw, i));
                            assert(sec_byte_matches(rv[i], env, spec_extract_byte(cw, i)));
                        }
                    }
                } else {
                    assert(rv[i] == SecByte::Public(0u8));
                    assert(s_post.ymm[base + i] == 0u8);
                }
            };
            assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] spec_write_ymm_rel(ry, dst, rv)[i], env, s_post.ymm[i]) by {
                if base <= i && i < base + 32 {
                    assert(sec_byte_matches(rv[i - base], env, s_post.ymm[base + (i - base)]));
                } else {
                    assert(sec_byte_matches(ry[i], env, cy[i]));
                }
            };
        }
        SimdInst::VmovdFromXmm { dst, src } => {
            let y = spec_read_ymm_rel(ry, src);
            let cy_s = spec_read_ymm_concrete(cy, src);
            let sw = SecWord { bytes: [y[0], y[1], y[2], y[3], SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8)] };
            let cv = spec_pack_u64(cy_s[0], cy_s[1], cy_s[2], cy_s[3], 0u8, 0u8, 0u8, 0u8);
            lemma_pack_extract_roundtrip(cy_s[0], cy_s[1], cy_s[2], cy_s[3], 0u8, 0u8, 0u8, 0u8);
            match dst {
                RegOrMem::Reg(r) => {
                    let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
                    let s_post = eval_simd_inst_spec(si, inst_len, s).unwrap().0;
                    lemma_write_reg_rel_sound(rel.regs, env, s.regs, r, Width::W32, true, sw, cv);
                    assert forall|i: int| 0 <= i < 128 implies sec_byte_matches(#[trigger] rel_post.regs[i], env, s_post.regs[i]) by {};
                }
                RegOrMem::Mem(addr) => {
                    let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                    lemma_eval_addr_ct_sound(rel, env, s, addr, rel.rip.wrapping_add(inst_len), ea);
                    let new_rel_mem = spec_write_mem_rel(rel, ea, Width::W32, sw).unwrap();
                    lemma_write_mem_rel_sound(rel, env, s, ea, Width::W32, sw, cv, new_rel_mem);
                }
            }
        }
        SimdInst::VmovqFromXmm { dst, src } => {
            let y = spec_read_ymm_rel(ry, src);
            let cy_s = spec_read_ymm_concrete(cy, src);
            let sw = SecWord { bytes: [y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7]] };
            let cv = spec_get_u64_le(cy_s, 0);
            lemma_pack_extract_roundtrip(cy_s[0], cy_s[1], cy_s[2], cy_s[3], cy_s[4], cy_s[5], cy_s[6], cy_s[7]);
            match dst {
                RegOrMem::Reg(r) => {
                    let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
                    let s_post = eval_simd_inst_spec(si, inst_len, s).unwrap().0;
                    lemma_write_reg_rel_sound(rel.regs, env, s.regs, r, Width::W64, true, sw, cv);
                    assert forall|i: int| 0 <= i < 128 implies sec_byte_matches(#[trigger] rel_post.regs[i], env, s_post.regs[i]) by {};
                }
                RegOrMem::Mem(addr) => {
                    let ea = spec_eval_addr_ct(rel, addr, rel.rip.wrapping_add(inst_len)).unwrap();
                    lemma_eval_addr_ct_sound(rel, env, s, addr, rel.rip.wrapping_add(inst_len), ea);
                    let new_rel_mem = spec_write_mem_rel(rel, ea, Width::W64, sw).unwrap();
                    lemma_write_mem_rel_sound(rel, env, s, ea, Width::W64, sw, cv, new_rel_mem);
                }
            }
        }
        SimdInst::Vpbroadcast { is_256, elem, dst, src_is_mem, src_reg, src_mem } => {
            let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
            let s_post = eval_simd_inst_spec(si, inst_len, s).unwrap().0;
            if !src_is_mem {
                let rv = spec_eval_broadcast_rel(elem, is_256, spec_read_ymm_rel(ry, src_reg));
                let cv = spec_eval_broadcast_concrete(elem, is_256, spec_read_ymm_concrete(cy, src_reg));
                assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {};
                lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
            } else {
                let w = spec_elem_width(elem);
                let ea = spec_eval_addr_ct(rel, src_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                lemma_eval_addr_ct_sound(rel, env, s, src_mem, rel.rip.wrapping_add(inst_len), ea);
                let sw = spec_read_mem_rel(rel, ea, w).unwrap();
                let cw = spec_read_mem_concrete(s, ea, w).unwrap();
                lemma_read_mem_rel_sound(rel, env, s, ea, w, sw);
                let rbs = Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) });
                let cbs = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(cw, i) } else { 0u8 });
                let rv = spec_eval_broadcast_rel(elem, is_256, rbs);
                let cv = spec_eval_broadcast_concrete(elem, is_256, cbs);
                assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {};
                lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
            }
        }
        SimdInst::Vbroadcasti128 { dst, src } => {
            let ea = spec_eval_addr_ct(rel, src, rel.rip.wrapping_add(inst_len)).unwrap();
            lemma_eval_addr_ct_sound(rel, env, s, src, rel.rip.wrapping_add(inst_len), ea);
            let rv16 = spec_read_vec_mem_rel(rel, ea, 16).unwrap();
            let cv16 = spec_read_vec_mem_concrete(s, ea, 16).unwrap();
            let rv = Seq::new(32, |i: int| rv16[i % 16]);
            let cv = Seq::new(32, |i: int| cv16[i % 16]);
            assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {
                let a = (ea as int + (i % 16)) as u64;
                assert(rel.mem_readable[a]);
            };
            lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
        }
        SimdInst::Vextracti128 { dst_is_mem, dst_reg, dst_mem, src, imm } => {
            let y = spec_read_ymm_rel(ry, src);
            let cy_s = spec_read_ymm_concrete(cy, src);
            let off: int = if (imm & 1u8) != 0u8 { 16 } else { 0 };
            let rv = Seq::new(32, |i: int| if i < 16 { y[off + i] } else { SecByte::Public(0u8) });
            let cv = Seq::new(32, |i: int| if i < 16 { cy_s[off + i] } else { 0u8 });
            assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {};
            if !dst_is_mem {
                lemma_simd_write_ymm_matches(ry, cy, dst_reg, rv, cv, env);
            } else {
                let ea = spec_eval_addr_ct(rel, dst_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                lemma_eval_addr_ct_sound(rel, env, s, dst_mem, rel.rip.wrapping_add(inst_len), ea);
                let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
                let s_post = eval_simd_inst_spec(si, inst_len, s).unwrap().0;
                assert(spec_write_vec_mem_concrete(s, ea, 16, cv).is_some());
                assert forall|a: u64| #[trigger] rel_post.mem_readable[a] implies sec_byte_matches(rel_post.mem[a], env, s_post.mem[a]) by {
                    lemma_all_u64_set_contains(a);
                    if (ea as int) <= (a as int) && (a as int) < (ea as int) + 16 {
                        assert(sec_byte_matches(rv[(a as int) - (ea as int)], env, cv[(a as int) - (ea as int)]));
                    } else {
                        assert(sec_byte_matches(rel.mem[a], env, s.mem[a]));
                    }
                };
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_simd_step_ct_zero_mov(
    si: SimdInst,
    inst_len: u64,
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel, env, s),
        spec_step_simd_ct(si, inst_len, rel).is_some(),
        matches!(si,
            SimdInst::Vzeroupper
            | SimdInst::Vzeroall
            | SimdInst::PxorSse { .. }
            | SimdInst::VmovdquReg { .. }
            | SimdInst::VmovdqaReg { .. }
            | SimdInst::VmovdquLoad { .. }
            | SimdInst::VmovdqaLoad { .. }
            | SimdInst::VmovdquStore { .. }
            | SimdInst::VmovdqaStore { .. }
        ),
    ensures
        eval_simd_inst_spec(si, inst_len, s).is_some(),
        ({
            let (s_post, obs) = eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
            obs == spec_step_simd_obs_ct(si, inst_len, rel)
                && rel_matches(rel_post, env, s_post)
        }),
{
    reveal(eval_simd_inst_spec);
    reveal(spec_step_simd_ct);
    reveal(spec_step_simd_obs_ct);
    let ry = rel.ymm.unwrap();
    let cy = s.ymm;
    assert(ry.len() == 512 && cy.len() == 512);
    assert(forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, cy[i]));
    match si {
        SimdInst::Vzeroupper => {
            let r_out = spec_vzeroupper_rel(ry);
            let c_out = spec_vzeroupper_concrete(cy);
            assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] r_out[i], env, c_out[i]) by {};
        }
        SimdInst::Vzeroall => {
            let r_out = spec_vzeroall_rel();
            let c_out = spec_vzeroall_concrete();
            assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] r_out[i], env, c_out[i]) by {};
        }
        SimdInst::PxorSse { dst, src } => {
            let ra = spec_read_ymm_rel(ry, dst);
            let rb = spec_read_ymm_rel(ry, src);
            let ca = spec_read_ymm_concrete(cy, dst);
            let cb = spec_read_ymm_concrete(cy, src);
            assert forall|i: int| 0 <= i < 16 implies sec_byte_matches(#[trigger] ra[i], env, ca[i]) by {};
            assert forall|i: int| 0 <= i < 16 implies sec_byte_matches(#[trigger] rb[i], env, cb[i]) by {};
            if dst == src {
                assert forall|i: int| 0 <= i < 16 implies (ca[i] ^ cb[i]) == 0u8 by {
                    assert(ca[i] == cb[i]);
                    assert((ca[i] ^ ca[i]) == 0u8) by (bit_vector);
                };
            } else if spec_all_pub_32(ra, 16).is_some() && spec_all_pub_32(rb, 16).is_some() {
                lemma_all_pub_32_matches(ra, ca, 16, env);
                lemma_all_pub_32_matches(rb, cb, 16, env);
            }
            let r_out = spec_step_simd_ct(si, inst_len, rel).unwrap().ymm.unwrap();
            let c_out = eval_simd_inst_spec(si, inst_len, s).unwrap().0.ymm;
            assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] r_out[i], env, c_out[i]) by {};
        }
        SimdInst::VmovdquReg { is_256, dst, src } | SimdInst::VmovdqaReg { is_256, dst, src } => {
            let rv = spec_zero_upper_32_rel(spec_read_ymm_rel(ry, src), is_256);
            let cv = spec_zero_upper_32(spec_read_ymm_concrete(cy, src), is_256);
            assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {};
            lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
        }
        SimdInst::VmovdquLoad { is_256, dst, src } | SimdInst::VmovdqaLoad { is_256, dst, src } => {
            let n: nat = if is_256 { 32 } else { 16 };
            let ea = spec_eval_addr_ct(rel, src, rel.rip.wrapping_add(inst_len)).unwrap();
            lemma_eval_addr_ct_sound(rel, env, s, src, rel.rip.wrapping_add(inst_len), ea);
            let rv = spec_read_vec_mem_rel(rel, ea, n).unwrap();
            let cv = spec_read_vec_mem_concrete(s, ea, n).unwrap();
            assert forall|i: int| 0 <= i < 32 implies sec_byte_matches(#[trigger] rv[i], env, cv[i]) by {
                if i < (n as int) {
                    let a = (ea as int + i) as u64;
                    assert(rel.mem_readable[a]);
                    assert(sec_byte_matches(rel.mem[a], env, s.mem[a]));
                }
            };
            lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
        }
        SimdInst::VmovdquStore { is_256, dst, src } | SimdInst::VmovdqaStore { is_256, dst, src } => {
            let n: nat = if is_256 { 32 } else { 16 };
            let ea = spec_eval_addr_ct(rel, dst, rel.rip.wrapping_add(inst_len)).unwrap();
            lemma_eval_addr_ct_sound(rel, env, s, dst, rel.rip.wrapping_add(inst_len), ea);
            let rv = spec_read_ymm_rel(ry, src);
            let cv = spec_read_ymm_concrete(cy, src);
            let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
            let s_post = eval_simd_inst_spec(si, inst_len, s).unwrap().0;
            assert(spec_write_vec_mem_concrete(s, ea, n, cv).is_some());
            assert forall|a: u64| #[trigger] rel_post.mem_readable[a] implies sec_byte_matches(rel_post.mem[a], env, s_post.mem[a]) by {
                lemma_all_u64_set_contains(a);
                assert(rel_post.mem_readable == rel.mem_readable);
                if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                    assert(rel_post.mem[a] == rv[(a as int) - (ea as int)]);
                    assert(s_post.mem[a] == cv[(a as int) - (ea as int)]);
                    assert(sec_byte_matches(rv[(a as int) - (ea as int)], env, cv[(a as int) - (ea as int)]));
                } else {
                    assert(rel_post.mem[a] == rel.mem[a]);
                    assert(s_post.mem[a] == s.mem[a]);
                    assert(sec_byte_matches(rel.mem[a], env, s.mem[a]));
                }
            };
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_simd_step_ct_compute(
    si: SimdInst,
    inst_len: u64,
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel, env, s),
        spec_step_simd_ct(si, inst_len, rel).is_some(),
        matches!(si,
            SimdInst::SimdBin { .. }
            | SimdInst::SimdShiftImm { .. }
            | SimdInst::SimdShuffleImm { .. }
            | SimdInst::SimdBinImm { .. }
        ),
    ensures
        eval_simd_inst_spec(si, inst_len, s).is_some(),
        ({
            let (s_post, obs) = eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
            obs == spec_step_simd_obs_ct(si, inst_len, rel)
                && rel_matches(rel_post, env, s_post)
        }),
{
    reveal(eval_simd_inst_spec);
    reveal(spec_step_simd_ct);
    reveal(spec_step_simd_obs_ct);
    let ry = rel.ymm.unwrap();
    let cy = s.ymm;
    assert(ry.len() == 512 && cy.len() == 512);
    assert(forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, cy[i]));
    match si {
        SimdInst::SimdBin { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem } => {
            let n: nat = if is_256 { 32 } else { 16 };
            let ra = spec_read_ymm_rel(ry, src1);
            let ca = spec_read_ymm_concrete(cy, src1);
            let (rb, cb) = if !src2_is_mem {
                (spec_read_ymm_rel(ry, src2_reg), spec_read_ymm_concrete(cy, src2_reg))
            } else {
                let ea = spec_eval_addr_ct(rel, src2_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                lemma_eval_addr_ct_sound(rel, env, s, src2_mem, rel.rip.wrapping_add(inst_len), ea);
                (spec_read_vec_mem_rel(rel, ea, n).unwrap(), spec_read_vec_mem_concrete(s, ea, n).unwrap())
            };
            assert forall|i: int| 0 <= i < 32 implies
                sec_byte_matches(#[trigger] ra[i], env, ca[i])
            by {};
            assert forall|i: int| 0 <= i < (n as int) implies
                sec_byte_matches(#[trigger] rb[i], env, cb[i])
            by {
                if src2_is_mem {
                    let ea = spec_eval_addr_ct(rel, src2_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                    assert(rel.mem_readable[(ea as int + i) as u64]);
                }
            };
            let rv = spec_eval_simd_bin_rel(op, is_256, src1, src2_is_mem, src2_reg, ra, rb);
            let cv = spec_zero_upper_32(spec_eval_simd_bin(op, ca, cb), is_256);
            lemma_simd_bin_ct_matches(op, is_256, src1, src2_is_mem, src2_reg, ra, rb, ca, cb, env);
            lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
        }
        SimdInst::SimdShiftImm { op, is_256, dst, src, imm } => {
            let n: int = if is_256 { 32 } else { 16 };
            let rs = spec_read_ymm_rel(ry, src);
            let cs = spec_read_ymm_concrete(cy, src);
            assert forall|i: int| 0 <= i < n implies sec_byte_matches(#[trigger] rs[i], env, cs[i]) by {};
            let rv = spec_eval_simd_shift_imm_rel(op, is_256, rs, imm);
            let cv = spec_zero_upper_32(spec_eval_simd_shift_imm(op, cs, imm), is_256);
            lemma_simd_shift_imm_ct_matches(op, is_256, rs, cs, imm, env);
            lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
        }
        SimdInst::SimdShuffleImm { op, is_256, dst, src_is_mem, src_reg, src_mem, imm } => {
            let n: nat = if is_256 { 32 } else { 16 };
            let (rs, cs) = if !src_is_mem {
                (spec_read_ymm_rel(ry, src_reg), spec_read_ymm_concrete(cy, src_reg))
            } else {
                let ea = spec_eval_addr_ct(rel, src_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                lemma_eval_addr_ct_sound(rel, env, s, src_mem, rel.rip.wrapping_add(inst_len), ea);
                (spec_read_vec_mem_rel(rel, ea, n).unwrap(), spec_read_vec_mem_concrete(s, ea, n).unwrap())
            };
            assert forall|i: int| 0 <= i < (n as int) implies sec_byte_matches(#[trigger] rs[i], env, cs[i]) by {
                if src_is_mem {
                    let ea = spec_eval_addr_ct(rel, src_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                    assert(rel.mem_readable[(ea as int + i) as u64]);
                }
            };
            let rv = spec_eval_simd_shuffle_imm_rel(op, is_256, rs, imm);
            let cv = spec_zero_upper_32(spec_eval_simd_shuffle_imm(op, cs, imm), is_256);
            lemma_simd_shuffle_imm_ct_matches(op, is_256, rs, cs, imm, env);
            lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
        }
        SimdInst::SimdBinImm { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem, imm } => {
            let n: nat = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
            let ra = spec_read_ymm_rel(ry, src1);
            let ca = spec_read_ymm_concrete(cy, src1);
            let (rb, cb) = if !src2_is_mem {
                (spec_read_ymm_rel(ry, src2_reg), spec_read_ymm_concrete(cy, src2_reg))
            } else {
                let ea = spec_eval_addr_ct(rel, src2_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                lemma_eval_addr_ct_sound(rel, env, s, src2_mem, rel.rip.wrapping_add(inst_len), ea);
                (spec_read_vec_mem_rel(rel, ea, n).unwrap(), spec_read_vec_mem_concrete(s, ea, n).unwrap())
            };
            assert forall|i: int| 0 <= i < 32 implies
                sec_byte_matches(#[trigger] ra[i], env, ca[i])
            by {};
            assert forall|i: int| 0 <= i < (n as int) implies
                sec_byte_matches(#[trigger] rb[i], env, cb[i])
            by {
                if src2_is_mem {
                    let ea = spec_eval_addr_ct(rel, src2_mem, rel.rip.wrapping_add(inst_len)).unwrap();
                    assert(rel.mem_readable[(ea as int + i) as u64]);
                }
            };
            let rv = spec_eval_simd_bin_imm_rel(op, is_256, ra, rb, imm);
            let cv = spec_zero_upper_32(spec_eval_simd_bin_imm(op, ca, cb, imm), is_256);
            lemma_simd_bin_imm_ct_matches(op, is_256, ra, rb, ca, cb, imm, env);
            lemma_simd_write_ymm_matches(ry, cy, dst, rv, cv, env);
        }
        _ => {}
    }
}

/// Single-step relational constant-time soundness for every `SimdInst`.
pub proof fn lemma_simd_step_ct_noninterference(
    si: SimdInst,
    inst_len: u64,
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel, env, s),
        spec_step_simd_ct(si, inst_len, rel).is_some(),
    ensures
        eval_simd_inst_spec(si, inst_len, s).is_some(),
        ({
            let (s_post, obs) = eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post = spec_step_simd_ct(si, inst_len, rel).unwrap();
            obs == spec_step_simd_obs_ct(si, inst_len, rel)
                && rel_matches(rel_post, env, s_post)
        }),
{
    match si {
        SimdInst::VmovdToXmm { .. }
        | SimdInst::VmovqToXmm { .. }
        | SimdInst::VmovdFromXmm { .. }
        | SimdInst::VmovqFromXmm { .. }
        | SimdInst::Vpbroadcast { .. }
        | SimdInst::Vbroadcasti128 { .. }
        | SimdInst::Vextracti128 { .. } => {
            lemma_simd_step_ct_moves(si, inst_len, rel, env, s);
        }
        SimdInst::Vzeroupper
        | SimdInst::Vzeroall
        | SimdInst::PxorSse { .. }
        | SimdInst::VmovdquReg { .. }
        | SimdInst::VmovdqaReg { .. }
        | SimdInst::VmovdquLoad { .. }
        | SimdInst::VmovdqaLoad { .. }
        | SimdInst::VmovdquStore { .. }
        | SimdInst::VmovdqaStore { .. } => {
            lemma_simd_step_ct_zero_mov(si, inst_len, rel, env, s);
        }
        SimdInst::SimdBin { .. }
        | SimdInst::SimdShiftImm { .. }
        | SimdInst::SimdShuffleImm { .. }
        | SimdInst::SimdBinImm { .. } => {
            lemma_simd_step_ct_compute(si, inst_len, rel, env, s);
        }
    }
}

} // verus!
