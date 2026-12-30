//! Verus-verified AVX2/VEX decoding, 256-bit SIMD execution lemmas (`i16x16` / `u64x4`),
//! win64 XMM callee-save / zero-residue epilogue lemmas, ML-KEM Montgomery/Barrett/twiddle
//! bridge lemmas, and Keccak lane helpers directly over `uws-x86-ct`.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::{spec_ranges_disjoint, *};
use uws_tls::mlkem::ntt::{GAMMAS, ZETAS, spec_gamma, spec_zeta};
use uws_x86_ct::isa::decoder::*;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::semantics::*;
use uws_x86_ct::isa::simd::*;

// ============================================================================
// Missing Scalar ModRM / Decode Helpers over `uws-x86-ct`
// ============================================================================

/// Helper: decode `modrm` byte for `mod == 3` (register-register).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_modrm_reg_reg_hs(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    rm_reg: u8,
)
    requires
        0 <= pos && pos + 1 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        rm_reg < 16u8,
        rex_r == (reg_f >= 8u8),
        rex_b == (rm_reg >= 8u8),
        code[pos] == spec_modrm_byte(3u8, reg_f, rm_reg),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((reg_f, (reg_f & 7u8), RegOrMem::Reg(rm_reg), (pos + 1) as usize)),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == 3u8 && ef == (reg_f & 7u8) && rf == reg_f && rr == rm_reg) by (bit_vector)
        requires
            reg_f < 16u8,
            rm_reg < 16u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (rm_reg >= 8u8),
            modrm == ((3u8 * 64u8 + (reg_f % 8u8) * 8u8 + (rm_reg % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 }));
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((reg_f, (reg_f & 7u8), RegOrMem::Reg(rm_reg), (pos + 1) as usize))) by {
        reveal(spec_decode_modrm);
    };
}

/// Convenience wrapper around `lemma_read_u32_le_bytes`.
#[verifier::spinoff_prover]
pub proof fn lemma_read_u32_le_hs(code: Seq<u8>, pos: int, val: u32)
    requires
        0 <= pos && pos + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        code[pos] == (val & 0xffu32) as u8,
        code[pos + 1] == ((val >> 8u32) & 0xffu32) as u8,
        code[pos + 2] == ((val >> 16u32) & 0xffu32) as u8,
        code[pos + 3] == ((val >> 24u32) & 0xffu32) as u8,
    ensures
        spec_read_u32_le(code, pos) == Some((val, (pos + 4) as usize)),
{
    let b0 = (val & 0xffu32) as u8;
    let b1 = ((val >> 8u32) & 0xffu32) as u8;
    let b2 = ((val >> 16u32) & 0xffu32) as u8;
    let b3 = ((val >> 24u32) & 0xffu32) as u8;
    assert(val as nat == (b0 as nat) + (b1 as nat) * 256nat + (b2 as nat) * 65536nat
        + (b3 as nat) * 16777216nat) by (bit_vector)
        requires
            b0 == ((val & 0xffu32) as u8),
            b1 == (((val >> 8u32) & 0xffu32) as u8),
            b2 == (((val >> 16u32) & 0xffu32) as u8),
            b3 == (((val >> 24u32) & 0xffu32) as u8),
    ;
    lemma_read_u32_le_bytes(code, pos, b0, b1, b2, b3, val);
}

/// Helper: decode `modrm` byte for `[base]` or `[base + disp8]` (`base & 7 != 4`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_modrm_base_disp_hs(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= pos && pos + (if use_disp8 { 2int } else { 1int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        use_disp8 || (base != 5u8 && base != 13u8),
        use_disp8 || disp == 0i8,
        rex_r == (reg_f >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, reg_f, base),
        !use_disp8 || code[pos + 1] == (disp as u8),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
            (
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(
                    MemAddr {
                        base: Some(base),
                        index: None,
                        disp: disp as i64,
                        rip_rel: false,
                    },
                ),
                (pos + (if use_disp8 { 2int } else { 1int })) as usize,
            ),
        ),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    let exp_mb: u8 = if use_disp8 { 1u8 } else { 0u8 };
    assert((base & 7u8) != 4u8 && (use_disp8 || (base & 7u8) != 5u8)) by (bit_vector)
        requires
            base < 16u8,
            base != 4u8 && base != 12u8,
            use_disp8 || (base != 5u8 && base != 13u8),
    ;
    assert(mb == exp_mb && ef == (reg_f & 7u8) && rl == (base & 7u8) && rf == reg_f && rr == base)
        by (bit_vector)
        requires
            reg_f < 16u8,
            base < 16u8,
            exp_mb == 0u8 || exp_mb == 1u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (base >= 8u8),
            modrm == (((exp_mb % 4u8) * 64u8 + (reg_f % 8u8) * 8u8 + (base % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 })),
    ;
    assert(spec_read_u8(code, pos) == Some((modrm, (pos + 1) as usize)));
    if use_disp8 {
        assert(spec_read_u8(code, pos + 1) == Some((disp as u8, (pos + 2) as usize)));
        assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector);
    }
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
        (
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(
                MemAddr {
                    base: Some(base),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                },
            ),
            (pos + (if use_disp8 { 2int } else { 1int })) as usize,
        ),
    )) by {
        reveal(spec_decode_modrm);
    };
}

/// Helper: decode `modrm` byte for `[rsp]` or `[rsp + disp8]` (SIB `0x24`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_modrm_rsp_disp_hs(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= pos && pos + (if use_disp8 { 3int } else { 2int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        rex_r == (reg_f >= 8u8),
        !rex_x,
        !rex_b,
        use_disp8 || disp == 0i8,
        code[pos] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, reg_f, 4u8),
        code[pos + 1] == 0x24u8,
        !use_disp8 || code[pos + 2] == (disp as u8),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
            (
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(
                    MemAddr {
                        base: Some(4u8),
                        index: None,
                        disp: disp as i64,
                        rip_rel: false,
                    },
                ),
                (pos + (if use_disp8 { 3int } else { 2int })) as usize,
            ),
        ),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let exp_mb: u8 = if use_disp8 { 1u8 } else { 0u8 };
    assert(mb == exp_mb && ef == (reg_f & 7u8) && rl == 4u8 && rf == reg_f) by (bit_vector)
        requires
            reg_f < 16u8,
            exp_mb == 0u8 || exp_mb == 1u8,
            rex_r == (reg_f >= 8u8),
            modrm == (((exp_mb % 4u8) * 64u8 + (reg_f % 8u8) * 8u8 + (4u8 % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
    ;
    assert(spec_read_u8(code, pos) == Some((modrm, (pos + 1) as usize)));
    assert(spec_read_u8(code, pos + 1) == Some((0x24u8, (pos + 2) as usize)));
    if use_disp8 {
        assert(spec_read_u8(code, pos + 2) == Some((disp as u8, (pos + 3) as usize)));
        assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector);
    }
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8 && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8 && (4u8 | 0u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
        (
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(
                MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                },
            ),
            (pos + (if use_disp8 { 3int } else { 2int })) as usize,
        ),
    )) by {
        reveal(spec_decode_modrm);
    };
}

/// Helper: decode `modrm` byte for `[base + disp32]` (`base & 7 != 4`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_modrm_base_disp32(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    disp32: u32,
)
    requires
        0 <= pos && pos + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        rex_r == (reg_f >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(2u8, reg_f, base),
        code[pos + 1] == (disp32 & 0xffu32) as u8,
        code[pos + 2] == ((disp32 >> 8u32) & 0xffu32) as u8,
        code[pos + 3] == ((disp32 >> 16u32) & 0xffu32) as u8,
        code[pos + 4] == ((disp32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
            (
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(
                    MemAddr {
                        base: Some(base),
                        index: None,
                        disp: spec_sext_u32_to_i64(disp32),
                        rip_rel: false,
                    },
                ),
                (pos + 5) as usize,
            ),
        ),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    assert((base & 7u8) != 4u8) by (bit_vector)
        requires
            base < 16u8,
            base != 4u8 && base != 12u8,
    ;
    assert(mb == 2u8 && ef == (reg_f & 7u8) && rl == (base & 7u8) && rf == reg_f && rr == base)
        by (bit_vector)
        requires
            reg_f < 16u8,
            base < 16u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (base >= 8u8),
            modrm == ((2u8 * 64u8 + (reg_f % 8u8) * 8u8 + (base % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 })),
    ;
    lemma_read_u32_le_hs(code, pos + 1, disp32);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
        (
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(
                MemAddr {
                    base: Some(base),
                    index: None,
                    disp: spec_sext_u32_to_i64(disp32),
                    rip_rel: false,
                },
            ),
            (pos + 5) as usize,
        ),
    )) by {
        reveal(spec_decode_modrm);
    };
}

/// Helper: decode `modrm` byte for `[rsp + disp32]` (SIB `0x24`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_modrm_rsp_disp32(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    disp32: u32,
)
    requires
        0 <= pos && pos + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        rex_r == (reg_f >= 8u8),
        !rex_x,
        !rex_b,
        code[pos] == spec_modrm_byte(2u8, reg_f, 4u8),
        code[pos + 1] == 0x24u8,
        code[pos + 2] == (disp32 & 0xffu32) as u8,
        code[pos + 3] == ((disp32 >> 8u32) & 0xffu32) as u8,
        code[pos + 4] == ((disp32 >> 16u32) & 0xffu32) as u8,
        code[pos + 5] == ((disp32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
            (
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(
                    MemAddr {
                        base: Some(4u8),
                        index: None,
                        disp: spec_sext_u32_to_i64(disp32),
                        rip_rel: false,
                    },
                ),
                (pos + 6) as usize,
            ),
        ),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    assert(mb == 2u8 && ef == (reg_f & 7u8) && rl == 4u8 && rf == reg_f) by (bit_vector)
        requires
            reg_f < 16u8,
            rex_r == (reg_f >= 8u8),
            modrm == ((2u8 * 64u8 + (reg_f % 8u8) * 8u8 + 4u8) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
    ;
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8
        && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8
        && (4u8 | 0u8) == 4u8) by (bit_vector);
    assert(spec_read_u8(code, pos) == Some((modrm, (pos + 1) as usize)));
    assert(spec_read_u8(code, pos + 1) == Some((0x24u8, (pos + 2) as usize)));
    lemma_read_u32_le_hs(code, pos + 2, disp32);
    assert(spec_read_u32_le(code, pos + 2) == Some((disp32, (pos + 6) as usize)));
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
        (
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(
                MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: spec_sext_u32_to_i64(disp32),
                    rip_rel: false,
                },
            ),
            (pos + 6) as usize,
        ),
    )) by {
        reveal(spec_decode_modrm);
    };
}

/// Helper: SIB byte `(scale_bits << 6) | ((index & 7) << 3) | (base & 7)`.
pub open spec fn spec_sib_byte(scale_bits: u8, index: u8, base: u8) -> u8 {
    ((scale_bits % 4u8) * 64u8 + (index % 8u8) * 8u8 + (base % 8u8)) as u8
}

/// Helper: decode `modrm` + `sib` for `[base + index*scale]` or `[base + index*scale + disp8]`.
/// Requires `index != 4` (cannot encode `rsp` as index) and `base & 7 != 5` when `!use_disp8`.
#[verifier::spinoff_prover]
pub proof fn lemma_decode_modrm_sib(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    index: u8,
    scale_bits: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= pos && pos + (if use_disp8 { 3int } else { 2int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        index < 16u8,
        index != 4u8,
        scale_bits < 4u8,
        use_disp8 || (base != 5u8 && base != 13u8),
        use_disp8 || disp == 0i8,
        rex_r == (reg_f >= 8u8),
        rex_x == (index >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, reg_f, 4u8),
        code[pos + 1] == spec_sib_byte(scale_bits, index, base),
        !use_disp8 || code[pos + 2] == (disp as u8),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
            (
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(
                    MemAddr {
                        base: Some(base),
                        index: Some((index, (1u8 << scale_bits) as u8)),
                        disp: disp as i64,
                        rip_rel: false,
                    },
                ),
                (pos + (if use_disp8 { 3int } else { 2int })) as usize,
            ),
        ),
{
    let modrm = code[pos];
    let sib = code[pos + 1];
    let exp_mb: u8 = if use_disp8 { 1u8 } else { 0u8 };
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let ss = (sib >> 6u8) & 3u8;
    let ix_lo = (sib >> 3u8) & 7u8;
    let bs_lo = sib & 7u8;
    let ix = ix_lo | (if rex_x { 8u8 } else { 0u8 });
    let bs = bs_lo | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == exp_mb && ef == (reg_f & 7u8) && rl == 4u8 && rf == reg_f) by (bit_vector)
        requires
            reg_f < 16u8,
            exp_mb == 0u8 || exp_mb == 1u8,
            rex_r == (reg_f >= 8u8),
            modrm == (((exp_mb % 4u8) * 64u8 + (reg_f % 8u8) * 8u8 + 4u8) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
    ;
    assert(ss == scale_bits && ix == index && ix != 4u8 && bs == base && (use_disp8 || bs_lo != 5u8))
        by (bit_vector)
        requires
            base < 16u8,
            index < 16u8,
            index != 4u8,
            scale_bits < 4u8,
            use_disp8 || (base != 5u8 && base != 13u8),
            rex_x == (index >= 8u8),
            rex_b == (base >= 8u8),
            sib == (((scale_bits % 4u8) * 64u8 + (index % 8u8) * 8u8 + (base % 8u8)) as u8),
            ss == ((sib >> 6u8) & 3u8),
            ix_lo == ((sib >> 3u8) & 7u8),
            bs_lo == (sib & 7u8),
            ix == (ix_lo | (if rex_x { 8u8 } else { 0u8 })),
            bs == (bs_lo | (if rex_b { 8u8 } else { 0u8 })),
    ;
    let scale_exp: u8 = if ss == 0u8 { 1u8 } else if ss == 1u8 { 2u8 } else if ss == 2u8 { 4u8 } else { 8u8 };
    assert(scale_exp == (1u8 << scale_bits)) by (bit_vector)
        requires
            ss == scale_bits,
            scale_bits < 4u8,
            scale_exp == (if ss == 0u8 { 1u8 } else if ss == 1u8 { 2u8 } else if ss == 2u8 { 4u8 } else { 8u8 }),
    ;
    assert(spec_read_u8(code, pos) == Some((modrm, (pos + 1) as usize)));
    assert(spec_read_u8(code, pos + 1) == Some((sib, (pos + 2) as usize)));
    if use_disp8 {
        assert(spec_read_u8(code, pos + 2) == Some((disp as u8, (pos + 3) as usize)));
        assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector);
    }
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
        (
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(
                MemAddr {
                    base: Some(base),
                    index: Some((index, (1u8 << scale_bits) as u8)),
                    disp: disp as i64,
                    rip_rel: false,
                },
            ),
            (pos + (if use_disp8 { 3int } else { 2int })) as usize,
        ),
    )) by {
        reveal(spec_decode_modrm);
    };
}

/// Helper: decode `modrm` + `sib` for `[base + index*scale + disp32]`.
#[verifier::spinoff_prover]
pub proof fn lemma_decode_modrm_sib_disp32(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    index: u8,
    scale_bits: u8,
    disp32: u32,
)
    requires
        0 <= pos && pos + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        index < 16u8,
        index != 4u8,
        scale_bits < 4u8,
        rex_r == (reg_f >= 8u8),
        rex_x == (index >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(2u8, reg_f, 4u8),
        code[pos + 1] == spec_sib_byte(scale_bits, index, base),
        code[pos + 2] == (disp32 & 0xffu32) as u8,
        code[pos + 3] == ((disp32 >> 8u32) & 0xffu32) as u8,
        code[pos + 4] == ((disp32 >> 16u32) & 0xffu32) as u8,
        code[pos + 5] == ((disp32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
            (
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(
                    MemAddr {
                        base: Some(base),
                        index: Some((index, (1u8 << scale_bits) as u8)),
                        disp: spec_sext_u32_to_i64(disp32),
                        rip_rel: false,
                    },
                ),
                (pos + 6) as usize,
            ),
        ),
{
    let modrm = code[pos];
    let sib = code[pos + 1];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let ss = (sib >> 6u8) & 3u8;
    let ix_lo = (sib >> 3u8) & 7u8;
    let bs_lo = sib & 7u8;
    let ix = ix_lo | (if rex_x { 8u8 } else { 0u8 });
    let bs = bs_lo | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == 2u8 && ef == (reg_f & 7u8) && rl == 4u8 && rf == reg_f) by (bit_vector)
        requires
            reg_f < 16u8,
            rex_r == (reg_f >= 8u8),
            modrm == ((2u8 * 64u8 + (reg_f % 8u8) * 8u8 + 4u8) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
    ;
    assert(ss == scale_bits && ix == index && ix != 4u8 && bs == base) by (bit_vector)
        requires
            base < 16u8,
            index < 16u8,
            index != 4u8,
            scale_bits < 4u8,
            rex_x == (index >= 8u8),
            rex_b == (base >= 8u8),
            sib == (((scale_bits % 4u8) * 64u8 + (index % 8u8) * 8u8 + (base % 8u8)) as u8),
            ss == ((sib >> 6u8) & 3u8),
            ix_lo == ((sib >> 3u8) & 7u8),
            bs_lo == (sib & 7u8),
            ix == (ix_lo | (if rex_x { 8u8 } else { 0u8 })),
            bs == (bs_lo | (if rex_b { 8u8 } else { 0u8 })),
    ;
    let scale_exp: u8 = if ss == 0u8 { 1u8 } else if ss == 1u8 { 2u8 } else if ss == 2u8 { 4u8 } else { 8u8 };
    assert(scale_exp == (1u8 << scale_bits)) by (bit_vector)
        requires
            ss == scale_bits,
            scale_bits < 4u8,
            scale_exp == (if ss == 0u8 { 1u8 } else if ss == 1u8 { 2u8 } else if ss == 2u8 { 4u8 } else { 8u8 }),
    ;
    assert(spec_read_u8(code, pos) == Some((modrm, (pos + 1) as usize)));
    assert(spec_read_u8(code, pos + 1) == Some((sib, (pos + 2) as usize)));
    lemma_read_u32_le_hs(code, pos + 2, disp32);
    assert(spec_read_u32_le(code, pos + 2) == Some((disp32, (pos + 6) as usize)));
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b) == Some(
        (
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(
                MemAddr {
                    base: Some(base),
                    index: Some((index, (1u8 << scale_bits) as u8)),
                    disp: spec_sext_u32_to_i64(disp32),
                    rip_rel: false,
                },
            ),
            (pos + 6) as usize,
        ),
    )) by {
        reveal(spec_decode_modrm);
    };
}

// ============================================================================
// Missing Scalar Decode Lemmas (`sub/add rsp imm32`, `cmp/add imm8`, `inc`, `jb`, `mov`)
// ============================================================================

/// Decode `add/sub/cmp r64, imm32_sext` (`REX.W + 0x81 + /ext + imm32`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_alu_r64_imm32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    ext_f: u8,
    imm32: u32,
)
    requires
        0 <= off && off + 7 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        ext_f < 8u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0x81u8,
        code[off + 2] == spec_modrm_byte(3u8, ext_f, dst),
        code[off + 3] == (imm32 & 0xffu32) as u8,
        code[off + 4] == ((imm32 >> 8u32) & 0xffu32) as u8,
        code[off + 5] == ((imm32 >> 16u32) & 0xffu32) as u8,
        code[off + 6] == ((imm32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some(
            (
                X86Inst::AluBin {
                    bin_op: spec_alu_op_from_code(ext_f),
                    width: Width::W64,
                    has_rex: true,
                    dst: RegOrMem::Reg(dst),
                    src_op: Operand::Imm(spec_sext_u32_to_u64(imm32)),
                },
                7usize,
            ),
        ),
{
    let rex = code[off];
    assert(0x40u8 <= rex && rex <= 0x4fu8 && !spec_is_prefix(rex)
        && ((rex & 0x08u8) != 0u8)
        && ((rex & 0x04u8) == 0u8)
        && ((rex & 0x02u8) == 0u8)
        && (((rex & 0x01u8) != 0u8) == (dst >= 8u8))) by (bit_vector)
        requires
            rex == (0x40u8 + 8u8 + (if dst >= 8u8 { 1u8 } else { 0u8 })) as u8,
    ;
    assert(spec_read_u8(code, off + 1) == Some((0x81u8, (off + 2) as usize)));
    assert((ext_f & 7u8) == ext_f) by (bit_vector)
        requires ext_f < 8u8;
    lemma_decode_modrm_reg_reg_hs(code, off + 2, false, false, dst >= 8u8, ext_f, dst);
    lemma_read_u32_le_hs(code, off + 3, imm32);
    let inst = X86Inst::AluBin {
        bin_op: spec_alu_op_from_code(ext_f),
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(spec_sext_u32_to_u64(imm32)),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 7usize)))
        by {
        reveal(spec_decode_after_prefixes);
        assert(spec_op_width(true, false) == Width::W64);
        assert(spec_read_u8(code, off) == Some((code[off], (off + 1) as usize)));
        assert(spec_read_u8(code, off + 1) == Some((0x81u8, (off + 2) as usize)));
        assert(spec_finish_decode(inst, off, (off + 7) as usize, code.len() as int)
            == Some((inst, 7usize)));
    };
    lemma_decode_no_prefix(code, off, rip, inst, 7usize);
}

/// Decode `inc r64` (`REX.W + 0xff + /0`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_inc_r64(code: Seq<u8>, off: int, rip: u64, dst: u8)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0xffu8,
        code[off + 2] == spec_modrm_byte(3u8, 0u8, dst),
    ensures
        spec_decode_x86_64(code, off, rip) == Some(
            (
                X86Inst::AluUnary {
                    un_op: UnaryOp::Inc,
                    width: Width::W64,
                    has_rex: true,
                    dst: RegOrMem::Reg(dst),
                },
                3usize,
            ),
        ),
{
    let rex = code[off];
    assert(0x40u8 <= rex && rex <= 0x4fu8 && !spec_is_prefix(rex)
        && ((rex & 0x08u8) != 0u8)
        && ((rex & 0x04u8) == 0u8)
        && ((rex & 0x02u8) == 0u8)
        && (((rex & 0x01u8) != 0u8) == (dst >= 8u8))) by (bit_vector)
        requires
            rex == (0x40u8 + 8u8 + (if dst >= 8u8 { 1u8 } else { 0u8 })) as u8,
    ;
    lemma_decode_modrm_reg_reg_hs(code, off + 2, false, false, dst >= 8u8, 0u8, dst);
    let inst = X86Inst::AluUnary {
        un_op: UnaryOp::Inc,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
    };
    assert(spec_read_u8(code, off) == Some((code[off], (off + 1) as usize)));
    assert(spec_read_u8(code, off + 1) == Some((0xffu8, (off + 2) as usize)));
    assert(spec_op_width(true, false) == Width::W64);
    assert((0u8 & 7u8) == 0u8) by (bit_vector);
    assert(spec_finish_decode(inst, off, (off + 3) as usize, code.len() as int)
        == Some((inst, 3usize)));
    assert(spec_decode_primary_e0_ff(
        code,
        off,
        0xffu8,
        (off + 2) as usize,
        rip,
        false,
        true,
        true,
        false,
        false,
        dst >= 8u8,
    ) == Some((inst, 3usize))) by {
        reveal(spec_decode_primary_e0_ff);
    };
    assert(spec_decode_primary_c0_ff(
        code,
        off,
        0xffu8,
        (off + 2) as usize,
        rip,
        false,
        true,
        true,
        false,
        false,
        dst >= 8u8,
    ) == Some((inst, 3usize))) by {
        reveal(spec_decode_primary_c0_ff);
    };
    assert(spec_decode_primary_high(
        code,
        off,
        0xffu8,
        (off + 2) as usize,
        rip,
        false,
        true,
        true,
        false,
        false,
        dst >= 8u8,
    ) == Some((inst, 3usize))) by {
        reveal(spec_decode_primary_high);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize)))
        by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 3usize);
}

/// Decode short `jb rel8` (`0x72 rel8`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_jb_rel8(code: Seq<u8>, off: int, rip: u64, rel8: u8)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0x72u8,
        code[off + 1] == rel8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some(
            (
                X86Inst::Jcc {
                    cc: 2u8,
                    target: rip.wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel8)),
                },
                2usize,
            ),
        ),
{
    let target = rip.wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel8));
    let inst = X86Inst::Jcc { cc: 2u8, target };
    assert((0x72u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_read_u8(code, off) == Some((0x72u8, (off + 1) as usize)));
    assert(spec_read_u8(code, off + 1) == Some((rel8, (off + 2) as usize)));
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 2usize)))
        by {
        reveal(spec_decode_after_prefixes);
        assert(spec_finish_decode(inst, off, (off + 2) as usize, code.len() as int)
            == Some((inst, 2usize)));
    };
    lemma_decode_no_prefix(code, off, rip, inst, 2usize);
}

/// Decode near `jb rel32` (`0x0f 0x82 rel32`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_jb_rel32(code: Seq<u8>, off: int, rip: u64, rel32: u32)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0x0fu8,
        code[off + 1] == 0x82u8,
        code[off + 2] == (rel32 & 0xffu32) as u8,
        code[off + 3] == ((rel32 >> 8u32) & 0xffu32) as u8,
        code[off + 4] == ((rel32 >> 16u32) & 0xffu32) as u8,
        code[off + 5] == ((rel32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some(
            (
                X86Inst::Jcc {
                    cc: 2u8,
                    target: rip.wrapping_add(6u64).wrapping_add(spec_sext_u32_to_u64(rel32)),
                },
                6usize,
            ),
        ),
{
    lemma_read_u32_le_hs(code, off + 2, rel32);
    let target = rip.wrapping_add(6u64).wrapping_add(spec_sext_u32_to_u64(rel32));
    let inst = X86Inst::Jcc { cc: 2u8, target };
    assert(!(0x40u8 <= code[off] && code[off] <= 0x4fu8));
    assert((0x82u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_read_u8(code, off) == Some((0x0fu8, (off + 1) as usize)));
    assert(spec_read_u8(code, off + 1) == Some((0x82u8, (off + 2) as usize)));
    assert(spec_finish_decode(inst, off, (off + 6) as usize, code.len() as int)
        == Some((inst, 6usize)));
    assert(spec_decode_0f_escape(
        code,
        off,
        (off + 1) as usize,
        rip,
        false,
        false,
        false,
        false,
        false,
        false,
    ) == Some((inst, 6usize))) by {
        reveal(spec_decode_0f_escape);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 6usize)))
        by {
        reveal(spec_decode_after_prefixes);
        assert(!spec_is_prefix(0x0fu8));
        assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 6usize);
}

/// Decode `mov r64, imm32_sext` (`REX.W + 0xc7 + /0 + imm32`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_mov_r64_imm32_s(code: Seq<u8>, off: int, rip: u64, dst: u8, imm32: u32)
    requires
        0 <= off && off + 7 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0xc7u8,
        code[off + 2] == spec_modrm_byte(3u8, 0u8, dst),
        code[off + 3] == (imm32 & 0xffu32) as u8,
        code[off + 4] == ((imm32 >> 8u32) & 0xffu32) as u8,
        code[off + 5] == ((imm32 >> 16u32) & 0xffu32) as u8,
        code[off + 6] == ((imm32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some(
            (
                X86Inst::Mov {
                    width: Width::W64,
                    has_rex: true,
                    dst: RegOrMem::Reg(dst),
                    src_op: Operand::Imm(spec_sext_u32_to_u64(imm32)),
                },
                7usize,
            ),
        ),
{
    let rex = code[off];
    assert(0x40u8 <= rex && rex <= 0x4fu8 && !spec_is_prefix(rex)
        && ((rex & 0x08u8) != 0u8)
        && ((rex & 0x04u8) == 0u8)
        && ((rex & 0x02u8) == 0u8)
        && (((rex & 0x01u8) != 0u8) == (dst >= 8u8))) by (bit_vector)
        requires
            rex == (0x40u8 + 8u8 + (if dst >= 8u8 { 1u8 } else { 0u8 })) as u8,
    ;
    lemma_decode_modrm_reg_reg_hs(code, off + 2, false, false, dst >= 8u8, 0u8, dst);
    lemma_read_u32_le_hs(code, off + 3, imm32);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(spec_sext_u32_to_u64(imm32)),
    };
    assert(spec_read_u8(code, off) == Some((code[off], (off + 1) as usize)));
    assert(spec_read_u8(code, off + 1) == Some((0xc7u8, (off + 2) as usize)));
    assert(spec_op_width(true, false) == Width::W64);
    assert((0u8 & 7u8) == 0u8) by (bit_vector);
    assert(spec_read_imm_for_width(code, off + 3, Width::W64)
        == Some((spec_sext_u32_to_u64(imm32), (off + 7) as usize)));
    assert(spec_finish_decode(inst, off, (off + 7) as usize, code.len() as int)
        == Some((inst, 7usize)));
    assert(spec_decode_primary_c0_ff(
        code,
        off,
        0xc7u8,
        (off + 2) as usize,
        rip,
        false,
        true,
        true,
        false,
        false,
        dst >= 8u8,
    ) == Some((inst, 7usize))) by {
        reveal(spec_decode_primary_c0_ff);
    };
    assert(spec_decode_primary_high(
        code,
        off,
        0xc7u8,
        (off + 2) as usize,
        rip,
        false,
        true,
        true,
        false,
        false,
        dst >= 8u8,
    ) == Some((inst, 7usize))) by {
        reveal(spec_decode_primary_high);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 7usize)))
        by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 7usize);
}

/// Decode `mov r64, [rsp + disp32]` (`REX.W + 0x8b + modrm + 0x24 + disp32`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_mov_r64_rsp_disp32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    disp32: u32,
)
    requires
        0 <= off && off + 8 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, dst >= 8u8, false, false),
        code[off + 1] == 0x8bu8,
        code[off + 2] == spec_modrm_byte(2u8, dst, 4u8),
        code[off + 3] == 0x24u8,
        code[off + 4] == (disp32 & 0xffu32) as u8,
        code[off + 5] == ((disp32 >> 8u32) & 0xffu32) as u8,
        code[off + 6] == ((disp32 >> 16u32) & 0xffu32) as u8,
        code[off + 7] == ((disp32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some(
            (
                X86Inst::Mov {
                    width: Width::W64,
                    has_rex: true,
                    dst: RegOrMem::Reg(dst),
                    src_op: Operand::Mem(
                        MemAddr {
                            base: Some(4u8),
                            index: None,
                            disp: spec_sext_u32_to_i64(disp32),
                            rip_rel: false,
                        },
                    ),
                },
                8usize,
            ),
        ),
{
    let rex = code[off];
    assert(0x40u8 <= rex && rex <= 0x4fu8 && !spec_is_prefix(rex)
        && ((rex & 0x08u8) != 0u8)
        && (((rex & 0x04u8) != 0u8) == (dst >= 8u8))
        && ((rex & 0x02u8) == 0u8)
        && ((rex & 0x01u8) == 0u8)) by (bit_vector)
        requires
            rex == (0x40u8 + 8u8 + (if dst >= 8u8 { 4u8 } else { 0u8 })) as u8,
    ;
    lemma_decode_modrm_rsp_disp32(code, off + 2, dst >= 8u8, false, false, dst, disp32);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Mem(
            MemAddr {
                base: Some(4u8),
                index: None,
                disp: spec_sext_u32_to_i64(disp32),
                rip_rel: false,
            },
        ),
    };
    assert(spec_read_u8(code, off) == Some((code[off], (off + 1) as usize)));
    assert(spec_read_u8(code, off + 1) == Some((0x8bu8, (off + 2) as usize)));
    assert(spec_op_width(true, false) == Width::W64);
    assert(spec_finish_decode(inst, off, (off + 8) as usize, code.len() as int)
        == Some((inst, 8usize)));
    assert(spec_decode_primary_high(
        code,
        off,
        0x8bu8,
        (off + 2) as usize,
        rip,
        false,
        true,
        true,
        dst >= 8u8,
        false,
        false,
    ) == Some((inst, 8usize))) by {
        reveal(spec_decode_primary_high);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 8usize)))
        by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 8usize);
}

/// Decode `mov [base + index*1], src` (64-bit, `REX.W + 0x89 + modrm + sib`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_mov_mr64_sib(
    code: Seq<u8>,
    off: int,
    rip: u64,
    base: u8,
    index: u8,
    src: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        base < 16u8,
        index < 16u8,
        src < 16u8,
        index != 4u8,
        base != 5u8 && base != 13u8,
        code[off] == spec_rex_byte(true, src >= 8u8, index >= 8u8, base >= 8u8),
        code[off + 1] == 0x89u8,
        code[off + 2] == spec_modrm_byte(0u8, src, 4u8),
        code[off + 3] == spec_sib_byte(0u8, index, base),
    ensures
        spec_decode_x86_64(code, off, rip) == Some(
            (
                X86Inst::Mov {
                    width: Width::W64,
                    has_rex: true,
                    dst: RegOrMem::Mem(
                        MemAddr {
                            base: Some(base),
                            index: Some((index, 1u8)),
                            disp: 0i64,
                            rip_rel: false,
                        },
                    ),
                    src_op: Operand::Reg(src),
                },
                4usize,
            ),
        ),
{
    let rex = code[off];
    assert(0x40u8 <= rex && rex <= 0x4fu8 && !spec_is_prefix(rex)
        && ((rex & 0x08u8) != 0u8)
        && (((rex & 0x04u8) != 0u8) == (src >= 8u8))
        && (((rex & 0x02u8) != 0u8) == (index >= 8u8))
        && (((rex & 0x01u8) != 0u8) == (base >= 8u8))) by (bit_vector)
        requires
            rex == (0x40u8 + 8u8
                + (if src >= 8u8 { 4u8 } else { 0u8 })
                + (if index >= 8u8 { 2u8 } else { 0u8 })
                + (if base >= 8u8 { 1u8 } else { 0u8 })) as u8,
    ;
    assert((1u8 << 0u8) == 1u8) by (bit_vector);
    lemma_decode_modrm_sib(
        code,
        off + 2,
        src >= 8u8,
        index >= 8u8,
        base >= 8u8,
        src,
        base,
        index,
        0u8,
        0i8,
        false,
    );
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Mem(
            MemAddr {
                base: Some(base),
                index: Some((index, 1u8)),
                disp: 0i64,
                rip_rel: false,
            },
        ),
        src_op: Operand::Reg(src),
    };
    assert(spec_read_u8(code, off) == Some((code[off], (off + 1) as usize)));
    assert(spec_read_u8(code, off + 1) == Some((0x89u8, (off + 2) as usize)));
    assert(spec_op_width(true, false) == Width::W64);
    assert(spec_finish_decode(inst, off, (off + 4) as usize, code.len() as int)
        == Some((inst, 4usize)));
    assert(spec_decode_primary_high(
        code,
        off,
        0x89u8,
        (off + 2) as usize,
        rip,
        false,
        true,
        true,
        src >= 8u8,
        index >= 8u8,
        base >= 8u8,
    ) == Some((inst, 4usize))) by {
        reveal(spec_decode_primary_high);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 4usize)))
        by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 4usize);
}

// ============================================================================
// Missing Scalar Step Lemma (`inc r64`)
// ============================================================================

#[verifier::spinoff_prover]
pub proof fn lemma_step_inc_r64(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.regs.len() == 128,
        dst < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::AluUnary {
                    un_op: UnaryOp::Inc,
                    width: Width::W64,
                    has_rex: true,
                    dst: RegOrMem::Reg(dst),
                },
                inst_len,
            ),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs.len() == 128,
        s_next.mem == s.mem,
        s_next.ymm == s.ymm,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.regs == spec_write_reg_concrete(
            s.regs,
            dst,
            Width::W64,
            true,
            spec_reg64(s, dst).wrapping_add(1u64),
        ),
        s_next.flags.cf == s.flags.cf,
        s_next.flags.df == s.flags.df,
{
    let inst = X86Inst::AluUnary {
        un_op: UnaryOp::Inc,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
    };
    let val = spec_reg64(s, dst);
    let (res, f_out) = spec_compute_unary(UnaryOp::Inc, Width::W64, val, s.flags);
    assert(spec_width_mask(Width::W64) == 0xffff_ffff_ffff_ffffu64);
    assert((val & 0xffff_ffff_ffff_ffffu64) == val
        && (val.wrapping_add(1u64) & 0xffff_ffff_ffff_ffffu64) == val.wrapping_add(1u64))
        by (bit_vector);
    assert(res == val.wrapping_add(1u64) && f_out.cf == s.flags.cf && f_out.df == s.flags.df) by {
        reveal(spec_compute_unary);
    };
    let ft = s.rip.wrapping_add(inst_len as u64);
    assert(spec_resolve_rm_concrete(s, RegOrMem::Reg(dst), Width::W64, ft)
        == Some((DstLoc::RegLoc(dst), None)));
    assert(spec_read_loc_concrete(s, DstLoc::RegLoc(dst), Width::W64, true) == Some(val));
    let s_next = SpecConcreteState {
        regs: spec_write_reg_concrete(s.regs, dst, Width::W64, true, res),
        flags: f_out,
        rip: ft,
        ..s
    };
    assert(spec_write_loc_concrete(s, DstLoc::RegLoc(dst), Width::W64, true, res, f_out, ft)
        == Some(s_next)) by {
        reveal(spec_write_loc_concrete);
        assert(dst < 16u8);
    };
    assert(eval_alu_unary_spec(inst, inst_len as u64, s) == Some(
        (s_next, spec_obs_base(s.rip, ft)),
    )) by {
        reveal(eval_alu_unary_spec);
    };
    assert(eval_inst_raw_spec(inst, inst_len as u64, s) == Some(
        (s_next, spec_obs_base(s.rip, ft)),
    )) by {
        reveal(eval_inst_raw_spec);
    };
    assert(eval_inst_ext_spec(inst, inst_len as u64, ext, s) == Some(
        (s_next, spec_obs_base(s.rip, ft)),
    )) by {
        reveal(eval_inst_ext_spec);
    };
    lemma_step_bytes_from_decode(
        code,
        code_base,
        ext,
        s,
        inst,
        inst_len,
        s_next,
        spec_obs_base(s.rip, s.rip.wrapping_add(inst_len as u64)),
    );
    lemma_write_reg_len(s.regs, dst, Width::W64, true, res);
    s_next
}

/// Step helper for `jb target` (taken iff `s.flags.cf == true`).
#[verifier::spinoff_prover]
pub proof fn lemma_step_jb(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    target: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.regs.len() == 128,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Jcc { cc: 2u8, target }, inst_len),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.ymm == s.ymm,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == (if s.flags.cf { target } else { s.rip.wrapping_add(inst_len as u64) }),
{
    let s_next = lemma_step_jcc(code, code_base, ext, s, inst_len, 2u8, target);
    assert((2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_eval_cond(s.flags, 2u8) == s.flags.cf);
    s_next
}

// ============================================================================
// VEX 2-Byte (`0xC5`) and 3-Byte (`0xC4`) Decode Bridges
// ============================================================================

/// Bridge for any 2-byte VEX (`0xC5 b1 ...`) instruction.
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex2(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    inst: X86Inst,
    len: usize,
)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xc5u8,
        code[off + 1] == b1,
        spec_decode_vex_payload(
            code,
            off,
            (off + 2) as usize,
            code.len() as int,
            1u8,
            b1 & 0x03u8,
            false,
            (b1 & 0x80u8) == 0u8,
            false,
            false,
            (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) as u8,
            (b1 & 0x04u8) != 0u8,
        ) == Some((inst, len)),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((inst, len)),
{
    assert(spec_decode_vex_inst(code, off, 0xc5u8, (off + 1) as usize, code.len() as int) == Some(
        (inst, len),
    )) by {
        reveal(spec_decode_vex_inst);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len)))
        by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// Bridge for any 3-byte VEX (`0xC4 b1 b2 ...`) instruction.
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex3(
    code: Seq<u8>,
    off: int,
    rip: u64,
    b1: u8,
    b2: u8,
    inst: X86Inst,
    len: usize,
)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xc4u8,
        code[off + 1] == b1,
        code[off + 2] == b2,
        1u8 <= (b1 & 0x1fu8) && (b1 & 0x1fu8) <= 3u8,
        spec_decode_vex_payload(
            code,
            off,
            (off + 3) as usize,
            code.len() as int,
            b1 & 0x1fu8,
            b2 & 0x03u8,
            (b2 & 0x80u8) != 0u8,
            (b1 & 0x80u8) == 0u8,
            (b1 & 0x40u8) == 0u8,
            (b1 & 0x20u8) == 0u8,
            (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) as u8,
            (b2 & 0x04u8) != 0u8,
        ) == Some((inst, len)),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((inst, len)),
{
    assert(spec_decode_vex_inst(code, off, 0xc4u8, (off + 1) as usize, code.len() as int) == Some(
        (inst, len),
    )) by {
        reveal(spec_decode_vex_inst);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len)))
        by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

// ============================================================================
// YMM / Memory Lane View Specs & Framing Lemmas
// ============================================================================

pub open spec fn spec_ymm_u16(y: Seq<u8>, lane: int) -> u16 {
    spec_get_u16_le(y, lane * 2)
}

pub open spec fn spec_ymm_i16(y: Seq<u8>, lane: int) -> i16 {
    spec_get_u16_le(y, lane * 2) as i16
}

pub open spec fn spec_ymm_u32(y: Seq<u8>, lane: int) -> u32 {
    spec_get_u32_le(y, lane * 4)
}

pub open spec fn spec_ymm_u64(y: Seq<u8>, lane: int) -> u64 {
    spec_get_u64_le(y, lane * 8)
}

pub open spec fn spec_mem_u16(mem: Map<u64, u8>, base: u64, idx: int) -> u16 {
    let a = ((base as int) + idx * 2) as u64;
    (mem[a] as u16) | ((mem[(a + 1u64) as u64] as u16) << 8u16)
}

pub open spec fn spec_mem_i16(mem: Map<u64, u8>, base: u64, idx: int) -> i16 {
    spec_mem_u16(mem, base, idx) as i16
}

pub open spec fn spec_mem_u64(mem: Map<u64, u8>, base: u64, idx: int) -> u64 {
    spec_read_u64_mem(mem, ((base as int) + idx * 8) as u64)
}

pub open spec fn spec_read_poly_u16(mem: Map<u64, u8>, base: u64) -> Seq<u16> {
    Seq::new(256, |k: int| spec_mem_u16(mem, base, k))
}

pub open spec fn spec_read_poly_i16(mem: Map<u64, u8>, base: u64) -> Seq<i16> {
    Seq::new(256, |k: int| spec_mem_i16(mem, base, k))
}

pub open spec fn spec_read_keccak_state(mem: Map<u64, u8>, base: u64) -> Seq<u64> {
    Seq::new(25, |j: int| spec_mem_u64(mem, base, j))
}

/// Zero-residue postcondition required for every leaf AVX2 kernel:
/// `YMM0..YMM5[255:0] == 0` and `YMM6..YMM15[255:128] == 0`.
pub open spec fn ymm_zero_residue(s: SpecConcreteState) -> bool {
    s.ymm.len() == 512 && (forall|r: int, k: int|
        0 <= r < 16 && 0 <= k < 32 && (r < 6 || k >= 16) ==> #[trigger] s.ymm[r * 32 + k] == 0u8)
}

#[verifier::spinoff_prover]
pub proof fn lemma_read_write_ymm_same(ymm: Seq<u8>, r: u8, val: Seq<u8>)
    requires
        ymm.len() == 512,
        val.len() == 32,
        r < 16u8,
    ensures
        spec_write_ymm_concrete(ymm, r, val).len() == 512,
        spec_read_ymm_concrete(spec_write_ymm_concrete(ymm, r, val), r) =~= val,
{
    let w = spec_write_ymm_concrete(ymm, r, val);
    assert forall|i: int| 0 <= i < 32 implies spec_read_ymm_concrete(w, r)[i] == #[trigger] val[i] by {
        assert(w[(r as int) * 32 + i] == val[i]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_read_write_ymm_diff(ymm: Seq<u8>, r_dst: u8, r_other: u8, val: Seq<u8>)
    requires
        ymm.len() == 512,
        val.len() == 32,
        r_dst < 16u8,
        r_other < 16u8,
        r_dst != r_other,
    ensures
        spec_read_ymm_concrete(spec_write_ymm_concrete(ymm, r_dst, val), r_other)
            =~= spec_read_ymm_concrete(ymm, r_other),
{
    let w = spec_write_ymm_concrete(ymm, r_dst, val);
    assert forall|i: int| 0 <= i < 32 implies spec_read_ymm_concrete(w, r_other)[i]
        == spec_read_ymm_concrete(ymm, r_other)[i] by {
        assert(w[(r_other as int) * 32 + i] == ymm[(r_other as int) * 32 + i]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_u16_byte_roundtrip(x: u16)
    ensures
        (spec_u16_byte(x, 0) as u16) | ((spec_u16_byte(x, 1) as u16) << 8u16) == x,
{
    assert((((x >> 0u16) & 0xffu16) as u8 as u16) | ((((x >> 8u16) & 0xffu16) as u8 as u16) << 8u16)
        == x) by (bit_vector);
}

#[verifier::spinoff_prover]
pub proof fn lemma_get_u16_from_bytes(b0: u8, b1: u8)
    ensures
        spec_u16_byte((b0 as u16) | ((b1 as u16) << 8u16), 0) == b0,
        spec_u16_byte((b0 as u16) | ((b1 as u16) << 8u16), 1) == b1,
{
    let x: u16 = (b0 as u16) | ((b1 as u16) << 8u16);
    assert(((x >> 0u16) & 0xffu16) as u8 == b0 && ((x >> 8u16) & 0xffu16) as u8 == b1)
        by (bit_vector)
        requires
            x == ((b0 as u16) | ((b1 as u16) << 8u16)),
    ;
}

#[verifier::spinoff_prover]
pub proof fn lemma_u32_byte_roundtrip(x: u32)
    ensures
        (spec_u32_byte(x, 0) as u32) | ((spec_u32_byte(x, 1) as u32) << 8u32) | (
            (spec_u32_byte(x, 2) as u32) << 16u32
        ) | ((spec_u32_byte(x, 3) as u32) << 24u32) == x,
{
    assert((((x >> 0u32) & 0xffu32) as u8 as u32) | ((((x >> 8u32) & 0xffu32) as u8 as u32) << 8u32)
        | ((((x >> 16u32) & 0xffu32) as u8 as u32) << 16u32) | (
        (((x >> 24u32) & 0xffu32) as u8 as u32) << 24u32
    ) == x) by (bit_vector);
}

#[verifier::spinoff_prover]
pub proof fn lemma_u64_byte_roundtrip(x: u64)
    ensures
        spec_pack_u64(
            spec_u64_byte(x, 0),
            spec_u64_byte(x, 1),
            spec_u64_byte(x, 2),
            spec_u64_byte(x, 3),
            spec_u64_byte(x, 4),
            spec_u64_byte(x, 5),
            spec_u64_byte(x, 6),
            spec_u64_byte(x, 7),
        ) == x,
{
    lemma_pack_u64_w64_roundtrip(x);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mem_read_u16_frame(m1: Map<u64, u8>, m2: Map<u64, u8>, wbase: u64, wlen: nat, addr: u64)
    requires
        spec_mem_eq_outside(m1, m2, wbase, wlen),
        spec_ranges_disjoint(addr, 2, wbase, wlen),
        (addr as nat) + 2 <= u64::MAX as nat + 1,
    ensures
        spec_mem_u16(m2, addr, 0) == spec_mem_u16(m1, addr, 0),
{
    assert(m1[addr] == m2[addr]);
    assert(m1[(addr + 1u64) as u64] == m2[(addr + 1u64) as u64]);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mem_eq_outside_write_vec(
    m: Map<u64, u8>,
    ea: u64,
    n: nat,
    m_new: Map<u64, u8>,
    outer: u64,
    outer_len: nat,
)
    requires
        (outer as nat) <= (ea as nat),
        (ea as nat) + n <= (outer as nat) + outer_len,
        forall|a: u64|
            !((ea as nat) <= (a as nat) && (a as nat) < (ea as nat) + n) ==> m_new[a] == m[a],
    ensures
        spec_mem_eq_outside(m, m_new, outer, outer_len),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_mem_eq_outside_write_u64_same(
    m1: Map<u64, u8>,
    ea: u64,
    val: u64,
    outer: u64,
    outer_len: nat,
)
    requires
        (outer as nat) <= (ea as nat),
        (ea as nat) + 8 <= (outer as nat) + outer_len,
        (ea as nat) + 8 <= (u64::MAX as nat) + 1,
    ensures
        spec_mem_eq_outside(m1, spec_write_u64_mem(m1, ea, val), outer, outer_len),
{
    lemma_mem_eq_outside_write_u64(m1, ea, val, outer, outer_len);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mem_eq_outside_vec_no_sink_true(s: SpecConcreteState, ea: u64, n: nat)
    requires
        spec_mem_bytes_no_sink(s.mem_sink, ea, n),
    ensures
        forall|k: int| 0 <= k < n ==> !(#[trigger] s.mem_sink[((ea as int) + k) as u64]),
{
}

/// No-sink predicate on a whole range (used for writable non-MMIO buffers and stack).
pub open spec fn spec_mem_range_no_sink(s: SpecConcreteState, base: u64, len: nat) -> bool {
    (base as nat) + len <= (u64::MAX as nat) + 1 && forall|k: nat|
        k < len ==> !(#[trigger] s.mem_sink[((base as nat) + k) as u64])
}

pub open spec fn spec_mem_range_rws(s: SpecConcreteState, base: u64, len: nat) -> bool {
    spec_mem_range_readable(s, base, len) && spec_mem_range_writable(s, base, len)
        && spec_mem_range_no_sink(s, base, len)
}

#[verifier::spinoff_prover]
pub proof fn lemma_mem_range_no_sink_subrange(
    s: SpecConcreteState,
    base: u64,
    len: nat,
    sub: u64,
    sub_len: nat,
)
    requires
        spec_mem_range_no_sink(s, base, len),
        (base as nat) <= (sub as nat),
        (sub as nat) + sub_len <= (base as nat) + len,
    ensures
        spec_mem_range_no_sink(s, sub, sub_len),
        spec_mem_bytes_no_sink(s.mem_sink, sub, sub_len),
{
    assert forall|k: nat| k < sub_len implies !(#[trigger] s.mem_sink[((sub as nat) + k) as u64]) by {
        let j: nat = (((sub as nat) - (base as nat)) + k) as nat;
        assert(j < len);
        assert(((base as nat) + j) as u64 == ((sub as nat) + k) as u64);
        assert(!s.mem_sink[((base as nat) + j) as u64]);
    }
    assert forall|k: int| 0 <= k < sub_len implies !(#[trigger] s.mem_sink[((sub as int) + k) as u64]) by {
        let j: nat = (((sub as nat) - (base as nat)) + (k as nat)) as nat;
        assert(j < len);
        assert(((base as nat) + j) as u64 == ((sub as int) + k) as u64);
        assert(!s.mem_sink[((base as nat) + j) as u64]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_mem_range_rws_subrange(
    s: SpecConcreteState,
    base: u64,
    len: nat,
    sub: u64,
    sub_len: nat,
)
    requires
        spec_mem_range_rws(s, base, len),
        (base as nat) <= (sub as nat),
        (sub as nat) + sub_len <= (base as nat) + len,
    ensures
        spec_mem_range_rws(s, sub, sub_len),
        spec_mem_bytes_readable(s.mem_readable, sub, sub_len),
        spec_mem_bytes_writable(s.mem_writable, sub, sub_len),
        spec_mem_bytes_no_sink(s.mem_sink, sub, sub_len),
{
    lemma_mem_range_readable_subrange(s, base, len, sub, sub_len);
    lemma_mem_range_writable_subrange(s, base, len, sub, sub_len);
    lemma_mem_range_no_sink_subrange(s, base, len, sub, sub_len);
    assert forall|k: int| 0 <= k < sub_len implies #[trigger] s.mem_readable[((sub as int) + k) as u64] by {
        assert(((sub as nat) + (k as nat)) as u64 == ((sub as int) + k) as u64);
    }
    assert forall|k: int| 0 <= k < sub_len implies #[trigger] s.mem_writable[((sub as int) + k) as u64] by {
        assert(((sub as nat) + (k as nat)) as u64 == ((sub as int) + k) as u64);
    }
}

// ============================================================================
// Core SIMD Execution Step Lemmas over `eval_simd_inst_spec`
// ============================================================================

/// Step `vmovdqu xmm/ymm, [addr]` (load).
#[verifier::spinoff_prover]
pub proof fn lemma_step_vmovdqu_load(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    is_256: bool,
    dst: u8,
    src: MemAddr,
    ea: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Simd(SimdInst::VmovdquLoad { is_256, dst, src }), inst_len),
        ),
        spec_eval_addr_concrete(s, src, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_bytes_readable(s.mem_readable, ea, if is_256 { 32nat } else { 16nat }),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        forall|i: int|
            0 <= i < 32 ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, dst)[i] == (
                if i < (if is_256 { 32int } else { 16int }) {
                    s.mem[((ea as int) + i) as u64]
                } else {
                    0u8
                }
            ),
{
    let n: nat = if is_256 { 32 } else { 16 };
    let v = spec_read_vec_mem_concrete(s, ea, n).unwrap();
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::VmovdquLoad { is_256, dst, src };
    let s_next = SpecConcreteState { ymm: spec_write_ymm_concrete(s.ymm, dst, v), rip: fallthrough, ..s };
    let obs = SpecObs { mem_read: Some((ea, n as u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, v);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, v);
    }
    s_next
}

/// Step `vmovdqu [addr], xmm/ymm` (store).
#[verifier::spinoff_prover]
pub proof fn lemma_step_vmovdqu_store(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    is_256: bool,
    dst: MemAddr,
    src: u8,
    ea: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        src < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Simd(SimdInst::VmovdquStore { is_256, dst, src }), inst_len),
        ),
        spec_eval_addr_concrete(s, dst, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_bytes_writable(s.mem_writable, ea, if is_256 { 32nat } else { 16nat }),
        spec_mem_bytes_no_sink(s.mem_sink, ea, if is_256 { 32nat } else { 16nat }),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.ymm == s.ymm,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        spec_mem_eq_outside(s.mem, s_next.mem, ea, if is_256 { 32nat } else { 16nat }),
        forall|i: int|
            0 <= i < (if is_256 { 32int } else { 16int }) ==> #[trigger] s_next.mem[(
                (ea as int) + i
            ) as u64] == spec_read_ymm_concrete(s.ymm, src)[i],
{
    let n: nat = if is_256 { 32 } else { 16 };
    let val = spec_read_ymm_concrete(s.ymm, src);
    let m = spec_write_vec_mem_concrete(s, ea, n, val).unwrap();
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::VmovdquStore { is_256, dst, src };
    let s_next = SpecConcreteState { mem: m, rip: fallthrough, ..s };
    let obs = SpecObs { mem_write: Some((ea, n as u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    assert forall|a: u64|
        !((ea as nat) <= (a as nat) && (a as nat) < (ea as nat) + n)
            implies s.mem[a] == m[a] by {
        lemma_all_u64_set_contains(a);
    }
    assert forall|i: int|
        0 <= i < (n as int) implies #[trigger] m[((ea as int) + i) as u64] == val[i] by {
        let a = ((ea as int) + i) as u64;
        lemma_all_u64_set_contains(a);
    }
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    s_next
}

/// Step `vmovd xmm, r32`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vmovd_to_xmm_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src_r: u8,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        src_r < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Simd(SimdInst::VmovdToXmm { dst, src: RegOrMem::Reg(src_r) }), inst_len),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        spec_ymm_u16(spec_read_ymm_concrete(s_next.ymm, dst), 0)
            == (spec_read_reg_concrete(s.regs, src_r, Width::W32, true) & 0xffffu64) as u16,
        spec_ymm_u32(spec_read_ymm_concrete(s_next.ymm, dst), 0)
            == spec_read_reg_concrete(s.regs, src_r, Width::W32, true) as u32,
{
    let v = spec_read_reg_concrete(s.regs, src_r, Width::W32, true);
    let out = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(v, i) } else { 0u8 });
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::VmovdToXmm { dst, src: RegOrMem::Reg(src_r) };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = spec_obs_base(s.rip, fallthrough);
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    let y = spec_read_ymm_concrete(s_next.ymm, dst);
    assert(y[0] == spec_extract_byte(v, 0));
    assert(y[1] == spec_extract_byte(v, 1));
    assert(y[2] == spec_extract_byte(v, 2));
    assert(y[3] == spec_extract_byte(v, 3));
    assert(((spec_extract_byte(v, 0) as u16) | ((spec_extract_byte(v, 1) as u16) << 8u16))
        == (v & 0xffffu64) as u16) by (bit_vector);
    assert(((spec_extract_byte(v, 0) as u32) | ((spec_extract_byte(v, 1) as u32) << 8u32)
        | ((spec_extract_byte(v, 2) as u32) << 16u32) | ((spec_extract_byte(v, 3) as u32) << 24u32))
        == v as u32) by (bit_vector);
    s_next
}

/// Step `vmovq xmm, [addr]`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vmovq_load(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src: MemAddr,
    ea: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Simd(SimdInst::VmovqToXmm { dst, src: RegOrMem::Mem(src) }), inst_len),
        ),
        spec_eval_addr_concrete(s, src, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_readable(s, ea, 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        spec_ymm_u64(spec_read_ymm_concrete(s_next.ymm, dst), 0) == spec_read_u64_mem(s.mem, ea),
{
    lemma_read_mem_concrete_w64(s, ea);
    let v = spec_read_u64_mem(s.mem, ea);
    let out = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::VmovqToXmm { dst, src: RegOrMem::Mem(src) };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = SpecObs { mem_read: Some((ea, 8u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    lemma_u64_byte_roundtrip(v);
    s_next
}

/// Step `vmovq [addr], xmm`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vmovq_store(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: MemAddr,
    src: u8,
    ea: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        src < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Simd(SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(dst), src }), inst_len),
        ),
        spec_eval_addr_concrete(s, dst, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_writable(s, ea, 8),
        spec_mem_range_no_sink(s, ea, 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.ymm == s.ymm,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.mem == spec_write_u64_mem(s.mem, ea, spec_ymm_u64(spec_read_ymm_concrete(s.ymm, src), 0)),
        spec_mem_eq_outside(s.mem, s_next.mem, ea, 8),
{
    let v = spec_ymm_u64(spec_read_ymm_concrete(s.ymm, src), 0);
    lemma_write_mem_concrete_w64(s, ea, v);
    let m = spec_write_u64_mem(s.mem, ea, v);
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(dst), src };
    let s_next = SpecConcreteState { mem: m, rip: fallthrough, ..s };
    let obs = SpecObs { mem_write: Some((ea, 8u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_mem_eq_outside_write_u64(s.mem, ea, v, ea, 8);
    s_next
}

/// Step `vpbroadcastw/d/q ymm, xmm` (reg source).
#[verifier::spinoff_prover]
pub proof fn lemma_step_vpbroadcast_reg(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    elem: SimdElemWidth,
    dst: u8,
    src_reg: u8,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        src_reg < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::Simd(
                    SimdInst::Vpbroadcast {
                        is_256: true,
                        elem,
                        dst,
                        src_is_mem: false,
                        src_reg,
                        src_mem: spec_dummy_mem(),
                    },
                ),
                inst_len,
            ),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        elem == SimdElemWidth::W16 ==> forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_u16(spec_read_ymm_concrete(s_next.ymm, dst), k)
                == spec_ymm_u16(spec_read_ymm_concrete(s.ymm, src_reg), 0),
        elem == SimdElemWidth::D32 ==> forall|k: int|
            0 <= k < 8 ==> #[trigger] spec_ymm_u32(spec_read_ymm_concrete(s_next.ymm, dst), k)
                == spec_ymm_u32(spec_read_ymm_concrete(s.ymm, src_reg), 0),
{
    let src_v = spec_read_ymm_concrete(s.ymm, src_reg);
    let out = spec_eval_broadcast_concrete(elem, true, src_v);
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::Vpbroadcast {
        is_256: true,
        elem,
        dst,
        src_is_mem: false,
        src_reg,
        src_mem: spec_dummy_mem(),
    };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = spec_obs_base(s.rip, fallthrough);
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    if elem == SimdElemWidth::W16 {
        assert forall|k: int|
            0 <= k < 16 implies spec_ymm_u16(spec_read_ymm_concrete(s_next.ymm, dst), k)
                == spec_ymm_u16(src_v, 0) by {
            assert((k * 2) % 2 == 0);
            assert((k * 2 + 1) % 2 == 1);
        }
    }
    if elem == SimdElemWidth::D32 {
        assert forall|k: int|
            0 <= k < 8 implies spec_ymm_u32(spec_read_ymm_concrete(s_next.ymm, dst), k)
                == spec_ymm_u32(src_v, 0) by {
            assert((k * 4) % 4 == 0);
            assert((k * 4 + 1) % 4 == 1);
            assert((k * 4 + 2) % 4 == 2);
            assert((k * 4 + 3) % 4 == 3);
        }
    }
    s_next
}

/// Step `vpbroadcastw ymm, word ptr [addr]`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vpbroadcastw_mem(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src_mem: MemAddr,
    ea: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::Simd(
                    SimdInst::Vpbroadcast {
                        is_256: true,
                        elem: SimdElemWidth::W16,
                        dst,
                        src_is_mem: true,
                        src_reg: 0u8,
                        src_mem,
                    },
                ),
                inst_len,
            ),
        ),
        spec_eval_addr_concrete(s, src_mem, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_readable(s, ea, 2),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_u16(spec_read_ymm_concrete(s_next.ymm, dst), k)
                == spec_mem_u16(s.mem, ea, 0),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_next.ymm, dst), k)
                == spec_mem_i16(s.mem, ea, 0),
{
    let b0 = s.mem[ea];
    let b1 = s.mem[(ea + 1u64) as u64];
    let v = spec_pack_u64(b0, b1, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8);
    assert(s.mem_readable[ea]) by {
        assert(((ea as nat) + 0nat) as u64 == ea);
        assert(s.mem_readable[((ea as nat) + 0nat) as u64]);
    };
    assert(s.mem_readable[(ea + 1u64) as u64]) by {
        assert(((ea as nat) + 1nat) as u64 == (ea + 1u64) as u64);
        assert(s.mem_readable[((ea as nat) + 1nat) as u64]);
    };
    assert(spec_mem_range_ok(s.mem_readable, ea, Width::W16)) by {
        assert forall|k: int| 0 <= k < 2 implies #[trigger] s.mem_readable[(ea + k) as u64] by {
            assert(((ea as nat) + (k as nat)) as u64 == (ea + k) as u64);
        }
    };
    assert(spec_read_mem_concrete(s, ea, Width::W16) == Some(v)) by {
        reveal(spec_read_mem_concrete);
    };
    let bs = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
    let out = spec_eval_broadcast_concrete(SimdElemWidth::W16, true, bs);
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::Vpbroadcast {
        is_256: true,
        elem: SimdElemWidth::W16,
        dst,
        src_is_mem: true,
        src_reg: 0u8,
        src_mem,
    };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = SpecObs { mem_read: Some((ea, 2u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    assert(spec_extract_byte(v, 0) == b0 && spec_extract_byte(v, 1) == b1) by (bit_vector)
        requires
            v == spec_pack_u64(b0, b1, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8),
    ;
    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_u16(spec_read_ymm_concrete(s_next.ymm, dst), k)
            == spec_mem_u16(s.mem, ea, 0) by {
        assert((k * 2) % 2 == 0);
        assert((k * 2 + 1) % 2 == 1);
    }
    s_next
}

/// Step `vpbroadcastq ymm, qword ptr [addr]`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vpbroadcastq_mem(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src_mem: MemAddr,
    ea: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::Simd(
                    SimdInst::Vpbroadcast {
                        is_256: true,
                        elem: SimdElemWidth::Q64,
                        dst,
                        src_is_mem: true,
                        src_reg: 0u8,
                        src_mem,
                    },
                ),
                inst_len,
            ),
        ),
        spec_eval_addr_concrete(s, src_mem, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_range_readable(s, ea, 8),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        forall|k: int|
            0 <= k < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_next.ymm, dst), k)
                == spec_read_u64_mem(s.mem, ea),
{
    lemma_read_mem_concrete_w64(s, ea);
    let v = spec_read_u64_mem(s.mem, ea);
    let bs = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(v, i) } else { 0u8 });
    let out = spec_eval_broadcast_concrete(SimdElemWidth::Q64, true, bs);
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::Vpbroadcast {
        is_256: true,
        elem: SimdElemWidth::Q64,
        dst,
        src_is_mem: true,
        src_reg: 0u8,
        src_mem,
    };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = SpecObs { mem_read: Some((ea, 8u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    lemma_u64_byte_roundtrip(v);
    assert forall|k: int|
        0 <= k < 4 implies spec_ymm_u64(spec_read_ymm_concrete(s_next.ymm, dst), k) == v by {
        let y = spec_read_ymm_concrete(s_next.ymm, dst);
        assert(y[k * 8 + 0] == spec_extract_byte(v, 0));
        assert(y[k * 8 + 1] == spec_extract_byte(v, 1));
        assert(y[k * 8 + 2] == spec_extract_byte(v, 2));
        assert(y[k * 8 + 3] == spec_extract_byte(v, 3));
        assert(y[k * 8 + 4] == spec_extract_byte(v, 4));
        assert(y[k * 8 + 5] == spec_extract_byte(v, 5));
        assert(y[k * 8 + 6] == spec_extract_byte(v, 6));
        assert(y[k * 8 + 7] == spec_extract_byte(v, 7));
    }
    s_next
}

/// Step any reg-reg `SimdBin` (`vpxor`, `vpand`, `vpandn`, `vpor`, `vpaddw`, `vpsubw`, `vpmullw`, `vpmulhw`, `vpunpck*`).
#[verifier::spinoff_prover]
pub proof fn lemma_step_simd_bin_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    src2: u8,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        src1 < 16u8,
        src2 < 16u8,
        !(op == SimdAluOp::Vpermd && !is_256),
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::Simd(
                    SimdInst::SimdBin {
                        op,
                        is_256,
                        dst,
                        src1,
                        src2_is_mem: false,
                        src2_reg: src2,
                        src2_mem: spec_dummy_mem(),
                    },
                ),
                inst_len,
            ),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        spec_read_ymm_concrete(s_next.ymm, dst) =~= spec_zero_upper_32(
            spec_eval_simd_bin(
                op,
                spec_read_ymm_concrete(s.ymm, src1),
                spec_read_ymm_concrete(s.ymm, src2),
            ),
            is_256,
        ),
{
    let out = spec_zero_upper_32(
        spec_eval_simd_bin(
            op,
            spec_read_ymm_concrete(s.ymm, src1),
            spec_read_ymm_concrete(s.ymm, src2),
        ),
        is_256,
    );
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::SimdBin {
        op,
        is_256,
        dst,
        src1,
        src2_is_mem: false,
        src2_reg: src2,
        src2_mem: spec_dummy_mem(),
    };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = spec_obs_base(s.rip, fallthrough);
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    s_next
}

/// Step any reg-mem `SimdBin` (`vpxor ymm, ymm, [addr]`).
#[verifier::spinoff_prover]
pub proof fn lemma_step_simd_bin_rm(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    op: SimdAluOp,
    dst: u8,
    src1: u8,
    src2_mem: MemAddr,
    ea: u64,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        src1 < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::Simd(
                    SimdInst::SimdBin {
                        op,
                        is_256: true,
                        dst,
                        src1,
                        src2_is_mem: true,
                        src2_reg: 0u8,
                        src2_mem,
                    },
                ),
                inst_len,
            ),
        ),
        spec_eval_addr_concrete(s, src2_mem, s.rip.wrapping_add(inst_len as u64)) == Some(ea),
        spec_mem_bytes_readable(s.mem_readable, ea, 32),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        spec_read_ymm_concrete(s_next.ymm, dst) =~= spec_eval_simd_bin(
            op,
            spec_read_ymm_concrete(s.ymm, src1),
            Seq::new(32, |i: int| s.mem[((ea as int) + i) as u64]),
        ),
{
    let v = spec_read_vec_mem_concrete(s, ea, 32).unwrap();
    let v_eq = Seq::new(32, |i: int| s.mem[((ea as int) + i) as u64]);
    assert(v =~= v_eq);
    let out = spec_zero_upper_32(spec_eval_simd_bin(op, spec_read_ymm_concrete(s.ymm, src1), v), true);
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::SimdBin {
        op,
        is_256: true,
        dst,
        src1,
        src2_is_mem: true,
        src2_reg: 0u8,
        src2_mem,
    };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = SpecObs { mem_read: Some((ea, 32u8)), ..spec_obs_base(s.rip, fallthrough) };
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    assert(out =~= spec_eval_simd_bin(op, spec_read_ymm_concrete(s.ymm, src1), v));
    s_next
}

/// Step `SimdShiftImm` (`vpsraw`, `vpsrld`, `vpslld`, `vpsllq`, `vpsrlq`).
#[verifier::spinoff_prover]
pub proof fn lemma_step_simd_shift_imm(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    op: SimdShiftImmOp,
    dst: u8,
    src: u8,
    imm: u8,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        src < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Simd(SimdInst::SimdShiftImm { op, is_256: true, dst, src, imm }), inst_len),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        spec_read_ymm_concrete(s_next.ymm, dst) =~= spec_eval_simd_shift_imm(
            op,
            spec_read_ymm_concrete(s.ymm, src),
            imm,
        ),
{
    let out = spec_zero_upper_32(
        spec_eval_simd_shift_imm(op, spec_read_ymm_concrete(s.ymm, src), imm),
        true,
    );
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::SimdShiftImm { op, is_256: true, dst, src, imm };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = spec_obs_base(s.rip, fallthrough);
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    assert(out =~= spec_eval_simd_shift_imm(op, spec_read_ymm_concrete(s.ymm, src), imm));
    s_next
}

/// Step `vpshufd ymm, ymm, imm8`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vpshufd_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src_reg: u8,
    imm: u8,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        src_reg < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::Simd(
                    SimdInst::SimdShuffleImm {
                        op: SimdShuffleImmOp::Vpshufd,
                        is_256: true,
                        dst,
                        src_is_mem: false,
                        src_reg,
                        src_mem: spec_dummy_mem(),
                        imm,
                    },
                ),
                inst_len,
            ),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        spec_read_ymm_concrete(s_next.ymm, dst) =~= spec_eval_simd_shuffle_imm(
            SimdShuffleImmOp::Vpshufd,
            spec_read_ymm_concrete(s.ymm, src_reg),
            imm,
        ),
{
    let out = spec_zero_upper_32(
        spec_eval_simd_shuffle_imm(
            SimdShuffleImmOp::Vpshufd,
            spec_read_ymm_concrete(s.ymm, src_reg),
            imm,
        ),
        true,
    );
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::SimdShuffleImm {
        op: SimdShuffleImmOp::Vpshufd,
        is_256: true,
        dst,
        src_is_mem: false,
        src_reg,
        src_mem: spec_dummy_mem(),
        imm,
    };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = spec_obs_base(s.rip, fallthrough);
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    assert(out =~= spec_eval_simd_shuffle_imm(
        SimdShuffleImmOp::Vpshufd,
        spec_read_ymm_concrete(s.ymm, src_reg),
        imm,
    ));
    s_next
}

/// Step `vperm2i128 ymm, ymm, ymm, imm8`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vperm2i128_rr(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
    dst: u8,
    src1: u8,
    src2_reg: u8,
    imm: u8,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        dst < 16u8,
        src1 < 16u8,
        src2_reg < 16u8,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (
                X86Inst::Simd(
                    SimdInst::SimdBinImm {
                        op: SimdBinImmOp::Vperm2i128,
                        is_256: true,
                        dst,
                        src1,
                        src2_is_mem: false,
                        src2_reg,
                        src2_mem: spec_dummy_mem(),
                        imm,
                    },
                ),
                inst_len,
            ),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: u8|
            r < 16u8 && r != dst ==> #[trigger] spec_read_ymm_concrete(s_next.ymm, r)
                == spec_read_ymm_concrete(s.ymm, r),
        spec_read_ymm_concrete(s_next.ymm, dst) =~= spec_eval_simd_bin_imm(
            SimdBinImmOp::Vperm2i128,
            spec_read_ymm_concrete(s.ymm, src1),
            spec_read_ymm_concrete(s.ymm, src2_reg),
            imm,
        ),
{
    let out = spec_zero_upper_32(
        spec_eval_simd_bin_imm(
            SimdBinImmOp::Vperm2i128,
            spec_read_ymm_concrete(s.ymm, src1),
            spec_read_ymm_concrete(s.ymm, src2_reg),
            imm,
        ),
        true,
    );
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::SimdBinImm {
        op: SimdBinImmOp::Vperm2i128,
        is_256: true,
        dst,
        src1,
        src2_is_mem: false,
        src2_reg,
        src2_mem: spec_dummy_mem(),
        imm,
    };
    let s_next = SpecConcreteState {
        ymm: spec_write_ymm_concrete(s.ymm, dst, out),
        rip: fallthrough,
        ..s
    };
    let obs = spec_obs_base(s.rip, fallthrough);
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8|
        r < 16u8 && r != dst implies spec_read_ymm_concrete(s_next.ymm, r)
            == spec_read_ymm_concrete(s.ymm, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    }
    assert(out =~= spec_eval_simd_bin_imm(
        SimdBinImmOp::Vperm2i128,
        spec_read_ymm_concrete(s.ymm, src1),
        spec_read_ymm_concrete(s.ymm, src2_reg),
        imm,
    ));
    s_next
}

/// Step `vzeroupper`.
#[verifier::spinoff_prover]
pub proof fn lemma_step_vzeroupper(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    inst_len: usize,
) -> (s_next: SpecConcreteState)
    requires
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        s.ymm.len() == 512,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip) == Some(
            (X86Inst::Simd(SimdInst::Vzeroupper), inst_len),
        ),
    ensures
        spec_step_bytes(code, code_base, ext, s) == Some(s_next),
        s_next.regs == s.regs,
        s_next.mem == s.mem,
        s_next.flags == s.flags,
        spec_perms_eq(s, s_next),
        s_next.rip == s.rip.wrapping_add(inst_len as u64),
        s_next.ymm.len() == 512,
        forall|r: int, k: int|
            0 <= r < 16 && 0 <= k < 16 ==> #[trigger] s_next.ymm[r * 32 + k] == s.ymm[r * 32 + k],
        forall|r: int, k: int|
            0 <= r < 16 && 16 <= k < 32 ==> #[trigger] s_next.ymm[r * 32 + k] == 0u8,
{
    let fallthrough = s.rip.wrapping_add(inst_len as u64);
    let si = SimdInst::Vzeroupper;
    let s_next = SpecConcreteState { ymm: spec_vzeroupper_concrete(s.ymm), rip: fallthrough, ..s };
    let obs = spec_obs_base(s.rip, fallthrough);
    assert(eval_simd_inst_spec(si, inst_len as u64, s) == Some((s_next, obs))) by {
        reveal(eval_simd_inst_spec);
    };
    lemma_step_bytes_simd(code, code_base, ext, s, si, inst_len, s_next, obs);
    assert forall|r: int, k: int|
        0 <= r < 16 && 0 <= k < 16 implies #[trigger] s_next.ymm[r * 32 + k] == s.ymm[r * 32 + k] by {
        assert((r * 32 + k) % 32 == k);
    }
    assert forall|r: int, k: int|
        0 <= r < 16 && 16 <= k < 32 implies #[trigger] s_next.ymm[r * 32 + k] == 0u8 by {
        assert((r * 32 + k) % 32 == k);
    }
    s_next
}

// ============================================================================
// Lane-Level View Corollaries for `i16x16`, `u32x8`, `u64x4`
// ============================================================================

pub open spec fn spec_mulhw_i16(a: i16, b: i16) -> i16 {
    (((((a as i32) * (b as i32)) as i32) >> 16i32) & 0xffffi32) as u16 as i16
}

#[verifier::spinoff_prover]
pub proof fn lemma_ymm_i16_bin_op(op: SimdAluOp, a: Seq<u8>, b: Seq<u8>, lane: int)
    requires
        a.len() == 32,
        b.len() == 32,
        0 <= lane < 16,
    ensures
        op == SimdAluOp::Vpaddw ==> spec_ymm_i16(spec_eval_simd_bin(op, a, b), lane) == spec_ymm_i16(
            a,
            lane,
        ).wrapping_add(spec_ymm_i16(b, lane)),
        op == SimdAluOp::Vpsubw ==> spec_ymm_i16(spec_eval_simd_bin(op, a, b), lane) == spec_ymm_i16(
            a,
            lane,
        ).wrapping_sub(spec_ymm_i16(b, lane)),
        op == SimdAluOp::Vpmullw ==> spec_ymm_i16(spec_eval_simd_bin(op, a, b), lane)
            == spec_ymm_i16(a, lane).wrapping_mul(spec_ymm_i16(b, lane)),
        op == SimdAluOp::Vpmulhw ==> spec_ymm_i16(spec_eval_simd_bin(op, a, b), lane)
            == spec_mulhw_i16(spec_ymm_i16(a, lane), spec_ymm_i16(b, lane)),
        op == SimdAluOp::Vpand ==> spec_ymm_i16(spec_eval_simd_bin(op, a, b), lane) == (
            spec_ymm_i16(a, lane) & spec_ymm_i16(b, lane)
        ),
        op == SimdAluOp::Vpor ==> spec_ymm_i16(spec_eval_simd_bin(op, a, b), lane) == (
            spec_ymm_i16(a, lane) | spec_ymm_i16(b, lane)
        ),
{
    let out = spec_eval_simd_bin(op, a, b);
    let off = lane * 2;
    assert((off / 2) * 2 == off && off % 2 == 0);
    assert(((off + 1) / 2) * 2 == off && (off + 1) % 2 == 1);
    let xu = spec_get_u16_le(a, off);
    let yu = spec_get_u16_le(b, off);
    if op == SimdAluOp::Vpaddw {
        let p = xu.wrapping_add(yu);
        lemma_u16_byte_roundtrip(p);
        assert(xu.wrapping_add(yu) as i16 == (xu as i16).wrapping_add(yu as i16)) by (bit_vector);
    } else if op == SimdAluOp::Vpsubw {
        let p = xu.wrapping_sub(yu);
        lemma_u16_byte_roundtrip(p);
        assert(xu.wrapping_sub(yu) as i16 == (xu as i16).wrapping_sub(yu as i16)) by (bit_vector);
    } else if op == SimdAluOp::Vpmullw {
        let p = xu.wrapping_mul(yu);
        lemma_u16_byte_roundtrip(p);
        lemma_i16_wrapping_mul_as_u16(xu as i16, yu as i16);
        assert(((xu as i16) as u16) == xu && ((yu as i16) as u16) == yu) by (bit_vector);
        assert(((p as i16) as u16) == p) by (bit_vector);
        assert(p as i16 == (xu as i16).wrapping_mul(yu as i16)) by {
            let lhs = p as i16;
            let rhs = (xu as i16).wrapping_mul(yu as i16);
            assert((lhs as u16) == (rhs as u16));
            assert((lhs as u16) == (rhs as u16) ==> lhs == rhs) by (bit_vector);
        };
    } else if op == SimdAluOp::Vpmulhw {
        let hi = (((((xu as i16 as i32) * (yu as i16 as i32)) as i32) >> 16i32) & 0xffffi32) as u16;
        lemma_u16_byte_roundtrip(hi);
    } else if op == SimdAluOp::Vpand {
        let a0 = a[off];
        let a1 = a[off + 1];
        let b0 = b[off];
        let b1 = b[off + 1];
        assert((((a0 & b0) as u16) | (((a1 & b1) as u16) << 8u16)) as i16
            == (((a0 as u16) | ((a1 as u16) << 8u16)) as i16) & (
                ((b0 as u16) | ((b1 as u16) << 8u16)) as i16
            )) by (bit_vector);
    } else if op == SimdAluOp::Vpor {
        let a0 = a[off];
        let a1 = a[off + 1];
        let b0 = b[off];
        let b1 = b[off + 1];
        assert((((a0 | b0) as u16) | (((a1 | b1) as u16) << 8u16)) as i16
            == (((a0 as u16) | ((a1 as u16) << 8u16)) as i16) | (
                ((b0 as u16) | ((b1 as u16) << 8u16)) as i16
            )) by (bit_vector);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_ymm_i16_vpsraw(a: Seq<u8>, imm: u8, lane: int)
    requires
        a.len() == 32,
        0 <= lane < 16,
        imm < 16u8,
    ensures
        spec_ymm_i16(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsraw, a, imm), lane)
            == (spec_ymm_i16(a, lane) >> (imm as i16)),
{
    let off = lane * 2;
    assert((off / 2) * 2 == off && off % 2 == 0);
    assert(((off + 1) / 2) * 2 == off && (off + 1) % 2 == 1);
    let sh: u16 = if imm >= 16u8 { 15u16 } else { imm as u16 };
    assert(sh == imm as u16);
    let raw: u16 = spec_get_u16_le(a, off);
    let v = ((raw as i16) >> (sh as i16)) as u16;
    lemma_u16_byte_roundtrip(v);
    let out = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsraw, a, imm);
    assert(out[off] == spec_u16_byte(v, 0) && out[off + 1] == spec_u16_byte(v, 1));
    assert(spec_get_u16_le(out, off) == v);
    assert((v as i16) == ((raw as i16) >> (imm as i16))) by (bit_vector)
        requires
            imm < 16u8,
            v == (((raw as i16) >> (imm as i16)) as u16),
    ;
}

#[verifier::spinoff_prover]
pub proof fn lemma_ymm_u64_bin_op(op: SimdAluOp, a: Seq<u8>, b: Seq<u8>, lane: int)
    requires
        a.len() == 32,
        b.len() == 32,
        0 <= lane < 4,
    ensures
        op == SimdAluOp::Vpxor ==> spec_ymm_u64(spec_eval_simd_bin(op, a, b), lane) == (
            spec_ymm_u64(a, lane) ^ spec_ymm_u64(b, lane)
        ),
        op == SimdAluOp::Vpor ==> spec_ymm_u64(spec_eval_simd_bin(op, a, b), lane) == (
            spec_ymm_u64(a, lane) | spec_ymm_u64(b, lane)
        ),
        op == SimdAluOp::Vpandn ==> spec_ymm_u64(spec_eval_simd_bin(op, a, b), lane) == (
            !spec_ymm_u64(a, lane) & spec_ymm_u64(b, lane)
        ),
{
    let off = lane * 8;
    let a0 = a[off];
    let a1 = a[off + 1];
    let a2 = a[off + 2];
    let a3 = a[off + 3];
    let a4 = a[off + 4];
    let a5 = a[off + 5];
    let a6 = a[off + 6];
    let a7 = a[off + 7];
    let b0 = b[off];
    let b1 = b[off + 1];
    let b2 = b[off + 2];
    let b3 = b[off + 3];
    let b4 = b[off + 4];
    let b5 = b[off + 5];
    let b6 = b[off + 6];
    let b7 = b[off + 7];
    if op == SimdAluOp::Vpxor {
        assert(spec_pack_u64(a0 ^ b0, a1 ^ b1, a2 ^ b2, a3 ^ b3, a4 ^ b4, a5 ^ b5, a6 ^ b6, a7 ^ b7)
            == (spec_pack_u64(a0, a1, a2, a3, a4, a5, a6, a7)
                ^ spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7))) by (bit_vector);
    } else if op == SimdAluOp::Vpor {
        assert(spec_pack_u64(a0 | b0, a1 | b1, a2 | b2, a3 | b3, a4 | b4, a5 | b5, a6 | b6, a7 | b7)
            == (spec_pack_u64(a0, a1, a2, a3, a4, a5, a6, a7)
                | spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7))) by (bit_vector);
    } else if op == SimdAluOp::Vpandn {
        assert(spec_pack_u64(
            (!a0) & b0,
            (!a1) & b1,
            (!a2) & b2,
            (!a3) & b3,
            (!a4) & b4,
            (!a5) & b5,
            (!a6) & b6,
            (!a7) & b7,
        ) == ((!spec_pack_u64(a0, a1, a2, a3, a4, a5, a6, a7))
            & spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7))) by (bit_vector);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_ymm_u64_shift_imm(op: SimdShiftImmOp, a: Seq<u8>, imm: u8, lane: int)
    requires
        a.len() == 32,
        0 <= lane < 4,
        imm < 64u8,
    ensures
        op == SimdShiftImmOp::Vpsllq ==> spec_ymm_u64(spec_eval_simd_shift_imm(op, a, imm), lane)
            == ((spec_ymm_u64(a, lane) << (imm as u64)) as u64),
        op == SimdShiftImmOp::Vpsrlq ==> spec_ymm_u64(spec_eval_simd_shift_imm(op, a, imm), lane)
            == (spec_ymm_u64(a, lane) >> (imm as u64)),
{
    let off = lane * 8;
    assert((off / 8) * 8 == off && off % 8 == 0);
    assert(((off + 1) / 8) * 8 == off && (off + 1) % 8 == 1);
    assert(((off + 2) / 8) * 8 == off && (off + 2) % 8 == 2);
    assert(((off + 3) / 8) * 8 == off && (off + 3) % 8 == 3);
    assert(((off + 4) / 8) * 8 == off && (off + 4) % 8 == 4);
    assert(((off + 5) / 8) * 8 == off && (off + 5) % 8 == 5);
    assert(((off + 6) / 8) * 8 == off && (off + 6) % 8 == 6);
    assert(((off + 7) / 8) * 8 == off && (off + 7) % 8 == 7);
    if op == SimdShiftImmOp::Vpsllq {
        let v = (spec_get_u64_le(a, off) << (imm as u64)) as u64;
        lemma_u64_byte_roundtrip(v);
    } else if op == SimdShiftImmOp::Vpsrlq {
        let v = spec_get_u64_le(a, off) >> (imm as u64);
        lemma_u64_byte_roundtrip(v);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_ymm_u32_pack_unpack(a: Seq<u8>, b: Seq<u8>, lane: int)
    requires
        a.len() == 32,
        b.len() == 32,
        0 <= lane < 8,
    ensures
        spec_ymm_u16(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, a, 16u8), lane * 2)
            == spec_ymm_u16(a, lane * 2 + 1),
        spec_ymm_u16(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, a, 16u8), lane * 2 + 1)
            == 0u16,
        spec_ymm_u16(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, b, 16u8), lane * 2) == 0u16,
        spec_ymm_u16(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, b, 16u8), lane * 2 + 1)
            == spec_ymm_u16(b, lane * 2),
{
    let off = lane * 4;
    assert((off / 4) * 4 == off && off % 4 == 0);
    assert(((off + 1) / 4) * 4 == off && (off + 1) % 4 == 1);
    assert(((off + 2) / 4) * 4 == off && (off + 2) % 4 == 2);
    assert(((off + 3) / 4) * 4 == off && (off + 3) % 4 == 3);
    let a0 = a[off];
    let a1 = a[off + 1];
    let a2 = a[off + 2];
    let a3 = a[off + 3];
    let b0 = b[off];
    let b1 = b[off + 1];
    let b2 = b[off + 2];
    let b3 = b[off + 3];
    let au = spec_get_u32_le(a, off);
    let bu = spec_get_u32_le(b, off);
    let r = au >> 16u32;
    let l = (bu << 16u32) as u32;
    lemma_u32_byte_roundtrip(r);
    lemma_u32_byte_roundtrip(l);
    assert(((spec_u32_byte(r, 0) as u16) | ((spec_u32_byte(r, 1) as u16) << 8u16))
        == ((a2 as u16) | ((a3 as u16) << 8u16))) by (bit_vector)
        requires
            au == (a0 as u32) | ((a1 as u32) << 8u32) | ((a2 as u32) << 16u32)
                | ((a3 as u32) << 24u32),
            r == (au >> 16u32),
    ;
    assert(((spec_u32_byte(r, 2) as u16) | ((spec_u32_byte(r, 3) as u16) << 8u16)) == 0u16)
        by (bit_vector)
        requires
            r == (au >> 16u32),
    ;
    assert(((spec_u32_byte(l, 0) as u16) | ((spec_u32_byte(l, 1) as u16) << 8u16)) == 0u16)
        by (bit_vector)
        requires
            l == (bu << 16u32),
    ;
    assert(((spec_u32_byte(l, 2) as u16) | ((spec_u32_byte(l, 3) as u16) << 8u16))
        == ((b0 as u16) | ((b1 as u16) << 8u16))) by (bit_vector)
        requires
            bu == (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32)
                | ((b3 as u32) << 24u32),
            l == (bu << 16u32),
    ;
}

// ============================================================================
// ML-KEM-768 Signed `i16` Montgomery, Barrett & Canonicalization Math
// ============================================================================

/// Exact signed `i16` Montgomery multiplication with `q = 3329`, `qinv = -3327` (`62209u16`).
pub open spec fn spec_mont_i16(a: i16, b: i16) -> i16 {
    let lo = a.wrapping_mul(b);
    let hi = spec_mulhw_i16(a, b);
    let t = lo.wrapping_mul(-3327i16);
    let u = spec_mulhw_i16(t, 3329i16);
    hi.wrapping_sub(u)
}

/// Exact signed `i16` Barrett reduction with `v = 20159`, `q = 3329`.
pub open spec fn spec_barrett_i16(a: i16) -> i16 {
    let t = spec_mulhw_i16(a, 20159i16);
    let v = (t.wrapping_add(512i16)) >> 10i16;
    a.wrapping_sub(v.wrapping_mul(3329i16))
}

/// Branchless conditional add of `q = 3329` when negative: `a + ((a >> 15) & 3329)`.
pub open spec fn spec_caddq_i16(a: i16) -> i16 {
    a.wrapping_add((a >> 15i16) & 3329i16)
}

/// Pure `i16` <-> `u16` cast identity: `x as u16 == x + (if x < 0 { 65536 } else { 0 })`.
#[verifier::spinoff_prover]
proof fn lemma_i16_as_u16_int(x: i16)
    ensures
        (x as u16 as int) == (x as int) + (if x < 0i16 { 65536int } else { 0int }),
{
    assert(x >= 0i16 ==> (x as u16 as i32) == (x as i32)) by (bit_vector);
    assert(x < 0i16 ==> (x as u16 as i32) == (x as i32) + 65536i32) by (bit_vector);
}

/// Pure `i16` wrapping multiply agrees with `u16` wrapping multiply on low 16 bits.
#[verifier::spinoff_prover]
pub proof fn lemma_i16_wrapping_mul_as_u16(a: i16, b: i16)
    ensures
        a.wrapping_mul(b) as u16 == (a as u16).wrapping_mul(b as u16),
        (a.wrapping_mul(b) as u16 as int) == ((a as int) * (b as int)) % 65536,
{
    lemma_i16_as_u16_int(a);
    lemma_i16_as_u16_int(b);
    let au = a as u16 as int;
    let bu = b as u16 as int;
    let qa: int = if a < 0i16 { 1 } else { 0 };
    let qb: int = if b < 0i16 { 1 } else { 0 };
    if a < 0i16 {
        if b < 0i16 {
            assert(qa == 1 && qb == 1);
            assert(au * bu - (a as int) * (b as int) == ((b as int) + (a as int) + 65536) * 65536) by (nonlinear_arith)
                requires au == (a as int) + 65536, bu == (b as int) + 65536;
        } else {
            assert(qa == 1 && qb == 0);
            assert(au * bu - (a as int) * (b as int) == (b as int) * 65536) by (nonlinear_arith)
                requires au == (a as int) + 65536, bu == (b as int);
        }
    } else {
        if b < 0i16 {
            assert(qa == 0 && qb == 1);
            assert(au * bu - (a as int) * (b as int) == (a as int) * 65536) by (nonlinear_arith)
                requires au == (a as int), bu == (b as int) + 65536;
        } else {
            assert(qa == 0 && qb == 0);
            assert(au * bu - (a as int) * (b as int) == 0);
        }
    }
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        qa * (b as int) + qb * (a as int) + qa * qb * 65536,
        (a as int) * (b as int),
        65536,
    );
    let p = (a as int) * (b as int);
    assert(((a as u16).wrapping_mul(b as u16) as int) == p % 65536);
    lemma_i16_as_u16_int(a.wrapping_mul(b));
    assert((a.wrapping_mul(b) as int) == ((p + 32768) % 65536) - 32768);
    let q_p = (p + 32768) / 65536;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p + 32768, 65536);
    let m = (a.wrapping_mul(b) as int);
    assert(m - p == (-(q_p)) * 65536);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-(q_p), p, 65536);
    assert(m % 65536 == p % 65536);
    assert((a.wrapping_mul(b) as u16 as int) % 65536 == p % 65536) by {
        let qm: int = if a.wrapping_mul(b) < 0i16 { 1 } else { 0 };
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(qm, m, 65536);
    };
    vstd::arithmetic::div_mod::lemma_small_mod((a.wrapping_mul(b) as u16) as nat, 65536);
}

/// Helper: exact signed integer arithmetic identity for `spec_mulhw_i16`.
#[verifier::spinoff_prover]
pub proof fn lemma_mulhw_i16_eq_div(a: i16, b: i16)
    ensures
        spec_mulhw_i16(a, b) as int == ((a as int) * (b as int)) / 65536 - (
            if (a as int) * (b as int) < 0 && ((a as int) * (b as int)) % 65536 != 0 {
                0int
            } else {
                0int
            }
        ),
        (a as int) * (b as int) == (spec_mulhw_i16(a, b) as int) * 65536 + (a.wrapping_mul(b) as u16 as int),
{
    let prod: i32 = ((a as i32) * (b as i32)) as i32;
    let hi_u: u16 = ((prod >> 16i32) & 0xffffi32) as u16;
    let lo_u: u16 = (prod & 0xffffi32) as u16;
    assert(prod as int == (a as int) * (b as int)) by (nonlinear_arith)
        requires
            -32768 <= a as int && a as int <= 32767,
            -32768 <= b as int && b as int <= 32767,
            prod == ((a as i32) * (b as i32)) as i32,
    ;
    assert(prod as int == (hi_u as i16 as int) * 65536 + (lo_u as int)) by (bit_vector)
        requires
            hi_u == (((prod >> 16i32) & 0xffffi32) as u16),
            lo_u == ((prod & 0xffffi32) as u16),
    ;
    assert(lo_u as int == ((prod as int) % 65536)) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            prod as int,
            65536,
            hi_u as i16 as int,
            lo_u as int,
        );
    };
    lemma_i16_wrapping_mul_as_u16(a, b);
    assert(a.wrapping_mul(b) as u16 == lo_u);
    let r = lo_u as int;
    let q = hi_u as i16 as int;
    assert(0 <= r < 65536);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((a as int) * (b as int), 65536, q, r);
}

/// Exact congruence & bound theorem for `spec_mont_i16`.
#[verifier::spinoff_prover]
pub proof fn lemma_mont_i16_math(a: i16, b: i16)
    requires
        -3328 <= a as int && a as int <= 3328,
        -3328 <= b as int && b as int <= 3328,
    ensures
        ((spec_mont_i16(a, b) as int) * 65536) % 3329 == ((a as int) * (b as int)) % 3329,
        -1900 <= spec_mont_i16(a, b) as int && spec_mont_i16(a, b) as int <= 1900,
{
    let lo = a.wrapping_mul(b);
    let hi = spec_mulhw_i16(a, b);
    let t = lo.wrapping_mul(-3327i16);
    let u = spec_mulhw_i16(t, 3329i16);
    lemma_mulhw_i16_eq_div(a, b);
    lemma_mulhw_i16_eq_div(t, 3329i16);
    assert((lo as u16 as int) == (t.wrapping_mul(3329i16) as u16 as int)) by {
        let lo_u = lo as u16;
        let t_u = t as u16;
        lemma_i16_wrapping_mul_as_u16(lo, -3327i16);
        assert((-3327i16) as u16 == 62209u16) by (bit_vector);
        assert(t_u == lo_u.wrapping_mul(62209u16));
        let q1 = ((lo_u as int) * 62209) / 65536;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((lo_u as int) * 62209, 65536);
        assert(t_u as int == (lo_u as int) * 62209 - q1 * 65536);
        assert((t_u as int) * 3329 - (lo_u as int) == (3160 * (lo_u as int) - q1 * 3329) * 65536)
            by (nonlinear_arith)
            requires
                t_u as int == (lo_u as int) * 62209 - q1 * 65536,
        ;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            3160 * (lo_u as int) - q1 * 3329,
            lo_u as int,
            65536,
        );
        lemma_i16_wrapping_mul_as_u16(t, 3329i16);
        assert((3329i16) as u16 == 3329u16) by (bit_vector);
        vstd::arithmetic::div_mod::lemma_small_mod(lo_u as nat, 65536);
    };
    let ab = (a as int) * (b as int);
    let tq = (t as int) * 3329;
    let diff = (hi as int) - (u as int);
    assert(diff * 65536 == ab - tq) by (nonlinear_arith)
        requires
            ab == (hi as int) * 65536 + (lo as u16 as int),
            tq == (u as int) * 65536 + (t.wrapping_mul(3329i16) as u16 as int),
            (lo as u16 as int) == (t.wrapping_mul(3329i16) as u16 as int),
            diff == (hi as int) - (u as int),
    ;
    assert(-3328 * 3328 <= ab && ab <= 3328 * 3328) by (nonlinear_arith)
        requires
            -3328 <= a as int && a as int <= 3328,
            -3328 <= b as int && b as int <= 3328,
            ab == (a as int) * (b as int),
    ;
    assert(-1900 <= diff && diff <= 1900);
    assert(hi.wrapping_sub(u) as int == diff);
    assert(diff * 65536 == ab + (-(t as int)) * 3329) by (nonlinear_arith)
        requires
            diff * 65536 == ab - (t as int) * 3329,
    ;
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(ab, 3329);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-(t as int), ab, 3329);
}

/// Exact congruence & bound theorem for `spec_barrett_i16` over ALL `i16`.
#[verifier::spinoff_prover]
pub proof fn lemma_barrett_i16_math(a: i16)
    ensures
        (spec_barrett_i16(a) as int) % 3329 == (a as int) % 3329,
        -1664 <= spec_barrett_i16(a) as int && spec_barrett_i16(a) as int <= 1664,
{
    let t = spec_mulhw_i16(a, 20159i16);
    let t_add = t.wrapping_add(512i16);
    let v = t_add >> 10i16;
    let res = a.wrapping_sub(v.wrapping_mul(3329i16));
    lemma_mulhw_i16_eq_div(a, 20159i16);
    let ai = a as int;
    let ti = t as int;
    let r1 = a.wrapping_mul(20159i16) as u16 as int;
    assert(-10080 <= ti && ti <= 10079);
    assert(t_add as int == ti + 512);
    let vi = v as int;
    let rem_i16 = t_add & 1023i16;
    assert(t_add == v.wrapping_mul(1024i16).wrapping_add(rem_i16)
        && 0i16 <= rem_i16 && rem_i16 < 1024i16) by (bit_vector)
        requires
            -10080i16 <= t_add && t_add <= 10591i16,
            v == (t_add >> 10i16),
            rem_i16 == (t_add & 1023i16),
    ;
    let rem_bv = rem_i16 as int;
    assert(-10i16 <= v && v <= 10i16) by (bit_vector)
        requires
            -10080i16 <= t_add && t_add <= 10591i16,
            v == (t_add >> 10i16),
    ;
    assert(v.wrapping_mul(1024i16).wrapping_add(rem_i16) as int == vi * 1024 + rem_bv);
    let r2 = (ti + 512) - vi * 1024;
    assert(vi == (ti + 512) / 1024 && 0 <= r2 && r2 < 1024) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(ti + 512, 1024, vi, rem_bv);
    };
    assert(-10 <= vi && vi <= 10);
    let d = ai - vi * 3329;
    // Pure linear identity: `20159 * 3329 == 67108864 + 447`, so
    // `20159 * (ai - vi * 3329) == r1 + r2 * 65536 - 447 * vi - 33554432`.
    assert(20159 * d == r1 + r2 * 65536 - 447 * vi - 33554432);
    assert(-1664 <= d && d <= 1664);
    assert(res as int == d) by {
        assert((v.wrapping_mul(3329i16) as int) == (vi * 3329 + 32768) % 65536 - 32768);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(vi * 3329 + 32768, 65536);
        assert((vi * 3329 - (v.wrapping_mul(3329i16) as int)) % 65536 == 0);
        assert((d - (res as int)) % 65536 == 0);
    };
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-vi, ai, 3329);
}

/// Exact canonicalization theorem for `spec_caddq_i16`.
#[verifier::spinoff_prover]
pub proof fn lemma_caddq_i16_math(a: i16)
    requires
        -3329 <= a as int && a as int <= 3328,
    ensures
        0 <= (spec_caddq_i16(a) as int) && (spec_caddq_i16(a) as int) < 3329,
        spec_caddq_i16(a) as int == (a as int) % 3329,
{
    let r = spec_caddq_i16(a);
    assert((a < 0i16 ==> r as int == (a as int) + 3329) && (a >= 0i16 ==> r as int == a as int))
        by (bit_vector)
        requires
            -3329i16 <= a && a <= 3328i16,
            r == a.wrapping_add((a >> 15i16) & 3329i16),
    ;
    if a < 0i16 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(a as int, 3329, -1, (a as int) + 3329);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod(a as nat, 3329);
    }
}

/// Combined `caddq(barrett(a))` matches canonical `a % 3329` as `u16`.
#[verifier::spinoff_prover]
pub proof fn lemma_caddq_barrett_canon(a: i16, target: u16)
    requires
        target < 3329u16,
        (a as int) % 3329 == target as int,
    ensures
        spec_caddq_i16(spec_barrett_i16(a)) as u16 == target,
{
    let b = spec_barrett_i16(a);
    lemma_barrett_i16_math(a);
    lemma_caddq_i16_math(b);
}

/// Combined `caddq(a + b - 3329)` matches `(a + b) % 3329` for canonical `a, b`.
#[verifier::spinoff_prover]
pub proof fn lemma_caddq_add_canon(a: u16, b: u16)
    requires
        a < 3329u16,
        b < 3329u16,
    ensures
        spec_caddq_i16(((a as i16).wrapping_add(b as i16)).wrapping_sub(3329i16)) as u16
            == ((a as int + b as int) % 3329) as u16,
{
    let d = ((a as i16).wrapping_add(b as i16)).wrapping_sub(3329i16);
    assert(d as int == (a as int) + (b as int) - 3329);
    lemma_caddq_i16_math(d);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-1, (a as int) + (b as int), 3329);
}

/// Scaling by `512` in Montgomery domain equals `* 3303 mod 3329` (`128^-1`).
#[verifier::spinoff_prover]
pub proof fn lemma_mont_512_caddq_canon(a: i16, target: u16)
    requires
        -3328 <= a as int && a as int <= 3328,
        target < 3329u16,
        (a as int) % 3329 == target as int,
    ensures
        spec_caddq_i16(spec_mont_i16(a, 512i16)) as u16 == ((target as int * 3303) % 3329) as u16,
{
    let m = spec_mont_i16(a, 512i16);
    lemma_mont_i16_math(a, 512i16);
    lemma_caddq_i16_math(m);
    let mi = m as int;
    let ai = a as int;
    let ti = target as int;
    // `(m * 65536) % 3329 == (a * 512) % 3329`, multiply both sides by `3303` (`128 * 3303 ≡ 1 mod 3329`, `512 * 3303 ≡ 4`, `65536 = 128 * 512`)!
    // Even simpler: `65536 * 3303 == 512 * (128 * 3303) == 512 * (1 + 127 * 3329)`!
    // Wait: `128 * 3303 = 422784 = 127 * 3329 + 1`!
    // So `m ≡ m * (128 * 3303) ≡ (m * 65536) * 3303 / 512` — better:
    // `512 * (m - a * 3303) ≡ 512 * m - a * (512 * 3303) ≡ 512 * m - 4 * a`?
    // Wait: `65536 = 128 * 512`, so `128 * (m * 65536) ≡ m * 65536 * 128`, and `gcd(65536, 3329) == 1`!
    // Check: `m * 65536 ≡ a * 512 ≡ (a * 3303) * 65536 (mod 3329)` because `3303 * 65536 = 3303 * 128 * 512 = (127 * 3329 + 1) * 512 ≡ 512 (mod 3329)`!
    // Now multiply by `inv(65536) = 169` (`65536 * 169 = 11075584 = 3327 * 3329 + 1`)!
    let k = (mi * 65536 - ai * 512) / 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(mi * 65536 - ai * 512, 3329);
    assert((mi * 65536 - ai * 512) % 3329 == 0) by {
        vstd::arithmetic::div_mod::lemma_sub_mod_noop(mi * 65536, ai * 512, 3329);
    };
    let q_at = (ai - ti) / 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ai - ti, 3329);
    assert((ai - ti) % 3329 == 0) by {
        vstd::arithmetic::div_mod::lemma_sub_mod_noop(ai, ti, 3329);
        vstd::arithmetic::div_mod::lemma_small_mod(ti as nat, 3329);
    };
    assert(ai - ti == 3329 * q_at);
    // `169 * 65536 == 3327 * 3329 + 1` and `169 * 512 == 25 * 3329 + 3303`.
    assert(mi - ti * 3303 == (169 * k - 3327 * mi + 25 * ai + 3303 * q_at) * 3329)
        by (nonlinear_arith)
        requires
            mi * 65536 - ai * 512 == 3329 * k,
            ai - ti == 3329 * q_at,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        169 * k - 3327 * mi + 25 * ai + 3303 * q_at,
        ti * 3303,
        3329,
    );
}

/// Congruence helper: Montgomery multiply of `a` with a centered twiddle `z_m` matching `z * R mod q`.
#[verifier::spinoff_prover]
pub proof fn lemma_mont_mul_twiddle_congr(a: i16, z_m: i16, a_mod: int, z_mod: int)
    requires
        -3328 <= a as int && a as int <= 3328,
        -1664 <= z_m as int && z_m as int <= 1664,
        (a as int) % 3329 == a_mod % 3329,
        (z_m as int) % 3329 == (z_mod * 65536) % 3329,
    ensures
        (spec_mont_i16(a, z_m) as int) % 3329 == (a_mod * z_mod) % 3329,
        -1900 <= spec_mont_i16(a, z_m) as int && spec_mont_i16(a, z_m) as int <= 1900,
{
    let m = spec_mont_i16(a, z_m);
    lemma_mont_i16_math(a, z_m);
    let mi = m as int;
    let ai = a as int;
    let zm = z_m as int;
    assert((ai * zm) % 3329 == (a_mod * (z_mod * 65536)) % 3329) by {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(ai, zm, 3329);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(a_mod, z_mod * 65536, 3329);
    };
    let lhs = mi * 65536;
    let rhs = a_mod * z_mod * 65536;
    assert(lhs % 3329 == rhs % 3329) by {
        assert(a_mod * (z_mod * 65536) == rhs) by (nonlinear_arith)
            requires
                rhs == a_mod * z_mod * 65536,
        ;
    };
    let k = (lhs - rhs) / 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(lhs - rhs, 3329);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(lhs, rhs, 3329);
    assert(lhs - rhs == 3329 * k);
    let diff = mi - a_mod * z_mod;
    assert(diff == (169 * k - 3327 * diff) * 3329) by (nonlinear_arith)
        requires
            diff * 65536 == 3329 * k,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        169 * k - 3327 * diff,
        a_mod * z_mod,
        3329,
    );
}

/// Congruence helper: Montgomery multiply of `a * b` followed by `R^2` (`1353`) equals `a * b mod q`.
#[verifier::spinoff_prover]
pub proof fn lemma_mont_mul_r2_congr(a: i16, b: i16)
    requires
        -3328 <= a as int && a as int <= 3328,
        -3328 <= b as int && b as int <= 3328,
    ensures
        (spec_mont_i16(spec_mont_i16(a, b), 1353i16) as int) % 3329 == ((a as int) * (b as int))
            % 3329,
        -1900 <= spec_mont_i16(spec_mont_i16(a, b), 1353i16) as int
            && spec_mont_i16(spec_mont_i16(a, b), 1353i16) as int <= 1900,
{
    let ab = spec_mont_i16(a, b);
    lemma_mont_i16_math(a, b);
    // `ab * 65536 ≡ a * b (mod 3329)`
    let r = spec_mont_i16(ab, 1353i16);
    lemma_mont_i16_math(ab, 1353i16);
    // `r * 65536 ≡ ab * 1353 ≡ ab * 65536^2 ≡ (a * b) * 65536 (mod 3329)`
    let k1 = ((ab as int) * 65536 - (a as int) * (b as int)) / 3329;
    let k2 = ((r as int) * 65536 - (ab as int) * 1353) / 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
        (ab as int) * 65536 - (a as int) * (b as int),
        3329,
    );
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(
        (ab as int) * 65536,
        (a as int) * (b as int),
        3329,
    );
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
        (r as int) * 65536 - (ab as int) * 1353,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_sub_mod_noop((r as int) * 65536, (ab as int) * 1353, 3329);
    // Note `65536 * 65536 - 1353 == 1290167 * 3329`.
    let d = (r as int) - (a as int) * (b as int);
    assert(d * 65536 == 3329 * (k2 + 65536 * k1 - 1290167 * (ab as int))) by (nonlinear_arith)
        requires
            (ab as int) * 65536 - (a as int) * (b as int) == 3329 * k1,
            (r as int) * 65536 - (ab as int) * 1353 == 3329 * k2,
            d == (r as int) - (a as int) * (b as int),
    ;
    let kk = k2 + 65536 * k1 - 1290167 * (ab as int);
    assert(d == (169 * kk - 3327 * d) * 3329) by (nonlinear_arith)
        requires
            d * 65536 == 3329 * kk,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        169 * kk - 3327 * d,
        (a as int) * (b as int),
        3329,
    );
}

/// Congruence helper: `mont(mont(a, b), gamma_r2)` equals `a * b * gamma mod 3329`.
#[verifier::spinoff_prover]
pub proof fn lemma_mont_mul_gamma_r2_congr(a: i16, b: i16, g_r2: i16, gamma: int)
    requires
        -3328 <= a as int && a as int <= 3328,
        -3328 <= b as int && b as int <= 3328,
        -1664 <= g_r2 as int && g_r2 as int <= 1664,
        (g_r2 as int) % 3329 == (gamma * 1353) % 3329,
    ensures
        (spec_mont_i16(spec_mont_i16(a, b), g_r2) as int) % 3329
            == ((a as int) * (b as int) * gamma) % 3329,
        -1900 <= spec_mont_i16(spec_mont_i16(a, b), g_r2) as int
            && spec_mont_i16(spec_mont_i16(a, b), g_r2) as int <= 1900,
{
    let ab = spec_mont_i16(a, b);
    lemma_mont_i16_math(a, b);
    let r = spec_mont_i16(ab, g_r2);
    lemma_mont_i16_math(ab, g_r2);
    let k1 = ((ab as int) * 65536 - (a as int) * (b as int)) / 3329;
    let k2 = ((r as int) * 65536 - (ab as int) * (g_r2 as int)) / 3329;
    let k3 = ((g_r2 as int) - gamma * 1353) / 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
        (ab as int) * 65536 - (a as int) * (b as int),
        3329,
    );
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(
        (ab as int) * 65536,
        (a as int) * (b as int),
        3329,
    );
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
        (r as int) * 65536 - (ab as int) * (g_r2 as int),
        3329,
    );
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(
        (r as int) * 65536,
        (ab as int) * (g_r2 as int),
        3329,
    );
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod((g_r2 as int) - gamma * 1353, 3329);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(g_r2 as int, gamma * 1353, 3329);
    let d = (r as int) - (a as int) * (b as int) * gamma;
    let kk = k2 + (ab as int) * k3 + 65536 * gamma * k1 - 1290167 * (ab as int) * gamma;
    assert(d * 65536 == 3329 * kk) by (nonlinear_arith)
        requires
            (ab as int) * 65536 - (a as int) * (b as int) == 3329 * k1,
            (r as int) * 65536 - (ab as int) * (g_r2 as int) == 3329 * k2,
            (g_r2 as int) - gamma * 1353 == 3329 * k3,
            d == (r as int) - (a as int) * (b as int) * gamma,
            kk == k2 + (ab as int) * k3 + 65536 * gamma * k1 - 1290167 * (ab as int) * gamma,
    ;
    assert(d == (169 * kk - 3327 * d) * 3329) by (nonlinear_arith)
        requires
            d * 65536 == 3329 * kk,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        169 * kk - 3327 * d,
        (a as int) * (b as int) * gamma,
        3329,
    );
}

// ============================================================================
pub const ZETAS_MONT_HS: [i16; 128] = [
    -1044, -758, -359, -1517, 1493, 1422, 287, 202, -171, 622, 1577, 182, 962, -1202, -1474, 1468,
    573, -1325, 264, 383, -829, 1458, -1602, -130, -681, 1017, 732, 608, -1542, 411, -205, -1571,
    1223, 652, -552, 1015, -1293, 1491, -282, -1544, 516, -8, -320, -666, -1618, -1162, 126, 1469,
    -853, -90, -271, 830, 107, -1421, -247, -951, -398, 961, -1508, -725, 448, -1065, 677, -1275,
    -1103, 430, 555, 843, -1251, 871, 1550, 105, 422, 587, 177, -235, -291, -460, 1574, 1653, -246,
    778, 1159, -147, -777, 1483, -602, 1119, -1590, 644, -872, 349, 418, 329, -156, -75, 817, 1097,
    603, 610, 1322, -1285, -1465, 384, -1215, -136, 1218, -1335, -874, 220, -1187, -1659, -1185,
    -1530, -1278, 794, -1510, -854, -870, 478, -108, -308, 996, 991, 958, -1460, 1522, 1628,
];
pub const ZETAS_NTT_L4_HS: [i16; 128] = [
    573, 573, 573, 573, 573, 573, 573, 573, -1325, -1325, -1325, -1325, -1325, -1325, -1325, -1325,
    264, 264, 264, 264, 264, 264, 264, 264, 383, 383, 383, 383, 383, 383, 383, 383, -829, -829,
    -829, -829, -829, -829, -829, -829, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, -1602,
    -1602, -1602, -1602, -1602, -1602, -1602, -1602, -130, -130, -130, -130, -130, -130, -130,
    -130, -681, -681, -681, -681, -681, -681, -681, -681, 1017, 1017, 1017, 1017, 1017, 1017, 1017,
    1017, 732, 732, 732, 732, 732, 732, 732, 732, 608, 608, 608, 608, 608, 608, 608, 608, -1542,
    -1542, -1542, -1542, -1542, -1542, -1542, -1542, 411, 411, 411, 411, 411, 411, 411, 411, -205,
    -205, -205, -205, -205, -205, -205, -205, -1571, -1571, -1571, -1571, -1571, -1571, -1571,
    -1571,
];
pub const ZETAS_NTT_L5_HS: [i16; 128] = [
    1223, 1223, 1223, 1223, -552, -552, -552, -552, 652, 652, 652, 652, 1015, 1015, 1015, 1015,
    -1293, -1293, -1293, -1293, -282, -282, -282, -282, 1491, 1491, 1491, 1491, -1544, -1544,
    -1544, -1544, 516, 516, 516, 516, -320, -320, -320, -320, -8, -8, -8, -8, -666, -666, -666,
    -666, -1618, -1618, -1618, -1618, 126, 126, 126, 126, -1162, -1162, -1162, -1162, 1469, 1469,
    1469, 1469, -853, -853, -853, -853, -271, -271, -271, -271, -90, -90, -90, -90, 830, 830, 830,
    830, 107, 107, 107, 107, -247, -247, -247, -247, -1421, -1421, -1421, -1421, -951, -951, -951,
    -951, -398, -398, -398, -398, -1508, -1508, -1508, -1508, 961, 961, 961, 961, -725, -725, -725,
    -725, 448, 448, 448, 448, 677, 677, 677, 677, -1065, -1065, -1065, -1065, -1275, -1275, -1275,
    -1275,
];
pub const ZETAS_NTT_L6_HS: [i16; 128] = [
    -1103, -1103, 430, 430, -1251, -1251, 871, 871, 555, 555, 843, 843, 1550, 1550, 105, 105, 422,
    422, 587, 587, -291, -291, -460, -460, 177, 177, -235, -235, 1574, 1574, 1653, 1653, -246,
    -246, 778, 778, -777, -777, 1483, 1483, 1159, 1159, -147, -147, -602, -602, 1119, 1119, -1590,
    -1590, 644, 644, 418, 418, 329, 329, -872, -872, 349, 349, -156, -156, -75, -75, 817, 817,
    1097, 1097, 1322, 1322, -1285, -1285, 603, 603, 610, 610, -1465, -1465, 384, 384, -1215, -1215,
    -136, -136, -874, -874, 220, 220, 1218, 1218, -1335, -1335, -1187, -1187, -1659, -1659, -1185,
    -1185, -1530, -1530, -1510, -1510, -854, -854, -1278, -1278, 794, 794, -870, -870, 478, 478,
    -108, -108, -308, -308, 958, 958, -1460, -1460, 996, 996, 991, 991, 1522, 1522, 1628, 1628,
];
pub const ZETAS_INV_L6_HS: [i16; 128] = [
    1628, 1628, 1522, 1522, 991, 991, 996, 996, -1460, -1460, 958, 958, -308, -308, -108, -108,
    478, 478, -870, -870, 794, 794, -1278, -1278, -854, -854, -1510, -1510, -1530, -1530, -1185,
    -1185, -1659, -1659, -1187, -1187, -1335, -1335, 1218, 1218, 220, 220, -874, -874, -136, -136,
    -1215, -1215, 384, 384, -1465, -1465, 610, 610, 603, 603, -1285, -1285, 1322, 1322, 1097, 1097,
    817, 817, -75, -75, -156, -156, 349, 349, -872, -872, 329, 329, 418, 418, 644, 644, -1590,
    -1590, 1119, 1119, -602, -602, -147, -147, 1159, 1159, 1483, 1483, -777, -777, 778, 778, -246,
    -246, 1653, 1653, 1574, 1574, -235, -235, 177, 177, -460, -460, -291, -291, 587, 587, 422, 422,
    105, 105, 1550, 1550, 843, 843, 555, 555, 871, 871, -1251, -1251, 430, 430, -1103, -1103,
];
pub const ZETAS_INV_L5_HS: [i16; 128] = [
    -1275, -1275, -1275, -1275, -1065, -1065, -1065, -1065, 677, 677, 677, 677, 448, 448, 448, 448,
    -725, -725, -725, -725, 961, 961, 961, 961, -1508, -1508, -1508, -1508, -398, -398, -398, -398,
    -951, -951, -951, -951, -1421, -1421, -1421, -1421, -247, -247, -247, -247, 107, 107, 107, 107,
    830, 830, 830, 830, -90, -90, -90, -90, -271, -271, -271, -271, -853, -853, -853, -853, 1469,
    1469, 1469, 1469, -1162, -1162, -1162, -1162, 126, 126, 126, 126, -1618, -1618, -1618, -1618,
    -666, -666, -666, -666, -8, -8, -8, -8, -320, -320, -320, -320, 516, 516, 516, 516, -1544,
    -1544, -1544, -1544, 1491, 1491, 1491, 1491, -282, -282, -282, -282, -1293, -1293, -1293,
    -1293, 1015, 1015, 1015, 1015, 652, 652, 652, 652, -552, -552, -552, -552, 1223, 1223, 1223,
    1223,
];
pub const ZETAS_INV_L4_HS: [i16; 128] = [
    -1571, -1571, -1571, -1571, -1571, -1571, -1571, -1571, -205, -205, -205, -205, -205, -205,
    -205, -205, 411, 411, 411, 411, 411, 411, 411, 411, -1542, -1542, -1542, -1542, -1542, -1542,
    -1542, -1542, 608, 608, 608, 608, 608, 608, 608, 608, 732, 732, 732, 732, 732, 732, 732, 732,
    1017, 1017, 1017, 1017, 1017, 1017, 1017, 1017, -681, -681, -681, -681, -681, -681, -681, -681,
    -130, -130, -130, -130, -130, -130, -130, -130, -1602, -1602, -1602, -1602, -1602, -1602,
    -1602, -1602, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, -829, -829, -829, -829, -829,
    -829, -829, -829, 383, 383, 383, 383, 383, 383, 383, 383, 264, 264, 264, 264, 264, 264, 264,
    264, -1325, -1325, -1325, -1325, -1325, -1325, -1325, -1325, 573, 573, 573, 573, 573, 573, 573,
    573,
];
pub const GAMMAS_R2_EVEN_HS: [i16; 256] = [
    -302, 0, 302, 0, 495, 0, -495, 0, -174, 0, 174, 0, -1236, 0, 1236, 0, 1076, 0, -1076, 0, -507,
    0, 507, 0, -306, 0, 306, 0, 237, 0, -237, 0, -1140, 0, 1140, 0, -292, 0, 292, 0, 1636, 0,
    -1636, 0, -1006, 0, 1006, 0, 865, 0, -865, 0, 864, 0, -864, 0, 1270, 0, -1270, 0, -1310, 0,
    1310, 0, 491, 0, -491, 0, 44, 0, -44, 0, -1569, 0, 1569, 0, 334, 0, -334, 0, -1088, 0, 1088, 0,
    -267, 0, 267, 0, -693, 0, 693, 0, 243, 0, -243, 0, -1211, 0, 1211, 0, 122, 0, -122, 0, 1551, 0,
    -1551, 0, -1495, 0, 1495, 0, -293, 0, 293, 0, -589, 0, 589, 0, -257, 0, 257, 0, -1596, 0, 1596,
    0, -724, 0, 724, 0, -92, 0, 92, 0, -351, 0, 351, 0, -1001, 0, 1001, 0, 1367, 0, -1367, 0, -47,
    0, 47, 0, 1449, 0, -1449, 0, -1416, 0, 1416, 0, 111, 0, -111, 0, -1163, 0, 1163, 0, 86, 0, -86,
    0, -1111, 0, 1111, 0, 310, 0, -310, 0, 21, 0, -21, 0, 840, 0, -840, 0, 916, 0, -916, 0, -1248,
    0, 1248, 0, -600, 0, 600, 0, -697, 0, 697, 0, -15, 0, 15, 0, -1506, 0, 1506, 0, -596, 0, 596,
    0, -537, 0, 537, 0, 318, 0, -318, 0, -434, 0, 434, 0, -1361, 0, 1361, 0, -1176, 0, 1176, 0,
    715, 0, -715, 0, -1452, 0, 1452, 0, -442, 0, 442, 0, -1035, 0, 1035, 0, 1487, 0, -1487, 0,
];

// Twiddle Table Congruence Proofs (computed directly in Verus `compute_only`)
// ============================================================================

spec fn spec_check_zetas_table(n: int) -> bool
    decreases n,
{
    if n <= 0 {
        true
    } else {
        let k = n - 1;
        (ZETAS@[k] as int) == spec_zeta(k) && ZETAS@[k] < 3329u16
            && -1664i16 <= ZETAS_MONT_HS@[k] && ZETAS_MONT_HS@[k] <= 1664i16
            && ((ZETAS_MONT_HS@[k] as int) % 3329) == ((ZETAS@[k] as int * 65536) % 3329)
            && spec_check_zetas_table(k)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_extract_zetas_table(n: int, k: int)
    requires
        0 <= k < n && n <= 128,
        spec_check_zetas_table(n),
    ensures
        (ZETAS_MONT_HS@[k] as int) % 3329 == (spec_zeta(k) * 65536) % 3329,
        -1664i16 <= ZETAS_MONT_HS@[k] && ZETAS_MONT_HS@[k] <= 1664i16,
    decreases n,
{
    if k < n - 1 {
        lemma_extract_zetas_table(n - 1, k);
    }
}

/// Verified property for every `ZETAS_MONT[k]` (`0 <= k < 128`) against FIPS 203 `spec_zeta(k)`.
#[verifier::spinoff_prover]
pub proof fn lemma_zetas_mont_prop(k: int)
    requires
        0 <= k < 128,
    ensures
        (ZETAS_MONT_HS@[k] as int) % 3329 == (spec_zeta(k) * 65536) % 3329,
        -1664i16 <= ZETAS_MONT_HS@[k] && ZETAS_MONT_HS@[k] <= 1664i16,
{
    assert(spec_check_zetas_table(128)) by (compute_only);
    lemma_extract_zetas_table(128, k);
}

spec fn spec_check_gammas_table(n: int) -> bool
    decreases n,
{
    if n <= 0 {
        true
    } else {
        let k = n - 1;
        (GAMMAS@[k] as int) == spec_gamma(k) && GAMMAS@[k] < 3329u16
            && -1664i16 <= GAMMAS_R2_EVEN_HS@[2 * k] && GAMMAS_R2_EVEN_HS@[2 * k] <= 1664i16
            && ((GAMMAS_R2_EVEN_HS@[2 * k] as int) % 3329) == ((GAMMAS@[k] as int * 1353) % 3329)
            && GAMMAS_R2_EVEN_HS@[2 * k + 1] == 0i16
            && spec_check_gammas_table(k)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_extract_gammas_table(n: int, k: int)
    requires
        0 <= k < n && n <= 128,
        spec_check_gammas_table(n),
    ensures
        (GAMMAS_R2_EVEN_HS@[2 * k] as int) % 3329 == (spec_gamma(k) * 1353) % 3329,
        -1664i16 <= GAMMAS_R2_EVEN_HS@[2 * k] && GAMMAS_R2_EVEN_HS@[2 * k] <= 1664i16,
        GAMMAS_R2_EVEN_HS@[2 * k + 1] == 0i16,
    decreases n,
{
    if k < n - 1 {
        lemma_extract_gammas_table(n - 1, k);
    }
}

/// Verified property for every `GAMMAS_R2_EVEN[2k]` / `[2k+1]` against FIPS 203 `spec_gamma(k)`.
#[verifier::spinoff_prover]
pub proof fn lemma_gammas_r2_even_prop(k: int)
    requires
        0 <= k < 128,
    ensures
        (GAMMAS_R2_EVEN_HS@[2 * k] as int) % 3329 == (spec_gamma(k) * 1353) % 3329,
        -1664i16 <= GAMMAS_R2_EVEN_HS@[2 * k] && GAMMAS_R2_EVEN_HS@[2 * k] <= 1664i16,
        GAMMAS_R2_EVEN_HS@[2 * k + 1] == 0i16,
{
    assert(spec_check_gammas_table(128)) by (compute_only);
    lemma_extract_gammas_table(128, k);
}

pub open spec fn spec_l5_perm(q: int) -> int {
    if q == 0 {
        0
    } else if q == 1 {
        2
    } else if q == 2 {
        1
    } else {
        3
    }
}

pub open spec fn spec_l6_perm(p: int) -> int {
    if p == 0 {
        0
    } else if p == 1 {
        1
    } else if p == 2 {
        4
    } else if p == 3 {
        5
    } else if p == 4 {
        2
    } else if p == 5 {
        3
    } else if p == 6 {
        6
    } else {
        7
    }
}

spec fn spec_check_layer_tables(n: int) -> bool
    decreases n,
{
    if n <= 0 {
        true
    } else {
        let k = n - 1;
        let c = k / 16;
        let rem = k % 16;
        ZETAS_NTT_L4_HS@[k] == ZETAS_MONT_HS@[16 + 2 * c + rem / 8]
            && ZETAS_INV_L4_HS@[k] == ZETAS_MONT_HS@[31 - (2 * c + rem / 8)]
            && ZETAS_NTT_L5_HS@[k] == ZETAS_MONT_HS@[32 + 4 * c + spec_l5_perm(rem / 4)]
            && ZETAS_INV_L5_HS@[k] == ZETAS_MONT_HS@[63 - (4 * c + spec_l5_perm(rem / 4))]
            && ZETAS_NTT_L6_HS@[k] == ZETAS_MONT_HS@[64 + 8 * c + spec_l6_perm(rem / 2)]
            && ZETAS_INV_L6_HS@[k] == ZETAS_MONT_HS@[127 - (8 * c + spec_l6_perm(rem / 2))]
            && spec_check_layer_tables(k)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_extract_layer_tables(n: int, k: int)
    requires
        0 <= k < n && n <= 128,
        spec_check_layer_tables(n),
    ensures
        ZETAS_NTT_L4_HS@[k] == ZETAS_MONT_HS@[16 + 2 * (k / 16) + (k % 16) / 8],
        ZETAS_INV_L4_HS@[k] == ZETAS_MONT_HS@[31 - (2 * (k / 16) + (k % 16) / 8)],
        ZETAS_NTT_L5_HS@[k] == ZETAS_MONT_HS@[32 + 4 * (k / 16) + spec_l5_perm((k % 16) / 4)],
        ZETAS_INV_L5_HS@[k] == ZETAS_MONT_HS@[63 - (4 * (k / 16) + spec_l5_perm((k % 16) / 4))],
        ZETAS_NTT_L6_HS@[k] == ZETAS_MONT_HS@[64 + 8 * (k / 16) + spec_l6_perm((k % 16) / 2)],
        ZETAS_INV_L6_HS@[k] == ZETAS_MONT_HS@[127 - (8 * (k / 16) + spec_l6_perm((k % 16) / 2))],
    decreases n,
{
    if k < n - 1 {
        lemma_extract_layer_tables(n - 1, k);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_layer_tables_prop(k: int)
    requires
        0 <= k < 128,
    ensures
        ZETAS_NTT_L4_HS@[k] == ZETAS_MONT_HS@[16 + 2 * (k / 16) + (k % 16) / 8],
        ZETAS_INV_L4_HS@[k] == ZETAS_MONT_HS@[31 - (2 * (k / 16) + (k % 16) / 8)],
        ZETAS_NTT_L5_HS@[k] == ZETAS_MONT_HS@[32 + 4 * (k / 16) + spec_l5_perm((k % 16) / 4)],
        ZETAS_INV_L5_HS@[k] == ZETAS_MONT_HS@[63 - (4 * (k / 16) + spec_l5_perm((k % 16) / 4))],
        ZETAS_NTT_L6_HS@[k] == ZETAS_MONT_HS@[64 + 8 * (k / 16) + spec_l6_perm((k % 16) / 2)],
        ZETAS_INV_L6_HS@[k] == ZETAS_MONT_HS@[127 - (8 * (k / 16) + spec_l6_perm((k % 16) / 2))],
{
    assert(spec_check_layer_tables(128)) by (compute_only);
    lemma_extract_layer_tables(128, k);
}

// ============================================================================
// Common ML-KEM YMM Constant Setup Predicate
// ============================================================================

/// Predicate asserting `ymm12 = 3329`, `ymm13 = -3327 (62209u16)`, `ymm14 = 20159`, `ymm15 = 512`.
pub open spec fn spec_mlkem_const_ymms(s: SpecConcreteState) -> bool {
    s.ymm.len() == 512
        && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s.ymm, 12u8), k) == 3329i16)
        && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s.ymm, 13u8), k) == -3327i16)
        && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s.ymm, 14u8), k) == 20159i16)
        && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s.ymm, 15u8), k) == 512i16)
}


// ============================================================================
// Parameterized VEX Decode Lemmas covering all 69 structural forms in the 4 HS kernels
// ============================================================================

/// Helper: decode 2-byte VEX `0xC5` header fields.
#[verifier::spinoff_prover]
pub proof fn lemma_vex2_header(b1: u8, r: bool, vvvv: u8, is_256: bool, pp: u8)
    requires
        vvvv < 16u8,
        pp < 4u8,
        b1 == (((if r { 0u8 } else { 0x80u8 }) | ((vvvv ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | pp)) as u8,
    ensures
        ((b1 & 0x80u8) == 0u8) == r,
        (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == vvvv,
        ((b1 & 0x04u8) != 0u8) == is_256,
        (b1 & 0x03u8) == pp,
{
    assert(((b1 & 0x80u8) == 0u8) == r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == vvvv
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == pp) by (bit_vector)
        requires
            vvvv < 16u8,
            pp < 4u8,
            b1 == (((if r { 0u8 } else { 0x80u8 }) | ((vvvv ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | pp)) as u8,
    ;
}

/// Helper: decode 3-byte VEX `0xC4` header fields.
#[verifier::spinoff_prover]
pub proof fn lemma_vex3_header(
    b1: u8,
    b2: u8,
    map: u8,
    pp: u8,
    w: bool,
    r: bool,
    x: bool,
    b: bool,
    vvvv: u8,
    is_256: bool,
)
    requires
        1u8 <= map && map <= 3u8,
        pp < 4u8,
        vvvv < 16u8,
        b1 == (((if r { 0u8 } else { 0x80u8 }) | (if x { 0u8 } else { 0x40u8 }) | (if b { 0u8 } else { 0x20u8 }) | map)) as u8,
        b2 == (((if w { 0x80u8 } else { 0u8 }) | ((vvvv ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | pp)) as u8,
    ensures
        (b1 & 0x1fu8) == map,
        ((b1 & 0x80u8) == 0u8) == r,
        ((b1 & 0x40u8) == 0u8) == x,
        ((b1 & 0x20u8) == 0u8) == b,
        ((b2 & 0x80u8) != 0u8) == w,
        (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == vvvv,
        ((b2 & 0x04u8) != 0u8) == is_256,
        (b2 & 0x03u8) == pp,
{
    assert((b1 & 0x1fu8) == map
        && ((b1 & 0x80u8) == 0u8) == r
        && ((b1 & 0x40u8) == 0u8) == x
        && ((b1 & 0x20u8) == 0u8) == b) by (bit_vector)
        requires
            1u8 <= map && map <= 3u8,
            b1 == (((if r { 0u8 } else { 0x80u8 }) | (if x { 0u8 } else { 0x40u8 }) | (if b { 0u8 } else { 0x20u8 }) | map)) as u8,
    ;
    assert(((b2 & 0x80u8) != 0u8) == w
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == vvvv
        && ((b2 & 0x04u8) != 0u8) == is_256
        && (b2 & 0x03u8) == pp) by (bit_vector)
        requires
            pp < 4u8,
            vvvv < 16u8,
            b2 == (((if w { 0x80u8 } else { 0u8 }) | ((vvvv ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | pp)) as u8,
    ;
}

/// Decode `vzeroupper` (`C5 F8 77`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vzeroupper(code: Seq<u8>, off: int, rip: u64)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xc5u8,
        code[off + 1] == 0xf8u8,
        code[off + 2] == 0x77u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((X86Inst::Simd(SimdInst::Vzeroupper), 3usize)),
{
    assert(0xf8u8 == (((if false { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if false { 4u8 } else { 0u8 }) | 0u8)) as u8) by (bit_vector);
    lemma_vex2_header(0xf8u8, false, 0u8, false, 0u8);
    assert(spec_read_u8(code, off + 2) == Some((0x77u8, (off + 3) as usize)));
    let inst = X86Inst::Simd(SimdInst::Vzeroupper);
    assert(spec_finish_decode(inst, off, (off + 3) as usize, code.len() as int) == Some((inst, 3usize)));
    lemma_decode_vex2(code, off, rip, 0xf8u8, inst, 3usize);
}

/// Decode 2-byte VEX reg-reg `SimdBin` (`map=1, pp=1`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex2_bin_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    op_byte: u8,
    alu_op: SimdAluOp,
    dst: u8,
    src1: u8,
    src2: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        src2 < 8u8,
        spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        code[off] == 0xc5u8,
        code[off + 1] == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | ((src1 ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | 1u8)) as u8,
        code[off + 2] == op_byte,
        code[off + 3] == spec_modrm_byte(3u8, dst, src2),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: spec_dummy_mem(),
            }),
            4usize,
        )),
{
    let b1 = code[off + 1];
    lemma_vex2_header(b1, dst >= 8u8, src1, is_256, 1u8);
    lemma_decode_modrm_reg_reg_hs(code, off + 3, dst >= 8u8, false, false, dst, src2);
    assert(spec_read_u8(code, off + 2) == Some((op_byte, (off + 3) as usize)));
    let inst = X86Inst::Simd(SimdInst::SimdBin {
        op: alu_op,
        is_256,
        dst,
        src1,
        src2_is_mem: false,
        src2_reg: src2,
        src2_mem: spec_dummy_mem(),
    });
    assert(spec_finish_decode(inst, off, (off + 4) as usize, code.len() as int) == Some((inst, 4usize)));
    lemma_decode_vex2(code, off, rip, b1, inst, 4usize);
}

/// Decode 3-byte VEX reg-reg `SimdBin` (`map=1, pp=1, w=0, x=0`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex3_bin_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_256: bool,
    op_byte: u8,
    alu_op: SimdAluOp,
    dst: u8,
    src1: u8,
    src2: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        src2 < 16u8,
        spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        code[off] == 0xc4u8,
        code[off + 1] == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if src2 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8)) as u8,
        code[off + 2] == (((src1 ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | 1u8) as u8,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(3u8, dst, src2),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: spec_dummy_mem(),
            }),
            5usize,
        )),
{
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    assert(b2 == (((if false { 0x80u8 } else { 0u8 }) | ((src1 ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector)
        requires
            src1 < 16u8,
            b2 == (((src1 ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | 1u8) as u8;
    lemma_vex3_header(b1, b2, 1u8, 1u8, false, dst >= 8u8, false, src2 >= 8u8, src1, is_256);
    lemma_decode_modrm_reg_reg_hs(code, off + 4, dst >= 8u8, false, src2 >= 8u8, dst, src2);
    assert(spec_read_u8(code, off + 3) == Some((op_byte, (off + 4) as usize)));
    let inst = X86Inst::Simd(SimdInst::SimdBin {
        op: alu_op,
        is_256,
        dst,
        src1,
        src2_is_mem: false,
        src2_reg: src2,
        src2_mem: spec_dummy_mem(),
    });
    assert(spec_finish_decode(inst, off, (off + 5) as usize, code.len() as int) == Some((inst, 5usize)));
    lemma_decode_vex3(code, off, rip, b1, b2, inst, 5usize);
}

/// Decode 2-byte VEX `SimdShiftImm` (`map=1, pp=1, is_256=true`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex2_shift_imm(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    ext_f: u8,
    sh_op: SimdShiftImmOp,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 8u8,
        ext_f < 8u8,
        op_byte == 0x71u8 || op_byte == 0x72u8 || op_byte == 0x73u8,
        spec_vex_shift_op(op_byte, ext_f) == Some(sh_op),
        code[off] == 0xc5u8,
        code[off + 1] == (0x80u8 | ((dst ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[off + 2] == op_byte,
        code[off + 3] == spec_modrm_byte(3u8, ext_f, src),
        code[off + 4] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShiftImm { op: sh_op, is_256: true, dst, src, imm }),
            5usize,
        )),
{
    let b1 = code[off + 1];
    lemma_vex2_header(b1, false, dst, true, 1u8);
    assert((b1 & 0x04u8) != 0u8 && (b1 & 0x03u8) == 1u8 && (b1 & 0x80u8) != 0u8
        && (((b1 >> 3u8) & 0x0fu8) ^ 0x0fu8) == dst) by (bit_vector)
        requires dst < 16u8, b1 == (0x80u8 | ((dst ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8;
    assert((ext_f & 7u8) == ext_f) by (bit_vector) requires ext_f < 8u8;
    lemma_decode_modrm_reg_reg_hs(code, off + 3, false, false, false, ext_f, src);
    assert(spec_vex_bin_op_map1_66(op_byte) == None);
    assert(spec_read_u8(code, off + 2) == Some((op_byte, (off + 3) as usize)));
    assert(spec_read_u8(code, off + 4) == Some((imm, (off + 5) as usize)));
    let inst = X86Inst::Simd(SimdInst::SimdShiftImm { op: sh_op, is_256: true, dst, src, imm });
    assert(spec_finish_decode(inst, off, (off + 5) as usize, code.len() as int) == Some((inst, 5usize)));
    assert(spec_decode_vex_payload(code, off, (off + 2) as usize, code.len() as int, 1u8, 1u8, false, false, false, false, dst, true) == Some((inst, 5usize)));
    lemma_decode_vex2(code, off, rip, b1, inst, 5usize);
}

/// Decode 3-byte VEX `SimdShiftImm` (`map=1, pp=1, is_256=true, w=0, r=0, x=0`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex3_shift_imm(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    ext_f: u8,
    sh_op: SimdShiftImmOp,
    dst: u8,
    src: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        ext_f < 8u8,
        op_byte == 0x71u8 || op_byte == 0x72u8 || op_byte == 0x73u8,
        spec_vex_shift_op(op_byte, ext_f) == Some(sh_op),
        code[off] == 0xc4u8,
        code[off + 1] == (0x80u8 | 0x40u8 | (if src >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8,
        code[off + 2] == (((dst ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(3u8, ext_f, src),
        code[off + 5] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShiftImm { op: sh_op, is_256: true, dst, src, imm }),
            6usize,
        )),
{
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    assert(b2 == (((if false { 0x80u8 } else { 0u8 }) | ((dst ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector)
        requires dst < 16u8, b2 == (((dst ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8;
    lemma_vex3_header(b1, b2, 1u8, 1u8, false, false, false, src >= 8u8, dst, true);
    assert((b1 & 0x1fu8) == 1u8 && (b2 & 0x03u8) == 1u8 && (b2 & 0x04u8) != 0u8
        && (b1 & 0x80u8) != 0u8 && (b1 & 0x40u8) != 0u8 && ((b1 & 0x20u8) == 0u8) == (src >= 8u8)
        && (((b2 >> 3u8) & 0x0fu8) ^ 0x0fu8) == dst) by (bit_vector)
        requires
            dst < 16u8, src < 16u8,
            b1 == (0x80u8 | 0x40u8 | (if src >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8,
            b2 == (((dst ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8;
    assert((ext_f & 7u8) == ext_f) by (bit_vector) requires ext_f < 8u8;
    lemma_decode_modrm_reg_reg_hs(code, off + 4, false, false, src >= 8u8, ext_f, src);
    assert(spec_vex_bin_op_map1_66(op_byte) == None);
    assert(spec_read_u8(code, off + 3) == Some((op_byte, (off + 4) as usize)));
    assert(spec_read_u8(code, off + 5) == Some((imm, (off + 6) as usize)));
    let inst = X86Inst::Simd(SimdInst::SimdShiftImm { op: sh_op, is_256: true, dst, src, imm });
    assert(spec_finish_decode(inst, off, (off + 6) as usize, code.len() as int) == Some((inst, 6usize)));
    assert(spec_decode_vex_payload(code, off, (off + 3) as usize, code.len() as int, 1u8, 1u8, false, false, false, src >= 8u8, dst, true) == Some((inst, 6usize)));
    lemma_decode_vex3(code, off, rip, b1, b2, inst, 6usize);
}

/// Decode `vmovd xmm, r32` (`C5 (79|F9) 6E modrm`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vmovd_xmm_r32(code: Seq<u8>, off: int, rip: u64, dst: u8, src_r: u8)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src_r < 8u8,
        code[off] == 0xc5u8,
        code[off + 1] == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | 0x79u8)) as u8,
        code[off + 2] == 0x6eu8,
        code[off + 3] == spec_modrm_byte(3u8, dst, src_r),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovdToXmm { dst, src: RegOrMem::Reg(src_r) }),
            4usize,
        )),
{
    let b1 = code[off + 1];
    assert(b1 == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | 0u8 | 1u8)) as u8)
        by (bit_vector)
        requires
            b1 == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | 0x79u8)) as u8,
    ;
    lemma_vex2_header(b1, dst >= 8u8, 0u8, false, 1u8);
    lemma_decode_modrm_reg_reg_hs(code, off + 3, dst >= 8u8, false, false, dst, src_r);
    assert(spec_read_u8(code, off + 2) == Some((0x6eu8, (off + 3) as usize)));
    let inst = X86Inst::Simd(SimdInst::VmovdToXmm { dst, src: RegOrMem::Reg(src_r) });
    assert(spec_finish_decode(inst, off, (off + 4) as usize, code.len() as int) == Some((inst, 4usize)));
    lemma_decode_vex2(code, off, rip, b1, inst, 4usize);
}

/// Decode `vpbroadcast{w,d} ymm, xmm` (reg source, `C4 (42|C2) 7D (79|58) modrm`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vpbroadcast_reg(
    code: Seq<u8>,
    off: int,
    rip: u64,
    elem: SimdElemWidth,
    op_byte: u8,
    dst: u8,
    src_reg: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src_reg < 16u8,
        (elem == SimdElemWidth::W16 && op_byte == 0x79u8)
            || (elem == SimdElemWidth::D32 && op_byte == 0x58u8),
        code[off] == 0xc4u8,
        code[off + 1] == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if src_reg >= 8u8 { 0u8 } else { 0x20u8 }) | 2u8)) as u8,
        code[off + 2] == 0x7du8,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(3u8, dst, src_reg),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::Vpbroadcast {
                is_256: true,
                elem,
                dst,
                src_is_mem: false,
                src_reg,
                src_mem: spec_dummy_mem(),
            }),
            5usize,
        )),
{
    let b1 = code[off + 1];
    assert(0x7du8 == (((if false { 0x80u8 } else { 0u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_vex3_header(b1, 0x7du8, 2u8, 1u8, false, dst >= 8u8, false, src_reg >= 8u8, 0u8, true);
    lemma_decode_modrm_reg_reg_hs(code, off + 4, dst >= 8u8, false, src_reg >= 8u8, dst, src_reg);
    assert(spec_read_u8(code, off + 3) == Some((op_byte, (off + 4) as usize)));
    let inst = X86Inst::Simd(SimdInst::Vpbroadcast {
        is_256: true,
        elem,
        dst,
        src_is_mem: false,
        src_reg,
        src_mem: spec_dummy_mem(),
    });
    assert(spec_finish_decode(inst, off, (off + 5) as usize, code.len() as int) == Some((inst, 5usize)));
    lemma_decode_vex3(code, off, rip, b1, 0x7du8, inst, 5usize);
}

/// Decode `vpshufd ymm, ymm, imm8` (`C5 (7D|FD) 70 modrm imm8`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vpshufd_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    src_reg: u8,
    imm: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src_reg < 8u8,
        code[off] == 0xc5u8,
        code[off + 1] == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8,
        code[off + 2] == 0x70u8,
        code[off + 3] == spec_modrm_byte(3u8, dst, src_reg),
        code[off + 4] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdShuffleImm {
                op: SimdShuffleImmOp::Vpshufd,
                is_256: true,
                dst,
                src_is_mem: false,
                src_reg,
                src_mem: spec_dummy_mem(),
                imm,
            }),
            5usize,
        )),
{
    let b1 = code[off + 1];
    assert(b1 == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8)) as u8)
        by (bit_vector)
        requires
            b1 == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8,
    ;
    lemma_vex2_header(b1, dst >= 8u8, 0u8, true, 1u8);
    lemma_decode_modrm_reg_reg_hs(code, off + 3, dst >= 8u8, false, false, dst, src_reg);
    assert(spec_read_u8(code, off + 2) == Some((0x70u8, (off + 3) as usize)));
    assert(spec_read_u8(code, off + 4) == Some((imm, (off + 5) as usize)));
    let inst = X86Inst::Simd(SimdInst::SimdShuffleImm {
        op: SimdShuffleImmOp::Vpshufd,
        is_256: true,
        dst,
        src_is_mem: false,
        src_reg,
        src_mem: spec_dummy_mem(),
        imm,
    });
    assert(spec_finish_decode(inst, off, (off + 5) as usize, code.len() as int) == Some((inst, 5usize)));
    lemma_decode_vex2(code, off, rip, b1, inst, 5usize);
}

/// Decode `vperm2i128 ymm, ymm, ymm, imm8` (`C4 E3/C3 b2 46 modrm imm8`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vperm2i128_rr(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    src1: u8,
    src2: u8,
    imm: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        src1 < 16u8,
        src2 < 16u8,
        src1 != 3u8 && src2 != 3u8,
        code[off] == 0xc4u8,
        code[off + 1] == (if src2 >= 8u8 { 0xc3u8 } else { 0xe3u8 }),
        code[off + 2] == (((src1 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[off + 3] == 0x46u8,
        code[off + 4] == spec_modrm_byte(3u8, dst, src2),
        code[off + 5] == imm,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBinImm {
                op: SimdBinImmOp::Vperm2i128,
                is_256: true,
                dst,
                src1,
                src2_is_mem: false,
                src2_reg: src2,
                src2_mem: spec_dummy_mem(),
                imm,
            }),
            6usize,
        )),
{
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    assert(b1 == (((if false { 0u8 } else { 0x80u8 }) | (if false { 0u8 } else { 0x40u8 }) | (if src2 >= 8u8 { 0u8 } else { 0x20u8 }) | 3u8)) as u8
        && b2 == (((if false { 0x80u8 } else { 0u8 }) | ((src1 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector)
        requires
            src1 < 16u8, src2 < 16u8,
            b1 == (if src2 >= 8u8 { 0xc3u8 } else { 0xe3u8 }),
            b2 == (((src1 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8;
    lemma_vex3_header(b1, b2, 3u8, 1u8, false, false, false, src2 >= 8u8, src1, true);
    lemma_decode_modrm_reg_reg_hs(code, off + 4, false, false, src2 >= 8u8, dst, src2);
    assert(spec_read_u8(code, off + 3) == Some((0x46u8, (off + 4) as usize)));
    assert(spec_read_u8(code, off + 5) == Some((imm, (off + 6) as usize)));
    let inst = X86Inst::Simd(SimdInst::SimdBinImm {
        op: SimdBinImmOp::Vperm2i128,
        is_256: true,
        dst,
        src1,
        src2_is_mem: false,
        src2_reg: src2,
        src2_mem: spec_dummy_mem(),
        imm,
    });
    assert(spec_finish_decode(inst, off, (off + 6) as usize, code.len() as int) == Some((inst, 6usize)));
    lemma_decode_vex3(code, off, rip, b1, b2, inst, 6usize);
}

/// Decode 2-byte VEX `vmovdqu ymm, [base + disp8/0]` or store (`base < 8`, `base != 4`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex2_vmovdqu_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_store: bool,
    reg: u8,
    base: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 5int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        base < 8u8,
        base != 4u8,
        use_disp8 || base != 5u8,
        use_disp8 || disp == 0i8,
        code[off] == 0xc5u8,
        code[off + 1] == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8,
        code[off + 2] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 3] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, reg, base),
        !use_disp8 || code[off + 4] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(
                if is_store {
                    SimdInst::VmovdquStore {
                        is_256: true,
                        dst: MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false },
                        src: reg,
                    }
                } else {
                    SimdInst::VmovdquLoad {
                        is_256: true,
                        dst: reg,
                        src: MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false },
                    }
                }
            ),
            if use_disp8 { 5usize } else { 4usize },
        )),
{
    let b1 = code[off + 1];
    let op_b = if is_store { 0x7fu8 } else { 0x6fu8 };
    let len: usize = if use_disp8 { 5usize } else { 4usize };
    assert(b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 2u8)) as u8)
        by (bit_vector)
        requires
            b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8,
    ;
    lemma_vex2_header(b1, reg >= 8u8, 0u8, true, 2u8);
    lemma_decode_modrm_base_disp_hs(code, off + 3, reg >= 8u8, false, false, reg, base, disp, use_disp8);
    assert(spec_read_u8(code, off + 2) == Some((op_b, (off + 3) as usize)));
    let mem = MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false };
    let inst = X86Inst::Simd(
        if is_store {
            SimdInst::VmovdquStore { is_256: true, dst: mem, src: reg }
        } else {
            SimdInst::VmovdquLoad { is_256: true, dst: reg, src: mem }
        }
    );
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex2(code, off, rip, b1, inst, len);
}

/// Decode 2-byte VEX `vmovdqu` load/store `[base]`, `[base+disp8]`, `[base+disp32]`, `[rsp+disp]`, `[base+idx]`, `[base+idx+disp]`.
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex2_vmovdqu_rsp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_store: bool,
    is_256: bool,
    reg: u8,
    disp: i64,
    use_disp_kind: u8, // 0 = none, 1 = disp8, 2 = disp32
)
    requires
        0 <= off && off + (if use_disp_kind == 0u8 { 5int } else if use_disp_kind == 1u8 { 6int } else { 9int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        use_disp_kind <= 2u8,
        use_disp_kind != 0u8 || disp == 0i64,
        use_disp_kind != 1u8 || (-128i64 <= disp && disp <= 127i64),
        use_disp_kind != 2u8 || (0i64 <= disp && disp <= 0x7fff_ffffi64),
        code[off] == 0xc5u8,
        code[off + 1] == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if is_256 { 4u8 } else { 0u8 }))) as u8,
        code[off + 2] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 3] == spec_modrm_byte(use_disp_kind, reg, 4u8),
        code[off + 4] == 0x24u8,
        use_disp_kind != 1u8 || code[off + 5] == (disp as i8 as u8),
        use_disp_kind != 2u8 || (
            code[off + 5] == ((disp as u32) & 0xffu32) as u8
            && code[off + 6] == (((disp as u32) >> 8u32) & 0xffu32) as u8
            && code[off + 7] == (((disp as u32) >> 16u32) & 0xffu32) as u8
            && code[off + 8] == (((disp as u32) >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(
                if is_store {
                    SimdInst::VmovdquStore {
                        is_256,
                        dst: MemAddr { base: Some(4u8), index: None, disp, rip_rel: false },
                        src: reg,
                    }
                } else {
                    SimdInst::VmovdquLoad {
                        is_256,
                        dst: reg,
                        src: MemAddr { base: Some(4u8), index: None, disp, rip_rel: false },
                    }
                }
            ),
            if use_disp_kind == 0u8 { 5usize } else if use_disp_kind == 1u8 { 6usize } else { 9usize },
        )),
{
    let b1 = code[off + 1];
    let op_b = if is_store { 0x7fu8 } else { 0x6fu8 };
    let len: usize = if use_disp_kind == 0u8 { 5usize } else if use_disp_kind == 1u8 { 6usize } else { 9usize };
    assert(b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if is_256 { 4u8 } else { 0u8 }) | 2u8)) as u8)
        by (bit_vector)
        requires
            b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if is_256 { 4u8 } else { 0u8 }))) as u8,
    ;
    lemma_vex2_header(b1, reg >= 8u8, 0u8, is_256, 2u8);
    let mem = MemAddr { base: Some(4u8), index: None, disp, rip_rel: false };
    if use_disp_kind == 2u8 {
        assert(spec_sext_u32_to_i64(disp as u32) == disp) by (bit_vector)
            requires 0i64 <= disp && disp <= 0x7fff_ffffi64;
        lemma_decode_modrm_rsp_disp32(code, off + 3, reg >= 8u8, false, false, reg, disp as u32);
    } else {
        lemma_decode_modrm_rsp_disp_hs(code, off + 3, reg >= 8u8, false, false, reg, disp as i8, use_disp_kind == 1u8);
    }
    assert(spec_read_u8(code, off + 2) == Some((op_b, (off + 3) as usize)));
    let inst = X86Inst::Simd(
        if is_store {
            SimdInst::VmovdquStore { is_256, dst: mem, src: reg }
        } else {
            SimdInst::VmovdquLoad { is_256, dst: reg, src: mem }
        }
    );
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex2(code, off, rip, b1, inst, len);
}

/// Decode 2-byte VEX `vmovdqu ymm, [base + index*1 + disp8/0]` or store (`base < 8`, `index < 8`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex2_vmovdqu_sib(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_store: bool,
    reg: u8,
    base: u8,
    index: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 6int } else { 5int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        base < 8u8,
        index < 8u8,
        index != 4u8,
        use_disp8 || base != 5u8,
        use_disp8 || disp == 0i8,
        code[off] == 0xc5u8,
        code[off + 1] == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8,
        code[off + 2] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 3] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, reg, 4u8),
        code[off + 4] == spec_sib_byte(0u8, index, base),
        !use_disp8 || code[off + 5] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(
                if is_store {
                    SimdInst::VmovdquStore {
                        is_256: true,
                        dst: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: disp as i64, rip_rel: false },
                        src: reg,
                    }
                } else {
                    SimdInst::VmovdquLoad {
                        is_256: true,
                        dst: reg,
                        src: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: disp as i64, rip_rel: false },
                    }
                }
            ),
            if use_disp8 { 6usize } else { 5usize },
        )),
{
    let b1 = code[off + 1];
    let op_b = if is_store { 0x7fu8 } else { 0x6fu8 };
    let len: usize = if use_disp8 { 6usize } else { 5usize };
    assert(b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 2u8)) as u8)
        by (bit_vector)
        requires
            b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8,
    ;
    lemma_vex2_header(b1, reg >= 8u8, 0u8, true, 2u8);
    assert((1u8 << 0u8) == 1u8) by (bit_vector);
    lemma_decode_modrm_sib(code, off + 3, reg >= 8u8, false, false, reg, base, index, 0u8, disp, use_disp8);
    assert(spec_read_u8(code, off + 2) == Some((op_b, (off + 3) as usize)));
    let mem = MemAddr { base: Some(base), index: Some((index, 1u8)), disp: disp as i64, rip_rel: false };
    let inst = X86Inst::Simd(
        if is_store {
            SimdInst::VmovdquStore { is_256: true, dst: mem, src: reg }
        } else {
            SimdInst::VmovdquLoad { is_256: true, dst: reg, src: mem }
        }
    );
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex2(code, off, rip, b1, inst, len);
}

/// Decode 3-byte VEX `vmovdqu ymm, [base + index*1]` (`map=1, pp=2, w=0, x=0, is_256=true`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex3_vmovdqu_sib(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_store: bool,
    reg: u8,
    base: u8,
    index: u8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        base < 16u8,
        index < 8u8,
        index != 4u8,
        base != 5u8 && base != 13u8,
        code[off] == 0xc4u8,
        code[off + 1] == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if base >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8)) as u8,
        code[off + 2] == 0x7eu8,
        code[off + 3] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 4] == spec_modrm_byte(0u8, reg, 4u8),
        code[off + 5] == spec_sib_byte(0u8, index, base),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(
                if is_store {
                    SimdInst::VmovdquStore {
                        is_256: true,
                        dst: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: 0i64, rip_rel: false },
                        src: reg,
                    }
                } else {
                    SimdInst::VmovdquLoad {
                        is_256: true,
                        dst: reg,
                        src: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: 0i64, rip_rel: false },
                    }
                }
            ),
            6usize,
        )),
{
    let b1 = code[off + 1];
    let op_b = if is_store { 0x7fu8 } else { 0x6fu8 };
    assert(0x7eu8 == (((if false { 0x80u8 } else { 0u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 2u8)) as u8) by (bit_vector);
    lemma_vex3_header(b1, 0x7eu8, 1u8, 2u8, false, reg >= 8u8, false, base >= 8u8, 0u8, true);
    assert((1u8 << 0u8) == 1u8) by (bit_vector);
    lemma_decode_modrm_sib(code, off + 4, reg >= 8u8, false, base >= 8u8, reg, base, index, 0u8, 0i8, false);
    assert(spec_read_u8(code, off + 3) == Some((op_b, (off + 4) as usize)));
    let mem = MemAddr { base: Some(base), index: Some((index, 1u8)), disp: 0i64, rip_rel: false };
    let inst = X86Inst::Simd(
        if is_store {
            SimdInst::VmovdquStore { is_256: true, dst: mem, src: reg }
        } else {
            SimdInst::VmovdquLoad { is_256: true, dst: reg, src: mem }
        }
    );
    assert(spec_finish_decode(inst, off, (off + 6) as usize, code.len() as int) == Some((inst, 6usize)));
    lemma_decode_vex3(code, off, rip, b1, 0x7eu8, inst, 6usize);
}

/// Decode 3-byte VEX `vmovdqu` load/store `[base]`, `[base+disp8]`, `[base+disp32]`.
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex3_vmovdqu_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_store: bool,
    reg: u8,
    base: u8,
    disp: i64,
    use_disp_kind: u8, // 0 = none, 1 = disp8, 2 = disp32
)
    requires
        0 <= off && off + (if use_disp_kind == 0u8 { 5int } else if use_disp_kind == 1u8 { 6int } else { 9int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        use_disp_kind <= 2u8,
        use_disp_kind != 0u8 || (base != 5u8 && base != 13u8 && disp == 0i64),
        use_disp_kind != 1u8 || (-128i64 <= disp && disp <= 127i64),
        use_disp_kind != 2u8 || (0i64 <= disp && disp <= 0x7fff_ffffi64),
        code[off] == 0xc4u8,
        code[off + 1] == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if base >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8)) as u8,
        code[off + 2] == 0x7eu8,
        code[off + 3] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 4] == spec_modrm_byte(use_disp_kind, reg, base),
        use_disp_kind != 1u8 || code[off + 5] == (disp as i8 as u8),
        use_disp_kind != 2u8 || (
            code[off + 5] == ((disp as u32) & 0xffu32) as u8
            && code[off + 6] == (((disp as u32) >> 8u32) & 0xffu32) as u8
            && code[off + 7] == (((disp as u32) >> 16u32) & 0xffu32) as u8
            && code[off + 8] == (((disp as u32) >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(
                if is_store {
                    SimdInst::VmovdquStore {
                        is_256: true,
                        dst: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
                        src: reg,
                    }
                } else {
                    SimdInst::VmovdquLoad {
                        is_256: true,
                        dst: reg,
                        src: MemAddr { base: Some(base), index: None, disp, rip_rel: false },
                    }
                }
            ),
            if use_disp_kind == 0u8 { 5usize } else if use_disp_kind == 1u8 { 6usize } else { 9usize },
        )),
{
    let b1 = code[off + 1];
    let op_b = if is_store { 0x7fu8 } else { 0x6fu8 };
    let len: usize = if use_disp_kind == 0u8 { 5usize } else if use_disp_kind == 1u8 { 6usize } else { 9usize };
    assert(0x7eu8 == (((if false { 0x80u8 } else { 0u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 2u8)) as u8) by (bit_vector);
    lemma_vex3_header(b1, 0x7eu8, 1u8, 2u8, false, reg >= 8u8, false, base >= 8u8, 0u8, true);
    if use_disp_kind == 2u8 {
        assert(spec_sext_u32_to_i64(disp as u32) == disp) by (bit_vector)
            requires 0i64 <= disp && disp <= 0x7fff_ffffi64;
        lemma_decode_modrm_base_disp32(code, off + 4, reg >= 8u8, false, base >= 8u8, reg, base, disp as u32);
    } else {
        lemma_decode_modrm_base_disp_hs(code, off + 4, reg >= 8u8, false, base >= 8u8, reg, base, disp as i8, use_disp_kind == 1u8);
    }
    assert(spec_read_u8(code, off + 3) == Some((op_b, (off + 4) as usize)));
    let mem = MemAddr { base: Some(base), index: None, disp, rip_rel: false };
    let inst = X86Inst::Simd(
        if is_store {
            SimdInst::VmovdquStore { is_256: true, dst: mem, src: reg }
        } else {
            SimdInst::VmovdquLoad { is_256: true, dst: reg, src: mem }
        }
    );
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex3(code, off, rip, b1, 0x7eu8, inst, len);
}

/// Decode 3-byte VEX `vpxor ymm, ymm, [base + disp32]` (`C4 c1.. 7d/75/.. ef modrm disp32`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vex3_vpxor_rm_disp32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    src1: u8,
    base: u8,
    disp32: u32,
)
    requires
        0 <= off && off + 9 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        code[off] == 0xc4u8,
        code[off + 1] == (((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if base >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8)) as u8,
        code[off + 2] == (((src1 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[off + 3] == 0xefu8,
        code[off + 4] == spec_modrm_byte(2u8, dst, base),
        code[off + 5] == (disp32 & 0xffu32) as u8,
        code[off + 6] == ((disp32 >> 8u32) & 0xffu32) as u8,
        code[off + 7] == ((disp32 >> 16u32) & 0xffu32) as u8,
        code[off + 8] == ((disp32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: SimdAluOp::Vpxor,
                is_256: true,
                dst,
                src1,
                src2_is_mem: true,
                src2_reg: 0u8,
                src2_mem: MemAddr { base: Some(base), index: None, disp: spec_sext_u32_to_i64(disp32), rip_rel: false },
            }),
            9usize,
        )),
{
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    assert(b2 == (((if false { 0x80u8 } else { 0u8 }) | ((src1 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector)
        requires src1 < 16u8, b2 == (((src1 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8;
    lemma_vex3_header(b1, b2, 1u8, 1u8, false, dst >= 8u8, false, base >= 8u8, src1, true);
    lemma_decode_modrm_base_disp32(code, off + 4, dst >= 8u8, false, base >= 8u8, dst, base, disp32);
    assert(spec_read_u8(code, off + 3) == Some((0xefu8, (off + 4) as usize)));
    let inst = X86Inst::Simd(SimdInst::SimdBin {
        op: SimdAluOp::Vpxor,
        is_256: true,
        dst,
        src1,
        src2_is_mem: true,
        src2_reg: 0u8,
        src2_mem: MemAddr { base: Some(base), index: None, disp: spec_sext_u32_to_i64(disp32), rip_rel: false },
    });
    assert(spec_finish_decode(inst, off, (off + 9) as usize, code.len() as int) == Some((inst, 9usize)));
    lemma_decode_vex3(code, off, rip, b1, b2, inst, 9usize);
}
// ============================================================================
// Remaining VEX Decode Lemmas: `vmovq`, `vpbroadcastw` mem, `vpbroadcastq` mem
// ============================================================================

/// Decode 2-byte VEX `vmovq xmm, [base + disp8/0]` (`C5 FA 7E modrm [disp8]`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vmovq_load_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    base: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 5int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        base < 8u8,
        base != 4u8,
        use_disp8 || (base != 5u8 && disp == 0i8),
        code[off] == 0xc5u8,
        code[off + 1] == 0xfau8,
        code[off + 2] == 0x7eu8,
        code[off + 3] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, dst, base),
        !use_disp8 || code[off + 4] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovqToXmm {
                dst,
                src: RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false }),
            }),
            if use_disp8 { 5usize } else { 4usize },
        )),
{
    let len: usize = if use_disp8 { 5usize } else { 4usize };
    assert(0xfau8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8 | 2u8) as u8) by (bit_vector);
    lemma_vex2_header(0xfau8, false, 0u8, false, 2u8);
    lemma_decode_modrm_base_disp_hs(code, off + 3, false, false, false, dst, base, disp, use_disp8);
    assert(spec_read_u8(code, off + 2) == Some((0x7eu8, (off + 3) as usize)));
    let mem = MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false };
    let inst = X86Inst::Simd(SimdInst::VmovqToXmm { dst, src: RegOrMem::Mem(mem) });
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex2(code, off, rip, 0xfau8, inst, len);
}

/// Decode 2-byte VEX `vmovq xmm, [base + idx*8 + disp32/0]` (`C5 FA 7E modrm sib [disp32]`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vmovq_load_sib_disp32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    base: u8,
    index: u8,
    disp32: u32,
    use_disp32: bool,
)
    requires
        0 <= off && off + (if use_disp32 { 9int } else { 5int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        base < 8u8,
        index < 8u8,
        index != 4u8,
        use_disp32 || (base != 5u8 && disp32 == 0u32),
        !use_disp32 || disp32 <= 0x7fff_ffffu32,
        code[off] == 0xc5u8,
        code[off + 1] == 0xfau8,
        code[off + 2] == 0x7eu8,
        code[off + 3] == spec_modrm_byte(if use_disp32 { 2u8 } else { 0u8 }, dst, 4u8),
        code[off + 4] == spec_sib_byte(3u8, index, base),
        !use_disp32 || (
            code[off + 5] == (disp32 & 0xffu32) as u8
            && code[off + 6] == ((disp32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((disp32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((disp32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovqToXmm {
                dst,
                src: RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: Some((index, 8u8)),
                    disp: if use_disp32 { spec_sext_u32_to_i64(disp32) } else { 0i64 },
                    rip_rel: false,
                }),
            }),
            if use_disp32 { 9usize } else { 5usize },
        )),
{
    let len: usize = if use_disp32 { 9usize } else { 5usize };
    assert(0xfau8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8 | 2u8) as u8) by (bit_vector);
    lemma_vex2_header(0xfau8, false, 0u8, false, 2u8);
    assert((1u8 << 3u8) == 8u8) by (bit_vector);
    if use_disp32 {
        lemma_decode_modrm_sib_disp32(code, off + 3, false, false, false, dst, base, index, 3u8, disp32);
    } else {
        lemma_decode_modrm_sib(code, off + 3, false, false, false, dst, base, index, 3u8, 0i8, false);
    }
    assert(spec_read_u8(code, off + 2) == Some((0x7eu8, (off + 3) as usize)));
    let mem = MemAddr {
        base: Some(base),
        index: Some((index, 8u8)),
        disp: if use_disp32 { spec_sext_u32_to_i64(disp32) } else { 0i64 },
        rip_rel: false,
    };
    let inst = X86Inst::Simd(SimdInst::VmovqToXmm { dst, src: RegOrMem::Mem(mem) });
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex2(code, off, rip, 0xfau8, inst, len);
}

/// Decode 2-byte VEX `vmovq [base + disp8/0], xmm` (`C5 F9 D6 modrm [disp8]`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vmovq_store_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    base: u8,
    disp: i8,
    use_disp8: bool,
    src: u8,
)
    requires
        0 <= off && off + (if use_disp8 { 5int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        src < 8u8,
        base < 8u8,
        base != 4u8,
        use_disp8 || (base != 5u8 && disp == 0i8),
        code[off] == 0xc5u8,
        code[off + 1] == 0xf9u8,
        code[off + 2] == 0xd6u8,
        code[off + 3] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, src, base),
        !use_disp8 || code[off + 4] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovqFromXmm {
                dst: RegOrMem::Mem(MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false }),
                src,
            }),
            if use_disp8 { 5usize } else { 4usize },
        )),
{
    let len: usize = if use_disp8 { 5usize } else { 4usize };
    assert(0xf9u8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8 | 1u8) as u8) by (bit_vector);
    lemma_vex2_header(0xf9u8, false, 0u8, false, 1u8);
    lemma_decode_modrm_base_disp_hs(code, off + 3, false, false, false, src, base, disp, use_disp8);
    assert(spec_read_u8(code, off + 2) == Some((0xd6u8, (off + 3) as usize)));
    let mem = MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false };
    let inst = X86Inst::Simd(SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(mem), src });
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex2(code, off, rip, 0xf9u8, inst, len);
}

/// Decode 2-byte VEX `vmovq [base + idx*8 + disp32/0], xmm` (`C5 F9 D6 modrm sib [disp32]`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vmovq_store_sib_disp32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    base: u8,
    index: u8,
    disp32: u32,
    use_disp32: bool,
    src: u8,
)
    requires
        0 <= off && off + (if use_disp32 { 9int } else { 5int }) <= code.len(),
        code.len() <= usize::MAX as int,
        src < 8u8,
        base < 8u8,
        index < 8u8,
        index != 4u8,
        use_disp32 || (base != 5u8 && disp32 == 0u32),
        !use_disp32 || disp32 <= 0x7fff_ffffu32,
        code[off] == 0xc5u8,
        code[off + 1] == 0xf9u8,
        code[off + 2] == 0xd6u8,
        code[off + 3] == spec_modrm_byte(if use_disp32 { 2u8 } else { 0u8 }, src, 4u8),
        code[off + 4] == spec_sib_byte(3u8, index, base),
        !use_disp32 || (
            code[off + 5] == (disp32 & 0xffu32) as u8
            && code[off + 6] == ((disp32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((disp32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((disp32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::VmovqFromXmm {
                dst: RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: Some((index, 8u8)),
                    disp: if use_disp32 { spec_sext_u32_to_i64(disp32) } else { 0i64 },
                    rip_rel: false,
                }),
                src,
            }),
            if use_disp32 { 9usize } else { 5usize },
        )),
{
    let len: usize = if use_disp32 { 9usize } else { 5usize };
    assert(0xf9u8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8 | 1u8) as u8) by (bit_vector);
    lemma_vex2_header(0xf9u8, false, 0u8, false, 1u8);
    assert((1u8 << 3u8) == 8u8) by (bit_vector);
    if use_disp32 {
        lemma_decode_modrm_sib_disp32(code, off + 3, false, false, false, src, base, index, 3u8, disp32);
    } else {
        lemma_decode_modrm_sib(code, off + 3, false, false, false, src, base, index, 3u8, 0i8, false);
    }
    assert(spec_read_u8(code, off + 2) == Some((0xd6u8, (off + 3) as usize)));
    let mem = MemAddr {
        base: Some(base),
        index: Some((index, 8u8)),
        disp: if use_disp32 { spec_sext_u32_to_i64(disp32) } else { 0i64 },
        rip_rel: false,
    };
    let inst = X86Inst::Simd(SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(mem), src });
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex2(code, off, rip, 0xf9u8, inst, len);
}

/// Decode `vpbroadcastw ymm, [base + disp8]` (`C4 E2 7D 79 modrm disp8`).
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vpbroadcastw_mem_base_disp8(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    base: u8,
    disp: i8,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        base < 8u8,
        base != 4u8,
        code[off] == 0xc4u8,
        code[off + 1] == 0xe2u8,
        code[off + 2] == 0x7du8,
        code[off + 3] == 0x79u8,
        code[off + 4] == spec_modrm_byte(1u8, dst, base),
        code[off + 5] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::Vpbroadcast {
                is_256: true,
                elem: SimdElemWidth::W16,
                dst,
                src_is_mem: true,
                src_reg: 0u8,
                src_mem: MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false },
            }),
            6usize,
        )),
{
    assert(0xe2u8 == (((if false { 0u8 } else { 0x80u8 }) | (if false { 0u8 } else { 0x40u8 }) | (if false { 0u8 } else { 0x20u8 }) | 2u8)) as u8
        && 0x7du8 == (((if false { 0x80u8 } else { 0u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_vex3_header(0xe2u8, 0x7du8, 2u8, 1u8, false, false, false, false, 0u8, true);
    lemma_decode_modrm_base_disp_hs(code, off + 4, false, false, false, dst, base, disp, true);
    assert(spec_read_u8(code, off + 3) == Some((0x79u8, (off + 4) as usize)));
    let mem = MemAddr { base: Some(base), index: None, disp: disp as i64, rip_rel: false };
    let inst = X86Inst::Simd(SimdInst::Vpbroadcast {
        is_256: true,
        elem: SimdElemWidth::W16,
        dst,
        src_is_mem: true,
        src_reg: 0u8,
        src_mem: mem,
    });
    assert(spec_finish_decode(inst, off, (off + 6) as usize, code.len() as int) == Some((inst, 6usize)));
    lemma_decode_vex3(code, off, rip, 0xe2u8, 0x7du8, inst, 6usize);
}

/// Decode `vpbroadcast{w,q} ymm, [base + index*scale + disp8/0]`.
#[verifier::spinoff_prover]
pub proof fn lemma_decode_vpbroadcast_mem_sib(
    code: Seq<u8>,
    off: int,
    rip: u64,
    elem: SimdElemWidth,
    op_byte: u8,
    dst: u8,
    base: u8,
    index: u8,
    scale_bits: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 7int } else { 6int }) <= code.len(),
        code.len() <= usize::MAX as int,
        (elem == SimdElemWidth::W16 && op_byte == 0x79u8)
            || (elem == SimdElemWidth::Q64 && op_byte == 0x59u8),
        dst < 8u8,
        base < 8u8,
        index < 16u8,
        index != 4u8,
        scale_bits < 4u8,
        use_disp8 || (base != 5u8 && disp == 0i8),
        code[off] == 0xc4u8,
        code[off + 1] == ((0x80u8 | (if index >= 8u8 { 0u8 } else { 0x40u8 }) | 0x20u8 | 2u8)) as u8,
        code[off + 2] == 0x7du8,
        code[off + 3] == op_byte,
        code[off + 4] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, dst, 4u8),
        code[off + 5] == spec_sib_byte(scale_bits, index, base),
        !use_disp8 || code[off + 6] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::Vpbroadcast {
                is_256: true,
                elem,
                dst,
                src_is_mem: true,
                src_reg: 0u8,
                src_mem: MemAddr {
                    base: Some(base),
                    index: Some((index, (1u8 << scale_bits) as u8)),
                    disp: disp as i64,
                    rip_rel: false,
                },
            }),
            if use_disp8 { 7usize } else { 6usize },
        )),
{
    let b1 = code[off + 1];
    let len: usize = if use_disp8 { 7usize } else { 6usize };
    assert(0x7du8 == (((if false { 0x80u8 } else { 0u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_vex3_header(b1, 0x7du8, 2u8, 1u8, false, false, index >= 8u8, false, 0u8, true);
    lemma_decode_modrm_sib(code, off + 4, false, index >= 8u8, false, dst, base, index, scale_bits, disp, use_disp8);
    assert(spec_read_u8(code, off + 3) == Some((op_byte, (off + 4) as usize)));
    let mem = MemAddr {
        base: Some(base),
        index: Some((index, (1u8 << scale_bits) as u8)),
        disp: disp as i64,
        rip_rel: false,
    };
    let inst = X86Inst::Simd(SimdInst::Vpbroadcast {
        is_256: true,
        elem,
        dst,
        src_is_mem: true,
        src_reg: 0u8,
        src_mem: mem,
    });
    assert(spec_finish_decode(inst, off, (off + len) as usize, code.len() as int) == Some((inst, len)));
    lemma_decode_vex3(code, off, rip, b1, 0x7du8, inst, len);
}

// ============================================================================
// Shared Composite Step Lemmas for the 4 AVX2 Handshake Kernels
// ============================================================================

/// Execute the identical 10-instruction `xmm6..xmm15` save sequence (65 bytes) to `[rsp + 0..0xa0]`.
#[verifier::spinoff_prover]
pub proof fn lemma_save_xmm6_15(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 65 <= (u64::MAX as nat) + 1,
        off + 65 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 10 <= exts.len(),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_RSP), 160),
        // Exact 65-byte sequence: vmovdqu [rsp + 16*k], xmm(6+k) for k in 0..10
        code.subrange(off as int, (off + 65) as int) == seq![
            0xc5u8, 0xfau8, 0x7fu8, 0x34u8, 0x24u8,
            0xc5u8, 0xfau8, 0x7fu8, 0x7cu8, 0x24u8, 0x10u8,
            0xc5u8, 0x7au8, 0x7fu8, 0x44u8, 0x24u8, 0x20u8,
            0xc5u8, 0x7au8, 0x7fu8, 0x4cu8, 0x24u8, 0x30u8,
            0xc5u8, 0x7au8, 0x7fu8, 0x54u8, 0x24u8, 0x40u8,
            0xc5u8, 0x7au8, 0x7fu8, 0x5cu8, 0x24u8, 0x50u8,
            0xc5u8, 0x7au8, 0x7fu8, 0x64u8, 0x24u8, 0x60u8,
            0xc5u8, 0x7au8, 0x7fu8, 0x6cu8, 0x24u8, 0x70u8,
            0xc5u8, 0x7au8, 0x7fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
            0xc5u8, 0x7au8, 0x7fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
        ],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.ymm == s0.ymm,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.rip == code_base.wrapping_add((off + 65) as u64),
        spec_mem_eq_outside(s0.mem, s_end.mem, spec_reg64(s0, REG_RSP), 160),
        forall|r: int, k: int|
            6 <= r < 16 && 0 <= k < 16
                ==> #[trigger] s_end.mem[((spec_reg64(s0, REG_RSP) as int) + (r - 6) * 16 + k) as u64]
                    == s0.ymm[r * 32 + k],
{
    let rsp = spec_reg64(s0, REG_RSP);
    let bs = code.subrange(off as int, (off + 65) as int);
    assert(forall|j: int| 0 <= j < 65 ==> code[(off as int) + j] == bs[j]);
    let mut s = s0;
    let mut n: nat = 0;

    // 0: xmm6 at [rsp] (5 bytes)
    assert((((0x80u8) | 0x7au8 | 0u8)) as u8 == 0xfau8) by (bit_vector);
    assert((((0x00u8) | 0x7au8 | 0u8)) as u8 == 0x7au8) by (bit_vector);
    assert((((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0xfau8) by (bit_vector);
    assert((((if 7u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0xfau8) by (bit_vector);
    assert((((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 9u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 10u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 11u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 12u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 13u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 14u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 15u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 0) as int, s.rip, true, false, 6u8, 0i64, 0u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, rsp, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 0i64, rip_rel: false }, s.rip.wrapping_add(5u64)) == Some(rsp));
    let s1 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s, 5usize, false, MemAddr { base: Some(4u8), index: None, disp: 0i64, rip_rel: false }, 6u8, rsp);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    s = s1; n = 1;

    // 1: xmm7 at [rsp + 0x10] (6 bytes)
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 5) as int, s.rip, true, false, 7u8, 16i64, 1u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 16) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 16i64, rip_rel: false }, s.rip.wrapping_add(6u64)) == Some((rsp + 16) as u64));
    let s2 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s, 6usize, false, MemAddr { base: Some(4u8), index: None, disp: 16i64, rip_rel: false }, 7u8, (rsp + 16) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s2, 1);
    s = s2;

    // 2: xmm8 at [rsp + 0x20] (6 bytes)
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 11) as int, s.rip, true, false, 8u8, 32i64, 1u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 32) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 32i64, rip_rel: false }, s.rip.wrapping_add(6u64)) == Some((rsp + 32) as u64));
    let s3 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s, 6usize, false, MemAddr { base: Some(4u8), index: None, disp: 32i64, rip_rel: false }, 8u8, (rsp + 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s3, 2);
    s = s3;

    // 3: xmm9 at [rsp + 0x30] (6 bytes)
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 17) as int, s.rip, true, false, 9u8, 48i64, 1u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 48) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 48i64, rip_rel: false }, s.rip.wrapping_add(6u64)) == Some((rsp + 48) as u64));
    let s4 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], s, 6usize, false, MemAddr { base: Some(4u8), index: None, disp: 48i64, rip_rel: false }, 9u8, (rsp + 48) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s4, 3);
    s = s4;

    // 4: xmm10 at [rsp + 0x40] (6 bytes)
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 23) as int, s.rip, true, false, 10u8, 64i64, 1u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 64) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 64i64, rip_rel: false }, s.rip.wrapping_add(6u64)) == Some((rsp + 64) as u64));
    let s5 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], s, 6usize, false, MemAddr { base: Some(4u8), index: None, disp: 64i64, rip_rel: false }, 10u8, (rsp + 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s5, 4);
    s = s5;

    // 5: xmm11 at [rsp + 0x50] (6 bytes)
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 29) as int, s.rip, true, false, 11u8, 80i64, 1u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 80) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 80i64, rip_rel: false }, s.rip.wrapping_add(6u64)) == Some((rsp + 80) as u64));
    let s6 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 5) as int], s, 6usize, false, MemAddr { base: Some(4u8), index: None, disp: 80i64, rip_rel: false }, 11u8, (rsp + 80) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s6, 5);
    s = s6;

    // 6: xmm12 at [rsp + 0x60] (6 bytes)
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 35) as int, s.rip, true, false, 12u8, 96i64, 1u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 96) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 96i64, rip_rel: false }, s.rip.wrapping_add(6u64)) == Some((rsp + 96) as u64));
    let s7 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 6) as int], s, 6usize, false, MemAddr { base: Some(4u8), index: None, disp: 96i64, rip_rel: false }, 12u8, (rsp + 96) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s7, 6);
    s = s7;

    // 7: xmm13 at [rsp + 0x70] (6 bytes)
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 41) as int, s.rip, true, false, 13u8, 112i64, 1u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 112) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 112i64, rip_rel: false }, s.rip.wrapping_add(6u64)) == Some((rsp + 112) as u64));
    let s8 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 7) as int], s, 6usize, false, MemAddr { base: Some(4u8), index: None, disp: 112i64, rip_rel: false }, 13u8, (rsp + 112) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s8, 7);
    s = s8;

    // 8: xmm14 at [rsp + 0x80] (9 bytes)
    assert(0x80u8 == ((128i64 as u32) & 0xffu32) as u8 && 0x00u8 == (((128i64 as u32) >> 8u32) & 0xffu32) as u8
        && 0x00u8 == (((128i64 as u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((128i64 as u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x90u8 == ((144i64 as u32) & 0xffu32) as u8 && 0x00u8 == (((144i64 as u32) >> 8u32) & 0xffu32) as u8
        && 0x00u8 == (((144i64 as u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((144i64 as u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 47) as int, s.rip, true, false, 14u8, 128i64, 2u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 128) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 128i64, rip_rel: false }, s.rip.wrapping_add(9u64)) == Some((rsp + 128) as u64));
    let s9 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 8) as int], s, 9usize, false, MemAddr { base: Some(4u8), index: None, disp: 128i64, rip_rel: false }, 14u8, (rsp + 128) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s9, 8);
    s = s9;

    // 9: xmm15 at [rsp + 0x90] (9 bytes)
    assert(0x80u8 == ((128i64 as u32) & 0xffu32) as u8 && 0x00u8 == (((128i64 as u32) >> 8u32) & 0xffu32) as u8
        && 0x00u8 == (((128i64 as u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((128i64 as u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x90u8 == ((144i64 as u32) & 0xffu32) as u8 && 0x00u8 == (((144i64 as u32) >> 8u32) & 0xffu32) as u8
        && 0x00u8 == (((144i64 as u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((144i64 as u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 56) as int, s.rip, true, false, 15u8, 144i64, 2u8);
    lemma_mem_range_rws_subrange(s, rsp, 160, (rsp + 144) as u64, 16);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(4u8), index: None, disp: 144i64, rip_rel: false }, s.rip.wrapping_add(9u64)) == Some((rsp + 144) as u64));
    let s10 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 9) as int], s, 9usize, false, MemAddr { base: Some(4u8), index: None, disp: 144i64, rip_rel: false }, 15u8, (rsp + 144) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s10, 9);
    s10
}

#[verifier::spinoff_prover]
proof fn lemma_mem_bytes_readable_sub(s: SpecConcreteState, base: u64, len: nat, sub: u64, sub_len: nat)
    requires
        spec_mem_range_readable(s, base, len),
        (base as nat) <= (sub as nat),
        (sub as nat) + sub_len <= (base as nat) + len,
    ensures
        spec_mem_bytes_readable(s.mem_readable, sub, sub_len),
{
    lemma_mem_range_readable_subrange(s, base, len, sub, sub_len);
    assert forall|k: int| 0 <= k < (sub_len as int)
        implies #[trigger] s.mem_readable[((sub as int) + k) as u64] by {
        assert(((sub as nat) + (k as nat)) as u64 == ((sub as int) + k) as u64);
    }
}

/// Execute the identical 17-instruction epilogue (92 bytes):
/// restore `xmm6..xmm15`, `vpxor xmm0..xmm5`, `vzeroupper`.
#[verifier::spinoff_prover]
pub proof fn lemma_restore_scrub_vzeroupper(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
    s_entry: SpecConcreteState,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s_entry.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 92 <= (u64::MAX as nat) + 1,
        off + 92 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 17 <= exts.len(),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 160),
        forall|r: int, k: int|
            6 <= r < 16 && 0 <= k < 16
                ==> #[trigger] s0.mem[((spec_reg64(s0, REG_RSP) as int) + (r - 6) * 16 + k) as u64]
                    == s_entry.ymm[r * 32 + k],
        code.subrange(off as int, (off + 92) as int) == seq![
            0xc5u8, 0xfau8, 0x6fu8, 0x34u8, 0x24u8,
            0xc5u8, 0xfau8, 0x6fu8, 0x7cu8, 0x24u8, 0x10u8,
            0xc5u8, 0x7au8, 0x6fu8, 0x44u8, 0x24u8, 0x20u8,
            0xc5u8, 0x7au8, 0x6fu8, 0x4cu8, 0x24u8, 0x30u8,
            0xc5u8, 0x7au8, 0x6fu8, 0x54u8, 0x24u8, 0x40u8,
            0xc5u8, 0x7au8, 0x6fu8, 0x5cu8, 0x24u8, 0x50u8,
            0xc5u8, 0x7au8, 0x6fu8, 0x64u8, 0x24u8, 0x60u8,
            0xc5u8, 0x7au8, 0x6fu8, 0x6cu8, 0x24u8, 0x70u8,
            0xc5u8, 0x7au8, 0x6fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
            0xc5u8, 0x7au8, 0x6fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
            0xc5u8, 0xf9u8, 0xefu8, 0xc0u8,
            0xc5u8, 0xf1u8, 0xefu8, 0xc9u8,
            0xc5u8, 0xe9u8, 0xefu8, 0xd2u8,
            0xc5u8, 0xe1u8, 0xefu8, 0xdbu8,
            0xc5u8, 0xd9u8, 0xefu8, 0xe4u8,
            0xc5u8, 0xd1u8, 0xefu8, 0xedu8,
            0xc5u8, 0xf8u8, 0x77u8,
        ],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 17) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.rip == code_base.wrapping_add((off + 92) as u64),
        s_end.ymm.len() == 512,
        win64_callee_saved_xmm_eq(s_entry, s_end),
        ymm_zero_residue(s_end),
{
    let rsp = spec_reg64(s0, REG_RSP);
    let bs = code.subrange(off as int, (off + 92) as int);
    assert(forall|j: int| 0 <= j < 92 ==> code[(off as int) + j] == bs[j]);
    let mut s = s0;

    // 0..9: restore xmm6..xmm15
    assert((((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0xfau8) by (bit_vector);
    assert((((if 7u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0xfau8) by (bit_vector);
    assert((((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 9u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 10u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 11u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 12u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 13u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 14u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert((((if 15u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7au8 | (if false { 4u8 } else { 0u8 }))) as u8 == 0x7au8) by (bit_vector);
    assert(0x80u8 == ((128i64 as u32) & 0xffu32) as u8 && 0x00u8 == (((128i64 as u32) >> 8u32) & 0xffu32) as u8
        && 0x00u8 == (((128i64 as u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((128i64 as u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x90u8 == ((144i64 as u32) & 0xffu32) as u8 && 0x00u8 == (((144i64 as u32) >> 8u32) & 0xffu32) as u8
        && 0x00u8 == (((144i64 as u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((144i64 as u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_rsp(code, (off + 0) as int, s.rip, false, false, 6u8, 0i64, 0u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, rsp, 16);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 0) as int], s, 5usize, false, 6u8, MemAddr { base: Some(4u8), index: None, disp: 0i64, rip_rel: false }, rsp);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    s = s1;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 5) as int, s.rip, false, false, 7u8, 16i64, 1u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 16) as u64, 16);
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s, 6usize, false, 7u8, MemAddr { base: Some(4u8), index: None, disp: 16i64, rip_rel: false }, (rsp + 16) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s2, 1);
    s = s2;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 11) as int, s.rip, false, false, 8u8, 32i64, 1u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 32) as u64, 16);
    let s3 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 2) as int], s, 6usize, false, 8u8, MemAddr { base: Some(4u8), index: None, disp: 32i64, rip_rel: false }, (rsp + 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s3, 2);
    s = s3;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 17) as int, s.rip, false, false, 9u8, 48i64, 1u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 48) as u64, 16);
    let s4 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 3) as int], s, 6usize, false, 9u8, MemAddr { base: Some(4u8), index: None, disp: 48i64, rip_rel: false }, (rsp + 48) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s4, 3);
    s = s4;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 23) as int, s.rip, false, false, 10u8, 64i64, 1u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 64) as u64, 16);
    let s5 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 4) as int], s, 6usize, false, 10u8, MemAddr { base: Some(4u8), index: None, disp: 64i64, rip_rel: false }, (rsp + 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s5, 4);
    s = s5;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 29) as int, s.rip, false, false, 11u8, 80i64, 1u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 80) as u64, 16);
    let s6 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 5) as int], s, 6usize, false, 11u8, MemAddr { base: Some(4u8), index: None, disp: 80i64, rip_rel: false }, (rsp + 80) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s6, 5);
    s = s6;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 35) as int, s.rip, false, false, 12u8, 96i64, 1u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 96) as u64, 16);
    let s7 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 6) as int], s, 6usize, false, 12u8, MemAddr { base: Some(4u8), index: None, disp: 96i64, rip_rel: false }, (rsp + 96) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s7, 6);
    s = s7;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 41) as int, s.rip, false, false, 13u8, 112i64, 1u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 112) as u64, 16);
    let s8 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 7) as int], s, 6usize, false, 13u8, MemAddr { base: Some(4u8), index: None, disp: 112i64, rip_rel: false }, (rsp + 112) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s8, 7);
    s = s8;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 47) as int, s.rip, false, false, 14u8, 128i64, 2u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 128) as u64, 16);
    let s9 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 8) as int], s, 9usize, false, 14u8, MemAddr { base: Some(4u8), index: None, disp: 128i64, rip_rel: false }, (rsp + 128) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s9, 8);
    s = s9;

    lemma_decode_vex2_vmovdqu_rsp(code, (off + 56) as int, s.rip, false, false, 15u8, 144i64, 2u8);
    lemma_mem_bytes_readable_sub(s, rsp, 160, (rsp + 144) as u64, 16);
    let s10 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 9) as int], s, 9usize, false, 15u8, MemAddr { base: Some(4u8), index: None, disp: 144i64, rip_rel: false }, (rsp + 144) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s10, 9);
    s = s10;

    // 10..15: vpxor xmm0..xmm5
    assert((((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | (if false { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0xf9u8) by (bit_vector);
    assert((((if 1u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((1u8 ^ 0x0fu8) << 3u8) | (if false { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0xf1u8) by (bit_vector);
    assert((((if 2u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((2u8 ^ 0x0fu8) << 3u8) | (if false { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0xe9u8) by (bit_vector);
    assert((((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((3u8 ^ 0x0fu8) << 3u8) | (if false { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0xe1u8) by (bit_vector);
    assert((((if 4u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((4u8 ^ 0x0fu8) << 3u8) | (if false { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0xd9u8) by (bit_vector);
    assert((((if 5u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((5u8 ^ 0x0fu8) << 3u8) | (if false { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0xd1u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, (off + 65) as int, s.rip, false, 0xefu8, SimdAluOp::Vpxor, 0u8, 0u8, 0u8);
    let s11 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 10) as int], s, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s11, 10);
    s = s11;

    lemma_decode_vex2_bin_rr(code, (off + 69) as int, s.rip, false, 0xefu8, SimdAluOp::Vpxor, 1u8, 1u8, 1u8);
    let s12 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 11) as int], s, 4usize, SimdAluOp::Vpxor, false, 1u8, 1u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s12, 11);
    s = s12;

    lemma_decode_vex2_bin_rr(code, (off + 73) as int, s.rip, false, 0xefu8, SimdAluOp::Vpxor, 2u8, 2u8, 2u8);
    let s13 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 12) as int], s, 4usize, SimdAluOp::Vpxor, false, 2u8, 2u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s13, 12);
    s = s13;

    lemma_decode_vex2_bin_rr(code, (off + 77) as int, s.rip, false, 0xefu8, SimdAluOp::Vpxor, 3u8, 3u8, 3u8);
    let s14 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 13) as int], s, 4usize, SimdAluOp::Vpxor, false, 3u8, 3u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s14, 13);
    s = s14;

    lemma_decode_vex2_bin_rr(code, (off + 81) as int, s.rip, false, 0xefu8, SimdAluOp::Vpxor, 4u8, 4u8, 4u8);
    let s15 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 14) as int], s, 4usize, SimdAluOp::Vpxor, false, 4u8, 4u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s15, 14);
    s = s15;

    lemma_decode_vex2_bin_rr(code, (off + 85) as int, s.rip, false, 0xefu8, SimdAluOp::Vpxor, 5u8, 5u8, 5u8);
    let s16 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 15) as int], s, 4usize, SimdAluOp::Vpxor, false, 5u8, 5u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s16, 15);
    s = s16;

    // 16: vzeroupper (3 bytes)
    lemma_decode_vzeroupper(code, (off + 89) as int, s.rip);
    let s17 = lemma_step_vzeroupper(code, code_base, exts[(idx + 16) as int], s, 3usize);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s17, 16);
    assert forall|r: int, k: int|
        6 <= r < 16 && 0 <= k < 16
            implies #[trigger] s17.ymm[r * 32 + k] == s_entry.ymm[r * 32 + k] by {
        assert(s17.ymm[r * 32 + k] == s16.ymm[r * 32 + k]);
        let ru = r as u8;
        assert(spec_read_ymm_concrete(s16.ymm, ru) == spec_read_ymm_concrete(s15.ymm, ru));
        assert(spec_read_ymm_concrete(s15.ymm, ru) == spec_read_ymm_concrete(s14.ymm, ru));
        assert(spec_read_ymm_concrete(s14.ymm, ru) == spec_read_ymm_concrete(s13.ymm, ru));
        assert(spec_read_ymm_concrete(s13.ymm, ru) == spec_read_ymm_concrete(s12.ymm, ru));
        assert(spec_read_ymm_concrete(s12.ymm, ru) == spec_read_ymm_concrete(s11.ymm, ru));
        assert(spec_read_ymm_concrete(s11.ymm, ru) == spec_read_ymm_concrete(s10.ymm, ru));
        assert(s16.ymm[r * 32 + k] == spec_read_ymm_concrete(s16.ymm, ru)[k]);
        if r == 6 {
            assert(spec_read_ymm_concrete(s10.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
            assert(spec_read_ymm_concrete(s1.ymm, 6u8)[k] == s0.mem[((rsp as int) + k) as u64]);
        } else if r == 7 {
            assert(spec_read_ymm_concrete(s10.ymm, 7u8) == spec_read_ymm_concrete(s2.ymm, 7u8));
            assert(spec_read_ymm_concrete(s2.ymm, 7u8)[k] == s0.mem[((rsp as int) + 16 + k) as u64]);
        } else if r == 8 {
            assert(spec_read_ymm_concrete(s10.ymm, 8u8) == spec_read_ymm_concrete(s3.ymm, 8u8));
            assert(spec_read_ymm_concrete(s3.ymm, 8u8)[k] == s0.mem[((rsp as int) + 32 + k) as u64]);
        } else if r == 9 {
            assert(spec_read_ymm_concrete(s10.ymm, 9u8) == spec_read_ymm_concrete(s4.ymm, 9u8));
            assert(spec_read_ymm_concrete(s4.ymm, 9u8)[k] == s0.mem[((rsp as int) + 48 + k) as u64]);
        } else if r == 10 {
            assert(spec_read_ymm_concrete(s10.ymm, 10u8) == spec_read_ymm_concrete(s5.ymm, 10u8));
            assert(spec_read_ymm_concrete(s5.ymm, 10u8)[k] == s0.mem[((rsp as int) + 64 + k) as u64]);
        } else if r == 11 {
            assert(spec_read_ymm_concrete(s10.ymm, 11u8) == spec_read_ymm_concrete(s6.ymm, 11u8));
            assert(spec_read_ymm_concrete(s6.ymm, 11u8)[k] == s0.mem[((rsp as int) + 80 + k) as u64]);
        } else if r == 12 {
            assert(spec_read_ymm_concrete(s10.ymm, 12u8) == spec_read_ymm_concrete(s7.ymm, 12u8));
            assert(spec_read_ymm_concrete(s7.ymm, 12u8)[k] == s0.mem[((rsp as int) + 96 + k) as u64]);
        } else if r == 13 {
            assert(spec_read_ymm_concrete(s10.ymm, 13u8) == spec_read_ymm_concrete(s8.ymm, 13u8));
            assert(spec_read_ymm_concrete(s8.ymm, 13u8)[k] == s0.mem[((rsp as int) + 112 + k) as u64]);
        } else if r == 14 {
            assert(spec_read_ymm_concrete(s10.ymm, 14u8) == spec_read_ymm_concrete(s9.ymm, 14u8));
            assert(spec_read_ymm_concrete(s9.ymm, 14u8)[k] == s0.mem[((rsp as int) + 128 + k) as u64]);
        } else {
            assert(spec_read_ymm_concrete(s10.ymm, 15u8)[k] == s0.mem[((rsp as int) + 144 + k) as u64]);
        }
        assert(((rsp as int) + (r - 6) * 16 + k) as u64 == ((rsp as int) + (r - 6) * 16 + k) as u64);
        assert(s0.mem[((rsp as int) + (r - 6) * 16 + k) as u64] == s_entry.ymm[r * 32 + k]);
    }
    assert forall|r: int, k: int|
        0 <= r < 6 && 0 <= k < 32 implies #[trigger] s17.ymm[r * 32 + k] == 0u8 by {
        assert forall|b: u8| (b ^ b) == 0u8 by {
            assert((b ^ b) == 0u8) by (bit_vector);
        }
        if k < 16 {
            assert(s17.ymm[r * 32 + k] == s16.ymm[r * 32 + k]);
            let ru = r as u8;
            assert(s16.ymm[r * 32 + k] == spec_read_ymm_concrete(s16.ymm, ru)[k]);
            if r == 0 {
                assert(spec_read_ymm_concrete(s16.ymm, 0u8) == spec_read_ymm_concrete(s11.ymm, 0u8));
                assert(spec_read_ymm_concrete(s11.ymm, 0u8)[k] == 0u8);
            } else if r == 1 {
                assert(spec_read_ymm_concrete(s16.ymm, 1u8) == spec_read_ymm_concrete(s12.ymm, 1u8));
                assert(spec_read_ymm_concrete(s12.ymm, 1u8)[k] == 0u8);
            } else if r == 2 {
                assert(spec_read_ymm_concrete(s16.ymm, 2u8) == spec_read_ymm_concrete(s13.ymm, 2u8));
                assert(spec_read_ymm_concrete(s13.ymm, 2u8)[k] == 0u8);
            } else if r == 3 {
                assert(spec_read_ymm_concrete(s16.ymm, 3u8) == spec_read_ymm_concrete(s14.ymm, 3u8));
                assert(spec_read_ymm_concrete(s14.ymm, 3u8)[k] == 0u8);
            } else if r == 4 {
                assert(spec_read_ymm_concrete(s16.ymm, 4u8) == spec_read_ymm_concrete(s15.ymm, 4u8));
                assert(spec_read_ymm_concrete(s15.ymm, 4u8)[k] == 0u8);
            } else {
                assert(spec_read_ymm_concrete(s16.ymm, 5u8)[k] == 0u8);
            }
        }
    }
    assert forall|r: int, k: int|
        0 <= r < 16 && 16 <= k < 32 implies #[trigger] s17.ymm[r * 32 + k] == 0u8 by {
        assert(spec_read_ymm_concrete(s17.ymm, r as u8)[k] == 0u8);
    }
    s17
}

#[verifier::spinoff_prover]
pub proof fn lemma_reg32_of_reg64(s: SpecConcreteState, r: u8)
    requires
        s.regs.len() == 128,
        r < 16u8,
    ensures
        spec_read_reg_concrete(s.regs, r, Width::W32, true) == (spec_reg64(s, r) & 0xffff_ffffu64),
{
    assert(spec_read_reg_concrete(s.regs, r, Width::W32, true) == spec_pack_u64(
        s.regs[r * 8 + 0], s.regs[r * 8 + 1], s.regs[r * 8 + 2], s.regs[r * 8 + 3], 0u8, 0u8, 0u8, 0u8,
    )) by {
        reveal(spec_read_reg_concrete);
    };
    assert(spec_reg64(s, r) == spec_pack_u64(
        s.regs[r * 8 + 0], s.regs[r * 8 + 1], s.regs[r * 8 + 2], s.regs[r * 8 + 3],
        s.regs[r * 8 + 4], s.regs[r * 8 + 5], s.regs[r * 8 + 6], s.regs[r * 8 + 7],
    )) by {
        reveal(spec_read_reg_concrete);
    };
    let b0 = s.regs[r * 8 + 0];
    let b1 = s.regs[r * 8 + 1];
    let b2 = s.regs[r * 8 + 2];
    let b3 = s.regs[r * 8 + 3];
    let b4 = s.regs[r * 8 + 4];
    let b5 = s.regs[r * 8 + 5];
    let b6 = s.regs[r * 8 + 6];
    let b7 = s.regs[r * 8 + 7];
    assert(spec_pack_u64(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8)
        == (spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) & 0xffff_ffffu64)) by (bit_vector);
}

/// Execute the identical 12-instruction ML-KEM constant setup (56 bytes):
/// `ymm12 = 3329`, `ymm13 = -3327`, `ymm14 = 20159`, `ymm15 = 512`.
#[verifier::spinoff_prover]
pub proof fn lemma_mlkem_const_setup(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 56 <= (u64::MAX as nat) + 1,
        off + 56 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 12 <= exts.len(),
        code.subrange(off as int, (off + 56) as int) == seq![
            0xb8u8, 0x01u8, 0x0du8, 0x00u8, 0x00u8,
            0xc5u8, 0x79u8, 0x6eu8, 0xe0u8,
            0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xe4u8,
            0xb8u8, 0x01u8, 0xf3u8, 0x00u8, 0x00u8,
            0xc5u8, 0x79u8, 0x6eu8, 0xe8u8,
            0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xedu8,
            0xb8u8, 0xbfu8, 0x4eu8, 0x00u8, 0x00u8,
            0xc5u8, 0x79u8, 0x6eu8, 0xf0u8,
            0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xf6u8,
            0xb8u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8,
            0xc5u8, 0x79u8, 0x6eu8, 0xf8u8,
            0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xffu8,
        ],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s_end),
        s_end.regs.len() == 128,
        s_end.ymm.len() == 512,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.rip == code_base.wrapping_add((off + 56) as u64),
        forall|r: u8| r < 16u8 && r != REG_RAX ==> spec_reg64(s_end, r) == spec_reg64(s0, r),
        forall|r: u8| r < 12u8 ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        spec_mlkem_const_ymms(s_end),
{
    let bs = code.subrange(off as int, (off + 56) as int);
    assert(forall|j: int| 0 <= j < 56 ==> code[(off as int) + j] == bs[j]);
    let mut s = s0;

    // Helper pattern repeated 4 times: mov eax, imm; vmovd xmm(dst), eax; vpbroadcastw ymm(dst), xmm(dst)
    assert(0x01u8 == (0x0d01u32 & 0xffu32) as u8 && 0x0du8 == ((0x0d01u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0d01u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0d01u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x01u8 == (0xf301u32 & 0xffu32) as u8 && 0xf3u8 == ((0xf301u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0xf301u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0xf301u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0xbfu8 == (0x4ebfu32 & 0xffu32) as u8 && 0x4eu8 == ((0x4ebfu32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x4ebfu32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x4ebfu32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x79u8 == (0x00u8 | 0x79u8) as u8) by (bit_vector);
    assert(0x42u8 == (0x00u8 | 0x40u8 | 0x00u8 | 2u8) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, (off + 1) as int, 0x0d01u32);
    lemma_decode_mov_ri32(code, (off + 0) as int, s.rip, REG_RAX, 0x0d01u32);
    let s1 = lemma_step_mov_ri(code, code_base, exts[(idx + 0) as int], s, 5usize, Width::W32, true, REG_RAX, 0x0d01u64);
    lemma_reg32_of_reg64(s1, REG_RAX);
    lemma_exec_one(code, code_base, exts, idx, s0, s1); s = s1;
    lemma_decode_vmovd_xmm_r32(code, (off + 5) as int, s.rip, 12u8, REG_RAX);
    let s2 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[(idx + 1) as int], s, 4usize, 12u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s2, 1); s = s2;
    lemma_decode_vpbroadcast_reg(code, (off + 9) as int, s.rip, SimdElemWidth::W16, 0x79u8, 12u8, 12u8);
    let s3 = lemma_step_vpbroadcast_reg(code, code_base, exts[(idx + 2) as int], s, 5usize, SimdElemWidth::W16, 12u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s3, 2); s = s3;

    lemma_read_u32_le_hs(code, (off + 15) as int, 0xf301u32);
    lemma_decode_mov_ri32(code, (off + 14) as int, s.rip, REG_RAX, 0xf301u32);
    let s4 = lemma_step_mov_ri(code, code_base, exts[(idx + 3) as int], s, 5usize, Width::W32, true, REG_RAX, 0xf301u64);
    lemma_reg32_of_reg64(s4, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s4, 3); s = s4;
    lemma_decode_vmovd_xmm_r32(code, (off + 19) as int, s.rip, 13u8, REG_RAX);
    let s5 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[(idx + 4) as int], s, 4usize, 13u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s5, 4); s = s5;
    lemma_decode_vpbroadcast_reg(code, (off + 23) as int, s.rip, SimdElemWidth::W16, 0x79u8, 13u8, 13u8);
    let s6 = lemma_step_vpbroadcast_reg(code, code_base, exts[(idx + 5) as int], s, 5usize, SimdElemWidth::W16, 13u8, 13u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s6, 5); s = s6;

    lemma_read_u32_le_hs(code, (off + 29) as int, 0x4ebfu32);
    lemma_decode_mov_ri32(code, (off + 28) as int, s.rip, REG_RAX, 0x4ebfu32);
    let s7 = lemma_step_mov_ri(code, code_base, exts[(idx + 6) as int], s, 5usize, Width::W32, true, REG_RAX, 0x4ebfu64);
    lemma_reg32_of_reg64(s7, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s7, 6); s = s7;
    lemma_decode_vmovd_xmm_r32(code, (off + 33) as int, s.rip, 14u8, REG_RAX);
    let s8 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[(idx + 7) as int], s, 4usize, 14u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s8, 7); s = s8;
    lemma_decode_vpbroadcast_reg(code, (off + 37) as int, s.rip, SimdElemWidth::W16, 0x79u8, 14u8, 14u8);
    let s9 = lemma_step_vpbroadcast_reg(code, code_base, exts[(idx + 8) as int], s, 5usize, SimdElemWidth::W16, 14u8, 14u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s9, 8); s = s9;

    lemma_read_u32_le_hs(code, (off + 43) as int, 0x0200u32);
    lemma_decode_mov_ri32(code, (off + 42) as int, s.rip, REG_RAX, 0x0200u32);
    let s10 = lemma_step_mov_ri(code, code_base, exts[(idx + 9) as int], s, 5usize, Width::W32, true, REG_RAX, 0x0200u64);
    lemma_reg32_of_reg64(s10, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s10, 9); s = s10;
    lemma_decode_vmovd_xmm_r32(code, (off + 47) as int, s.rip, 15u8, REG_RAX);
    let s11 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[(idx + 10) as int], s, 4usize, 15u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s11, 10); s = s11;
    lemma_decode_vpbroadcast_reg(code, (off + 51) as int, s.rip, SimdElemWidth::W16, 0x79u8, 15u8, 15u8);
    let s12 = lemma_step_vpbroadcast_reg(code, code_base, exts[(idx + 11) as int], s, 5usize, SimdElemWidth::W16, 15u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s, s12, 11);
    assert((0x0d01u64 & 0xffffu64) as u16 == 0x0d01u16) by (bit_vector);
    assert((0xf301u64 & 0xffffu64) as u16 == 0xf301u16) by (bit_vector);
    assert((0x4ebfu64 & 0xffffu64) as u16 == 0x4ebfu16) by (bit_vector);
    assert((0x0200u64 & 0xffffu64) as u16 == 0x0200u16) by (bit_vector);
    assert((0x0d01u32 as u16) as i16 == 3329i16) by (bit_vector);
    assert((0xf301u32 as u16) as i16 == -3327i16) by (bit_vector);
    assert((0x4ebfu32 as u16) as i16 == 20159i16) by (bit_vector);
    assert((0x0200u32 as u16) as i16 == 512i16) by (bit_vector);
    assert forall|r: u8| r < 16u8 && r != REG_RAX implies spec_reg64(s12, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s1, r) == spec_reg64(s0, r));
        assert(spec_reg64(s4, r) == spec_reg64(s3, r));
        assert(spec_reg64(s7, r) == spec_reg64(s6, r));
        assert(spec_reg64(s10, r) == spec_reg64(s9, r));
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s12.ymm, 12u8), k) == 3329i16 by {
        assert(spec_ymm_u16(spec_read_ymm_concrete(s2.ymm, 12u8), 0) == 0x0d01u16);
        assert(spec_ymm_u16(spec_read_ymm_concrete(s3.ymm, 12u8), k) == 0x0d01u16);
        assert(spec_read_ymm_concrete(s12.ymm, 12u8) == spec_read_ymm_concrete(s3.ymm, 12u8));
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s12.ymm, 13u8), k) == -3327i16 by {
        assert(spec_ymm_u16(spec_read_ymm_concrete(s5.ymm, 13u8), 0) == 0xf301u16);
        assert(spec_ymm_u16(spec_read_ymm_concrete(s6.ymm, 13u8), k) == 0xf301u16);
        assert(spec_read_ymm_concrete(s12.ymm, 13u8) == spec_read_ymm_concrete(s6.ymm, 13u8));
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s12.ymm, 14u8), k) == 20159i16 by {
        assert(spec_ymm_u16(spec_read_ymm_concrete(s8.ymm, 14u8), 0) == 0x4ebfu16);
        assert(spec_ymm_u16(spec_read_ymm_concrete(s9.ymm, 14u8), k) == 0x4ebfu16);
        assert(spec_read_ymm_concrete(s12.ymm, 14u8) == spec_read_ymm_concrete(s9.ymm, 14u8));
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s12.ymm, 15u8), k) == 512i16 by {
        assert(spec_ymm_u16(spec_read_ymm_concrete(s11.ymm, 15u8), 0) == 0x0200u16);
        assert(spec_ymm_u16(spec_read_ymm_concrete(s12.ymm, 15u8), k) == 0x0200u16);
    }
    s12
}

#[verifier::spinoff_prover]
pub proof fn lemma_i16_wrapping_mul_comm(a: i16, b: i16)
    ensures
        a.wrapping_mul(b) == b.wrapping_mul(a),
{
    lemma_i16_wrapping_mul_as_u16(a, b);
    lemma_i16_wrapping_mul_as_u16(b, a);
    assert((a as int) * (b as int) == (b as int) * (a as int)) by (nonlinear_arith);
    let lhs = a.wrapping_mul(b);
    let rhs = b.wrapping_mul(a);
    assert((lhs as u16) == (rhs as u16));
    assert((lhs as u16) == (rhs as u16) ==> lhs == rhs) by (bit_vector);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mulhw_i16_comm(a: i16, b: i16)
    ensures
        spec_mulhw_i16(a, b) == spec_mulhw_i16(b, a),
{
    assert((a as i32) * (b as i32) == (b as i32) * (a as i32)) by (nonlinear_arith);
}

/// Composite 5-instruction Montgomery multiply (20 bytes, all regs < 16 with `src1 < 16, src2 < 8, dst < 8`):
///   `vpmullw ymm3, ymm(src1), ymm(src2)`
///   `vpmulhw ymm4, ymm(src1), ymm(src2)`
///   `vpmullw ymm3, ymm13, ymm3`
///   `vpmulhw ymm3, ymm12, ymm3`
///   `vpsubw  ymm(dst), ymm4, ymm3`
#[verifier::spinoff_prover]
pub proof fn lemma_step_mont_mul_ymm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
    dst: u8,
    src1: u8,
    src2: u8,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 20 <= (u64::MAX as nat) + 1,
        off + 20 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 5 <= exts.len(),
        dst < 8u8,
        src1 < 16u8,
        src2 < 8u8,
        src1 != 3u8 && src2 != 3u8,
        code[off as int] == 0xc5u8,
        code[(off + 1) as int] == (0x80u8 | ((src1 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[(off + 2) as int] == 0xd5u8,
        code[(off + 3) as int] == spec_modrm_byte(3u8, 3u8, src2),
        code[(off + 4) as int] == 0xc5u8,
        code[(off + 5) as int] == (0x80u8 | ((src1 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[(off + 6) as int] == 0xe5u8,
        code[(off + 7) as int] == spec_modrm_byte(3u8, 4u8, src2),
        code.subrange((off + 8) as int, (off + 16) as int) == seq![
            0xc5u8, 0x95u8, 0xd5u8, 0xdbu8,
            0xc5u8, 0x9du8, 0xe5u8, 0xdbu8,
        ],
        code[(off + 16) as int] == 0xc5u8,
        code[(off + 17) as int] == 0xddu8,
        code[(off + 18) as int] == 0xf9u8,
        code[(off + 19) as int] == spec_modrm_byte(3u8, dst, 3u8),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 20) as u64),
        forall|r: u8|
            r < 16u8 && r != dst && r != 3u8 && r != 4u8
                ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        spec_mlkem_const_ymms(s_end),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, dst), k)
                == spec_mont_i16(
                    spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, src1), k),
                    spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, src2), k),
                ),
{
    let a = spec_read_ymm_concrete(s0.ymm, src1);
    let b = spec_read_ymm_concrete(s0.ymm, src2);
    let bs = code.subrange((off + 8) as int, (off + 16) as int);
    assert(forall|j: int| 0 <= j < 8 ==> code[(off + 8) as int + j] == bs[j]);

    assert((((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((13u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0x95u8) by (bit_vector);
    assert((((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((12u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0x9du8) by (bit_vector);
    assert((((if dst >= 8u8 { 0u8 } else { 0x80u8 }) | ((4u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0xddu8)
        by (bit_vector) requires dst < 8u8;
    lemma_decode_vex2_bin_rr(code, (off + 0) as int, s0.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, src1, src2);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 4usize, SimdAluOp::Vpmullw, true, 3u8, src1, src2);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex2_bin_rr(code, (off + 4) as int, s1.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 4u8, src1, src2);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpmulhw, true, 4u8, src1, src2);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vex2_bin_rr(code, (off + 8) as int, s2.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, 13u8, 3u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpmullw, true, 3u8, 13u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_vex2_bin_rr(code, (off + 12) as int, s3.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 3u8, 12u8, 3u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpmulhw, true, 3u8, 12u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_vex2_bin_rr(code, (off + 16) as int, s4.rip, true, 0xf9u8, SimdAluOp::Vpsubw, dst, 4u8, 3u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpsubw, true, dst, 4u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, dst), k)
            == spec_mont_i16(spec_ymm_i16(a, k), spec_ymm_i16(b, k)) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, a, b, k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, a, b, k);
        let s1_y3 = spec_read_ymm_concrete(s1.ymm, 3u8);
        let s2_y4 = spec_read_ymm_concrete(s2.ymm, 4u8);
        let s3_y3 = spec_read_ymm_concrete(s3.ymm, 3u8);
        let s4_y3 = spec_read_ymm_concrete(s4.ymm, 3u8);
        assert(spec_ymm_i16(s1_y3, k) == spec_ymm_i16(a, k).wrapping_mul(spec_ymm_i16(b, k)));
        assert(spec_ymm_i16(s2_y4, k) == spec_mulhw_i16(spec_ymm_i16(a, k), spec_ymm_i16(b, k)));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, spec_read_ymm_concrete(s0.ymm, 13u8), s1_y3, k);
        assert(spec_ymm_i16(s3_y3, k) == (-3327i16).wrapping_mul(spec_ymm_i16(s1_y3, k)));
        lemma_i16_wrapping_mul_comm(-3327i16, spec_ymm_i16(s1_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, spec_read_ymm_concrete(s0.ymm, 12u8), s3_y3, k);
        assert(spec_ymm_i16(s4_y3, k) == spec_mulhw_i16(3329i16, spec_ymm_i16(s3_y3, k)));
        lemma_mulhw_i16_comm(3329i16, spec_ymm_i16(s3_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, s2_y4, s4_y3, k);
    }
    s5
}

/// Composite 5-instruction Barrett reduction (21 bytes, `reg < 8`):
///   `vpmulhw ymm3, ymm14, ymm(reg)`
///   `vpaddw  ymm3, ymm15, ymm3`
///   `vpsraw  ymm3, ymm3, 0xa`
///   `vpmullw ymm3, ymm12, ymm3`
///   `vpsubw  ymm(reg), ymm(reg), ymm3`
#[verifier::spinoff_prover]
pub proof fn lemma_step_barrett_ymm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
    reg: u8,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 21 <= (u64::MAX as nat) + 1,
        off + 21 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 5 <= exts.len(),
        reg < 8u8,
        reg != 3u8,
        code[off as int] == 0xc5u8,
        code[(off + 1) as int] == 0x8du8,
        code[(off + 2) as int] == 0xe5u8,
        code[(off + 3) as int] == spec_modrm_byte(3u8, 3u8, reg),
        code.subrange((off + 4) as int, (off + 17) as int) == seq![
            0xc5u8, 0x85u8, 0xfdu8, 0xdbu8,
            0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8,
            0xc5u8, 0x9du8, 0xd5u8, 0xdbu8,
        ],
        code[(off + 17) as int] == 0xc5u8,
        code[(off + 18) as int] == (0x80u8 | ((reg ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[(off + 19) as int] == 0xf9u8,
        code[(off + 20) as int] == spec_modrm_byte(3u8, reg, 3u8),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 21) as u64),
        forall|r: u8|
            r < 16u8 && r != reg && r != 3u8
                ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        spec_mlkem_const_ymms(s_end),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, reg), k)
                == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, reg), k)),
{
    let a = spec_read_ymm_concrete(s0.ymm, reg);
    let bs = code.subrange((off + 4) as int, (off + 17) as int);
    assert(forall|j: int| 0 <= j < 13 ==> code[(off + 4) as int + j] == bs[j]);

    assert((((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((14u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0x8du8) by (bit_vector);
    assert((((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0x85u8) by (bit_vector);
    assert((0x80u8 | ((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8 == 0xe5u8) by (bit_vector);
    assert((((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((12u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0x9du8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, (off + 0) as int, s0.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 3u8, 14u8, reg);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 4usize, SimdAluOp::Vpmulhw, true, 3u8, 14u8, reg);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex2_bin_rr(code, (off + 4) as int, s1.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 3u8, 15u8, 3u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpaddw, true, 3u8, 15u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vex2_shift_imm(code, (off + 8) as int, s2.rip, 0x71u8, 4u8, SimdShiftImmOp::Vpsraw, 3u8, 3u8, 10u8);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 5usize, SimdShiftImmOp::Vpsraw, 3u8, 3u8, 10u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_vex2_bin_rr(code, (off + 13) as int, s3.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, 12u8, 3u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpmullw, true, 3u8, 12u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_vex2_bin_rr(code, (off + 17) as int, s4.rip, true, 0xf9u8, SimdAluOp::Vpsubw, reg, reg, 3u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpsubw, true, reg, reg, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, reg), k)
            == spec_barrett_i16(spec_ymm_i16(a, k)) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, spec_read_ymm_concrete(s0.ymm, 14u8), a, k);
        lemma_mulhw_i16_comm(20159i16, spec_ymm_i16(a, k));
        let s1_y3 = spec_read_ymm_concrete(s1.ymm, 3u8);
        let s2_y3 = spec_read_ymm_concrete(s2.ymm, 3u8);
        let s3_y3 = spec_read_ymm_concrete(s3.ymm, 3u8);
        let s4_y3 = spec_read_ymm_concrete(s4.ymm, 3u8);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, spec_read_ymm_concrete(s0.ymm, 15u8), s1_y3, k);
        let y_s1: i16 = spec_ymm_i16(s1_y3, k);
        assert((512i16).wrapping_add(y_s1) == y_s1.wrapping_add(512i16)) by (bit_vector);
        lemma_ymm_i16_vpsraw(s2_y3, 10u8, k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, spec_read_ymm_concrete(s0.ymm, 12u8), s3_y3, k);
        lemma_i16_wrapping_mul_comm(3329i16, spec_ymm_i16(s3_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, a, s4_y3, k);
    }
    s5
}

/// Composite 3-instruction `caddq` (13 bytes, `reg < 8, reg != 3`):
///   `vpsraw ymm3, ymm(reg), 0xf`
///   `vpand  ymm3, ymm12, ymm3`
///   `vpaddw ymm(reg), ymm(reg), ymm3`
#[verifier::spinoff_prover]
pub proof fn lemma_step_caddq_ymm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
    reg: u8,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 13 <= (u64::MAX as nat) + 1,
        off + 13 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 3 <= exts.len(),
        reg < 8u8,
        reg != 3u8,
        code[off as int] == 0xc5u8,
        code[(off + 1) as int] == 0xe5u8,
        code[(off + 2) as int] == 0x71u8,
        code[(off + 3) as int] == spec_modrm_byte(3u8, 4u8, reg),
        code[(off + 4) as int] == 0x0fu8,
        code.subrange((off + 5) as int, (off + 9) as int) == seq![0xc5u8, 0x9du8, 0xdbu8, 0xdbu8],
        code[(off + 9) as int] == 0xc5u8,
        code[(off + 10) as int] == (0x80u8 | ((reg ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8,
        code[(off + 11) as int] == 0xfdu8,
        code[(off + 12) as int] == spec_modrm_byte(3u8, reg, 3u8),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 3) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 13) as u64),
        forall|r: u8|
            r < 16u8 && r != reg && r != 3u8
                ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        spec_mlkem_const_ymms(s_end),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, reg), k)
                == spec_caddq_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, reg), k)),
{
    let a = spec_read_ymm_concrete(s0.ymm, reg);
    let bs = code.subrange((off + 5) as int, (off + 9) as int);
    assert(forall|j: int| 0 <= j < 4 ==> code[(off + 5) as int + j] == bs[j]);

    assert((0x80u8 | ((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8 == 0xe5u8) by (bit_vector);
    assert((((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((12u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8 == 0x9du8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, (off + 0) as int, s0.rip, 0x71u8, 4u8, SimdShiftImmOp::Vpsraw, 3u8, reg, 15u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdShiftImmOp::Vpsraw, 3u8, reg, 15u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex2_bin_rr(code, (off + 5) as int, s1.rip, true, 0xdbu8, SimdAluOp::Vpand, 3u8, 12u8, 3u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpand, true, 3u8, 12u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vex2_bin_rr(code, (off + 9) as int, s2.rip, true, 0xfdu8, SimdAluOp::Vpaddw, reg, reg, 3u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpaddw, true, reg, reg, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_i16(spec_read_ymm_concrete(s3.ymm, reg), k)
            == spec_caddq_i16(spec_ymm_i16(a, k)) by {
        lemma_ymm_i16_vpsraw(a, 15u8, k);
        let s1_y3 = spec_read_ymm_concrete(s1.ymm, 3u8);
        let s2_y3 = spec_read_ymm_concrete(s2.ymm, 3u8);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpand, spec_read_ymm_concrete(s0.ymm, 12u8), s1_y3, k);
        let y_s1: i16 = spec_ymm_i16(s1_y3, k);
        assert((3329i16 & y_s1) == (y_s1 & 3329i16)) by (bit_vector);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, a, s2_y3, k);
    }
    s3
}

/// Composite 5-instruction Barrett reduction on `ymm8` (22 bytes, `invntt`):
///   `vpmulhw ymm3, ymm8, ymm14`
///   `vpaddw  ymm3, ymm15, ymm3`
///   `vpsraw  ymm3, ymm3, 0xa`
///   `vpmullw ymm3, ymm12, ymm3`
///   `vpsubw  ymm8, ymm8, ymm3`
#[verifier::spinoff_prover]
pub proof fn lemma_step_barrett_ymm8(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 22 <= (u64::MAX as nat) + 1,
        off + 22 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 5 <= exts.len(),
        code.subrange(off as int, (off + 22) as int) == seq![
            0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8,
            0xc5u8, 0x85u8, 0xfdu8, 0xdbu8,
            0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8,
            0xc5u8, 0x9du8, 0xd5u8, 0xdbu8,
            0xc5u8, 0x3du8, 0xf9u8, 0xc3u8,
        ],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 22) as u64),
        forall|r: u8|
            r < 16u8 && r != 8u8 && r != 3u8
                ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        spec_mlkem_const_ymms(s_end),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, 8u8), k)
                == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 8u8), k)),
{
    let a = spec_read_ymm_concrete(s0.ymm, 8u8);
    let bs = code.subrange(off as int, (off + 22) as int);
    assert(forall|j: int| 0 <= j < 22 ==> code[off as int + j] == bs[j]);

    assert(0xc1u8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 14u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x3du8 == (((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x85u8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xe5u8 == (0x80u8 | ((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x9du8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x3du8 == ((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    lemma_decode_vex3_bin_rr(code, (off + 0) as int, s0.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 3u8, 8u8, 14u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdAluOp::Vpmulhw, true, 3u8, 8u8, 14u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex2_bin_rr(code, (off + 5) as int, s1.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 3u8, 15u8, 3u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpaddw, true, 3u8, 15u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vex2_shift_imm(code, (off + 9) as int, s2.rip, 0x71u8, 4u8, SimdShiftImmOp::Vpsraw, 3u8, 3u8, 10u8);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 5usize, SimdShiftImmOp::Vpsraw, 3u8, 3u8, 10u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_vex2_bin_rr(code, (off + 14) as int, s3.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, 12u8, 3u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpmullw, true, 3u8, 12u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_vex2_bin_rr(code, (off + 18) as int, s4.rip, true, 0xf9u8, SimdAluOp::Vpsubw, 8u8, 8u8, 3u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpsubw, true, 8u8, 8u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(a, k)) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, a, spec_read_ymm_concrete(s0.ymm, 14u8), k);
        let s1_y3 = spec_read_ymm_concrete(s1.ymm, 3u8);
        let s2_y3 = spec_read_ymm_concrete(s2.ymm, 3u8);
        let s3_y3 = spec_read_ymm_concrete(s3.ymm, 3u8);
        let s4_y3 = spec_read_ymm_concrete(s4.ymm, 3u8);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, spec_read_ymm_concrete(s0.ymm, 15u8), s1_y3, k);
        let y_s1: i16 = spec_ymm_i16(s1_y3, k);
        assert((512i16).wrapping_add(y_s1) == y_s1.wrapping_add(512i16)) by (bit_vector);
        lemma_ymm_i16_vpsraw(s2_y3, 10u8, k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, spec_read_ymm_concrete(s0.ymm, 12u8), s3_y3, k);
        lemma_i16_wrapping_mul_comm(3329i16, spec_ymm_i16(s3_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, a, s4_y3, k);
    }
    s5
}

/// Composite 5-instruction Montgomery multiply `ymm9 = mont(ymm9, ymm2)` (20 bytes, `invntt`):
///   `vpmullw ymm3, ymm9, ymm2`
///   `vpmulhw ymm4, ymm9, ymm2`
///   `vpmullw ymm3, ymm13, ymm3`
///   `vpmulhw ymm3, ymm12, ymm3`
///   `vpsubw  ymm9, ymm4, ymm3`
#[verifier::spinoff_prover]
pub proof fn lemma_step_mont_mul_ymm9_src2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 20 <= (u64::MAX as nat) + 1,
        off + 20 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 5 <= exts.len(),
        code.subrange(off as int, (off + 20) as int) == seq![
            0xc5u8, 0xb5u8, 0xd5u8, 0xdau8,
            0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8,
            0xc5u8, 0x95u8, 0xd5u8, 0xdbu8,
            0xc5u8, 0x9du8, 0xe5u8, 0xdbu8,
            0xc5u8, 0x5du8, 0xf9u8, 0xcbu8,
        ],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 20) as u64),
        forall|r: u8|
            r < 16u8 && r != 9u8 && r != 3u8 && r != 4u8
                ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        spec_mlkem_const_ymms(s_end),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, 9u8), k)
                == spec_mont_i16(
                    spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 9u8), k),
                    spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k),
                ),
{
    let a = spec_read_ymm_concrete(s0.ymm, 9u8);
    let b = spec_read_ymm_concrete(s0.ymm, 2u8);
    let bs = code.subrange(off as int, (off + 20) as int);
    assert(forall|j: int| 0 <= j < 20 ==> code[off as int + j] == bs[j]);

    assert(0xb5u8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((9u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x95u8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x9du8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x5du8 == ((if 9u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((4u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    lemma_decode_vex2_bin_rr(code, (off + 0) as int, s0.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, 9u8, 2u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 4usize, SimdAluOp::Vpmullw, true, 3u8, 9u8, 2u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex2_bin_rr(code, (off + 4) as int, s1.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 4u8, 9u8, 2u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpmulhw, true, 4u8, 9u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vex2_bin_rr(code, (off + 8) as int, s2.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, 13u8, 3u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpmullw, true, 3u8, 13u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_vex2_bin_rr(code, (off + 12) as int, s3.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 3u8, 12u8, 3u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpmulhw, true, 3u8, 12u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_vex2_bin_rr(code, (off + 16) as int, s4.rip, true, 0xf9u8, SimdAluOp::Vpsubw, 9u8, 4u8, 3u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpsubw, true, 9u8, 4u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(a, k), spec_ymm_i16(b, k)) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, a, b, k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, a, b, k);
        let s1_y3 = spec_read_ymm_concrete(s1.ymm, 3u8);
        let s2_y4 = spec_read_ymm_concrete(s2.ymm, 4u8);
        let s3_y3 = spec_read_ymm_concrete(s3.ymm, 3u8);
        let s4_y3 = spec_read_ymm_concrete(s4.ymm, 3u8);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, spec_read_ymm_concrete(s0.ymm, 13u8), s1_y3, k);
        lemma_i16_wrapping_mul_comm(-3327i16, spec_ymm_i16(s1_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, spec_read_ymm_concrete(s0.ymm, 12u8), s3_y3, k);
        lemma_mulhw_i16_comm(3329i16, spec_ymm_i16(s3_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, s2_y4, s4_y3, k);
    }
    s5
}

/// Composite 5-instruction Montgomery multiply `ymm(r) = mont(ymm(r), ymm15)` (22 bytes, `r in {8, 9}`).
#[verifier::spinoff_prover]
pub proof fn lemma_step_mont_mul_ymm_hi_15(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
    r: u8,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 22 <= (u64::MAX as nat) + 1,
        off + 22 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 5 <= exts.len(),
        r == 8u8 || r == 9u8,
        code.subrange(off as int, (off + 22) as int) == (
            if r == 8u8 {
                seq![
                    0xc4u8, 0xc1u8, 0x3du8, 0xd5u8, 0xdfu8,
                    0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xe7u8,
                    0xc5u8, 0x95u8, 0xd5u8, 0xdbu8,
                    0xc5u8, 0x9du8, 0xe5u8, 0xdbu8,
                    0xc5u8, 0x5du8, 0xf9u8, 0xc3u8,
                ]
            } else {
                seq![
                    0xc4u8, 0xc1u8, 0x35u8, 0xd5u8, 0xdfu8,
                    0xc4u8, 0xc1u8, 0x35u8, 0xe5u8, 0xe7u8,
                    0xc5u8, 0x95u8, 0xd5u8, 0xdbu8,
                    0xc5u8, 0x9du8, 0xe5u8, 0xdbu8,
                    0xc5u8, 0x5du8, 0xf9u8, 0xcbu8,
                ]
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 22) as u64),
        forall|reg: u8|
            reg < 16u8 && reg != r && reg != 3u8 && reg != 4u8
                ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, reg) == spec_read_ymm_concrete(s0.ymm, reg),
        spec_mlkem_const_ymms(s_end),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, r), k)
                == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, r), k), 512i16),
{
    let a = spec_read_ymm_concrete(s0.ymm, r);
    let b = spec_read_ymm_concrete(s0.ymm, 15u8);
    let bs = code.subrange(off as int, (off + 22) as int);
    assert(forall|j: int| 0 <= j < 22 ==> code[off as int + j] == bs[j]);

    assert(0xc1u8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 15u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x3du8 == (((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x35u8 == (((9u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x95u8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x9du8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x5du8 == ((if r >= 8u8 { 0u8 } else { 0x80u8 }) | ((4u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector) requires r == 8u8 || r == 9u8;

    lemma_decode_vex3_bin_rr(code, (off + 0) as int, s0.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, r, 15u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdAluOp::Vpmullw, true, 3u8, r, 15u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex3_bin_rr(code, (off + 5) as int, s1.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 4u8, r, 15u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdAluOp::Vpmulhw, true, 4u8, r, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vex2_bin_rr(code, (off + 10) as int, s2.rip, true, 0xd5u8, SimdAluOp::Vpmullw, 3u8, 13u8, 3u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpmullw, true, 3u8, 13u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_vex2_bin_rr(code, (off + 14) as int, s3.rip, true, 0xe5u8, SimdAluOp::Vpmulhw, 3u8, 12u8, 3u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpmulhw, true, 3u8, 12u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_vex2_bin_rr(code, (off + 18) as int, s4.rip, true, 0xf9u8, SimdAluOp::Vpsubw, r, 4u8, 3u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpsubw, true, r, 4u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, r), k)
            == spec_mont_i16(spec_ymm_i16(a, k), 512i16) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, a, b, k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, a, b, k);
        let s1_y3 = spec_read_ymm_concrete(s1.ymm, 3u8);
        let s2_y4 = spec_read_ymm_concrete(s2.ymm, 4u8);
        let s3_y3 = spec_read_ymm_concrete(s3.ymm, 3u8);
        let s4_y3 = spec_read_ymm_concrete(s4.ymm, 3u8);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmullw, spec_read_ymm_concrete(s0.ymm, 13u8), s1_y3, k);
        lemma_i16_wrapping_mul_comm(-3327i16, spec_ymm_i16(s1_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpmulhw, spec_read_ymm_concrete(s0.ymm, 12u8), s3_y3, k);
        lemma_mulhw_i16_comm(3329i16, spec_ymm_i16(s3_y3, k));
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, s2_y4, s4_y3, k);
    }
    s5
}

/// Composite 3-instruction `caddq` on `ymm8` or `ymm9` (14 bytes, `invntt`).
#[verifier::spinoff_prover]
pub proof fn lemma_step_caddq_ymm_hi(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
    r: u8,
) -> (s_end: SpecConcreteState)
    requires
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        (code_base as nat) + off + 14 <= (u64::MAX as nat) + 1,
        off + 14 <= code.len(),
        code.len() <= usize::MAX as int,
        idx + 3 <= exts.len(),
        r == 8u8 || r == 9u8,
        code.subrange(off as int, (off + 14) as int) == (
            if r == 8u8 {
                seq![
                    0xc4u8, 0xc1u8, 0x65u8, 0x71u8, 0xe0u8, 0x0fu8,
                    0xc5u8, 0x9du8, 0xdbu8, 0xdbu8,
                    0xc5u8, 0x3du8, 0xfdu8, 0xc3u8,
                ]
            } else {
                seq![
                    0xc4u8, 0xc1u8, 0x65u8, 0x71u8, 0xe1u8, 0x0fu8,
                    0xc5u8, 0x9du8, 0xdbu8, 0xdbu8,
                    0xc5u8, 0x35u8, 0xfdu8, 0xcbu8,
                ]
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 3) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 14) as u64),
        forall|reg: u8|
            reg < 16u8 && reg != r && reg != 3u8
                ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, reg) == spec_read_ymm_concrete(s0.ymm, reg),
        spec_mlkem_const_ymms(s_end),
        forall|k: int|
            0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, r), k)
                == spec_caddq_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, r), k)),
{
    let a = spec_read_ymm_concrete(s0.ymm, r);
    let bs = code.subrange(off as int, (off + 14) as int);
    assert(forall|j: int| 0 <= j < 14 ==> code[off as int + j] == bs[j]);

    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if r >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector) requires r == 8u8 || r == 9u8;
    assert(0x65u8 == (((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x9du8 == ((if 3u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x3du8 == ((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x35u8 == ((if 9u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((9u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    lemma_decode_vex3_shift_imm(code, (off + 0) as int, s0.rip, 0x71u8, 4u8, SimdShiftImmOp::Vpsraw, 3u8, r, 15u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 0) as int], s0, 6usize, SimdShiftImmOp::Vpsraw, 3u8, r, 15u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex2_bin_rr(code, (off + 6) as int, s1.rip, true, 0xdbu8, SimdAluOp::Vpand, 3u8, 12u8, 3u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpand, true, 3u8, 12u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vex2_bin_rr(code, (off + 10) as int, s2.rip, true, 0xfdu8, SimdAluOp::Vpaddw, r, r, 3u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpaddw, true, r, r, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    assert forall|k: int|
        0 <= k < 16 implies spec_ymm_i16(spec_read_ymm_concrete(s3.ymm, r), k)
            == spec_caddq_i16(spec_ymm_i16(a, k)) by {
        lemma_ymm_i16_vpsraw(a, 15u8, k);
        let s1_y3 = spec_read_ymm_concrete(s1.ymm, 3u8);
        let s2_y3 = spec_read_ymm_concrete(s2.ymm, 3u8);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpand, spec_read_ymm_concrete(s0.ymm, 12u8), s1_y3, k);
        let y_s1: i16 = spec_ymm_i16(s1_y3, k);
        assert((3329i16 & y_s1) == (y_s1 & 3329i16)) by (bit_vector);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, a, s2_y3, k);
    }
    s3
}

} // verus!
