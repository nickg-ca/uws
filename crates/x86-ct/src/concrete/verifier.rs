//! Verus-verified executable `x86_64` constant-time abstract interpreter (`step_inst_ct_exec`,
//! `verify_function_ct_direct`, and `verify_function_ct_with_contracts`).
//!
//! Every accepted machine instruction step is proved in Verus to refine
//! [`spec_step_inst_ct`], which by [`lemma_step_ct_noninterference`] and
//! [`lemma_decoded_trace_ct_noninterference`] guarantees zero secret-dependent
//! branches, memory addresses, dynamic shift counts, `rep` counts, or variable-time
//! `div`/`idiv` operands across all concrete executions.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::isa::simd::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Executable Machine State & Memory Layout
// ============================================================================

/// Executable relational `x86_64` CPU state (`16` 64-bit GPRs = `128` `SecByte`s,
/// `16` 256-bit `YMM0..YMM15` regs = `512` `SecByte`s, `RFLAGS`, and public `RIP`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelCpu {
    pub regs: [SecByte; 128],
    pub ymm: [SecByte; 512],
    pub flags: RelFlags,
    pub rip: u64,
}

/// Immutable virtual memory layout & byte-granular permission maps (`0` = unmapped
/// guard band, `1` = read-only, `3` = read-write) for `.rdata`, stack, and arena.
pub struct MemLayout<'a> {
    pub rdata: &'a [u8],
    pub rdata_base: u64,
    pub extra_pub: &'a [u8],
    pub extra_pub_base: u64,
    pub stack_perm: &'a [u8],
    pub stack_base: u64,
    pub arena_perm: &'a [u8],
    pub arena_base: u64,
}


impl<'a> MemLayout<'a> {
    pub open spec fn wf(&self, stack_len: nat, arena_len: nat) -> bool {
        self.rdata@.len() <= 0x4000_0000
            && (self.rdata_base as int) + (self.rdata@.len() as int) <= (u64::MAX as int)
            && self.extra_pub@.len() <= 0x4000_0000
            && (self.extra_pub_base as int) + (self.extra_pub@.len() as int) <= (u64::MAX as int)
            && self.stack_perm@.len() == stack_len
            && stack_len <= 0x4000_0000
            && (self.stack_base as int) + (stack_len as int) <= (u64::MAX as int)
            && self.arena_perm@.len() == arena_len
            && arena_len <= 0x4000_0000
            && (self.arena_base as int) + (arena_len as int) <= (u64::MAX as int)
            && spec_ranges_disjoint(self.rdata_base, self.rdata@.len(), self.extra_pub_base, self.extra_pub@.len())
            && spec_ranges_disjoint(self.rdata_base, self.rdata@.len(), self.stack_base, stack_len)
            && spec_ranges_disjoint(self.rdata_base, self.rdata@.len(), self.arena_base, arena_len)
            && spec_ranges_disjoint(self.extra_pub_base, self.extra_pub@.len(), self.stack_base, stack_len)
            && spec_ranges_disjoint(self.extra_pub_base, self.extra_pub@.len(), self.arena_base, arena_len)
            && spec_ranges_disjoint(self.stack_base, stack_len, self.arena_base, arena_len)
            && (forall|i: int| 0 <= i < self.stack_perm@.len() ==> (
                #[trigger] self.stack_perm@[i] == 0u8
                || self.stack_perm@[i] == 1u8
                || self.stack_perm@[i] == 3u8
            ))
            && (forall|i: int| 0 <= i < self.arena_perm@.len() ==> (
                #[trigger] self.arena_perm@[i] == 0u8
                || self.arena_perm@[i] == 1u8
                || self.arena_perm@[i] == 3u8
            ))
    }

    pub fn check_wf(&self, stack_len: usize, arena_len: usize) -> (ok: bool)
        ensures
            ok == self.wf(stack_len as nat, arena_len as nat),
    {
        if self.rdata.len() > 0x4000_0000
            || self.extra_pub.len() > 0x4000_0000
            || self.stack_perm.len() != stack_len
            || stack_len > 0x4000_0000
            || self.arena_perm.len() != arena_len
            || arena_len > 0x4000_0000
        {
            return false;
        }
        let rlen = self.rdata.len() as u64;
        let elen = self.extra_pub.len() as u64;
        let slen = stack_len as u64;
        let alen = arena_len as u64;
        if self.rdata_base > u64::MAX - rlen
            || self.extra_pub_base > u64::MAX - elen
            || self.stack_base > u64::MAX - slen
            || self.arena_base > u64::MAX - alen
        {
            return false;
        }
        let d_re = rlen == 0 || elen == 0
            || self.rdata_base + rlen <= self.extra_pub_base
            || self.extra_pub_base + elen <= self.rdata_base;
        let d_rs = rlen == 0 || slen == 0
            || self.rdata_base + rlen <= self.stack_base
            || self.stack_base + slen <= self.rdata_base;
        let d_ra = rlen == 0 || alen == 0
            || self.rdata_base + rlen <= self.arena_base
            || self.arena_base + alen <= self.rdata_base;
        let d_es = elen == 0 || slen == 0
            || self.extra_pub_base + elen <= self.stack_base
            || self.stack_base + slen <= self.extra_pub_base;
        let d_ea = elen == 0 || alen == 0
            || self.extra_pub_base + elen <= self.arena_base
            || self.arena_base + alen <= self.extra_pub_base;
        let d_sa = slen == 0 || alen == 0
            || self.stack_base + slen <= self.arena_base
            || self.arena_base + alen <= self.stack_base;
        if !d_re || !d_rs || !d_ra || !d_es || !d_ea || !d_sa {
            return false;
        }
        let mut i: usize = 0;
        while i < self.stack_perm.len()
            invariant
                0 <= i <= self.stack_perm@.len(),
                forall|j: int| 0 <= j < i ==> (
                    #[trigger] self.stack_perm@[j] == 0u8
                    || self.stack_perm@[j] == 1u8
                    || self.stack_perm@[j] == 3u8
                ),
            decreases self.stack_perm@.len() - i,
        {
            let p = self.stack_perm[i];
            if p != 0 && p != 1 && p != 3 {
                return false;
            }
            i += 1;
        }
        let mut k: usize = 0;
        while k < self.arena_perm.len()
            invariant
                0 <= k <= self.arena_perm@.len(),
                forall|j: int| 0 <= j < k ==> (
                    #[trigger] self.arena_perm@[j] == 0u8
                    || self.arena_perm@[j] == 1u8
                    || self.arena_perm@[j] == 3u8
                ),
            decreases self.arena_perm@.len() - k,
        {
            let p = self.arena_perm[k];
            if p != 0 && p != 1 && p != 3 {
                return false;
            }
            k += 1;
        }
        true
    }
}

pub open spec fn spec_addr_readable(cfg: &MemLayout<'_>, a: u64) -> bool {
    if (cfg.rdata_base as int) <= (a as int) && (a as int) < (cfg.rdata_base as int) + cfg.rdata@.len() {
        true
    } else if (cfg.extra_pub_base as int) <= (a as int) && (a as int) < (cfg.extra_pub_base as int) + cfg.extra_pub@.len() {
        true
    } else if (cfg.stack_base as int) <= (a as int) && (a as int) < (cfg.stack_base as int) + cfg.stack_perm@.len() {
        cfg.stack_perm@[(a as int) - (cfg.stack_base as int)] >= 1u8
    } else if (cfg.arena_base as int) <= (a as int) && (a as int) < (cfg.arena_base as int) + cfg.arena_perm@.len() {
        cfg.arena_perm@[(a as int) - (cfg.arena_base as int)] >= 1u8
    } else {
        false
    }
}

pub open spec fn spec_addr_writable(cfg: &MemLayout<'_>, a: u64) -> bool {
    if (cfg.stack_base as int) <= (a as int) && (a as int) < (cfg.stack_base as int) + cfg.stack_perm@.len() {
        cfg.stack_perm@[(a as int) - (cfg.stack_base as int)] == 3u8
    } else if (cfg.arena_base as int) <= (a as int) && (a as int) < (cfg.arena_base as int) + cfg.arena_perm@.len() {
        cfg.arena_perm@[(a as int) - (cfg.arena_base as int)] == 3u8
    } else {
        false
    }
}

pub open spec fn spec_addr_byte(
    cfg: &MemLayout<'_>,
    stack: Seq<SecByte>,
    arena: Seq<SecByte>,
    a: u64,
) -> SecByte {
    if (cfg.rdata_base as int) <= (a as int) && (a as int) < (cfg.rdata_base as int) + cfg.rdata@.len() {
        SecByte::Public(cfg.rdata@[(a as int) - (cfg.rdata_base as int)])
    } else if (cfg.extra_pub_base as int) <= (a as int) && (a as int) < (cfg.extra_pub_base as int) + cfg.extra_pub@.len() {
        SecByte::Public(cfg.extra_pub@[(a as int) - (cfg.extra_pub_base as int)])
    } else if (cfg.stack_base as int) <= (a as int) && (a as int) < (cfg.stack_base as int) + stack.len() {
        stack[(a as int) - (cfg.stack_base as int)]
    } else if (cfg.arena_base as int) <= (a as int) && (a as int) < (cfg.arena_base as int) + arena.len() {
        arena[(a as int) - (cfg.arena_base as int)]
    } else {
        SecByte::Public(0u8)
    }
}


proof fn lemma_rel_mem_lookup(
    cpu: RelCpu,
    cfg: &MemLayout<'_>,
    stack: Seq<SecByte>,
    arena: Seq<SecByte>,
    a: u64,
)
    ensures
        spec_all_u64_set().contains(a),
        spec_mem_map(cfg, stack, arena).dom().contains(a),
        spec_mem_map(cfg, stack, arena)[a] == spec_addr_byte(cfg, stack, arena, a),
        spec_to_rel_state(cpu, cfg, stack, arena).mem_readable.dom().contains(a),
        spec_to_rel_state(cpu, cfg, stack, arena).mem_readable[a] == spec_addr_readable(cfg, a),
        spec_to_rel_state(cpu, cfg, stack, arena).mem_writable.dom().contains(a),
        spec_to_rel_state(cpu, cfg, stack, arena).mem_writable[a] == spec_addr_writable(cfg, a),
        !spec_to_rel_state(cpu, cfg, stack, arena).mem_sink[a],
        !spec_to_rel_state(cpu, cfg, stack, arena).mem_dma[a],
{
    lemma_all_u64_set_contains(a);
}

pub open spec fn spec_mem_map(
    cfg: &MemLayout<'_>,
    stack: Seq<SecByte>,
    arena: Seq<SecByte>,
) -> Map<u64, SecByte> {
    Map::new(spec_all_u64_set(), |a: u64| spec_addr_byte(cfg, stack, arena, a))
}

pub open spec fn spec_to_rel_state(
    cpu: RelCpu,
    cfg: &MemLayout<'_>,
    stack: Seq<SecByte>,
    arena: Seq<SecByte>,
) -> SpecRelState {
    SpecRelState {
        regs: cpu.regs@,
        ymm: Some(cpu.ymm@),
        flags: cpu.flags,
        if_flag: SecBit::Secret,
        rip: cpu.rip,
        irq_handler_rip: None,
        mem_readable: Map::new(spec_all_u64_set(), |a: u64| spec_addr_readable(cfg, a)),
        mem_writable: Map::new(spec_all_u64_set(), |a: u64| spec_addr_writable(cfg, a)),
        mem_sink: Map::new(spec_all_u64_set(), |_a: u64| false),
        mem_dma: Map::new(spec_all_u64_set(), |_a: u64| false),
        mem: spec_mem_map(cfg, stack, arena),
    }
}

// ============================================================================
// Verified Register, Word, & Memory Access Primitives
// ============================================================================

pub fn width_u8_exec(w: Width) -> (n: u8)
    ensures
        n == spec_width_u8(w),
        n == 1u8 || n == 2u8 || n == 4u8 || n == 8u8,
{
    match w {
        Width::W8 => 1,
        Width::W16 => 2,
        Width::W32 => 4,
        Width::W64 => 8,
    }
}


pub fn read_reg_rel_exec(regs: &[SecByte; 128], reg: u8, w: Width, has_rex: bool) -> (sw: SecWord)
    requires
        reg < 16,
    ensures
        sw == spec_read_reg_rel(regs@, reg, w, has_rex),
{
    proof { reveal(spec_read_reg_rel); }
    let n = w.byte_len();
    let base = (reg as usize) * 8;
    let b0 = regs[reg_byte_index_exec(reg, w, has_rex, 0)];
    let b1 = if n >= 2 { regs[base + 1] } else { SecByte::Public(0) };
    let b2 = if n >= 4 { regs[base + 2] } else { SecByte::Public(0) };
    let b3 = if n >= 4 { regs[base + 3] } else { SecByte::Public(0) };
    let b4 = if n >= 8 { regs[base + 4] } else { SecByte::Public(0) };
    let b5 = if n >= 8 { regs[base + 5] } else { SecByte::Public(0) };
    let b6 = if n >= 8 { regs[base + 6] } else { SecByte::Public(0) };
    let b7 = if n >= 8 { regs[base + 7] } else { SecByte::Public(0) };
    SecWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] }
}

pub fn write_reg_rel_exec(regs: &mut [SecByte; 128], reg: u8, w: Width, has_rex: bool, sw: SecWord)
    requires
        reg < 16,
    ensures
        final(regs)@ == spec_write_reg_rel(old(regs)@, reg, w, has_rex, sw),
{
    proof { reveal(spec_write_reg_rel); }
    let base = (reg as usize) * 8;
    match w {
        Width::W8 => {
            let idx = reg_byte_index_exec(reg, Width::W8, has_rex, 0);
            regs[idx] = sw.bytes[0];
        }
        Width::W16 => {
            regs[base] = sw.bytes[0];
            regs[base + 1] = sw.bytes[1];
        }
        Width::W32 => {
            regs[base] = sw.bytes[0];
            regs[base + 1] = sw.bytes[1];
            regs[base + 2] = sw.bytes[2];
            regs[base + 3] = sw.bytes[3];
            regs[base + 4] = SecByte::Public(0);
            regs[base + 5] = SecByte::Public(0);
            regs[base + 6] = SecByte::Public(0);
            regs[base + 7] = SecByte::Public(0);
        }
        Width::W64 => {
            regs[base] = sw.bytes[0];
            regs[base + 1] = sw.bytes[1];
            regs[base + 2] = sw.bytes[2];
            regs[base + 3] = sw.bytes[3];
            regs[base + 4] = sw.bytes[4];
            regs[base + 5] = sw.bytes[5];
            regs[base + 6] = sw.bytes[6];
            regs[base + 7] = sw.bytes[7];
        }
    }
    proof {
        assert(final(regs)@ =~= spec_write_reg_rel(old(regs)@, reg, w, has_rex, sw));
    }
}

pub fn word_from_public_exec(v: u64) -> (sw: SecWord)
    ensures
        sw == spec_word_from_public(v),
{
    SecWord {
        bytes: [
            SecByte::Public(extract_byte(v, 0)),
            SecByte::Public(extract_byte(v, 1)),
            SecByte::Public(extract_byte(v, 2)),
            SecByte::Public(extract_byte(v, 3)),
            SecByte::Public(extract_byte(v, 4)),
            SecByte::Public(extract_byte(v, 5)),
            SecByte::Public(extract_byte(v, 6)),
            SecByte::Public(extract_byte(v, 7)),
        ],
    }
}

pub fn word_secret_exec() -> (sw: SecWord)
    ensures
        sw == spec_word_secret(),
{
    SecWord {
        bytes: [
            SecByte::Secret, SecByte::Secret, SecByte::Secret, SecByte::Secret,
            SecByte::Secret, SecByte::Secret, SecByte::Secret, SecByte::Secret,
        ],
    }
}

pub fn word_to_public_exec(sw: SecWord, w: Width) -> (res: Option<u64>)
    ensures
        res == spec_word_to_public(sw, w),
{
    proof { reveal(spec_word_to_public); }
    match w {
        Width::W8 => match sw.bytes[0] {
            SecByte::Public(b0) => Some(pack_u64(b0, 0, 0, 0, 0, 0, 0, 0)),
            _ => None,
        },
        Width::W16 => match (sw.bytes[0], sw.bytes[1]) {
            (SecByte::Public(b0), SecByte::Public(b1)) => Some(pack_u64(b0, b1, 0, 0, 0, 0, 0, 0)),
            _ => None,
        },
        Width::W32 => match (sw.bytes[0], sw.bytes[1], sw.bytes[2], sw.bytes[3]) {
            (SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3)) =>
                Some(pack_u64(b0, b1, b2, b3, 0, 0, 0, 0)),
            _ => None,
        },
        Width::W64 => match (
            sw.bytes[0], sw.bytes[1], sw.bytes[2], sw.bytes[3],
            sw.bytes[4], sw.bytes[5], sw.bytes[6], sw.bytes[7],
        ) {
            (
                SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3),
                SecByte::Public(b4), SecByte::Public(b5), SecByte::Public(b6), SecByte::Public(b7),
            ) => Some(pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)),
            _ => None,
        },
    }
}

pub fn and_sec_word_exec(a: SecWord, b: SecWord) -> (sw: SecWord)
    ensures
        sw == spec_and_sec_word(a, b),
{
    SecWord {
        bytes: [
            and_sec_byte(a.bytes[0], b.bytes[0]),
            and_sec_byte(a.bytes[1], b.bytes[1]),
            and_sec_byte(a.bytes[2], b.bytes[2]),
            and_sec_byte(a.bytes[3], b.bytes[3]),
            and_sec_byte(a.bytes[4], b.bytes[4]),
            and_sec_byte(a.bytes[5], b.bytes[5]),
            and_sec_byte(a.bytes[6], b.bytes[6]),
            and_sec_byte(a.bytes[7], b.bytes[7]),
        ],
    }
}

pub fn or_sec_word_exec(a: SecWord, b: SecWord) -> (sw: SecWord)
    ensures
        sw == spec_or_sec_word(a, b),
{
    SecWord {
        bytes: [
            or_sec_byte(a.bytes[0], b.bytes[0]),
            or_sec_byte(a.bytes[1], b.bytes[1]),
            or_sec_byte(a.bytes[2], b.bytes[2]),
            or_sec_byte(a.bytes[3], b.bytes[3]),
            or_sec_byte(a.bytes[4], b.bytes[4]),
            or_sec_byte(a.bytes[5], b.bytes[5]),
            or_sec_byte(a.bytes[6], b.bytes[6]),
            or_sec_byte(a.bytes[7], b.bytes[7]),
        ],
    }
}

pub fn zero_extend_rel_exec(sw: SecWord, src_w: Width) -> (zsw: SecWord)
    ensures
        zsw == spec_zero_extend_rel(sw, src_w),
{
    let n = src_w.byte_len();
    SecWord {
        bytes: [
            sw.bytes[0],
            if n >= 2 { sw.bytes[1] } else { SecByte::Public(0) },
            if n >= 4 { sw.bytes[2] } else { SecByte::Public(0) },
            if n >= 4 { sw.bytes[3] } else { SecByte::Public(0) },
            if n >= 8 { sw.bytes[4] } else { SecByte::Public(0) },
            if n >= 8 { sw.bytes[5] } else { SecByte::Public(0) },
            if n >= 8 { sw.bytes[6] } else { SecByte::Public(0) },
            if n >= 8 { sw.bytes[7] } else { SecByte::Public(0) },
        ],
    }
}

pub fn bswap_rel_exec(w: Width, sw: SecWord) -> (out: SecWord)
    ensures
        out == spec_bswap_rel(w, sw),
{
    match w {
        Width::W32 => SecWord {
            bytes: [
                sw.bytes[3], sw.bytes[2], sw.bytes[1], sw.bytes[0],
                SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
            ],
        },
        _ => SecWord {
            bytes: [
                sw.bytes[7], sw.bytes[6], sw.bytes[5], sw.bytes[4],
                sw.bytes[3], sw.bytes[2], sw.bytes[1], sw.bytes[0],
            ],
        },
    }
}

pub fn sec_bit_eq(a: SecBit, b: SecBit) -> (eq: bool)
    ensures
        eq == (a == b),
{
    match (a, b) {
        (SecBit::Public(x), SecBit::Public(y)) => x == y,
        (SecBit::Secret, SecBit::Secret) => true,
        _ => false,
    }
}

pub fn sec_byte_eq(a: SecByte, b: SecByte) -> (eq: bool)
    ensures
        eq == (a == b),
{
    match (a, b) {
        (SecByte::Public(x), SecByte::Public(y)) => x == y,
        (SecByte::Param(x), SecByte::Param(y)) => x == y,
        (SecByte::CallerXmm(x), SecByte::CallerXmm(y)) => x == y,
        (SecByte::Secret, SecByte::Secret) => true,
        _ => false,
    }
}

pub fn cmov_merge_word_exec(dst_sw: SecWord, src_sw: SecWord) -> (out: SecWord)
    ensures
        out == spec_cmov_merge_word(dst_sw, src_sw),
{
    SecWord {
        bytes: [
            if sec_byte_eq(dst_sw.bytes[0], src_sw.bytes[0]) { dst_sw.bytes[0] } else { SecByte::Secret },
            if sec_byte_eq(dst_sw.bytes[1], src_sw.bytes[1]) { dst_sw.bytes[1] } else { SecByte::Secret },
            if sec_byte_eq(dst_sw.bytes[2], src_sw.bytes[2]) { dst_sw.bytes[2] } else { SecByte::Secret },
            if sec_byte_eq(dst_sw.bytes[3], src_sw.bytes[3]) { dst_sw.bytes[3] } else { SecByte::Secret },
            if sec_byte_eq(dst_sw.bytes[4], src_sw.bytes[4]) { dst_sw.bytes[4] } else { SecByte::Secret },
            if sec_byte_eq(dst_sw.bytes[5], src_sw.bytes[5]) { dst_sw.bytes[5] } else { SecByte::Secret },
            if sec_byte_eq(dst_sw.bytes[6], src_sw.bytes[6]) { dst_sw.bytes[6] } else { SecByte::Secret },
            if sec_byte_eq(dst_sw.bytes[7], src_sw.bytes[7]) { dst_sw.bytes[7] } else { SecByte::Secret },
        ],
    }
}

pub fn flags_taint_arith_exec(df: SecBit) -> (rf: RelFlags)
    ensures
        rf == spec_flags_taint_arith(df),
{
    RelFlags {
        cf: SecBit::Secret,
        pf: SecBit::Secret,
        af: SecBit::Secret,
        zf: SecBit::Secret,
        sf: SecBit::Secret,
        of: SecBit::Secret,
        df,
    }
}

pub fn flags_taint_logic_exec(df: SecBit) -> (rf: RelFlags)
    ensures
        rf == spec_flags_taint_logic(df),
{
    RelFlags {
        cf: SecBit::Public(false),
        pf: SecBit::Secret,
        af: SecBit::Secret,
        zf: SecBit::Secret,
        sf: SecBit::Secret,
        of: SecBit::Public(false),
        df,
    }
}

fn check_readable_byte(cfg: &MemLayout<'_>, stack_len: usize, arena_len: usize, a: u64) -> (ok: bool)
    requires
        cfg.wf(stack_len as nat, arena_len as nat),
    ensures
        ok == spec_addr_readable(cfg, a),
{
    let rlen = cfg.rdata.len() as u64;
    if rlen > 0 && a >= cfg.rdata_base && a - cfg.rdata_base < rlen {
        return true;
    }
    let elen = cfg.extra_pub.len() as u64;
    if elen > 0 && a >= cfg.extra_pub_base && a - cfg.extra_pub_base < elen {
        return true;
    }
    let slen = stack_len as u64;
    if slen > 0 && a >= cfg.stack_base && a - cfg.stack_base < slen {
        let off = (a - cfg.stack_base) as usize;
        return cfg.stack_perm[off] >= 1;
    }
    let alen = arena_len as u64;
    if alen > 0 && a >= cfg.arena_base && a - cfg.arena_base < alen {
        let off = (a - cfg.arena_base) as usize;
        return cfg.arena_perm[off] >= 1;
    }
    false
}

fn read_single_byte(cfg: &MemLayout<'_>, stack: &[SecByte], arena: &[SecByte], a: u64) -> (b: SecByte)
    requires
        cfg.wf(stack@.len(), arena@.len()),
        spec_addr_readable(cfg, a),
    ensures
        b == spec_addr_byte(cfg, stack@, arena@, a),
{
    let rlen = cfg.rdata.len() as u64;
    if rlen > 0 && a >= cfg.rdata_base && a - cfg.rdata_base < rlen {
        let off = (a - cfg.rdata_base) as usize;
        return SecByte::Public(cfg.rdata[off]);
    }
    let elen = cfg.extra_pub.len() as u64;
    if elen > 0 && a >= cfg.extra_pub_base && a - cfg.extra_pub_base < elen {
        let off = (a - cfg.extra_pub_base) as usize;
        return SecByte::Public(cfg.extra_pub[off]);
    }
    let slen = stack.len() as u64;
    if slen > 0 && a >= cfg.stack_base && a - cfg.stack_base < slen {
        let off = (a - cfg.stack_base) as usize;
        return stack[off];
    }
    let off = (a - cfg.arena_base) as usize;
    arena[off]
}

fn check_writable_byte(cfg: &MemLayout<'_>, stack_len: usize, arena_len: usize, a: u64) -> (ok: bool)
    requires
        cfg.wf(stack_len as nat, arena_len as nat),
    ensures
        ok == spec_addr_writable(cfg, a),
{
    let slen = stack_len as u64;
    if slen > 0 && a >= cfg.stack_base && a - cfg.stack_base < slen {
        let off = (a - cfg.stack_base) as usize;
        return cfg.stack_perm[off] == 3;
    }
    let alen = arena_len as u64;
    if alen > 0 && a >= cfg.arena_base && a - cfg.arena_base < alen {
        let off = (a - cfg.arena_base) as usize;
        return cfg.arena_perm[off] == 3;
    }
    false
}

fn write_single_byte(cfg: &MemLayout<'_>, stack: &mut [SecByte], arena: &mut [SecByte], a: u64, b: SecByte)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        spec_addr_writable(cfg, a),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        spec_mem_map(cfg, final(stack)@, final(arena)@)
            == spec_mem_map(cfg, old(stack)@, old(arena)@).insert(a, b),
{
    let slen = stack.len() as u64;
    if slen > 0 && a >= cfg.stack_base && a - cfg.stack_base < slen {
        let off = (a - cfg.stack_base) as usize;
        stack[off] = b;
    } else {
        let off = (a - cfg.arena_base) as usize;
        arena[off] = b;
    }
    proof {
        let m1 = spec_mem_map(cfg, final(stack)@, final(arena)@);
        let m2 = spec_mem_map(cfg, old(stack)@, old(arena)@).insert(a, b);
        assert forall|x: u64| m1.dom().contains(x) == m2.dom().contains(x) by {
            lemma_all_u64_set_contains(x);
            lemma_all_u64_set_contains(a);
        };
        assert forall|x: u64| #[trigger] m1.dom().contains(x) implies m1[x] == m2[x] by {
            lemma_all_u64_set_contains(x);
            lemma_all_u64_set_contains(a);
        };
        assert(m1 =~= m2);
    }
}

pub fn read_mem_rel_exec(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &[SecByte],
    arena: &[SecByte],
    addr: u64,
    w: Width,
) -> (res: Option<SecWord>)
    requires
        cfg.wf(stack@.len(), arena@.len()),
    ensures
        res == spec_read_mem_rel(spec_to_rel_state(*cpu, cfg, stack@, arena@), addr, w),
{
    proof { reveal(spec_read_mem_rel); }
    let ghost rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
    let n = w.byte_len();
    let n_u64 = n as u64;
    if addr > u64::MAX - n_u64 {
        proof {
            let k_top: int = (u64::MAX as int) - (addr as int);
            if (addr as int) + w.spec_bytes() <= (u64::MAX as int) + 1 {
                assert(0 <= k_top < w.spec_bytes());
                assert(((addr + k_top) as u64) == u64::MAX);
                lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, u64::MAX);
                assert(!spec_addr_readable(cfg, u64::MAX));
                assert(!rel.mem_readable[(addr + k_top) as u64]);
            }
        }
        return None;
    }
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n,
            n as int == w.spec_bytes(),
            (addr as int) + (n as int) <= (u64::MAX as int),
            cfg.wf(stack@.len(), arena@.len()),
            rel == spec_to_rel_state(*cpu, cfg, stack@, arena@),
            forall|j: int| 0 <= j < k ==> #[trigger] rel.mem_readable[(addr + j) as u64],
        decreases n - k,
    {
        let ak: u64 = addr + (k as u64);
        proof {
            assert(ak == ((addr as int) + (k as int)) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, ak);
        }
        if !check_readable_byte(cfg, stack.len(), arena.len(), ak) {
            proof {
                reveal(spec_read_mem_rel);
                let ki: int = k as int;
                assert(0 <= ki < w.spec_bytes());
                assert(!rel.mem_readable[(addr + ki) as u64]);
                assert(!spec_mem_range_ok(rel.mem_readable, addr, w));
            }
            return None;
        }
        k += 1;
    }
    proof {
        reveal(spec_read_mem_rel);
        assert(rel.mem_readable[(addr + 0) as u64]);
        lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, addr);
        if n >= 2 {
            assert(rel.mem_readable[(addr + 1) as u64]);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, (addr + 1) as u64);
        }
        if n >= 4 {
            assert(rel.mem_readable[(addr + 2) as u64]);
            assert(rel.mem_readable[(addr + 3) as u64]);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, (addr + 2) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, (addr + 3) as u64);
        }
        if n >= 8 {
            assert(rel.mem_readable[(addr + 4) as u64]);
            assert(rel.mem_readable[(addr + 5) as u64]);
            assert(rel.mem_readable[(addr + 6) as u64]);
            assert(rel.mem_readable[(addr + 7) as u64]);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, (addr + 4) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, (addr + 5) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, (addr + 6) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, (addr + 7) as u64);
        }
    }
    let b0 = read_single_byte(cfg, stack, arena, addr);
    let b1 = if n >= 2 { read_single_byte(cfg, stack, arena, addr + 1) } else { SecByte::Public(0) };
    let b2 = if n >= 4 { read_single_byte(cfg, stack, arena, addr + 2) } else { SecByte::Public(0) };
    let b3 = if n >= 4 { read_single_byte(cfg, stack, arena, addr + 3) } else { SecByte::Public(0) };
    let b4 = if n >= 8 { read_single_byte(cfg, stack, arena, addr + 4) } else { SecByte::Public(0) };
    let b5 = if n >= 8 { read_single_byte(cfg, stack, arena, addr + 5) } else { SecByte::Public(0) };
    let b6 = if n >= 8 { read_single_byte(cfg, stack, arena, addr + 6) } else { SecByte::Public(0) };
    let b7 = if n >= 8 { read_single_byte(cfg, stack, arena, addr + 7) } else { SecByte::Public(0) };
    Some(SecWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] })
}

pub fn write_mem_rel_exec(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    addr: u64,
    w: Width,
    sw: SecWord,
) -> (ok: bool)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        ok == spec_write_mem_rel(spec_to_rel_state(*cpu, cfg, old(stack)@, old(arena)@), addr, w, sw).is_some(),
        ok ==> spec_to_rel_state(*cpu, cfg, final(stack)@, final(arena)@) == (SpecRelState {
            mem: spec_write_mem_rel(spec_to_rel_state(*cpu, cfg, old(stack)@, old(arena)@), addr, w, sw).unwrap(),
            ..spec_to_rel_state(*cpu, cfg, old(stack)@, old(arena)@)
        }),
        !ok ==> final(stack)@ == old(stack)@ && final(arena)@ == old(arena)@,
{
    proof { reveal(spec_write_mem_rel); }
    let ghost rel = spec_to_rel_state(*cpu, cfg, old(stack)@, old(arena)@);
    let n = w.byte_len();
    let n_u64 = n as u64;
    if addr > u64::MAX - n_u64 {
        proof {
            let k_top: int = (u64::MAX as int) - (addr as int);
            if (addr as int) + w.spec_bytes() <= (u64::MAX as int) + 1 {
                assert(0 <= k_top < w.spec_bytes());
                assert(((addr + k_top) as u64) == u64::MAX);
                lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, u64::MAX);
                assert(!spec_addr_writable(cfg, u64::MAX));
                assert(!rel.mem_writable[(addr + k_top) as u64]);
            }
        }
        return false;
    }
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n,
            n as int == w.spec_bytes(),
            (addr as int) + (n as int) <= (u64::MAX as int),
            stack@.len() == old(stack)@.len(),
            arena@.len() == old(arena)@.len(),
            stack@ == old(stack)@,
            arena@ == old(arena)@,
            cfg.wf(old(stack)@.len(), old(arena)@.len()),
            rel == spec_to_rel_state(*cpu, cfg, old(stack)@, old(arena)@),
            forall|j: int| 0 <= j < k ==> #[trigger] rel.mem_writable[(addr + j) as u64],
            forall|j: int| 0 <= j < k ==> !#[trigger] rel.mem_sink[(addr + j) as u64],
        decreases n - k,
    {
        let ak: u64 = addr + (k as u64);
        proof {
            assert(ak == ((addr as int) + (k as int)) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, ak);
        }
        if !check_writable_byte(cfg, stack.len(), arena.len(), ak) {
            proof {
                reveal(spec_write_mem_rel);
                let ki: int = k as int;
                assert(0 <= ki < w.spec_bytes());
                assert(!rel.mem_writable[(addr + ki) as u64]);
                assert(!spec_mem_range_ok(rel.mem_writable, addr, w));
            }
            return false;
        }
        k += 1;
    }
    proof {
        reveal(spec_write_mem_rel);
        assert(rel.mem_writable[(addr + 0) as u64]);
        lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, addr);
        if n >= 2 {
            assert(rel.mem_writable[(addr + 1) as u64]);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, (addr + 1) as u64);
        }
        if n >= 4 {
            assert(rel.mem_writable[(addr + 2) as u64]);
            assert(rel.mem_writable[(addr + 3) as u64]);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, (addr + 2) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, (addr + 3) as u64);
        }
        if n >= 8 {
            assert(rel.mem_writable[(addr + 4) as u64]);
            assert(rel.mem_writable[(addr + 5) as u64]);
            assert(rel.mem_writable[(addr + 6) as u64]);
            assert(rel.mem_writable[(addr + 7) as u64]);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, (addr + 4) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, (addr + 5) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, (addr + 6) as u64);
            lemma_rel_mem_lookup(*cpu, cfg, old(stack)@, old(arena)@, (addr + 7) as u64);
        }
    }
    write_single_byte(cfg, stack, arena, addr, sw.bytes[0]);
    match w {
        Width::W8 => {}
        Width::W16 => {
            write_single_byte(cfg, stack, arena, addr + 1, sw.bytes[1]);
        }
        Width::W32 => {
            write_single_byte(cfg, stack, arena, addr + 1, sw.bytes[1]);
            write_single_byte(cfg, stack, arena, addr + 2, sw.bytes[2]);
            write_single_byte(cfg, stack, arena, addr + 3, sw.bytes[3]);
        }
        Width::W64 => {
            write_single_byte(cfg, stack, arena, addr + 1, sw.bytes[1]);
            write_single_byte(cfg, stack, arena, addr + 2, sw.bytes[2]);
            write_single_byte(cfg, stack, arena, addr + 3, sw.bytes[3]);
            write_single_byte(cfg, stack, arena, addr + 4, sw.bytes[4]);
            write_single_byte(cfg, stack, arena, addr + 5, sw.bytes[5]);
            write_single_byte(cfg, stack, arena, addr + 6, sw.bytes[6]);
            write_single_byte(cfg, stack, arena, addr + 7, sw.bytes[7]);
        }
    }
    true
}

pub fn addr_regs_valid_exec(addr: MemAddr) -> (ok: bool)
    ensures
        ok == spec_addr_regs_valid(addr),
{
    if addr.rip_rel {
        true
    } else {
        let b_ok = match addr.base {
            None => true,
            Some(b) => b < 16,
        };
        let i_ok = match addr.index {
            None => true,
            Some((ix, sc)) => ix < 16 && (sc == 1 || sc == 2 || sc == 4 || sc == 8),
        };
        b_ok && i_ok
    }
}

pub fn eval_addr_ct_exec(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &[SecByte],
    arena: &[SecByte],
    addr: MemAddr,
    next_rip: u64,
) -> (res: Result<u64, CtViolationKind>)
    ensures
        res matches Ok(ea) ==> spec_eval_addr_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), addr, next_rip) == Some(ea),
        res.is_err() ==> spec_eval_addr_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), addr, next_rip).is_none(),
{
    let disp_u64 = addr.disp as u64;
    if addr.rip_rel {
        return Ok(next_rip.wrapping_add(disp_u64));
    }
    let bv: u64 = match addr.base {
        None => 0,
        Some(b) => {
            if b >= 16 {
                return Err(CtViolationKind::InvalidRegister);
            }
            match word_to_public_exec(read_reg_rel_exec(&cpu.regs, b, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretMemoryAddress),
            }
        }
    };
    let iv: u64 = match addr.index {
        None => 0,
        Some((ix, sc)) => {
            if ix >= 16 || (sc != 1 && sc != 2 && sc != 4 && sc != 8) {
                return Err(CtViolationKind::InvalidRegister);
            }
            match word_to_public_exec(read_reg_rel_exec(&cpu.regs, ix, Width::W64, true), Width::W64) {
                Some(v) => v.wrapping_mul(sc as u64),
                None => return Err(CtViolationKind::SecretMemoryAddress),
            }
        }
    };
    Ok(bv.wrapping_add(iv).wrapping_add(disp_u64))
}

pub fn resolve_rm_ct_exec(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &[SecByte],
    arena: &[SecByte],
    rm: RegOrMem,
    w: Width,
    fallthrough: u64,
) -> (res: Result<(DstLoc, Option<(u64, u8)>), CtViolationKind>)
    ensures
        res matches Ok(pair) ==> spec_resolve_rm_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), rm, w, fallthrough) == Some(pair),
        res.is_err() ==> spec_resolve_rm_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), rm, w, fallthrough).is_none(),
{
    match rm {
        RegOrMem::Reg(r) => {
            if r < 16 {
                Ok((DstLoc::RegLoc(r), None))
            } else {
                Err(CtViolationKind::InvalidRegister)
            }
        }
        RegOrMem::Mem(addr) => match eval_addr_ct_exec(cpu, cfg, stack, arena, addr, fallthrough) {
            Ok(ea) => Ok((DstLoc::MemLoc(ea), Some((ea, width_u8_exec(w))))),
            Err(e) => Err(e),
        },
    }
}

pub fn read_loc_ct_exec(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &[SecByte],
    arena: &[SecByte],
    loc: DstLoc,
    w: Width,
    has_rex: bool,
) -> (res: Result<SecWord, CtViolationKind>)
    requires
        cfg.wf(stack@.len(), arena@.len()),
    ensures
        res matches Ok(sw) ==> spec_read_loc_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), loc, w, has_rex) == Some(sw),
        res.is_err() ==> spec_read_loc_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), loc, w, has_rex).is_none(),
{
    match loc {
        DstLoc::RegLoc(r) => {
            if r < 16 {
                Ok(read_reg_rel_exec(&cpu.regs, r, w, has_rex))
            } else {
                Err(CtViolationKind::InvalidRegister)
            }
        }
        DstLoc::MemLoc(ea) => match read_mem_rel_exec(cpu, cfg, stack, arena, ea, w) {
            Some(sw) => Ok(sw),
            None => Err(CtViolationKind::MemoryAccessViolation),
        },
    }
}

pub fn write_loc_ct_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    sw: SecWord,
    flags: RelFlags,
    next_rip: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_write_loc_ct(
            spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            loc, w, has_rex, sw, flags, next_rip,
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_write_loc_ct); }
    match loc {
        DstLoc::RegLoc(r) => {
            if r >= 16 {
                return Err(CtViolationKind::InvalidRegister);
            }
            write_reg_rel_exec(&mut cpu.regs, r, w, has_rex, sw);
            cpu.flags = flags;
            cpu.rip = next_rip;
            Ok(())
        }
        DstLoc::MemLoc(ea) => {
            let cpu_snap = *cpu;
            if !write_mem_rel_exec(&cpu_snap, cfg, stack, arena, ea, w, sw) {
                return Err(CtViolationKind::MemoryAccessViolation);
            }
            cpu.flags = flags;
            cpu.rip = next_rip;
            Ok(())
        }
    }
}

pub fn read_operand_ct_exec(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &[SecByte],
    arena: &[SecByte],
    op: Operand,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
) -> (res: Result<(SecWord, Option<(u64, u8)>), CtViolationKind>)
    requires
        cfg.wf(stack@.len(), arena@.len()),
    ensures
        res matches Ok(pair) ==> spec_read_operand_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), op, w, has_rex, fallthrough) == Some(pair),
        res.is_err() ==> spec_read_operand_ct(spec_to_rel_state(*cpu, cfg, stack@, arena@), op, w, has_rex, fallthrough).is_none(),
{
    match op {
        Operand::Imm(imm) => Ok((word_from_public_exec(imm & width_mask(w)), None)),
        Operand::Reg(r) => {
            if r < 16 {
                Ok((read_reg_rel_exec(&cpu.regs, r, w, has_rex), None))
            } else {
                Err(CtViolationKind::InvalidRegister)
            }
        }
        Operand::Mem(addr) => match eval_addr_ct_exec(cpu, cfg, stack, arena, addr, fallthrough) {
            Ok(ea) => match read_mem_rel_exec(cpu, cfg, stack, arena, ea, w) {
                Some(sw) => Ok((sw, Some((ea, width_u8_exec(w))))),
                None => Err(CtViolationKind::MemoryAccessViolation),
            },
            Err(e) => Err(e),
        },
    }
}

// ============================================================================
// Modular Per-Group Instruction Stepper (`step_inst_ct_exec`)
// ============================================================================

fn step_mov_basic_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Mov { .. } | X86Inst::Movzx { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_mov_basic_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_mov_basic_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Nop | X86Inst::Lfence => {
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Cld => {
            cpu.flags.df = SecBit::Public(false);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Std => {
            cpu.flags.df = SecBit::Public(true);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                return Err(CtViolationKind::DecodeOrTrapError);
            }
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, dst, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let (sw, _) = match read_operand_ct_exec(cpu, cfg, stack, arena, src_op, width, has_rex, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let fl = cpu.flags;
            write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, sw, fl, fallthrough)
        }
        X86Inst::Movzx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16 || src_width.byte_len() >= dst_width.byte_len() {
                return Err(CtViolationKind::InvalidRegister);
            }
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, src, src_width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, src_width, src_has_rex) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let zsw = zero_extend_rel_exec(sw, src_width);
            write_reg_rel_exec(&mut cpu.regs, dst_reg, dst_width, true, zsw);
            cpu.rip = fallthrough;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_sext_lea_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_sext_lea_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_sext_lea_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Movsx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16 || src_width.byte_len() >= dst_width.byte_len() {
                return Err(CtViolationKind::InvalidRegister);
            }
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, src, src_width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, src_width, src_has_rex) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let out_sw = match word_to_public_exec(sw, src_width) {
                Some(v) => word_from_public_exec(sign_extend_val(v, src_width, dst_width)),
                None => word_secret_exec(),
            };
            write_reg_rel_exec(&mut cpu.regs, dst_reg, dst_width, true, out_sw);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Cdqe { width } => {
            if matches!(width, Width::W8) {
                return Err(CtViolationKind::DecodeOrTrapError);
            }
            let src_w = match width {
                Width::W16 => Width::W8,
                Width::W32 => Width::W16,
                Width::W64 => Width::W32,
                Width::W8 => Width::W8,
            };
            let sw = read_reg_rel_exec(&cpu.regs, 0, src_w, true);
            let out_sw = match word_to_public_exec(sw, src_w) {
                Some(v) => word_from_public_exec(sign_extend_val(v, src_w, width)),
                None => word_secret_exec(),
            };
            write_reg_rel_exec(&mut cpu.regs, 0, width, true, out_sw);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Cqo { width } => {
            if matches!(width, Width::W8) {
                return Err(CtViolationKind::DecodeOrTrapError);
            }
            let sw = read_reg_rel_exec(&cpu.regs, 0, width, true);
            let out_sw = match word_to_public_exec(sw, width) {
                Some(v) => {
                    let neg = (v & width_sign_bit(width)) != 0;
                    word_from_public_exec(if neg { width_mask(width) } else { 0 })
                }
                None => word_secret_exec(),
            };
            write_reg_rel_exec(&mut cpu.regs, 2, width, true, out_sw);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Lea { width, dst_reg, addr } => {
            if dst_reg >= 16 || (!matches!(width, Width::W32) && !matches!(width, Width::W64)) || !addr_regs_valid_exec(addr) {
                return Err(CtViolationKind::InvalidRegister);
            }
            let out_sw = match eval_addr_ct_exec(cpu, cfg, stack, arena, addr, fallthrough) {
                Ok(ea) => word_from_public_exec(ea & width_mask(width)),
                Err(_) => word_secret_exec(),
            };
            write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, out_sw);
            cpu.rip = fallthrough;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_alu_bin_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::AluBin { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_alu_bin_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_alu_bin_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                return Err(CtViolationKind::DecodeOrTrapError);
            }
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, dst, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let (sw_b, _) = match read_operand_ct_exec(cpu, cfg, stack, arena, src_op, width, has_rex, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw_a = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let is_cmp_test = matches!(bin_op, AluOp::Cmp | AluOp::Test);
            let self_clear = matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
                && match (dst, src_op) {
                    (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                    _ => false,
                };
            if self_clear {
                let rf = RelFlags {
                    cf: SecBit::Public(false),
                    pf: SecBit::Public(true),
                    af: if matches!(bin_op, AluOp::Xor) { SecBit::Secret } else { SecBit::Public(false) },
                    zf: SecBit::Public(true),
                    sf: SecBit::Public(false),
                    of: SecBit::Public(false),
                    df: cpu.flags.df,
                };
                if is_cmp_test {
                    cpu.flags = rf;
                    cpu.rip = fallthrough;
                    return Ok(());
                } else {
                    return write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_from_public_exec(0), rf, fallthrough);
                }
            }
            let need_cf = matches!(bin_op, AluOp::Adc | AluOp::Sbb);
            let is_logic = matches!(bin_op, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test);
            let cf_pub: Option<bool> = if need_cf {
                match cpu.flags.cf {
                    SecBit::Public(b) => Some(b),
                    SecBit::Secret => None,
                }
            } else {
                Some(false)
            };
            match (word_to_public_exec(sw_a, width), word_to_public_exec(sw_b, width), cf_pub) {
                (Some(va), Some(vb), Some(cf_b)) => {
                    let (res_v, f_out) = compute_alu(bin_op, width, va, vb, cf_b, false);
                    let rf = RelFlags {
                        cf: SecBit::Public(f_out.cf),
                        pf: SecBit::Public(f_out.pf),
                        af: if is_logic { SecBit::Secret } else { SecBit::Public(f_out.af) },
                        zf: SecBit::Public(f_out.zf),
                        sf: SecBit::Public(f_out.sf),
                        of: SecBit::Public(f_out.of),
                        df: cpu.flags.df,
                    };
                    if is_cmp_test {
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    } else {
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_from_public_exec(res_v), rf, fallthrough)
                    }
                }
                _ => {
                    if matches!(bin_op, AluOp::And) {
                        let rf = flags_taint_logic_exec(cpu.flags.df);
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, and_sec_word_exec(sw_a, sw_b), rf, fallthrough)
                    } else if matches!(bin_op, AluOp::Or) {
                        let rf = flags_taint_logic_exec(cpu.flags.df);
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, or_sec_word_exec(sw_a, sw_b), rf, fallthrough)
                    } else if matches!(bin_op, AluOp::Xor | AluOp::Test) {
                        let rf = flags_taint_logic_exec(cpu.flags.df);
                        if is_cmp_test {
                            cpu.flags = rf;
                            cpu.rip = fallthrough;
                            Ok(())
                        } else {
                            write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_secret_exec(), rf, fallthrough)
                        }
                    } else {
                        let rf = flags_taint_arith_exec(cpu.flags.df);
                        if is_cmp_test {
                            cpu.flags = rf;
                            cpu.rip = fallthrough;
                            Ok(())
                        } else {
                            write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_secret_exec(), rf, fallthrough)
                        }
                    }
                }
            }
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_alu_unary_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::AluUnary { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_alu_unary_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_alu_unary_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluUnary { un_op, width, has_rex, dst } => {
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, dst, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw_a = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            match word_to_public_exec(sw_a, width) {
                Some(va) => {
                    let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
                    let (res_v, f_out) = compute_unary(un_op, width, va, dummy_f);
                    let rf = match un_op {
                        UnaryOp::Not => cpu.flags,
                        UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                            cf: cpu.flags.cf,
                            pf: SecBit::Public(f_out.pf),
                            af: SecBit::Public(f_out.af),
                            zf: SecBit::Public(f_out.zf),
                            sf: SecBit::Public(f_out.sf),
                            of: SecBit::Public(f_out.of),
                            df: cpu.flags.df,
                        },
                        UnaryOp::Neg => RelFlags {
                            cf: SecBit::Public(f_out.cf),
                            pf: SecBit::Public(f_out.pf),
                            af: SecBit::Public(f_out.af),
                            zf: SecBit::Public(f_out.zf),
                            sf: SecBit::Public(f_out.sf),
                            of: SecBit::Public(f_out.of),
                            df: cpu.flags.df,
                        },
                    };
                    write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_from_public_exec(res_v), rf, fallthrough)
                }
                None => {
                    let rf = match un_op {
                        UnaryOp::Not => cpu.flags,
                        UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                            cf: cpu.flags.cf,
                            pf: SecBit::Secret,
                            af: SecBit::Secret,
                            zf: SecBit::Secret,
                            sf: SecBit::Secret,
                            of: SecBit::Secret,
                            df: cpu.flags.df,
                        },
                        UnaryOp::Neg => flags_taint_arith_exec(cpu.flags.df),
                    };
                    write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_secret_exec(), rf, fallthrough)
                }
            }
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_shift_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::Shift { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_shift_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_shift_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Shift { sh_op, width, has_rex, dst, count } => {
            let raw_c: u8 = match count {
                ShiftCount::Imm(c) => c,
                ShiftCount::Cl => match read_reg_rel_exec(&cpu.regs, 1, Width::W8, true).bytes[0] {
                    SecByte::Public(c) => c,
                    _ => return Err(CtViolationKind::SecretShiftCount),
                },
            };
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, dst, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw_a = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let masked = raw_c & shift_mask(width);
            let cnt = masked as u64;
            let bits = width_bits(width);
            if masked == 0 {
                let fl = cpu.flags;
                write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, sw_a, fl, fallthrough)
            } else {
                match word_to_public_exec(sw_a, width) {
                    Some(va) => {
                        let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
                        let (res_v, f_out) = compute_shift(sh_op, width, va, raw_c, dummy_f);
                        let rf = match sh_op {
                            ShiftOp::Rol | ShiftOp::Ror => RelFlags {
                                cf: if cnt < bits { SecBit::Public(f_out.cf) } else { SecBit::Secret },
                                of: if cnt == 1 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                ..cpu.flags
                            },
                            _ => if cnt >= bits {
                                flags_taint_arith_exec(cpu.flags.df)
                            } else {
                                RelFlags {
                                    cf: SecBit::Public(f_out.cf),
                                    pf: SecBit::Public(f_out.pf),
                                    af: SecBit::Secret,
                                    zf: SecBit::Public(f_out.zf),
                                    sf: SecBit::Public(f_out.sf),
                                    of: if cnt == 1 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                    df: cpu.flags.df,
                                }
                            },
                        };
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_from_public_exec(res_v), rf, fallthrough)
                    }
                    None => {
                        let rf = match sh_op {
                            ShiftOp::Rol | ShiftOp::Ror => RelFlags {
                                cf: SecBit::Secret,
                                of: SecBit::Secret,
                                ..cpu.flags
                            },
                            _ => flags_taint_arith_exec(cpu.flags.df),
                        };
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, has_rex, word_secret_exec(), rf, fallthrough)
                    }
                }
            }
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_dshift_bt_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_dshift_bt_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_dshift_bt_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::DoubleShift { left, width, dst, src_reg, count } => {
            if src_reg >= 16 || matches!(width, Width::W8) {
                return Err(CtViolationKind::InvalidRegister);
            }
            let raw_c: u8 = match count {
                ShiftCount::Imm(c) => c,
                ShiftCount::Cl => match read_reg_rel_exec(&cpu.regs, 1, Width::W8, true).bytes[0] {
                    SecByte::Public(c) => c,
                    _ => return Err(CtViolationKind::SecretShiftCount),
                },
            };
            let sw_s = read_reg_rel_exec(&cpu.regs, src_reg, width, true);
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, dst, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw_d = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let cnt = (raw_c & shift_mask(width)) as u64;
            let bits = width_bits(width);
            if cnt == 0 {
                let fl = cpu.flags;
                write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true, sw_d, fl, fallthrough)
            } else if cnt > bits {
                let rf = flags_taint_arith_exec(cpu.flags.df);
                write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true, word_secret_exec(), rf, fallthrough)
            } else {
                match (word_to_public_exec(sw_d, width), word_to_public_exec(sw_s, width)) {
                    (Some(vd), Some(vs)) => {
                        let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
                        let (res_v, f_out) = compute_double_shift(left, width, vd, vs, raw_c, dummy_f);
                        let rf = if cnt == bits {
                            flags_taint_arith_exec(cpu.flags.df)
                        } else {
                            RelFlags {
                                cf: SecBit::Public(f_out.cf),
                                pf: SecBit::Public(f_out.pf),
                                af: SecBit::Secret,
                                zf: SecBit::Public(f_out.zf),
                                sf: SecBit::Public(f_out.sf),
                                of: if cnt == 1 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                df: cpu.flags.df,
                            }
                        };
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true, word_from_public_exec(res_v), rf, fallthrough)
                    }
                    _ => {
                        let rf = flags_taint_arith_exec(cpu.flags.df);
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true, word_secret_exec(), rf, fallthrough)
                    }
                }
            }
        }
        X86Inst::BitTest { set_bit, width, base, bit_off } => {
            if matches!(width, Width::W8) || (matches!(base, RegOrMem::Mem(_)) && !matches!(bit_off, Operand::Imm(_))) {
                return Err(CtViolationKind::DecodeOrTrapError);
            }
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, base, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let (sw_b, off_mem) = match read_operand_ct_exec(cpu, cfg, stack, arena, bit_off, width, true, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            if off_mem.is_some() {
                return Err(CtViolationKind::DecodeOrTrapError);
            }
            let sw_a = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            match (word_to_public_exec(sw_a, width), word_to_public_exec(sw_b, width)) {
                (Some(va), Some(vb)) => {
                    let bits = width_bits(width);
                    let mask_b = bits - 1;
                    assert((vb & mask_b) < 64u64) by (bit_vector)
                        requires mask_b == 15u64 || mask_b == 31u64 || mask_b == 63u64;
                    let bidx = vb & mask_b;
                    let cf = ((va >> bidx) & 1) != 0;
                    let rf = RelFlags {
                        cf: SecBit::Public(cf),
                        pf: SecBit::Secret,
                        af: SecBit::Secret,
                        zf: cpu.flags.zf,
                        sf: SecBit::Secret,
                        of: SecBit::Secret,
                        df: cpu.flags.df,
                    };
                    if set_bit {
                        let res_v = (va | (1u64 << bidx)) & width_mask(width);
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true, word_from_public_exec(res_v), rf, fallthrough)
                    } else {
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                }
                _ => {
                    let rf = RelFlags {
                        cf: SecBit::Secret,
                        pf: SecBit::Secret,
                        af: SecBit::Secret,
                        zf: cpu.flags.zf,
                        sf: SecBit::Secret,
                        of: SecBit::Secret,
                        df: cpu.flags.df,
                    };
                    if set_bit {
                        write_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true, word_secret_exec(), rf, fallthrough)
                    } else {
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                }
            }
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_mul_div_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::Mul { .. } | X86Inst::Div { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_mul_div_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_mul_div_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mul { signed, width, form } => match form {
            MulForm::OneOp { src } => {
                let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let sw_b = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let sw_a = read_reg_rel_exec(&cpu.regs, 0, width, true);
                match (word_to_public_exec(sw_a, width), word_to_public_exec(sw_b, width)) {
                    (Some(va), Some(vb)) => {
                        let (lo, hi, ovf) = compute_mul128(signed, width, va, vb);
                        let rf = RelFlags {
                            cf: SecBit::Public(ovf),
                            pf: SecBit::Secret,
                            af: SecBit::Secret,
                            zf: SecBit::Secret,
                            sf: SecBit::Secret,
                            of: SecBit::Public(ovf),
                            df: cpu.flags.df,
                        };
                        if matches!(width, Width::W8) {
                            write_reg_rel_exec(&mut cpu.regs, 0, Width::W16, true, word_from_public_exec(lo));
                        } else {
                            write_reg_rel_exec(&mut cpu.regs, 0, width, true, word_from_public_exec(lo));
                            write_reg_rel_exec(&mut cpu.regs, 2, width, true, word_from_public_exec(hi));
                        }
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                    _ => {
                        let rf = flags_taint_arith_exec(cpu.flags.df);
                        if matches!(width, Width::W8) {
                            write_reg_rel_exec(&mut cpu.regs, 0, Width::W16, true, word_secret_exec());
                        } else {
                            write_reg_rel_exec(&mut cpu.regs, 0, width, true, word_secret_exec());
                            write_reg_rel_exec(&mut cpu.regs, 2, width, true, word_secret_exec());
                        }
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                }
            }
            MulForm::TwoOp { dst_reg, src } => {
                if dst_reg >= 16 || matches!(width, Width::W8) || !signed {
                    return Err(CtViolationKind::InvalidRegister);
                }
                let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let sw_b = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let sw_a = read_reg_rel_exec(&cpu.regs, dst_reg, width, true);
                match (word_to_public_exec(sw_a, width), word_to_public_exec(sw_b, width)) {
                    (Some(va), Some(vb)) => {
                        let (lo, _, ovf) = compute_mul128(true, width, va, vb);
                        let rf = RelFlags {
                            cf: SecBit::Public(ovf),
                            pf: SecBit::Secret,
                            af: SecBit::Secret,
                            zf: SecBit::Secret,
                            sf: SecBit::Secret,
                            of: SecBit::Public(ovf),
                            df: cpu.flags.df,
                        };
                        write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_from_public_exec(lo));
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                    _ => {
                        let rf = flags_taint_arith_exec(cpu.flags.df);
                        write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_secret_exec());
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                }
            }
            MulForm::ThreeOp { dst_reg, src, imm } => {
                if dst_reg >= 16 || matches!(width, Width::W8) || !signed {
                    return Err(CtViolationKind::InvalidRegister);
                }
                let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let sw_a = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                match word_to_public_exec(sw_a, width) {
                    Some(va) => {
                        let (lo, _, ovf) = compute_mul128(true, width, va, imm);
                        let rf = RelFlags {
                            cf: SecBit::Public(ovf),
                            pf: SecBit::Secret,
                            af: SecBit::Secret,
                            zf: SecBit::Secret,
                            sf: SecBit::Secret,
                            of: SecBit::Public(ovf),
                            df: cpu.flags.df,
                        };
                        write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_from_public_exec(lo));
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                    None => {
                        let rf = flags_taint_arith_exec(cpu.flags.df);
                        write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_secret_exec());
                        cpu.flags = rf;
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                }
            }
        },
        X86Inst::Div { signed, width, src } => {
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw_div = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let lo_opt = if matches!(width, Width::W8) {
                word_to_public_exec(read_reg_rel_exec(&cpu.regs, 0, Width::W16, true), Width::W16)
            } else {
                word_to_public_exec(read_reg_rel_exec(&cpu.regs, 0, width, true), width)
            };
            let hi_opt = if matches!(width, Width::W8) {
                Some(0u64)
            } else {
                word_to_public_exec(read_reg_rel_exec(&cpu.regs, 2, width, true), width)
            };
            match (lo_opt, hi_opt, word_to_public_exec(sw_div, width)) {
                (Some(lo), Some(hi), Some(div_v)) => match compute_div(signed, width, lo, hi, div_v) {
                    Some((q, r)) => {
                        if matches!(width, Width::W8) {
                            let packed = (q & 0xff) | ((r & 0xff) << 8);
                            write_reg_rel_exec(&mut cpu.regs, 0, Width::W16, true, word_from_public_exec(packed));
                        } else {
                            write_reg_rel_exec(&mut cpu.regs, 0, width, true, word_from_public_exec(q));
                            write_reg_rel_exec(&mut cpu.regs, 2, width, true, word_from_public_exec(r));
                        }
                        cpu.flags = flags_taint_arith_exec(cpu.flags.df);
                        cpu.rip = fallthrough;
                        Ok(())
                    }
                    None => Err(CtViolationKind::SecretOrFaultingDiv),
                },
                _ => Err(CtViolationKind::SecretOrFaultingDiv),
            }
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_misc_cond_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_misc_cond_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_misc_cond_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Bswap { width, reg } => {
            if reg >= 16 || (!matches!(width, Width::W32) && !matches!(width, Width::W64)) {
                return Err(CtViolationKind::InvalidRegister);
            }
            let sw = read_reg_rel_exec(&cpu.regs, reg, width, true);
            let out_sw = bswap_rel_exec(width, sw);
            write_reg_rel_exec(&mut cpu.regs, reg, width, true, out_sw);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Setcc { cc, has_rex, dst } => {
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, dst, Width::W8, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let b0 = match eval_cond_ct(cpu.flags, cc) {
                SecBit::Public(b) => SecByte::Public(if b { 1 } else { 0 }),
                SecBit::Secret => SecByte::Secret,
            };
            let sw = SecWord {
                bytes: [
                    b0, SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                    SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                ],
            };
            let fl = cpu.flags;
            write_loc_ct_exec(cpu, cfg, stack, arena, loc, Width::W8, has_rex, sw, fl, fallthrough)
        }
        X86Inst::Cmovcc { cc, width, dst_reg, src } => {
            if dst_reg >= 16 || matches!(width, Width::W8) {
                return Err(CtViolationKind::InvalidRegister);
            }
            let (loc, _) = match resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw_s = match read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let sw_d = read_reg_rel_exec(&cpu.regs, dst_reg, width, true);
            let out_sw = match eval_cond_ct(cpu.flags, cc) {
                SecBit::Public(true) => sw_s,
                SecBit::Public(false) => sw_d,
                SecBit::Secret => cmov_merge_word_exec(sw_d, sw_s),
            };
            write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, out_sw);
            cpu.rip = fallthrough;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_stack_branch_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(
            inst,
            X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
        ),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_stack_branch_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_stack_branch_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            let rsp = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 4, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretControlFlow),
            };
            let (sw, _) = match read_operand_ct_exec(cpu, cfg, stack, arena, src_op, Width::W64, true, fallthrough) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let new_rsp = rsp.wrapping_sub(8);
            let cpu_snap = *cpu;
            if !write_mem_rel_exec(&cpu_snap, cfg, stack, arena, new_rsp, Width::W64, sw) {
                return Err(CtViolationKind::MemoryAccessViolation);
            }
            write_reg_rel_exec(&mut cpu.regs, 4, Width::W64, true, word_from_public_exec(new_rsp));
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Pop { dst_reg } => {
            if dst_reg >= 16 {
                return Err(CtViolationKind::InvalidRegister);
            }
            let rsp = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 4, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretControlFlow),
            };
            let sw = match read_mem_rel_exec(cpu, cfg, stack, arena, rsp, Width::W64) {
                Some(x) => x,
                None => return Err(CtViolationKind::MemoryAccessViolation),
            };
            let new_rsp = rsp.wrapping_add(8);
            write_reg_rel_exec(&mut cpu.regs, 4, Width::W64, true, word_from_public_exec(new_rsp));
            write_reg_rel_exec(&mut cpu.regs, dst_reg, Width::W64, true, sw);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Leave => {
            let rbp = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 5, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretControlFlow),
            };
            let sw_rbp = match read_mem_rel_exec(cpu, cfg, stack, arena, rbp, Width::W64) {
                Some(x) => x,
                None => return Err(CtViolationKind::MemoryAccessViolation),
            };
            let new_rsp = rbp.wrapping_add(8);
            write_reg_rel_exec(&mut cpu.regs, 4, Width::W64, true, word_from_public_exec(new_rsp));
            write_reg_rel_exec(&mut cpu.regs, 5, Width::W64, true, sw_rbp);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Jmp { target } => {
            cpu.rip = target;
            Ok(())
        }
        X86Inst::Jcc { cc, target } => match eval_cond_ct(cpu.flags, cc) {
            SecBit::Public(true) => {
                cpu.rip = target;
                Ok(())
            }
            SecBit::Public(false) => {
                cpu.rip = fallthrough;
                Ok(())
            }
            SecBit::Secret => Err(CtViolationKind::SecretBranch),
        },
        X86Inst::Call { target } => {
            let rsp = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 4, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretControlFlow),
            };
            let new_rsp = rsp.wrapping_sub(8);
            let cpu_snap = *cpu;
            if !write_mem_rel_exec(&cpu_snap, cfg, stack, arena, new_rsp, Width::W64, word_from_public_exec(fallthrough)) {
                return Err(CtViolationKind::MemoryAccessViolation);
            }
            write_reg_rel_exec(&mut cpu.regs, 4, Width::W64, true, word_from_public_exec(new_rsp));
            cpu.rip = target;
            Ok(())
        }
        X86Inst::Ret => {
            let rsp = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 4, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretControlFlow),
            };
            let ret_sw = match read_mem_rel_exec(cpu, cfg, stack, arena, rsp, Width::W64) {
                Some(x) => x,
                None => return Err(CtViolationKind::MemoryAccessViolation),
            };
            let ret_addr = match word_to_public_exec(ret_sw, Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretControlFlow),
            };
            let new_rsp = rsp.wrapping_add(8);
            write_reg_rel_exec(&mut cpu.regs, 4, Width::W64, true, word_from_public_exec(new_rsp));
            cpu.rip = ret_addr;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

fn step_rep_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_rep_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_rep_ct); }
    let curr_rip = cpu.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::RepMovs { width } => {
            let rcx = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 1, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretStringRep),
            };
            let df = match cpu.flags.df {
                SecBit::Public(b) => b,
                SecBit::Secret => return Err(CtViolationKind::SecretStringRep),
            };
            if rcx == 0 {
                cpu.rip = fallthrough;
                return Ok(());
            }
            let rsi = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 6, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretMemoryAddress),
            };
            let rdi = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 7, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretMemoryAddress),
            };
            let sw = match read_mem_rel_exec(cpu, cfg, stack, arena, rsi, width) {
                Some(x) => x,
                None => return Err(CtViolationKind::MemoryAccessViolation),
            };
            let cpu_snap = *cpu;
            if !write_mem_rel_exec(&cpu_snap, cfg, stack, arena, rdi, width, sw) {
                return Err(CtViolationKind::MemoryAccessViolation);
            }
            let step = if df {
                0u64.wrapping_sub(width_u8_exec(width) as u64)
            } else {
                width_u8_exec(width) as u64
            };
            write_reg_rel_exec(&mut cpu.regs, 6, Width::W64, true, word_from_public_exec(rsi.wrapping_add(step)));
            write_reg_rel_exec(&mut cpu.regs, 7, Width::W64, true, word_from_public_exec(rdi.wrapping_add(step)));
            write_reg_rel_exec(&mut cpu.regs, 1, Width::W64, true, word_from_public_exec(rcx.wrapping_sub(1)));
            cpu.rip = curr_rip;
            Ok(())
        }
        X86Inst::RepStos { width } => {
            let rcx = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 1, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretStringRep),
            };
            let df = match cpu.flags.df {
                SecBit::Public(b) => b,
                SecBit::Secret => return Err(CtViolationKind::SecretStringRep),
            };
            if rcx == 0 {
                cpu.rip = fallthrough;
                return Ok(());
            }
            let rdi = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 7, Width::W64, true), Width::W64) {
                Some(v) => v,
                None => return Err(CtViolationKind::SecretMemoryAddress),
            };
            let sw_rax = read_reg_rel_exec(&cpu.regs, 0, width, true);
            let cpu_snap = *cpu;
            if !write_mem_rel_exec(&cpu_snap, cfg, stack, arena, rdi, width, sw_rax) {
                return Err(CtViolationKind::MemoryAccessViolation);
            }
            let step = if df {
                0u64.wrapping_sub(width_u8_exec(width) as u64)
            } else {
                width_u8_exec(width) as u64
            };
            write_reg_rel_exec(&mut cpu.regs, 7, Width::W64, true, word_from_public_exec(rdi.wrapping_add(step)));
            write_reg_rel_exec(&mut cpu.regs, 1, Width::W64, true, word_from_public_exec(rcx.wrapping_sub(1)));
            cpu.rip = curr_rip;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_non_simd_step_preserves_ymm(
    inst: X86Inst,
    inst_len: u64,
    pre: SpecRelState,
    post: SpecRelState,
)
    requires
        !matches!(inst, X86Inst::Simd(_)),
        spec_step_inst_ct(inst, inst_len, pre) == Some(post),
    ensures
        post.ymm == pre.ymm,
{
    reveal(spec_step_inst_ct);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            reveal(spec_step_mov_basic_ct);
            reveal(spec_write_loc_ct);
            assert(post.ymm == pre.ymm);
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            reveal(spec_step_sext_lea_ct);
            assert(post.ymm == pre.ymm);
        }
        X86Inst::AluBin { .. } => { reveal(spec_step_alu_bin_ct); reveal(spec_write_loc_ct); assert(post.ymm == pre.ymm); }
        X86Inst::AluUnary { .. } => { reveal(spec_step_alu_unary_ct); reveal(spec_write_loc_ct); assert(post.ymm == pre.ymm); }
        X86Inst::Shift { .. } => { reveal(spec_step_shift_ct); reveal(spec_write_loc_ct); assert(post.ymm == pre.ymm); }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => { reveal(spec_step_dshift_bt_ct); reveal(spec_write_loc_ct); assert(post.ymm == pre.ymm); }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => { reveal(spec_step_mul_div_ct); assert(post.ymm == pre.ymm); }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => { reveal(spec_step_bmi2_adx_ct); assert(post.ymm == pre.ymm); }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => { reveal(spec_step_misc_cond_ct); reveal(spec_write_loc_ct); assert(post.ymm == pre.ymm); }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            reveal(spec_step_stack_branch_ct);
            assert(post.ymm == pre.ymm);
        }
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => { reveal(spec_step_rep_ct); assert(post.ymm == pre.ymm); }
        X86Inst::PortOut { .. } => { reveal(spec_step_port_out_ct); assert(post.ymm == pre.ymm); }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(spec_step_rmw_ct);
            reveal(spec_write_loc_ct);
            assert(post.ymm == pre.ymm);
        }
        X86Inst::Iretq => { reveal(spec_step_iret_ct); assert(post.ymm == pre.ymm); }
        _ => {}
    }
}

/// Verified single-instruction relational constant-time stepper.
///
/// Whenever `Ok(())` is returned, `spec_step_inst_ct` transitions `old` relational
/// state to `final` relational state, invoking [`lemma_step_ct_noninterference`].
pub fn step_inst_ct_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: usize,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        1 <= inst_len <= 15,
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_inst_ct(
            inst, inst_len as u64, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@))
            && (!matches!(inst, X86Inst::Simd(_)) ==> final(cpu).ymm@ == old(cpu).ymm@),
{
    proof { reveal(spec_step_inst_ct); }
    let len64 = inst_len as u64;
    let ghost pre_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
    let res = match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Mov { .. } | X86Inst::Movzx { .. } =>
            step_mov_basic_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } =>
            step_sext_lea_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::AluBin { .. } =>
            step_alu_bin_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::AluUnary { .. } =>
            step_alu_unary_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::Shift { .. } =>
            step_shift_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } =>
            step_dshift_bt_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::Mul { .. } | X86Inst::Div { .. } =>
            step_mul_div_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } =>
            step_bmi2_adx_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::Simd(si) =>
            step_simd_exec(cpu, cfg, stack, arena, si, len64),
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } =>
            step_misc_cond_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret =>
            step_stack_branch_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } =>
            step_rep_exec(cpu, cfg, stack, arena, inst, len64),
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. }
        | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }
        | X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }
        | X86Inst::Cpuid | X86Inst::Rdtsc
        | X86Inst::Cli | X86Inst::Sti | X86Inst::Hlt | X86Inst::Iretq | X86Inst::Ud2 =>
            Err(CtViolationKind::DecodeOrTrapError),
    };
    proof {
        if res matches Ok(()) && !matches!(inst, X86Inst::Simd(_)) {
            let post_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
            lemma_non_simd_step_preserves_ymm(inst, len64, pre_rel, post_rel);
            assert(cpu.ymm@ == old(cpu).ymm@);
        }
    }
    res
}

// ============================================================================
// Decoded Instruction Trace Non-Interference Theorem & Whole-Function Verifier
// ============================================================================

pub open spec fn spec_run_decoded_ct(
    trace: Seq<(X86Inst, u64)>,
    rel: SpecRelState,
) -> Option<SpecRelState>
    decreases trace.len(),
{
    if trace.len() == 0 {
        Some(rel)
    } else {
        let (inst, len) = trace[0];
        match spec_step_inst_ct(inst, len, rel) {
            None => None,
            Some(rel_next) => spec_run_decoded_ct(trace.subrange(1, trace.len() as int), rel_next),
        }
    }
}

pub open spec fn spec_run_decoded_concrete(
    trace: Seq<(X86Inst, u64)>,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, Seq<SpecObs>)>
    decreases trace.len(),
{
    if trace.len() == 0 {
        Some((s, Seq::empty()))
    } else {
        let (inst, len) = trace[0];
        match eval_inst_spec(inst, len, s) {
            None => None,
            Some((s_next, obs)) => match spec_run_decoded_concrete(trace.subrange(1, trace.len() as int), s_next) {
                None => None,
                Some((s_fin, rest)) => Some((s_fin, seq![obs].add(rest))),
            },
        }
    }
}

proof fn lemma_decoded_ct_snoc(
    trace: Seq<(X86Inst, u64)>,
    rel_init: SpecRelState,
    rel_mid: SpecRelState,
    inst: X86Inst,
    len: u64,
    rel_fin: SpecRelState,
)
    requires
        spec_run_decoded_ct(trace, rel_init) == Some(rel_mid),
        spec_step_inst_ct(inst, len, rel_mid) == Some(rel_fin),
    ensures
        spec_run_decoded_ct(trace.push((inst, len)), rel_init) == Some(rel_fin),
    decreases trace.len(),
{
    reveal_with_fuel(spec_run_decoded_ct, 2);
    let pushed = trace.push((inst, len));
    if trace.len() == 0 {
        assert(pushed[0] == (inst, len));
        assert(pushed.subrange(1, pushed.len() as int) =~= Seq::empty());
    } else {
        let (h_inst, h_len) = trace[0];
        let rel_next = spec_step_inst_ct(h_inst, h_len, rel_init).unwrap();
        let tail = trace.subrange(1, trace.len() as int);
        assert(pushed[0] == (h_inst, h_len));
        assert(pushed.subrange(1, pushed.len() as int) =~= tail.push((inst, len)));
        lemma_decoded_ct_snoc(tail, rel_next, rel_mid, inst, len, rel_fin);
    }
}

/// **Whole-Decoded-Trace Constant-Time Non-Interference Theorem:**
///
/// If `spec_run_decoded_ct(trace, rel_init) == Some(rel_fin)` (established dynamically
/// by [`verify_function_ct_direct`]), then for **any** two concrete `x86_64` states
/// `s1, s2` agreeing on public inputs, both execute `trace` without faulting and
/// emit **bit-for-bit identical `Seq<SpecObs>` leakage traces**.
pub proof fn lemma_decoded_trace_ct_noninterference(
    trace: Seq<(X86Inst, u64)>,
    rel_init: SpecRelState,
    rel_fin: SpecRelState,
    env1: Seq<u8>,
    env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        rel_matches(rel_init, env1, s1),
        rel_matches(rel_init, env2, s2),
        spec_run_decoded_ct(trace, rel_init) == Some(rel_fin),
    ensures
        spec_run_decoded_concrete(trace, s1).is_some(),
        spec_run_decoded_concrete(trace, s2).is_some(),
        ({
            let (s1_fin, obs1) = spec_run_decoded_concrete(trace, s1).unwrap();
            let (s2_fin, obs2) = spec_run_decoded_concrete(trace, s2).unwrap();
            obs1 == obs2
                && s1_fin.rip == s2_fin.rip
                && s1_fin.rip == rel_fin.rip
                && rel_matches(rel_fin, env1, s1_fin)
                && rel_matches(rel_fin, env2, s2_fin)
        }),
    decreases trace.len(),
{
    if trace.len() == 0 {
    } else {
        let (inst, len) = trace[0];
        let rel_next = spec_step_inst_ct(inst, len, rel_init).unwrap();
        lemma_step_ct_noninterference(inst, len, rel_init, rel_next, env1, env2, s1, s2);
        let (s1_next, _o1) = eval_inst_spec(inst, len, s1).unwrap();
        let (s2_next, _o2) = eval_inst_spec(inst, len, s2).unwrap();
        let tail = trace.subrange(1, trace.len() as int);
        lemma_decoded_trace_ct_noninterference(tail, rel_next, rel_fin, env1, env2, s1_next, s2_next);
    }
}

/// Compositional machine-code constant-time non-interference relation over a
/// concrete decoded `x86_64` execution trace `trace`:
/// for **every** pair of concrete `x86_64` states `s1, s2` matching `rel_init`
/// under environments `env1, env2`, both execute `trace` without faulting, emit
/// **bit-for-bit identical `Seq<SpecObs>` side-channel leakage traces**, reach
/// `rel_fin.rip`, and satisfy `rel_matches(rel_fin, ...)`.
pub open spec fn spec_decoded_trace_ct_sound(
    trace: Seq<(X86Inst, u64)>,
    rel_init: SpecRelState,
    rel_fin: SpecRelState,
) -> bool {
    forall|env1: Seq<u8>, env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger rel_matches(rel_init, env1, s1), rel_matches(rel_init, env2, s2)]
        rel_matches(rel_init, env1, s1) && rel_matches(rel_init, env2, s2)
        ==> ({
            &&& spec_run_decoded_concrete(trace, s1).is_some()
            &&& spec_run_decoded_concrete(trace, s2).is_some()
            &&& ({
                let (s1_fin, obs1) = spec_run_decoded_concrete(trace, s1).unwrap();
                let (s2_fin, obs2) = spec_run_decoded_concrete(trace, s2).unwrap();
                &&& obs1 == obs2
                &&& s1_fin.rip == s2_fin.rip
                &&& s1_fin.rip == rel_fin.rip
                &&& rel_matches(rel_fin, env1, s1_fin)
                &&& rel_matches(rel_fin, env2, s2_fin)
            })
        })
}

pub proof fn lemma_run_decoded_concrete_concat(
    t1: Seq<(X86Inst, u64)>,
    t2: Seq<(X86Inst, u64)>,
    s: SpecConcreteState,
)
    requires
        spec_run_decoded_concrete(t1, s).is_some(),
        spec_run_decoded_concrete(t2, spec_run_decoded_concrete(t1, s).unwrap().0).is_some(),
    ensures
        ({
            let (s_mid, o1) = spec_run_decoded_concrete(t1, s).unwrap();
            let (s_fin, o2) = spec_run_decoded_concrete(t2, s_mid).unwrap();
            spec_run_decoded_concrete(t1.add(t2), s) == Some((s_fin, o1.add(o2)))
        }),
    decreases t1.len(),
{
    reveal_with_fuel(spec_run_decoded_concrete, 2);
    if t1.len() == 0 {
        let (_s_mid, o1) = spec_run_decoded_concrete(t1, s).unwrap();
        let (_s_fin, o2) = spec_run_decoded_concrete(t2, s).unwrap();
        assert(t1.add(t2) =~= t2);
        assert(o1.add(o2) =~= o2);
    } else {
        let (inst, len) = t1[0];
        let (s_next, obs) = eval_inst_spec(inst, len, s).unwrap();
        let tail = t1.subrange(1, t1.len() as int);
        let cat = t1.add(t2);
        assert(cat[0] == (inst, len));
        assert(cat.subrange(1, cat.len() as int) =~= tail.add(t2));
        lemma_run_decoded_concrete_concat(tail, t2, s_next);
        let (_s_mid, rest1) = spec_run_decoded_concrete(tail, s_next).unwrap();
        let (_s_fin, o2) = spec_run_decoded_concrete(t2, _s_mid).unwrap();
        assert(seq![obs].add(rest1).add(o2) =~= seq![obs].add(rest1.add(o2)));
    }
}

pub proof fn lemma_run_decoded_perm_frame(
    trace: Seq<(X86Inst, u64)>,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_run_decoded_concrete(trace, s_sub).is_some(),
    ensures
        ({
            let (s_sub_fin, obs) = spec_run_decoded_concrete(trace, s_sub).unwrap();
            let s_sup_fin = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_fin
            };
            spec_run_decoded_concrete(trace, s_sup) == Some((s_sup_fin, obs))
                && s_sub_fin.mem_readable == s_sub.mem_readable
                && s_sub_fin.mem_writable == s_sub.mem_writable
                && s_sub_fin.mem_sink == s_sub.mem_sink
                && s_sub_fin.mem_dma == s_sub.mem_dma
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_fin.mem[a] == s_sub.mem[a])
        }),
    decreases trace.len(),
{
    reveal_with_fuel(spec_run_decoded_concrete, 2);
    if trace.len() > 0 {
        let (inst, len) = trace[0];
        lemma_eval_inst_perm_frame(inst, len, s_sub, s_sup);
        crate::isa::refinement::lemma_eval_inst_preserves_mem_dma(
            inst,
            len,
            crate::isa::model::spec_default_ext_input(),
            s_sub,
        );
        let (s_sub_next, _o) = eval_inst_spec(inst, len, s_sub).unwrap();
        let (s_sup_next, _o2) = eval_inst_spec(inst, len, s_sup).unwrap();
        let tail = trace.subrange(1, trace.len() as int);
        lemma_run_decoded_perm_frame(tail, s_sub_next, s_sup_next);
    }
}

pub proof fn lemma_decoded_trace_ct_sound_empty(rel: SpecRelState)
    ensures
        spec_decoded_trace_ct_sound(Seq::empty(), rel, rel),
{
}

pub proof fn lemma_decoded_trace_ct_sound_from_direct(
    trace: Seq<(X86Inst, u64)>,
    rel_init: SpecRelState,
    rel_fin: SpecRelState,
)
    requires
        spec_run_decoded_ct(trace, rel_init) == Some(rel_fin),
    ensures
        spec_decoded_trace_ct_sound(trace, rel_init, rel_fin),
{
    assert forall|env1: Seq<u8>, env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
        rel_matches(rel_init, env1, s1) && rel_matches(rel_init, env2, s2)
        implies ({
            &&& spec_run_decoded_concrete(trace, s1).is_some()
            &&& spec_run_decoded_concrete(trace, s2).is_some()
            &&& ({
                let (s1_fin, obs1) = spec_run_decoded_concrete(trace, s1).unwrap();
                let (s2_fin, obs2) = spec_run_decoded_concrete(trace, s2).unwrap();
                &&& obs1 == obs2
                &&& s1_fin.rip == s2_fin.rip
                &&& s1_fin.rip == rel_fin.rip
                &&& rel_matches(rel_fin, env1, s1_fin)
                &&& rel_matches(rel_fin, env2, s2_fin)
            })
        })
    by {
        lemma_decoded_trace_ct_noninterference(trace, rel_init, rel_fin, env1, env2, s1, s2);
    };
}

pub proof fn lemma_decoded_trace_ct_sound_step(
    inst: X86Inst,
    len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
)
    requires
        spec_step_inst_ct(inst, len, rel_pre) == Some(rel_post),
    ensures
        spec_decoded_trace_ct_sound(seq![(inst, len)], rel_pre, rel_post),
{
    reveal_with_fuel(spec_run_decoded_ct, 2);
    let tr = seq![(inst, len)];
    assert(tr[0] == (inst, len));
    assert(tr.subrange(1, tr.len() as int) =~= Seq::empty());
    assert(spec_run_decoded_ct(tr, rel_pre) == Some(rel_post));
    lemma_decoded_trace_ct_sound_from_direct(tr, rel_pre, rel_post);
}

pub proof fn lemma_decoded_trace_ct_sound_concat(
    t1: Seq<(X86Inst, u64)>,
    t2: Seq<(X86Inst, u64)>,
    r0: SpecRelState,
    r1: SpecRelState,
    r2: SpecRelState,
)
    requires
        spec_decoded_trace_ct_sound(t1, r0, r1),
        spec_decoded_trace_ct_sound(t2, r1, r2),
    ensures
        spec_decoded_trace_ct_sound(t1.add(t2), r0, r2),
{
    assert forall|env1: Seq<u8>, env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
        rel_matches(r0, env1, s1) && rel_matches(r0, env2, s2)
        implies ({
            &&& spec_run_decoded_concrete(t1.add(t2), s1).is_some()
            &&& spec_run_decoded_concrete(t1.add(t2), s2).is_some()
            &&& ({
                let (s1_fin, obs1) = spec_run_decoded_concrete(t1.add(t2), s1).unwrap();
                let (s2_fin, obs2) = spec_run_decoded_concrete(t1.add(t2), s2).unwrap();
                &&& obs1 == obs2
                &&& s1_fin.rip == s2_fin.rip
                &&& s1_fin.rip == r2.rip
                &&& rel_matches(r2, env1, s1_fin)
                &&& rel_matches(r2, env2, s2_fin)
            })
        })
    by {
        assert(rel_matches(r0, env1, s1) && rel_matches(r0, env2, s2));
        let (s1_mid, o1a) = spec_run_decoded_concrete(t1, s1).unwrap();
        let (s2_mid, o2a) = spec_run_decoded_concrete(t1, s2).unwrap();
        assert(rel_matches(r1, env1, s1_mid) && rel_matches(r1, env2, s2_mid));
        lemma_run_decoded_concrete_concat(t1, t2, s1);
        lemma_run_decoded_concrete_concat(t1, t2, s2);
    };
}

pub open spec fn spec_nv_reg_index(reg: int) -> Option<int> {
    if reg == 3 { Some(0) }
    else if reg == 5 { Some(1) }
    else if reg == 6 { Some(2) }
    else if reg == 7 { Some(3) }
    else if reg == 12 { Some(4) }
    else if reg == 13 { Some(5) }
    else if reg == 14 { Some(6) }
    else if reg == 15 { Some(7) }
    else { None }
}

pub open spec fn spec_nv_reg_of_slot(r_idx: int) -> int {
    if r_idx == 0 { 3 }
    else if r_idx == 1 { 5 }
    else if r_idx == 2 { 6 }
    else if r_idx == 3 { 7 }
    else if r_idx == 4 { 12 }
    else if r_idx == 5 { 13 }
    else if r_idx == 6 { 14 }
    else { 15 }
}

pub open spec fn spec_extract_nv_env(regs: Seq<u8>) -> Seq<u8> {
    Seq::new(64, |slot: int| regs[spec_nv_reg_of_slot(slot / 8) * 8 + (slot % 8)])
}

pub open spec fn spec_extract_nv_env_with_ymm(regs: Seq<u8>, ymm: Seq<u8>) -> Seq<u8> {
    Seq::new(288, |slot: int| {
        if slot < 64 {
            regs[spec_nv_reg_of_slot(slot / 8) * 8 + (slot % 8)]
        } else if slot < 128 {
            0u8
        } else {
            let xs = slot - 128;
            ymm[(6 + xs / 16) * 32 + (xs % 16)]
        }
    })
}

pub open spec fn spec_ms_x64_exit_abi_ok(regs: Seq<SecByte>, flags: RelFlags, expected_exit_rsp: u64) -> bool {
    spec_word_to_public(spec_read_reg_rel(regs, 4u8, Width::W64, true), Width::W64) == Some(expected_exit_rsp)
        && flags.df == SecBit::Public(false)
        && (forall|r_idx: int, b: int| 0 <= r_idx < 8 && 0 <= b < 8 ==>
            #[trigger] regs[spec_nv_reg_of_slot(r_idx) * 8 + b] == SecByte::Param((r_idx * 8 + b) as u8))
}

/// MS x64 ABI non-volatile 64-bit GPR indices (`RBX, RBP, RSI, RDI, R12, R13, R14, R15`).
pub fn ms_x64_nonvolatile_regs() -> (regs: [u8; 8])
    ensures
        regs@ == seq![3u8, 5u8, 6u8, 7u8, 12u8, 13u8, 14u8, 15u8],
{
    [3, 5, 6, 7, 12, 13, 14, 15]
}

/// Initialize the 8 MS x64 non-volatile 64-bit GPRs (`RBX, RBP, RSI, RDI, R12..R15`)
/// with distinct `SecByte::Param(0..64)` symbolic bytes so the verifier proves
/// exact callee-saved register preservation on return.
pub fn init_ms_x64_nonvolatile_params(regs: &mut [SecByte; 128])
    ensures
        forall|i: int| 0 <= i < 128 ==> #[trigger] final(regs)@[i] == (
            match spec_nv_reg_index(i / 8) {
                Some(r_idx) => SecByte::Param((r_idx * 8 + (i % 8)) as u8),
                None => old(regs)@[i],
            }
        ),
{
    let nv = ms_x64_nonvolatile_params_table();
    let mut r_idx: usize = 0;
    while r_idx < 8
        invariant
            0 <= r_idx <= 8,
            nv@ == seq![3u8, 5u8, 6u8, 7u8, 12u8, 13u8, 14u8, 15u8],
            forall|i: int| 0 <= i < 128 ==> #[trigger] regs@[i] == (
                match spec_nv_reg_index(i / 8) {
                    Some(ri) => if ri < r_idx as int {
                        SecByte::Param((ri * 8 + (i % 8)) as u8)
                    } else {
                        old(regs)@[i]
                    },
                    None => old(regs)@[i],
                }
            ),
        decreases 8 - r_idx,
    {
        let reg = nv[r_idx] as usize;
        let ghost pre_row = regs@;
        let mut b: usize = 0;
        while b < 8
            invariant
                0 <= r_idx < 8,
                0 <= b <= 8,
                reg == spec_nv_reg_of_slot(r_idx as int),
                reg < 16,
                nv@ == seq![3u8, 5u8, 6u8, 7u8, 12u8, 13u8, 14u8, 15u8],
                forall|i: int| 0 <= i < 128 ==> #[trigger] regs@[i] == (
                    if i / 8 == reg as int && (i % 8) < b as int {
                        SecByte::Param(((r_idx as int) * 8 + (i % 8)) as u8)
                    } else {
                        pre_row[i]
                    }
                ),
            decreases 8 - b,
        {
            let slot = (r_idx * 8 + b) as u8;
            regs[reg * 8 + b] = SecByte::Param(slot);
            b += 1;
        }
        r_idx += 1;
    }
}

fn ms_x64_nonvolatile_params_table() -> (regs: [u8; 8])
    ensures
        regs@ == seq![3u8, 5u8, 6u8, 7u8, 12u8, 13u8, 14u8, 15u8],
{
    [3, 5, 6, 7, 12, 13, 14, 15]
}

/// Check that all 8 MS x64 non-volatile GPRs still hold their exact `SecByte::Param(0..64)`
/// entry bytes, `RSP == Public(expected_exit_rsp)`, and `DF == Public(false)`.
pub fn check_ms_x64_exit_abi(cpu: &RelCpu, expected_exit_rsp: u64) -> (ok: bool)
    ensures
        ok ==> spec_ms_x64_exit_abi_ok(cpu.regs@, cpu.flags, expected_exit_rsp),
{
    match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 4, Width::W64, true), Width::W64) {
        Some(rsp) => {
            if rsp != expected_exit_rsp {
                return false;
            }
        }
        None => return false,
    }
    if !sec_bit_eq(cpu.flags.df, SecBit::Public(false)) {
        return false;
    }
    let nv = ms_x64_nonvolatile_params_table();
    let mut r_idx: usize = 0;
    while r_idx < 8
        invariant
            0 <= r_idx <= 8,
            nv@ == seq![3u8, 5u8, 6u8, 7u8, 12u8, 13u8, 14u8, 15u8],
            forall|ri: int, bi: int| 0 <= ri < r_idx && 0 <= bi < 8 ==>
                #[trigger] cpu.regs@[spec_nv_reg_of_slot(ri) * 8 + bi] == SecByte::Param((ri * 8 + bi) as u8),
        decreases 8 - r_idx,
    {
        let reg = nv[r_idx] as usize;
        let mut b: usize = 0;
        while b < 8
            invariant
                0 <= r_idx < 8,
                0 <= b <= 8,
                reg == spec_nv_reg_of_slot(r_idx as int),
                reg < 16,
                nv@ == seq![3u8, 5u8, 6u8, 7u8, 12u8, 13u8, 14u8, 15u8],
                forall|ri: int, bi: int| 0 <= ri < r_idx && 0 <= bi < 8 ==>
                    #[trigger] cpu.regs@[spec_nv_reg_of_slot(ri) * 8 + bi] == SecByte::Param((ri * 8 + bi) as u8),
                forall|bi: int| 0 <= bi < b ==>
                    #[trigger] cpu.regs@[reg * 8 + bi] == SecByte::Param(((r_idx as int) * 8 + bi) as u8),
            decreases 8 - b,
        {
            let slot = (r_idx * 8 + b) as u8;
            if !sec_byte_eq(cpu.regs[reg * 8 + b], SecByte::Param(slot)) {
                return false;
            }
            b += 1;
        }
        r_idx += 1;
    }
    true
}

/// Initialize a 512-byte MS x64 ABI relational `YMM` bank:
/// `XMM6..XMM15[127:0]` = `CallerXmm((reg - 6) * 16 + b)`, all other bytes = `Secret`.
pub fn init_ms_x64_ymm() -> (ymm: [SecByte; 512])
    ensures
        ymm@ == spec_simd_entry_ymm_rel(),
{
    let mut ymm = [SecByte::Secret; 512];
    let mut r: usize = 6;
    while r < 16
        invariant
            6 <= r <= 16,
            forall|i: int| 0 <= i < 512 ==> #[trigger] ymm@[i] == (
                if (i / 32) >= 6 && (i / 32) < (r as int) && (i % 32) < 16 {
                    SecByte::CallerXmm((((i / 32) - 6) * 16 + (i % 32)) as u8)
                } else {
                    SecByte::Secret
                }
            ),
        decreases 16 - r,
    {
        let mut b: usize = 0;
        while b < 16
            invariant
                6 <= r < 16,
                0 <= b <= 16,
                forall|i: int| 0 <= i < 512 ==> #[trigger] ymm@[i] == (
                    if ((i / 32) >= 6 && (i / 32) < (r as int) && (i % 32) < 16)
                        || ((i / 32) == (r as int) && (i % 32) < (b as int))
                    {
                        SecByte::CallerXmm((((i / 32) - 6) * 16 + (i % 32)) as u8)
                    } else {
                        SecByte::Secret
                    }
                ),
            decreases 16 - b,
        {
            ymm[r * 32 + b] = SecByte::CallerXmm(((r - 6) * 16 + b) as u8);
            b += 1;
        }
        r += 1;
    }
    proof { assert(ymm@ =~= spec_simd_entry_ymm_rel()); }
    ymm
}

/// Check that a SIMD-using function exits with zero vector residue and intact `XMM6..XMM15[127:0]`.
pub fn check_ms_x64_exit_ymm(ymm: &[SecByte; 512]) -> (ok: bool)
    ensures
        ok == (ymm@ == spec_simd_exit_ymm_rel()),
{
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            forall|k: int| 0 <= k < i ==> #[trigger] ymm@[k] == spec_simd_exit_ymm_rel()[k],
        decreases 512 - i,
    {
        let reg = i / 32;
        let b = i % 32;
        let expected = if reg >= 6 && b < 16 {
            SecByte::CallerXmm(((reg - 6) * 16 + b) as u8)
        } else {
            SecByte::Public(0)
        };
        if !sec_byte_eq(ymm[i], expected) {
            return false;
        }
        i += 1;
    }
    proof { assert(ymm@ =~= spec_simd_exit_ymm_rel()); }
    true
}

fn read_ymm_rel_exec(ymm: &[SecByte; 512], reg: u8) -> (out: [SecByte; 32])
    requires reg < 16u8,
    ensures out@ == spec_read_ymm_rel(ymm@, reg),
{
    let base = (reg as usize) * 32;
    let mut out = [SecByte::Public(0); 32];
    let mut i = 0usize;
    while i < 32
        invariant i <= 32, base == (reg as usize) * 32, reg < 16u8,
            forall|k: int| 0 <= k < i ==> out@[k] == ymm@[base as int + k],
        decreases 32 - i,
    {
        out[i] = ymm[base + i];
        i += 1;
    }
    proof { assert(out@ =~= spec_read_ymm_rel(ymm@, reg)); }
    out
}

fn write_ymm_rel_exec(ymm: &mut [SecByte; 512], reg: u8, val: &[SecByte; 32])
    requires reg < 16u8,
    ensures final(ymm)@ == spec_write_ymm_rel(old(ymm)@, reg, val@),
{
    let base = (reg as usize) * 32;
    let mut i = 0usize;
    while i < 32
        invariant i <= 32, base == (reg as usize) * 32, reg < 16u8,
            forall|k: int| 0 <= k < 512 ==> #[trigger] ymm@[k] == (
                if (base as int) <= k && k < (base + i) as int { val@[k - base as int] } else { old(ymm)@[k] }
            ),
        decreases 32 - i,
    {
        ymm[base + i] = val[i];
        i += 1;
    }
    proof { assert(final(ymm)@ =~= spec_write_ymm_rel(old(ymm)@, reg, val@)); }
}

fn all_pub_32_exec(v: &[SecByte; 32], n: usize) -> (res: Option<[u8; 32]>)
    requires n == 16 || n == 32,
    ensures
        match res {
            Some(p) => spec_all_pub_32(v@, n as int) == Some(p@),
            None => spec_all_pub_32(v@, n as int).is_none(),
        },
{
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < n
        invariant
            i <= n, n == 16 || n == 32,
            forall|k: int| 0 <= k < i ==> #[trigger] v@[k] is Public && out@[k] == (match v@[k] { SecByte::Public(b) => b, _ => 0u8 }),
            forall|k: int| i <= k < 32 ==> out@[k] == 0u8,
        decreases n - i,
    {
        match v[i] {
            SecByte::Public(b) => {
                out[i] = b;
                assert(v@[i as int] is Public);
                assert(out@[i as int] == b);
            }
            _ => return None,
        }
        i += 1;
    }
    proof {
        assert(forall|k: int| 0 <= k < n as int ==> #[trigger] v@[k] is Public);
        assert(spec_all_pub_32(v@, n as int) == Some(out@));
    }
    Some(out)
}

fn read_vec_mem_exec(
    cfg: &MemLayout<'_>,
    stack: &[SecByte],
    arena: &[SecByte],
    ea: u64,
    n: usize,
) -> (res: Result<[SecByte; 32], CtViolationKind>)
    requires
        cfg.wf(stack@.len(), arena@.len()),
        n == 16 || n == 32,
    ensures
        res matches Ok(v) ==> (
            spec_mem_bytes_readable(Map::new(spec_all_u64_set(), |a: u64| spec_addr_readable(cfg, a)), ea, n as nat)
            && v@ == Seq::new(32, |i: int| if i < n as int { spec_mem_map(cfg, stack@, arena@)[(ea as int + i) as u64] } else { SecByte::Public(0u8) })
        ),
{
    if ea > u64::MAX - ((n - 1) as u64) {
        return Err(CtViolationKind::MemoryAccessViolation);
    }
    let mut out = [SecByte::Public(0); 32];
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == 16 || n == 32,
            cfg.wf(stack@.len(), arena@.len()),
            (ea as int) + (n as int) <= (u64::MAX as int) + 1,
            forall|k: int| 0 <= k < i ==> #[trigger] spec_addr_readable(cfg, (ea as int + k) as u64)
                && out@[k] == spec_addr_byte(cfg, stack@, arena@, (ea as int + k) as u64),
            forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
        decreases n - i,
    {
        let a = ea + (i as u64);
        let dummy_cpu = RelCpu { regs: [SecByte::Secret; 128], ymm: [SecByte::Secret; 512], flags: RelFlags { cf: SecBit::Secret, pf: SecBit::Secret, af: SecBit::Secret, zf: SecBit::Secret, sf: SecBit::Secret, of: SecBit::Secret, df: SecBit::Secret }, rip: 0 };
        let Some(sw) = read_mem_rel_exec(&dummy_cpu, cfg, stack, arena, a, Width::W8) else {
            return Err(CtViolationKind::MemoryAccessViolation);
        };
        out[i] = sw.bytes[0];
        proof {
            reveal(spec_read_mem_rel);
            let rel_tmp = spec_to_rel_state(dummy_cpu, cfg, stack@, arena@);
            lemma_rel_mem_lookup(dummy_cpu, cfg, stack@, arena@, a);
            assert(a == (ea as int + i as int) as u64);
            assert(spec_mem_range_ok(rel_tmp.mem_readable, a, Width::W8));
            assert(rel_tmp.mem_readable[(a + 0int) as u64]);
            assert(rel_tmp.mem_readable[a]);
            assert(spec_addr_readable(cfg, (ea as int + i as int) as u64));
            assert(out@[i as int] == spec_addr_byte(cfg, stack@, arena@, (ea as int + i as int) as u64));
        }
        i += 1;
    }
    proof {
        let rmap = Map::new(spec_all_u64_set(), |a: u64| spec_addr_readable(cfg, a));
        assert forall|k: int| 0 <= k < n as int implies
            #[trigger] rmap[(ea as int + k) as u64]
        by {
            lemma_all_u64_set_contains((ea as int + k) as u64);
        };
        assert forall|k: int| 0 <= k < 32 implies
            out@[k] == (if k < n as int { spec_mem_map(cfg, stack@, arena@)[(ea as int + k) as u64] } else { SecByte::Public(0u8) })
        by {
            if k < n as int {
                let dummy_cpu: RelCpu = arbitrary();
                lemma_rel_mem_lookup(dummy_cpu, cfg, stack@, arena@, (ea as int + k) as u64);
                assert(out@[k] == spec_addr_byte(cfg, stack@, arena@, (ea as int + k) as u64));
            }
        };
    }
    Ok(out)
}

fn write_vec_mem_exec(
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    ea: u64,
    n: usize,
    val: &[SecByte; 32],
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        n == 16 || n == 32,
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> (
            spec_mem_bytes_writable(Map::new(spec_all_u64_set(), |a: u64| spec_addr_writable(cfg, a)), ea, n as nat)
            && spec_mem_bytes_no_sink(Map::new(spec_all_u64_set(), |_a: u64| false), ea, n as nat)
            && spec_mem_map(cfg, final(stack)@, final(arena)@) == Map::new(
                spec_mem_map(cfg, old(stack)@, old(arena)@).dom(),
                |a: u64| if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                    val@[(a as int) - (ea as int)]
                } else {
                    spec_mem_map(cfg, old(stack)@, old(arena)@)[a]
                },
            )
        ),
{
    if ea > u64::MAX - ((n - 1) as u64) {
        return Err(CtViolationKind::MemoryAccessViolation);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == 16 || n == 32,
            stack@.len() == old(stack)@.len(),
            arena@.len() == old(arena)@.len(),
            cfg.wf(stack@.len(), arena@.len()),
            (ea as int) + (n as int) <= (u64::MAX as int) + 1,
            forall|k: int| 0 <= k < i ==> #[trigger] spec_addr_writable(cfg, (ea as int + k) as u64),
            forall|a: u64| spec_addr_byte(cfg, stack@, arena@, a) == (
                if (ea as int) <= (a as int) && (a as int) < (ea as int) + (i as int) {
                    val@[(a as int) - (ea as int)]
                } else {
                    spec_addr_byte(cfg, old(stack)@, old(arena)@, a)
                }
            ),
        decreases n - i,
    {
        let a = ea + (i as u64);
        let dummy_cpu = RelCpu { regs: [SecByte::Secret; 128], ymm: [SecByte::Secret; 512], flags: RelFlags { cf: SecBit::Secret, pf: SecBit::Secret, af: SecBit::Secret, zf: SecBit::Secret, sf: SecBit::Secret, of: SecBit::Secret, df: SecBit::Secret }, rip: 0 };
        let sw = SecWord { bytes: [val[i], SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0)] };
        let ghost old_s = stack@;
        let ghost old_a = arena@;
        if !write_mem_rel_exec(&dummy_cpu, cfg, stack, arena, a, Width::W8, sw) {
            return Err(CtViolationKind::MemoryAccessViolation);
        }
        proof {
            reveal(spec_write_mem_rel);
            let old_rel = spec_to_rel_state(dummy_cpu, cfg, old_s, old_a);
            let new_rel = spec_to_rel_state(dummy_cpu, cfg, stack@, arena@);
            assert(spec_mem_range_ok(old_rel.mem_writable, a, Width::W8));
            lemma_rel_mem_lookup(dummy_cpu, cfg, old_s, old_a, a);
            lemma_rel_mem_lookup(dummy_cpu, cfg, stack@, arena@, a);
            assert(old_rel.mem_writable[(a + 0int) as u64]);
            assert(old_rel.mem_writable[a]);
            assert(spec_addr_writable(cfg, a));
            assert(new_rel.mem[a] == val@[i as int]);
            assert(spec_addr_byte(cfg, stack@, arena@, a) == val@[i as int]);
            assert forall|x: u64| spec_addr_byte(cfg, stack@, arena@, x) == (
                if x == a { val@[i as int] } else { spec_addr_byte(cfg, old_s, old_a, x) }
            ) by {
                lemma_rel_mem_lookup(dummy_cpu, cfg, old_s, old_a, x);
                lemma_rel_mem_lookup(dummy_cpu, cfg, stack@, arena@, x);
            };
        }
        i += 1;
    }
    proof {
        let dummy_cpu: RelCpu = arbitrary();
        let wmap = Map::new(spec_all_u64_set(), |a: u64| spec_addr_writable(cfg, a));
        let smap = Map::new(spec_all_u64_set(), |_a: u64| false);
        assert forall|k: int| 0 <= k < n as int implies
            #[trigger] wmap[(ea as int + k) as u64]
        by {
            lemma_all_u64_set_contains((ea as int + k) as u64);
        };
        assert forall|k: int| 0 <= k < n as int implies
            !(#[trigger] smap[(ea as int + k) as u64])
        by {
            lemma_all_u64_set_contains((ea as int + k) as u64);
        };
        let expected_mem = Map::new(
            spec_mem_map(cfg, old(stack)@, old(arena)@).dom(),
            |a: u64| if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                val@[(a as int) - (ea as int)]
            } else {
                spec_mem_map(cfg, old(stack)@, old(arena)@)[a]
            },
        );
        assert forall|a: u64| #[trigger] spec_mem_map(cfg, stack@, arena@).dom().contains(a) <==> expected_mem.dom().contains(a) by {
            lemma_rel_mem_lookup(dummy_cpu, cfg, stack@, arena@, a);
            lemma_rel_mem_lookup(dummy_cpu, cfg, old(stack)@, old(arena)@, a);
        };
        assert forall|a: u64| #[trigger] spec_mem_map(cfg, stack@, arena@).dom().contains(a) implies
            spec_mem_map(cfg, stack@, arena@)[a] == expected_mem[a]
        by {
            lemma_rel_mem_lookup(dummy_cpu, cfg, stack@, arena@, a);
            lemma_rel_mem_lookup(dummy_cpu, cfg, old(stack)@, old(arena)@, a);
        };
        assert(spec_mem_map(cfg, stack@, arena@) =~= expected_mem);
        assert(spec_mem_bytes_writable(wmap, ea, n as nat));
        assert(spec_mem_bytes_no_sink(smap, ea, n as nat));
        assert(spec_mem_bytes_writable(Map::new(spec_all_u64_set(), |a: u64| spec_addr_writable(cfg, a)), ea, n as nat));
        assert(spec_mem_bytes_no_sink(Map::new(spec_all_u64_set(), |_a: u64| false), ea, n as nat));
    }
    Ok(())
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn step_bmi2_adx_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    inst: X86Inst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(inst, X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_bmi2_adx_ct(
            inst, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_bmi2_adx_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, dst_hi, dst_lo, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_hi >= 16 || dst_lo >= 16 {
                return Err(CtViolationKind::InvalidRegister);
            }
            let (loc, _) = resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough)?;
            let sw_b = read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true)?;
            let sw_a = read_reg_rel_exec(&cpu.regs, 2, width, true);
            let (sw_lo, sw_hi) = match (word_to_public_exec(sw_a, width), word_to_public_exec(sw_b, width)) {
                (Some(va), Some(vb)) => {
                    let (lo, hi, _ovf) = compute_mul128(false, width, va, vb);
                    (word_from_public_exec(lo), word_from_public_exec(hi))
                }
                _ => (word_secret_exec(), word_secret_exec()),
            };
            write_reg_rel_exec(&mut cpu.regs, dst_lo, width, true, sw_lo);
            write_reg_rel_exec(&mut cpu.regs, dst_hi, width, true, sw_hi);
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Adcx { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16 {
                return Err(CtViolationKind::InvalidRegister);
            }
            let (loc, _) = resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough)?;
            let sw_b = read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true)?;
            let sw_a = read_reg_rel_exec(&cpu.regs, dst_reg, width, true);
            match (word_to_public_exec(sw_a, width), word_to_public_exec(sw_b, width), cpu.flags.cf) {
                (Some(va), Some(vb), SecBit::Public(cf_in)) => {
                    let (res_v, cf_out) = compute_adcx_adox_exec(va, vb, cf_in, width);
                    write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_from_public_exec(res_v));
                    cpu.flags.cf = SecBit::Public(cf_out);
                }
                _ => {
                    write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_secret_exec());
                    cpu.flags.cf = SecBit::Secret;
                }
            }
            cpu.rip = fallthrough;
            Ok(())
        }
        X86Inst::Adox { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16 {
                return Err(CtViolationKind::InvalidRegister);
            }
            let (loc, _) = resolve_rm_ct_exec(cpu, cfg, stack, arena, src, width, fallthrough)?;
            let sw_b = read_loc_ct_exec(cpu, cfg, stack, arena, loc, width, true)?;
            let sw_a = read_reg_rel_exec(&cpu.regs, dst_reg, width, true);
            match (word_to_public_exec(sw_a, width), word_to_public_exec(sw_b, width), cpu.flags.of) {
                (Some(va), Some(vb), SecBit::Public(of_in)) => {
                    let (res_v, of_out) = compute_adcx_adox_exec(va, vb, of_in, width);
                    write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_from_public_exec(res_v));
                    cpu.flags.of = SecBit::Public(of_out);
                }
                _ => {
                    write_reg_rel_exec(&mut cpu.regs, dst_reg, width, true, word_secret_exec());
                    cpu.flags.of = SecBit::Secret;
                }
            }
            cpu.rip = fallthrough;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
fn step_simd_exec_moves(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    si: SimdInst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(si,
            SimdInst::VmovdquReg { .. } | SimdInst::VmovdqaReg { .. }
            | SimdInst::VmovdquLoad { .. } | SimdInst::VmovdqaLoad { .. }
            | SimdInst::VmovdquStore { .. } | SimdInst::VmovdqaStore { .. }
            | SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
            | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }
        ),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_simd_ct(
            si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_simd_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdquReg { is_256, dst, src } | SimdInst::VmovdqaReg { is_256, dst, src } => {
            if dst >= 16 || src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let mut v = read_ymm_rel_exec(&cpu.ymm, src);
            if !is_256 {
                let mut i = 16usize;
                while i < 32 invariant 16 <= i <= 32, forall|k: int| 16 <= k < i ==> v@[k] == SecByte::Public(0u8),
                    forall|k: int| 0 <= k < 16 ==> v@[k] == spec_read_ymm_rel(old(cpu).ymm@, src)[k],
                    decreases 32 - i,
                {
                    v[i] = SecByte::Public(0);
                    i += 1;
                }
            }
            proof { assert(v@ =~= spec_zero_upper_32_rel(spec_read_ymm_rel(old(cpu).ymm@, src), is_256)); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &v);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovdquLoad { is_256, dst, src } => {
            if dst >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, src, fallthrough)?;
            let n = if is_256 { 32usize } else { 16usize };
            let v = read_vec_mem_exec(cfg, stack, arena, ea, n)?;
            write_ymm_rel_exec(&mut cpu.ymm, dst, &v);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovdqaLoad { is_256, dst, src } => {
            if dst >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, src, fallthrough)?;
            let align_mask = if is_256 { 31u64 } else { 15u64 };
            if (ea & align_mask) != 0 { return Err(CtViolationKind::MemoryAccessViolation); }
            let n = if is_256 { 32usize } else { 16usize };
            let v = read_vec_mem_exec(cfg, stack, arena, ea, n)?;
            write_ymm_rel_exec(&mut cpu.ymm, dst, &v);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovdquStore { is_256, dst, src } => {
            if src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, dst, fallthrough)?;
            let n = if is_256 { 32usize } else { 16usize };
            let v = read_ymm_rel_exec(&cpu.ymm, src);
            write_vec_mem_exec(cfg, stack, arena, ea, n, &v)?;
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovdqaStore { is_256, dst, src } => {
            if src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, dst, fallthrough)?;
            let align_mask = if is_256 { 31u64 } else { 15u64 };
            if (ea & align_mask) != 0 { return Err(CtViolationKind::MemoryAccessViolation); }
            let n = if is_256 { 32usize } else { 16usize };
            let v = read_ymm_rel_exec(&cpu.ymm, src);
            write_vec_mem_exec(cfg, stack, arena, ea, n, &v)?;
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovdToXmm { dst, src } => {
            if dst >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let sw = match src {
                RegOrMem::Reg(r) => {
                    if r >= 16 { return Err(CtViolationKind::InvalidRegister); }
                    read_reg_rel_exec(&cpu.regs, r, Width::W32, true)
                }
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, addr, fallthrough)?;
                    read_mem_rel_exec(cpu, cfg, stack, arena, ea, Width::W32)
                        .ok_or(CtViolationKind::MemoryAccessViolation)?
                }
            };
            let mut out = [SecByte::Public(0); 32];
            out[0] = sw.bytes[0]; out[1] = sw.bytes[1]; out[2] = sw.bytes[2]; out[3] = sw.bytes[3];
            proof { assert(out@ =~= Seq::new(32, |i: int| if i < 4 { sw.bytes[i] } else { SecByte::Public(0u8) })); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovqToXmm { dst, src } => {
            if dst >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let sw = match src {
                RegOrMem::Reg(r) => {
                    if r >= 16 { return Err(CtViolationKind::InvalidRegister); }
                    read_reg_rel_exec(&cpu.regs, r, Width::W64, true)
                }
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, addr, fallthrough)?;
                    read_mem_rel_exec(cpu, cfg, stack, arena, ea, Width::W64)
                        .ok_or(CtViolationKind::MemoryAccessViolation)?
                }
            };
            let mut out = [SecByte::Public(0); 32];
            out[0] = sw.bytes[0]; out[1] = sw.bytes[1]; out[2] = sw.bytes[2]; out[3] = sw.bytes[3];
            out[4] = sw.bytes[4]; out[5] = sw.bytes[5]; out[6] = sw.bytes[6]; out[7] = sw.bytes[7];
            proof { assert(out@ =~= Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) })); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovdFromXmm { dst, src } => {
            if src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let y = read_ymm_rel_exec(&cpu.ymm, src);
            let sw = SecWord { bytes: [y[0], y[1], y[2], y[3], SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0)] };
            match dst {
                RegOrMem::Reg(r) => {
                    if r >= 16 { return Err(CtViolationKind::InvalidRegister); }
                    write_reg_rel_exec(&mut cpu.regs, r, Width::W32, true, sw);
                }
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, addr, fallthrough)?;
                    if !write_mem_rel_exec(cpu, cfg, stack, arena, ea, Width::W32, sw) {
                        return Err(CtViolationKind::MemoryAccessViolation);
                    }
                }
            }
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::VmovqFromXmm { dst, src } => {
            if src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let y = read_ymm_rel_exec(&cpu.ymm, src);
            let sw = SecWord { bytes: [y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7]] };
            match dst {
                RegOrMem::Reg(r) => {
                    if r >= 16 { return Err(CtViolationKind::InvalidRegister); }
                    write_reg_rel_exec(&mut cpu.regs, r, Width::W64, true, sw);
                }
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, addr, fallthrough)?;
                    if !write_mem_rel_exec(cpu, cfg, stack, arena, ea, Width::W64, sw) {
                        return Err(CtViolationKind::MemoryAccessViolation);
                    }
                }
            }
            cpu.rip = fallthrough;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
fn step_simd_exec_misc(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    si: SimdInst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        matches!(si,
            SimdInst::Vzeroupper | SimdInst::Vzeroall | SimdInst::PxorSse { .. }
            | SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. } | SimdInst::Vextracti128 { .. }
        ),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_simd_ct(
            si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    proof { reveal(spec_step_simd_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match si {
        SimdInst::Vzeroupper => {
            let mut i: usize = 0;
            while i < 512
                invariant i <= 512, forall|k: int| 0 <= k < i ==> #[trigger] cpu.ymm@[k] == (if k % 32 >= 16 { SecByte::Public(0u8) } else { old(cpu).ymm@[k] }),
                    forall|k: int| i <= k < 512 ==> #[trigger] cpu.ymm@[k] == old(cpu).ymm@[k],
                decreases 512 - i,
            {
                if i % 32 >= 16 { cpu.ymm[i] = SecByte::Public(0); }
                i += 1;
            }
            proof {
                assert(cpu.ymm@ =~= spec_vzeroupper_rel(old(cpu).ymm@));
            }
            cpu.rip = fallthrough;
            proof {
                assert(spec_step_simd_ct(si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@))
                    == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
            }
            Ok(())
        }
        SimdInst::Vzeroall => {
            let mut i: usize = 0;
            while i < 512
                invariant i <= 512, forall|k: int| 0 <= k < i ==> #[trigger] cpu.ymm@[k] == SecByte::Public(0u8),
                decreases 512 - i,
            {
                cpu.ymm[i] = SecByte::Public(0);
                i += 1;
            }
            proof { assert(cpu.ymm@ =~= spec_vzeroall_rel()); }
            cpu.rip = fallthrough;
            proof {
                assert(spec_step_simd_ct(si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@))
                    == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
            }
            Ok(())
        }
        SimdInst::PxorSse { dst, src } => {
            if dst >= 16 || src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let a = read_ymm_rel_exec(&cpu.ymm, dst);
            let b = read_ymm_rel_exec(&cpu.ymm, src);
            let mut out = [SecByte::Secret; 16];
            if dst == src {
                out = [SecByte::Public(0); 16];
                proof {
                    assert(out@ =~= Seq::new(16, |_i: int| SecByte::Public(0u8)));
                }
            } else if let (Some(pa), Some(pb)) = (all_pub_32_exec(&a, 16), all_pub_32_exec(&b, 16)) {
                let mut i = 0usize;
                while i < 16 invariant i <= 16, forall|k: int| 0 <= k < i ==> out@[k] == SecByte::Public(pa@[k] ^ pb@[k]), decreases 16 - i {
                    out[i] = SecByte::Public(pa[i] ^ pb[i]);
                    i += 1;
                }
                proof {
                    assert(out@ =~= Seq::new(16, |i: int| SecByte::Public(pa@[i] ^ pb@[i])));
                }
            } else {
                proof {
                    assert(out@ =~= Seq::new(16, |_i: int| SecByte::Secret));
                }
            }
            let base = (dst as usize) * 32;
            let mut i = 0usize;
            while i < 16
                invariant i <= 16, base == (dst as usize) * 32, dst < 16,
                    forall|k: int| 0 <= k < 512 ==> #[trigger] cpu.ymm@[k] == (if (base as int) <= k && k < (base + i) as int { out@[k - base as int] } else { old(cpu).ymm@[k] }),
                decreases 16 - i,
            {
                cpu.ymm[base + i] = out[i];
                i += 1;
            }
            proof { assert(cpu.ymm@ =~= spec_write_xmm_preserve_upper_rel(old(cpu).ymm@, dst, out@)); }
            cpu.rip = fallthrough;
            proof {
                assert(spec_read_ymm_rel(old(cpu).ymm@, dst) == a@);
                assert(spec_read_ymm_rel(old(cpu).ymm@, src) == b@);
                assert(spec_step_simd_ct(si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@))
                    == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
            }
            Ok(())
        }
        SimdInst::Vpbroadcast { is_256, elem, dst, src_is_mem, src_reg, src_mem } => {
            if dst >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let src_bs = if !src_is_mem {
                if src_reg >= 16 { return Err(CtViolationKind::InvalidRegister); }
                read_ymm_rel_exec(&cpu.ymm, src_reg)
            } else {
                let w = elem_width_exec(elem);
                let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, src_mem, fallthrough)?;
                let sw = read_mem_rel_exec(cpu, cfg, stack, arena, ea, w)
                    .ok_or(CtViolationKind::MemoryAccessViolation)?;
                let mut bs = [SecByte::Public(0); 32];
                bs[0] = sw.bytes[0]; bs[1] = sw.bytes[1]; bs[2] = sw.bytes[2]; bs[3] = sw.bytes[3];
                bs[4] = sw.bytes[4]; bs[5] = sw.bytes[5]; bs[6] = sw.bytes[6]; bs[7] = sw.bytes[7];
                proof { assert(bs@ =~= Seq::new(32, |i: int| if i < 8 { sw.bytes[i] } else { SecByte::Public(0u8) })); }
                bs
            };
            let eb: usize = match elem { SimdElemWidth::B8 => 1, SimdElemWidth::W16 => 2, SimdElemWidth::D32 => 4, SimdElemWidth::Q64 => 8 };
            let n: usize = if is_256 { 32 } else { 16 };
            let mut out = [SecByte::Public(0); 32];
            let mut i: usize = 0;
            while i < n
                invariant i <= n, n == 16 || n == 32, eb == 1 || eb == 2 || eb == 4 || eb == 8,
                    eb == (match elem { SimdElemWidth::B8 => 1usize, SimdElemWidth::W16 => 2usize, SimdElemWidth::D32 => 4usize, SimdElemWidth::Q64 => 8usize }),
                    forall|k: int| 0 <= k < i ==> out@[k] == src_bs@[k % (eb as int)],
                    forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                decreases n - i,
            {
                out[i] = src_bs[i % eb];
                i += 1;
            }
            proof { assert(out@ =~= spec_eval_broadcast_rel(elem, is_256, src_bs@)); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            proof {
                assert(spec_step_simd_ct(si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@))
                    == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
            }
            Ok(())
        }
        SimdInst::Vbroadcasti128 { dst, src } => {
            if dst >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, src, fallthrough)?;
            let v16 = read_vec_mem_exec(cfg, stack, arena, ea, 16)?;
            let mut out = [SecByte::Public(0); 32];
            let mut i: usize = 0;
            while i < 32
                invariant i <= 32, forall|k: int| 0 <= k < i ==> out@[k] == v16@[k % 16],
                decreases 32 - i,
            {
                out[i] = v16[i % 16];
                i += 1;
            }
            proof { assert(out@ =~= Seq::new(32, |k: int| v16@[k % 16])); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            proof {
                assert(spec_step_simd_ct(si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@))
                    == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
            }
            Ok(())
        }
        SimdInst::Vextracti128 { dst_is_mem, dst_reg, dst_mem, src, imm } => {
            if src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let y = read_ymm_rel_exec(&cpu.ymm, src);
            let off: usize = if (imm & 1u8) != 0u8 { 16 } else { 0 };
            let mut out = [SecByte::Public(0); 32];
            let mut i = 0usize;
            while i < 16 invariant i <= 16, off == 0 || off == 16,
                forall|k: int| 0 <= k < i ==> out@[k] == y@[off as int + k],
                forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                decreases 16 - i,
            { out[i] = y[off + i]; i += 1; }
            proof { assert(out@ =~= Seq::new(32, |k: int| if k < 16 { y@[off as int + k] } else { SecByte::Public(0u8) })); }
            if !dst_is_mem {
                if dst_reg >= 16 { return Err(CtViolationKind::InvalidRegister); }
                write_ymm_rel_exec(&mut cpu.ymm, dst_reg, &out);
            } else {
                let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, dst_mem, fallthrough)?;
                write_vec_mem_exec(cfg, stack, arena, ea, 16, &out)?;
            }
            cpu.rip = fallthrough;
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
pub fn step_simd_exec(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    si: SimdInst,
    inst_len: u64,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_step_simd_ct(
            si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
        ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@)),
{
    if matches!(si,
        SimdInst::VmovdquReg { .. } | SimdInst::VmovdqaReg { .. }
        | SimdInst::VmovdquLoad { .. } | SimdInst::VmovdqaLoad { .. }
        | SimdInst::VmovdquStore { .. } | SimdInst::VmovdqaStore { .. }
        | SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
        | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }
    ) {
        return step_simd_exec_moves(cpu, cfg, stack, arena, si, inst_len);
    }
    if matches!(si,
        SimdInst::Vzeroupper | SimdInst::Vzeroall | SimdInst::PxorSse { .. }
        | SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. } | SimdInst::Vextracti128 { .. }
    ) {
        return step_simd_exec_misc(cpu, cfg, stack, arena, si, inst_len);
    }
    proof { reveal(spec_step_simd_ct); }
    let fallthrough = cpu.rip.wrapping_add(inst_len);
    match si {
        SimdInst::SimdBin { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem } => {
            if dst >= 16 || src1 >= 16 || (matches!(op, SimdAluOp::Vpermd) && !is_256) { return Err(CtViolationKind::InvalidRegister); }
            let n: usize = if is_256 { 32 } else { 16 };
            let a = read_ymm_rel_exec(&cpu.ymm, src1);
            let b = if !src2_is_mem {
                if src2_reg >= 16 { return Err(CtViolationKind::InvalidRegister); }
                read_ymm_rel_exec(&cpu.ymm, src2_reg)
            } else {
                let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, src2_mem, fallthrough)?;
                read_vec_mem_exec(cfg, stack, arena, ea, n)?
            };
            let is_zero = !src2_is_mem && src1 == src2_reg && matches!(
                op, SimdAluOp::Vpxor | SimdAluOp::Vpandn | SimdAluOp::Vpsubb | SimdAluOp::Vpsubw | SimdAluOp::Vpsubd | SimdAluOp::Vpsubq
            );
            let mut out = [SecByte::Public(0); 32];
            if is_zero {
                // Already all Public(0)
            } else if let (Some(pa), Some(pb)) = (all_pub_32_exec(&a, n), all_pub_32_exec(&b, n)) {
                let rp = eval_simd_bin_exec(op, &pa, &pb, is_256);
                let mut i = 0usize;
                while i < n
                    invariant i <= n, n == 16 || n == 32,
                        forall|k: int| 0 <= k < i ==> out@[k] == SecByte::Public(rp@[k]),
                        forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                    decreases n - i,
                {
                    out[i] = SecByte::Public(rp[i]);
                    i += 1;
                }
            } else {
                let mut i = 0usize;
                while i < n
                    invariant i <= n, n == 16 || n == 32,
                        n == (if is_256 { 32usize } else { 16usize }),
                        !spec_is_simd_zero_idiom(op, src1, src2_is_mem, src2_reg),
                        spec_all_pub_32(a@, n as int).is_none() || spec_all_pub_32(b@, n as int).is_none(),
                        forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_rel(op, is_256, src1, src2_is_mem, src2_reg, a@, b@)[k],
                        forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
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
                        SimdAluOp::Vpunpckhqdq => if lo < 8 { a[lane + 8 + (lo % 8)] } else { b[lane + 8 + (lo % 8)] },
                        SimdAluOp::Vpor if !src2_is_mem && src1 == src2_reg => a[i],
                        SimdAluOp::Vpand if !src2_is_mem && src1 == src2_reg => a[i],
                        SimdAluOp::Vpxor | SimdAluOp::Vpor => {
                            if sec_byte_eq(a[i], SecByte::Public(0)) { b[i] }
                            else if sec_byte_eq(b[i], SecByte::Public(0)) { a[i] }
                            else { SecByte::Secret }
                        }
                        SimdAluOp::Vpand => {
                            if sec_byte_eq(a[i], SecByte::Public(0)) || sec_byte_eq(b[i], SecByte::Public(0)) { SecByte::Public(0) }
                            else if sec_byte_eq(a[i], SecByte::Public(0xff)) { b[i] }
                            else if sec_byte_eq(b[i], SecByte::Public(0xff)) { a[i] }
                            else { SecByte::Secret }
                        }
                        _ => SecByte::Secret,
                    };
                    i += 1;
                }
            }
            proof { assert(out@ =~= spec_eval_simd_bin_rel(op, is_256, src1, src2_is_mem, src2_reg, a@, b@)); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::SimdShiftImm { op, is_256, dst, src, imm } => {
            if dst >= 16 || src >= 16 { return Err(CtViolationKind::InvalidRegister); }
            let n: usize = if is_256 { 32 } else { 16 };
            let s = read_ymm_rel_exec(&cpu.ymm, src);
            let mut out = [SecByte::Public(0); 32];
            if let Some(ps) = all_pub_32_exec(&s, n) {
                let rp = eval_simd_shift_imm_exec(op, &ps, imm, is_256);
                let mut i = 0usize;
                while i < n invariant i <= n, n == 16 || n == 32,
                    forall|k: int| 0 <= k < i ==> out@[k] == SecByte::Public(rp@[k]),
                    forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                    decreases n - i,
                { out[i] = SecByte::Public(rp[i]); i += 1; }
            } else {
                let mut i = 0usize;
                while i < n invariant i <= n, n == 16 || n == 32,
                    n == (if is_256 { 32usize } else { 16usize }),
                    spec_all_pub_32(s@, n as int).is_none(),
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shift_imm_rel(op, is_256, s@, imm)[k],
                    forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                    decreases n - i,
                {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    out[i] = match op {
                        SimdShiftImmOp::Vpslldq => if (imm as usize) >= 16 || lo < (imm as usize) { SecByte::Public(0) } else { s[lane + lo - (imm as usize)] },
                        SimdShiftImmOp::Vpsrldq => if (imm as usize) >= 16 || lo + (imm as usize) >= 16 { SecByte::Public(0) } else { s[lane + lo + (imm as usize)] },
                        _ => SecByte::Secret,
                    };
                    i += 1;
                }
            }
            proof { assert(out@ =~= spec_eval_simd_shift_imm_rel(op, is_256, s@, imm)); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::SimdShuffleImm { op, is_256, dst, src_is_mem, src_reg, src_mem, imm } => {
            if dst >= 16 || (matches!(op, SimdShuffleImmOp::Vpermq) && !is_256) { return Err(CtViolationKind::InvalidRegister); }
            let n: usize = if is_256 { 32 } else { 16 };
            let s = if !src_is_mem {
                if src_reg >= 16 { return Err(CtViolationKind::InvalidRegister); }
                read_ymm_rel_exec(&cpu.ymm, src_reg)
            } else {
                let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, src_mem, fallthrough)?;
                read_vec_mem_exec(cfg, stack, arena, ea, n)?
            };
            let mut out = [SecByte::Public(0); 32];
            if matches!(op, SimdShuffleImmOp::Vaeskeygenassist) {
                if let Some(ps) = all_pub_32_exec(&s, 16) {
                    let rp = eval_simd_shuffle_imm_exec(op, &ps, imm, false);
                    let mut i = 0usize;
                    while i < 16 invariant i <= 16,
                        forall|k: int| 0 <= k < i ==> out@[k] == SecByte::Public(rp@[k]),
                        forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                        decreases 16 - i,
                    { out[i] = SecByte::Public(rp[i]); i += 1; }
                } else {
                    let mut i = 0usize;
                    while i < 16 invariant i <= 16,
                        forall|k: int| 0 <= k < i ==> out@[k] == SecByte::Secret,
                        forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                        decreases 16 - i,
                    { out[i] = SecByte::Secret; i += 1; }
                }
            } else {
                let mut i = 0usize;
                while i < n invariant i <= n, n == 16 || n == 32,
                    n == (if is_256 { 32usize } else { 16usize }),
                    !matches!(op, SimdShuffleImmOp::Vaeskeygenassist),
                    is_256 || !matches!(op, SimdShuffleImmOp::Vpermq),
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_shuffle_imm_rel(op, is_256, s@, imm)[k],
                    forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                    decreases n - i,
                {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    out[i] = match op {
                        SimdShuffleImmOp::Vpshufd => {
                            let sh = ((lo / 4) * 2) as u8;
                            proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                            let sel = ((imm >> sh) & 3u8) as usize;
                            s[lane + sel * 4 + (lo % 4)]
                        }
                        SimdShuffleImmOp::Vpshuflw => {
                            if lo < 8 {
                                let sh = ((lo / 2) * 2) as u8;
                                proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                                let sel = ((imm >> sh) & 3u8) as usize;
                                s[lane + sel * 2 + (lo % 2)]
                            } else { s[lane + lo] }
                        }
                        SimdShuffleImmOp::Vpshufhw => {
                            if lo >= 8 {
                                let sh = (((lo - 8) / 2) * 2) as u8;
                                proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                                let sel = ((imm >> sh) & 3u8) as usize;
                                s[lane + 8 + sel * 2 + (lo % 2)]
                            } else { s[lane + lo] }
                        }
                        _ => {
                            let sh = ((i / 8) * 2) as u8;
                            proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                            let sel = ((imm >> sh) & 3u8) as usize;
                            s[sel * 8 + (i % 8)]
                        }
                    };
                    i += 1;
                }
            }
            proof { assert(out@ =~= spec_eval_simd_shuffle_imm_rel(op, is_256, s@, imm)); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            Ok(())
        }
        SimdInst::SimdBinImm { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem, imm } => {
            if dst >= 16 || src1 >= 16 || (matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128) && !is_256) { return Err(CtViolationKind::InvalidRegister); }
            let n_load: usize = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
            let n_out: usize = if is_256 { 32 } else { 16 };
            let a = read_ymm_rel_exec(&cpu.ymm, src1);
            let b = if !src2_is_mem {
                if src2_reg >= 16 { return Err(CtViolationKind::InvalidRegister); }
                read_ymm_rel_exec(&cpu.ymm, src2_reg)
            } else {
                let ea = eval_addr_ct_exec(cpu, cfg, stack, arena, src2_mem, fallthrough)?;
                read_vec_mem_exec(cfg, stack, arena, ea, n_load)?
            };
            let mut out = [SecByte::Public(0); 32];
            if matches!(op, SimdBinImmOp::Vpclmulqdq) {
                if let (Some(pa), Some(pb)) = (all_pub_32_exec(&a, 16), all_pub_32_exec(&b, 16)) {
                    let rp = eval_simd_bin_imm_exec(op, &pa, &pb, imm, false);
                    let mut i = 0usize;
                    while i < 16 invariant i <= 16,
                        forall|k: int| 0 <= k < i ==> out@[k] == SecByte::Public(rp@[k]),
                        forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                        decreases 16 - i,
                    { out[i] = SecByte::Public(rp[i]); i += 1; }
                } else {
                    let mut i = 0usize;
                    while i < 16 invariant i <= 16,
                        forall|k: int| 0 <= k < i ==> out@[k] == SecByte::Secret,
                        forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                        decreases 16 - i,
                    { out[i] = SecByte::Secret; i += 1; }
                }
            } else {
                let mut i = 0usize;
                while i < n_out invariant i <= n_out, n_out == 16 || n_out == 32,
                    n_out == (if is_256 { 32usize } else { 16usize }),
                    !matches!(op, SimdBinImmOp::Vpclmulqdq),
                    is_256 || !matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128),
                    forall|k: int| 0 <= k < i ==> out@[k] == spec_eval_simd_bin_imm_rel(op, is_256, a@, b@, imm)[k],
                    forall|k: int| i <= k < 32 ==> out@[k] == SecByte::Public(0u8),
                    decreases n_out - i,
                {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    out[i] = match op {
                        SimdBinImmOp::Vpalignr => {
                            let idx = lo + (imm as usize);
                            if idx < 16 { b[lane + idx] } else if idx < 32 { a[lane + idx - 16] } else { SecByte::Public(0) }
                        }
                        SimdBinImmOp::Vperm2i128 => {
                            let sel = if i < 16 { imm & 0x0fu8 } else { (imm >> 4u8) & 0x0fu8 };
                            if (sel & 0x08u8) != 0u8 { SecByte::Public(0) }
                            else {
                                let s2 = sel & 3u8;
                                if s2 == 0 { a[lo] } else if s2 == 1 { a[16 + lo] } else if s2 == 2 { b[lo] } else { b[16 + lo] }
                            }
                        }
                        SimdBinImmOp::Vinserti128 => {
                            if (imm & 1u8) != 0u8 { if i < 16 { a[i] } else { b[i - 16] } }
                            else { if i < 16 { b[i] } else { a[i] } }
                        }
                        SimdBinImmOp::Vpblendd => if ((imm >> ((i / 4) as u8)) & 1u8) != 0u8 { b[i] } else { a[i] },
                        _ => if ((imm >> ((lo / 2) as u8)) & 1u8) != 0u8 { b[i] } else { a[i] },
                    };
                    i += 1;
                }
            }
            proof { assert(out@ =~= spec_eval_simd_bin_imm_rel(op, is_256, a@, b@, imm)); }
            write_ymm_rel_exec(&mut cpu.ymm, dst, &out);
            cpu.rip = fallthrough;
            proof {
                assert(spec_step_simd_ct(si, inst_len, spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@))
                    == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
            }
            Ok(())
        }
        _ => Err(CtViolationKind::DecodeOrTrapError),
    }
}

/// Direct Verus-verified constant-time verifier over an `x86_64` `.text` slice.
///
/// Steps every decoded instruction directly until `cpu.rip == sentinel_rip`,
/// proving via ghost `trace` that [`spec_run_decoded_ct`] accepts the entire
/// execution from initial relational state to exit relational state!
pub fn verify_function_ct_direct(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    code: &[u8],
    code_base: u64,
    entry_rsp: u64,
    sentinel_rip: u64,
    max_steps: usize,
) -> (res: Result<(), CtViolation>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        entry_rsp <= u64::MAX - 8,
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> (
            exists|tr: Seq<(X86Inst, u64)>|
                #[trigger] spec_run_decoded_ct(
                    tr,
                    spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                ) == Some(spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@))
        )
            && final(cpu).rip == sentinel_rip
            && spec_ms_x64_exit_abi_ok(final(cpu).regs@, final(cpu).flags, (entry_rsp + 8) as u64)
            && (final(cpu).ymm@ == spec_simd_exit_ymm_rel() || final(cpu).ymm@ == old(cpu).ymm@),
{
    let ghost init_rel = spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@);
    let ghost mut trace: Seq<(X86Inst, u64)> = Seq::empty();
    let mut steps: usize = 0;
    let mut last_rip: u64 = cpu.rip;
    let mut touched_simd: bool = false;

    while steps < max_steps
        invariant
            0 <= steps <= max_steps,
            entry_rsp <= u64::MAX - 8,
            stack@.len() == old(stack)@.len(),
            arena@.len() == old(arena)@.len(),
            cfg.wf(stack@.len(), arena@.len()),
            !touched_simd ==> cpu.ymm@ == old(cpu).ymm@,
            init_rel == spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            spec_run_decoded_ct(trace, init_rel) == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)),
        decreases max_steps - steps,
    {
        if cpu.rip == sentinel_rip {
            if !check_ms_x64_exit_abi(cpu, entry_rsp + 8) {
                return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
            }
            if touched_simd && !check_ms_x64_exit_ymm(&cpu.ymm) {
                return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
            }
            proof {
                assert(spec_run_decoded_ct(
                    trace,
                    spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                ) == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
            }
            return Ok(());
        }
        let curr_rip = cpu.rip;
        last_rip = curr_rip;
        let clen = code.len() as u64;
        if curr_rip < code_base || curr_rip - code_base >= clen {
            return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::DecodeOrTrapError });
        }
        let off = (curr_rip - code_base) as usize;
        let (inst, len) = match decode_x86_64(code, off, curr_rip) {
            Some(x) => x,
            None => return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::DecodeOrTrapError }),
        };
        if matches!(inst, X86Inst::Simd(_)) {
            touched_simd = true;
        }
        let ghost pre_step_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
        match step_inst_ct_exec(cpu, cfg, stack, arena, inst, len) {
            Ok(()) => {
                proof {
                    let post_step_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                    lemma_decoded_ct_snoc(trace, init_rel, pre_step_rel, inst, len as u64, post_step_rel);
                    trace = trace.push((inst, len as u64));
                }
            }
            Err(kind) => return Err(CtViolation { rip: curr_rip, kind }),
        }
        steps += 1;
    }

    if cpu.rip == sentinel_rip {
        if !check_ms_x64_exit_abi(cpu, entry_rsp + 8)
            || (touched_simd && !check_ms_x64_exit_ymm(&cpu.ymm))
        {
            return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
        }
        proof {
            assert(spec_run_decoded_ct(
                trace,
                spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            ) == Some(spec_to_rel_state(*cpu, cfg, stack@, arena@)));
        }
        return Ok(());
    }
    Err(CtViolation { rip: cpu.rip, kind: CtViolationKind::StepBudgetExceeded })
}

// ============================================================================
// Sandbox-Verified Callee Contract Memoization (`verify_function_ct_with_contracts`)
// ============================================================================

/// Modular MS x64 `sret` leaf/helper contract (`fn(rcx=sret, rdx=arg1, r8=arg2, r9=arg3)`).
///
/// Before any contract summary is ever applied at a call site, [`verify_function_ct_with_contracts`]
/// **machine-checks the callee's actual `.text` bytes at that exact call site** inside a
/// permission-isolated sandbox where ONLY `[sub_rsp - stack_frame_bytes .. sub_rsp + 8)`,
/// `[sret_ptr .. sret_ptr + sret_len)` (RW), `[arg1..3]` (RO), and `.rdata` (RO) are mapped!
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CalleeContract {
    pub entry_rip: u64,
    pub sret_len: usize,
    pub arg1_len: usize,
    pub arg2_len: usize,
    pub arg3_len: usize,
    pub stack_frame_bytes: usize,
    pub sub_max_steps: usize,
}

pub open spec fn spec_dummy_rel_state() -> SpecRelState {
    SpecRelState {
        regs: Seq::new(128, |_i: int| SecByte::Secret),
        ymm: None,
        flags: RelFlags {
            cf: SecBit::Secret,
            pf: SecBit::Secret,
            af: SecBit::Secret,
            zf: SecBit::Secret,
            sf: SecBit::Secret,
            of: SecBit::Secret,
            df: SecBit::Public(false),
        },
        if_flag: SecBit::Secret,
        rip: 0u64,
        irq_handler_rip: None,
        mem_readable: Map::empty(),
        mem_writable: Map::empty(),
        mem_sink: Map::empty(),
        mem_dma: Map::empty(),
        mem: Map::empty(),
    }
}

#[derive(Clone, Copy)]
pub struct CachedCallSite {
    pub valid: bool,
    pub entry_rip: u64,
    pub fallthrough: u64,
    pub sub_rsp: u64,
    pub sret_ptr: u64,
    pub sret_len: usize,
    pub arg1_ptr: u64,
    pub arg1_len: usize,
    pub arg2_ptr: u64,
    pub arg2_len: usize,
    pub arg3_ptr: u64,
    pub arg3_len: usize,
    pub stack_frame_bytes: usize,
    pub ret_rax: SecWord,
    pub sub_trace: Ghost<Seq<(X86Inst, u64)>>,
    pub sbx_init: Ghost<SpecRelState>,
    pub sbx_fin: Ghost<SpecRelState>,
}

impl CachedCallSite {
    pub fn empty() -> (res: Self)
        ensures
            !res.valid,
    {
        CachedCallSite {
            valid: false,
            entry_rip: 0,
            fallthrough: 0,
            sub_rsp: 0,
            sret_ptr: 0,
            sret_len: 0,
            arg1_ptr: 0,
            arg1_len: 0,
            arg2_ptr: 0,
            arg2_len: 0,
            arg3_ptr: 0,
            arg3_len: 0,
            stack_frame_bytes: 0,
            ret_rax: SecWord { bytes: [SecByte::Secret; 8] },
            sub_trace: Ghost(Seq::empty()),
            sbx_init: Ghost(spec_dummy_rel_state()),
            sbx_fin: Ghost(spec_dummy_rel_state()),
        }
    }
}

pub open spec fn spec_in_range(a: u64, ptr: u64, len: usize) -> bool {
    len > 0 && (ptr as int) <= (a as int) && (a as int) < (ptr as int) + (len as int)
}

pub open spec fn spec_in_rdata(cfg: &MemLayout<'_>, a: u64) -> bool {
    (cfg.rdata_base as int) <= (a as int) && (a as int) < (cfg.rdata_base as int) + cfg.rdata@.len()
}

pub open spec fn spec_in_extra_pub(cfg: &MemLayout<'_>, a: u64) -> bool {
    (cfg.extra_pub_base as int) <= (a as int) && (a as int) < (cfg.extra_pub_base as int) + cfg.extra_pub@.len()
}

pub open spec fn spec_sanitize_sec_byte(b: SecByte) -> SecByte {
    match b {
        SecByte::Param(_) | SecByte::CallerXmm(_) => SecByte::Secret,
        x => x,
    }
}

pub open spec fn spec_sanitize_return_word(sw: SecWord) -> SecWord {
    SecWord {
        bytes: [
            spec_sanitize_sec_byte(sw.bytes[0]),
            spec_sanitize_sec_byte(sw.bytes[1]),
            spec_sanitize_sec_byte(sw.bytes[2]),
            spec_sanitize_sec_byte(sw.bytes[3]),
            spec_sanitize_sec_byte(sw.bytes[4]),
            spec_sanitize_sec_byte(sw.bytes[5]),
            spec_sanitize_sec_byte(sw.bytes[6]),
            spec_sanitize_sec_byte(sw.bytes[7]),
        ],
    }
}

pub open spec fn spec_expected_sbx_reg_byte(c: CachedCallSite, idx: int) -> SecByte {
    let reg = idx / 8;
    let b = idx % 8;
    match spec_nv_reg_index(reg) {
        Some(r_idx) => SecByte::Param((r_idx * 8 + b) as u8),
        None => if reg == 4 {
            SecByte::Public(spec_extract_byte(c.sub_rsp, b))
        } else if reg == 1 && c.sret_len > 0 {
            SecByte::Public(spec_extract_byte(c.sret_ptr, b))
        } else if reg == 2 && c.arg1_len > 0 {
            SecByte::Public(spec_extract_byte(c.arg1_ptr, b))
        } else if reg == 8 && c.arg2_len > 0 {
            SecByte::Public(spec_extract_byte(c.arg2_ptr, b))
        } else if reg == 9 && c.arg3_len > 0 {
            SecByte::Public(spec_extract_byte(c.arg3_ptr, b))
        } else {
            SecByte::Secret
        },
    }
}

pub open spec fn spec_valid_cached_site(c: CachedCallSite, cfg: &MemLayout<'_>) -> bool {
    !c.valid || ({
        let fbytes = c.stack_frame_bytes;
        let frame_lo = (c.sub_rsp - (fbytes as u64)) as u64;
        let frame_total = (fbytes + 8) as usize;
        let sbx_i = c.sbx_init@;
        let sbx_f = c.sbx_fin@;
        &&& fbytes <= 0x1000_0000
        &&& c.sub_rsp >= fbytes as u64
        &&& c.sub_rsp <= u64::MAX - 8
        &&& spec_run_decoded_ct(c.sub_trace@, sbx_i) == Some(sbx_f)
        &&& sbx_i.regs.len() == 128
        &&& sbx_f.regs.len() == 128
        &&& sbx_i.rip == c.entry_rip
        &&& sbx_f.rip == c.fallthrough
        &&& sbx_i.flags == RelFlags {
            cf: SecBit::Secret,
            pf: SecBit::Secret,
            af: SecBit::Secret,
            zf: SecBit::Secret,
            sf: SecBit::Secret,
            of: SecBit::Secret,
            df: SecBit::Public(false),
        }
        &&& sbx_i.if_flag == SecBit::Secret
        &&& sbx_i.irq_handler_rip.is_none()
        &&& sbx_i.ymm == Some(spec_simd_entry_ymm_rel())
        &&& (sbx_f.ymm == Some(spec_simd_entry_ymm_rel()) || sbx_f.ymm == Some(spec_simd_exit_ymm_rel()))
        &&& sbx_i.mem_sink == Map::new(spec_all_u64_set(), |_a: u64| false)
        &&& sbx_i.mem_dma == Map::new(spec_all_u64_set(), |_a: u64| false)
        &&& (forall|idx: int| 0 <= idx < 128 ==> #[trigger] sbx_i.regs[idx] == spec_expected_sbx_reg_byte(c, idx))
        &&& (forall|a: u64| #[trigger] sbx_i.mem_readable[a] ==> (
            spec_in_rdata(cfg, a)
                || spec_in_extra_pub(cfg, a)
                || spec_in_range(a, c.arg1_ptr, c.arg1_len)
                || spec_in_range(a, c.arg2_ptr, c.arg2_len)
                || spec_in_range(a, c.arg3_ptr, c.arg3_len)
                || spec_in_range(a, c.sret_ptr, c.sret_len)
                || spec_in_range(a, frame_lo, frame_total)
        ))
        &&& (forall|a: u64| #[trigger] sbx_i.mem_writable[a] ==> (
            spec_in_range(a, c.sret_ptr, c.sret_len)
                || spec_in_range(a, frame_lo, frame_total)
        ))
        &&& (forall|a: u64| #[trigger] sbx_i.mem_readable[a] ==> (
            if spec_in_rdata(cfg, a) {
                sbx_i.mem[a] == SecByte::Public(cfg.rdata@[(a as int) - (cfg.rdata_base as int)])
            } else if spec_in_extra_pub(cfg, a) {
                sbx_i.mem[a] == SecByte::Public(cfg.extra_pub@[(a as int) - (cfg.extra_pub_base as int)])
            } else if spec_in_range(a, c.sub_rsp, 8) {
                sbx_i.mem[a] == SecByte::Public(spec_extract_byte(c.fallthrough, (a as int) - (c.sub_rsp as int)))
            } else {
                sbx_i.mem[a] == SecByte::Secret
            }
        ))
        &&& spec_ms_x64_exit_abi_ok(sbx_f.regs, sbx_f.flags, (c.sub_rsp + 8) as u64)
        &&& c.ret_rax == spec_sanitize_return_word(spec_read_reg_rel(sbx_f.regs, 0u8, Width::W64, true))
    })
}

pub open spec fn spec_caller_matches_site(
    caller_pre: SpecRelState,
    cfg: &MemLayout<'_>,
    stack_len: nat,
    arena_len: nat,
    c: CachedCallSite,
) -> bool {
    let frame_lo = (c.sub_rsp - (c.stack_frame_bytes as u64)) as u64;
    let frame_total = (c.stack_frame_bytes + 8) as usize;
    &&& cfg.wf(stack_len, arena_len)
    &&& caller_pre.regs.len() == 128
    &&& caller_pre.ymm.is_some()
    &&& caller_pre.ymm.unwrap().len() == 512
    &&& caller_pre.rip == c.entry_rip
    &&& caller_pre.flags.df == SecBit::Public(false)
    &&& caller_pre.mem_readable == Map::new(spec_all_u64_set(), |a: u64| spec_addr_readable(cfg, a))
    &&& caller_pre.mem_writable == Map::new(spec_all_u64_set(), |a: u64| spec_addr_writable(cfg, a))
    &&& caller_pre.mem_sink == Map::new(spec_all_u64_set(), |_a: u64| false)
    &&& caller_pre.mem_dma == Map::new(spec_all_u64_set(), |_a: u64| false)
    &&& (forall|a: u64| #[trigger] spec_in_rdata(cfg, a) ==>
        caller_pre.mem[a] == SecByte::Public(cfg.rdata@[(a as int) - (cfg.rdata_base as int)]))
    &&& (forall|a: u64| #[trigger] spec_in_extra_pub(cfg, a) ==>
        caller_pre.mem[a] == SecByte::Public(cfg.extra_pub@[(a as int) - (cfg.extra_pub_base as int)]))
    &&& spec_word_to_public(spec_read_reg_rel(caller_pre.regs, 4u8, Width::W64, true), Width::W64) == Some(c.sub_rsp)
    &&& spec_read_mem_rel(caller_pre, c.sub_rsp, Width::W64).is_some()
    &&& (forall|k: int| 0 <= k < 8 ==>
        #[trigger] spec_read_mem_rel(caller_pre, c.sub_rsp, Width::W64).unwrap().bytes[k]
            == spec_word_from_public(c.fallthrough).bytes[k])
    &&& (c.sret_len > 0 ==> spec_word_to_public(spec_read_reg_rel(caller_pre.regs, 1u8, Width::W64, true), Width::W64) == Some(c.sret_ptr))
    &&& (c.arg1_len > 0 ==> spec_word_to_public(spec_read_reg_rel(caller_pre.regs, 2u8, Width::W64, true), Width::W64) == Some(c.arg1_ptr))
    &&& (c.arg2_len > 0 ==> spec_word_to_public(spec_read_reg_rel(caller_pre.regs, 8u8, Width::W64, true), Width::W64) == Some(c.arg2_ptr))
    &&& (c.arg3_len > 0 ==> spec_word_to_public(spec_read_reg_rel(caller_pre.regs, 9u8, Width::W64, true), Width::W64) == Some(c.arg3_ptr))
    &&& (forall|a: u64| #[trigger] spec_in_range(a, frame_lo, frame_total) ==> spec_addr_writable(cfg, a) && spec_addr_readable(cfg, a))
    &&& (forall|a: u64| #[trigger] spec_in_range(a, c.sret_ptr, c.sret_len) ==> spec_addr_writable(cfg, a) && spec_addr_readable(cfg, a))
    &&& (forall|a: u64| #[trigger] spec_in_range(a, c.arg1_ptr, c.arg1_len) ==> spec_addr_readable(cfg, a))
    &&& (forall|a: u64| #[trigger] spec_in_range(a, c.arg2_ptr, c.arg2_len) ==> spec_addr_readable(cfg, a))
    &&& (forall|a: u64| #[trigger] spec_in_range(a, c.arg3_ptr, c.arg3_len) ==> spec_addr_readable(cfg, a))
}

pub open spec fn spec_caller_post_matches_site(
    caller_pre: SpecRelState,
    caller_post: SpecRelState,
    c: CachedCallSite,
) -> bool {
    let frame_lo = (c.sub_rsp - (c.stack_frame_bytes as u64)) as u64;
    let frame_total = (c.stack_frame_bytes + 8) as usize;
    &&& caller_post.regs.len() == 128
    &&& caller_post.rip == c.fallthrough
    &&& caller_post.flags == RelFlags {
        cf: SecBit::Secret,
        pf: SecBit::Secret,
        af: SecBit::Secret,
        zf: SecBit::Secret,
        sf: SecBit::Secret,
        of: SecBit::Secret,
        df: SecBit::Public(false),
    }
    &&& caller_post.if_flag == SecBit::Secret
    &&& caller_post.irq_handler_rip.is_none()
    &&& caller_post.ymm.is_some()
    &&& caller_post.ymm.unwrap().len() == 512
    &&& caller_pre.ymm.is_some()
    &&& caller_pre.ymm.unwrap().len() == 512
    &&& (forall|i: int| 0 <= i < 512 ==> #[trigger] caller_post.ymm.unwrap()[i] == (
        if (i / 32) >= 6 && (i % 32) < 16 {
            caller_pre.ymm.unwrap()[i]
        } else {
            SecByte::Secret
        }
    ))
    &&& caller_post.mem_readable == caller_pre.mem_readable
    &&& caller_post.mem_writable == caller_pre.mem_writable
    &&& caller_post.mem_sink == caller_pre.mem_sink
    &&& caller_post.mem_dma == caller_pre.mem_dma
    &&& (forall|idx: int| 0 <= idx < 128 ==> #[trigger] caller_post.regs[idx] == (
        if idx / 8 == 0 {
            c.ret_rax.bytes[idx % 8]
        } else if idx / 8 == 4 {
            SecByte::Public(spec_extract_byte((c.sub_rsp + 8) as u64, idx % 8))
        } else if spec_nv_reg_index(idx / 8).is_some() {
            caller_pre.regs[idx]
        } else {
            SecByte::Secret
        }
    ))
    &&& (forall|a: u64| #[trigger] caller_post.mem_readable[a] ==> (
        if spec_in_range(a, frame_lo, frame_total) || spec_in_range(a, c.sret_ptr, c.sret_len) {
            caller_post.mem[a] == SecByte::Secret
        } else {
            caller_post.mem[a] == caller_pre.mem[a]
        }
    ))
}

proof fn lemma_writable_implies_readable(cfg: &MemLayout<'_>, stack_len: nat, arena_len: nat, a: u64)
    requires
        cfg.wf(stack_len, arena_len),
        spec_addr_writable(cfg, a),
    ensures
        spec_addr_readable(cfg, a),
        !spec_in_rdata(cfg, a),
        !spec_in_extra_pub(cfg, a),
{
}

proof fn lemma_public_reg_bytes_match(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    reg: u8,
    ptr: u64,
)
    requires
        rel_matches(rel, env, s),
        reg < 16u8,
        spec_word_to_public(spec_read_reg_rel(rel.regs, reg, Width::W64, true), Width::W64) == Some(ptr),
    ensures
        forall|b: int| 0 <= b < 8 ==> s.regs[(reg as int) * 8 + b] == #[trigger] spec_extract_byte(ptr, b),
{
    lemma_read_reg_rel_sound(rel, env, s, reg, Width::W64, true);
    reveal(spec_read_reg_concrete);
    let base = (reg as int) * 8;
    lemma_pack_extract_roundtrip(
        s.regs[base + 0], s.regs[base + 1], s.regs[base + 2], s.regs[base + 3],
        s.regs[base + 4], s.regs[base + 5], s.regs[base + 6], s.regs[base + 7],
    );
}

#[verifier::rlimit(25)]
proof fn lemma_caller_pre_refines_sandbox_init(
    caller_pre: SpecRelState,
    cfg: &MemLayout<'_>,
    stack_len: nat,
    arena_len: nat,
    c: CachedCallSite,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        c.valid,
        spec_valid_cached_site(c, cfg),
        spec_caller_matches_site(caller_pre, cfg, stack_len, arena_len, c),
        rel_matches(caller_pre, env, s),
    ensures
        ({
            let s_sbx = SpecConcreteState {
                mem_readable: c.sbx_init@.mem_readable,
                mem_writable: c.sbx_init@.mem_writable,
                mem_sink: c.sbx_init@.mem_sink,
                ..s
            };
            rel_matches(c.sbx_init@, spec_extract_nv_env_with_ymm(s.regs, s.ymm), s_sbx)
                && spec_perm_substate(s_sbx, s)
        }),
{
    let sbx_i = c.sbx_init@;
    let sbx_env = spec_extract_nv_env_with_ymm(s.regs, s.ymm);
    let s_sbx = SpecConcreteState {
        mem_readable: sbx_i.mem_readable,
        mem_writable: sbx_i.mem_writable,
        mem_sink: sbx_i.mem_sink,
        ..s
    };

    lemma_public_reg_bytes_match(caller_pre, env, s, 4u8, c.sub_rsp);
    if c.sret_len > 0 {
        lemma_public_reg_bytes_match(caller_pre, env, s, 1u8, c.sret_ptr);
    }
    if c.arg1_len > 0 {
        lemma_public_reg_bytes_match(caller_pre, env, s, 2u8, c.arg1_ptr);
    }
    if c.arg2_len > 0 {
        lemma_public_reg_bytes_match(caller_pre, env, s, 8u8, c.arg2_ptr);
    }
    if c.arg3_len > 0 {
        lemma_public_reg_bytes_match(caller_pre, env, s, 9u8, c.arg3_ptr);
    }

    assert forall|idx: int| 0 <= idx < 128 implies
        sec_byte_matches(#[trigger] sbx_i.regs[idx], sbx_env, s_sbx.regs[idx])
    by {
        assert(sbx_i.regs[idx] == spec_expected_sbx_reg_byte(c, idx));
        let reg = idx / 8;
        let b = idx % 8;
        if let Some(r_idx) = spec_nv_reg_index(reg) {
            let slot = r_idx * 8 + b;
            assert(0 <= slot < 64);
            assert(slot / 8 == r_idx && slot % 8 == b);
            assert(spec_nv_reg_of_slot(r_idx) == reg);
            assert(sbx_env[slot] == s.regs[idx]);
        } else if reg == 4 || (reg == 1 && c.sret_len > 0) || (reg == 2 && c.arg1_len > 0)
            || (reg == 8 && c.arg2_len > 0) || (reg == 9 && c.arg3_len > 0)
        {
            assert(idx == reg * 8 + b);
        }
    };

    assert forall|a: u64| #[trigger] sbx_i.mem_readable[a] implies s.mem_readable[a] by {
        lemma_all_u64_set_contains(a);
        assert(spec_addr_readable(cfg, a));
    };

    assert(crate::isa::simd::spec_rel_matches_ymm(sbx_i.ymm, s_sbx.ymm, sbx_env)) by {
        assert(sbx_i.ymm == Some(spec_simd_entry_ymm_rel()));
        let sy = sbx_i.ymm.unwrap();
        assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] sy[i], sbx_env, s_sbx.ymm[i]) by {
            let reg = i / 32;
            let b = i % 32;
            if reg >= 6 && b < 16 {
                let xs = (reg - 6) * 16 + b;
                assert(0 <= xs < 160);
                assert(sy[i] == SecByte::CallerXmm(xs as u8));
                assert(xs / 16 == reg - 6 && xs % 16 == b);
                assert(sbx_env[xs + 128] == s.ymm[i]);
            }
        };
    };

    assert forall|a: u64| #[trigger] sbx_i.mem_readable[a] implies (s_sbx.mem_dma[a] == sbx_i.mem_dma[a]) by {
        lemma_all_u64_set_contains(a);
        assert(caller_pre.mem_readable[a]);
    };

    assert forall|a: u64| #[trigger] sbx_i.mem_writable[a] implies s.mem_writable[a] by {
        lemma_all_u64_set_contains(a);
        assert(spec_addr_writable(cfg, a));
    };

    reveal(spec_read_mem_rel);
    assert forall|a: u64| #[trigger] sbx_i.mem_readable[a] implies
        sec_byte_matches(sbx_i.mem[a], sbx_env, s_sbx.mem[a])
    by {
        lemma_all_u64_set_contains(a);
        assert(caller_pre.mem_readable[a]);
        assert(sec_byte_matches(caller_pre.mem[a], env, s.mem[a]));
        if spec_in_rdata(cfg, a) {
            assert(caller_pre.mem[a] == SecByte::Public(cfg.rdata@[(a as int) - (cfg.rdata_base as int)]));
        } else if spec_in_extra_pub(cfg, a) {
            assert(caller_pre.mem[a] == SecByte::Public(cfg.extra_pub@[(a as int) - (cfg.extra_pub_base as int)]));
        } else if spec_in_range(a, c.sub_rsp, 8) {
            let k: int = (a as int) - (c.sub_rsp as int);
            assert(0 <= k < 8);
            assert(((c.sub_rsp + k) as u64) == a);
            let ret_sw = spec_read_mem_rel(caller_pre, c.sub_rsp, Width::W64).unwrap();
            assert(ret_sw.bytes[k] == spec_word_from_public(c.fallthrough).bytes[k]);
            assert(caller_pre.mem[(c.sub_rsp + 0) as u64] == ret_sw.bytes[0]);
            assert(caller_pre.mem[(c.sub_rsp + 1) as u64] == ret_sw.bytes[1]);
            assert(caller_pre.mem[(c.sub_rsp + 2) as u64] == ret_sw.bytes[2]);
            assert(caller_pre.mem[(c.sub_rsp + 3) as u64] == ret_sw.bytes[3]);
            assert(caller_pre.mem[(c.sub_rsp + 4) as u64] == ret_sw.bytes[4]);
            assert(caller_pre.mem[(c.sub_rsp + 5) as u64] == ret_sw.bytes[5]);
            assert(caller_pre.mem[(c.sub_rsp + 6) as u64] == ret_sw.bytes[6]);
            assert(caller_pre.mem[(c.sub_rsp + 7) as u64] == ret_sw.bytes[7]);
            assert(caller_pre.mem[a] == SecByte::Public(spec_extract_byte(c.fallthrough, k)));
        }
    };
}

#[verifier::rlimit(25)]
proof fn lemma_sandbox_fin_refines_caller_post(
    caller_pre: SpecRelState,
    caller_post: SpecRelState,
    cfg: &MemLayout<'_>,
    c: CachedCallSite,
    env: Seq<u8>,
    s: SpecConcreteState,
    s_sbx_fin: SpecConcreteState,
)
    requires
        c.valid,
        spec_valid_cached_site(c, cfg),
        spec_caller_post_matches_site(caller_pre, caller_post, c),
        rel_matches(caller_pre, env, s),
        rel_matches(c.sbx_fin@, spec_extract_nv_env_with_ymm(s.regs, s.ymm), s_sbx_fin),
        s_sbx_fin.mem_dma == s.mem_dma,
        forall|a: u64| !#[trigger] c.sbx_init@.mem_writable[a] ==> s_sbx_fin.mem[a] == s.mem[a],
    ensures
        rel_matches(
            caller_post,
            env,
            SpecConcreteState {
                mem_readable: s.mem_readable,
                mem_writable: s.mem_writable,
                mem_sink: s.mem_sink,
                ..s_sbx_fin
            },
        ),
{
    let sbx_f = c.sbx_fin@;
    let sbx_env = spec_extract_nv_env_with_ymm(s.regs, s.ymm);
    let s_fin = SpecConcreteState {
        mem_readable: s.mem_readable,
        mem_writable: s.mem_writable,
        mem_sink: s.mem_sink,
        ..s_sbx_fin
    };

    assert forall|a: u64| #[trigger] caller_post.mem_readable[a] implies (s_fin.mem_dma[a] == caller_post.mem_dma[a]) by {
        lemma_all_u64_set_contains(a);
        assert(caller_pre.mem_readable[a]);
        assert(s_sbx_fin.mem_dma == s.mem_dma);
    };

    assert(crate::isa::simd::spec_rel_matches_ymm(caller_post.ymm, s_fin.ymm, env)) by {
        assert(crate::isa::simd::spec_rel_matches_ymm(sbx_f.ymm, s_sbx_fin.ymm, sbx_env));
        assert(crate::isa::simd::spec_rel_matches_ymm(caller_pre.ymm, s.ymm, env));
        let fy = sbx_f.ymm.unwrap();
        let py = caller_post.ymm.unwrap();
        let ry0 = caller_pre.ymm.unwrap();
        assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] py[i], env, s_fin.ymm[i]) by {
            let reg = i / 32;
            let b = i % 32;
            if reg >= 6 && b < 16 {
                let xs = (reg - 6) * 16 + b;
                assert(0 <= xs < 160);
                assert(fy[i] == SecByte::CallerXmm(xs as u8));
                assert(sec_byte_matches(fy[i], sbx_env, s_sbx_fin.ymm[i]));
                assert(xs / 16 == reg - 6 && xs % 16 == b);
                assert(s_fin.ymm[i] == s.ymm[i]);
                assert(py[i] == ry0[i]);
                assert(sec_byte_matches(ry0[i], env, s.ymm[i]));
            }
        };
    };

    lemma_public_reg_bytes_match(sbx_f, sbx_env, s_sbx_fin, 4u8, (c.sub_rsp + 8) as u64);
    reveal(spec_read_reg_rel);

    assert forall|idx: int| 0 <= idx < 128 implies
        sec_byte_matches(#[trigger] caller_post.regs[idx], env, s_fin.regs[idx])
    by {
        let reg = idx / 8;
        let b = idx % 8;
        if reg == 0 {
            assert(idx == b);
            assert(spec_read_reg_rel(sbx_f.regs, 0u8, Width::W64, true).bytes[b] == sbx_f.regs[b]);
            assert(sec_byte_matches(sbx_f.regs[b], sbx_env, s_sbx_fin.regs[b]));
            assert(c.ret_rax.bytes[b] == spec_sanitize_sec_byte(sbx_f.regs[b]));
        } else if reg == 4 {
            assert(idx == 32 + b);
            assert(s_sbx_fin.regs[32 + b] == spec_extract_byte((c.sub_rsp + 8) as u64, b));
        } else if let Some(r_idx) = spec_nv_reg_index(reg) {
            let slot = r_idx * 8 + b;
            assert(0 <= r_idx < 8 && 0 <= b < 8);
            assert(spec_nv_reg_of_slot(r_idx) == reg);
            assert(idx == spec_nv_reg_of_slot(r_idx) * 8 + b);
            assert(sbx_f.regs[idx] == SecByte::Param((r_idx * 8 + b) as u8));
            assert(sec_byte_matches(sbx_f.regs[idx], sbx_env, s_sbx_fin.regs[idx]));
            assert(slot / 8 == r_idx && slot % 8 == b);
            assert(sbx_env[slot] == s.regs[idx]);
            assert(s_fin.regs[idx] == s.regs[idx]);
            assert(sec_byte_matches(caller_pre.regs[idx], env, s.regs[idx]));
        }
    };

    let frame_lo = (c.sub_rsp - (c.stack_frame_bytes as u64)) as u64;
    let frame_total = (c.stack_frame_bytes + 8) as usize;
    assert forall|a: u64| #[trigger] caller_post.mem_readable[a] implies
        sec_byte_matches(caller_post.mem[a], env, s_fin.mem[a])
    by {
        if !(spec_in_range(a, frame_lo, frame_total) || spec_in_range(a, c.sret_ptr, c.sret_len)) {
            assert(!c.sbx_init@.mem_writable[a]);
            assert(s_sbx_fin.mem[a] == s.mem[a]);
            assert(caller_pre.mem_readable[a]);
            assert(sec_byte_matches(caller_pre.mem[a], env, s.mem[a]));
        }
    };
}

/// **Compositional Callee-Contract Constant-Time Soundness Theorem:**
///
/// Whenever `c` is a sandbox-verified `CachedCallSite` (`spec_valid_cached_site(c, cfg)`)
/// whose entry contract holds on `caller_pre` and whose conservative post-state summary
/// produces `caller_post`, the callee's actual decoded instruction trace `c.sub_trace@`
/// satisfies [`spec_decoded_trace_ct_sound`] directly from `caller_pre` to `caller_post`!
pub proof fn lemma_contract_call_ct_sound(
    caller_pre: SpecRelState,
    caller_post: SpecRelState,
    cfg: &MemLayout<'_>,
    stack_len: nat,
    arena_len: nat,
    c: CachedCallSite,
)
    requires
        c.valid,
        spec_valid_cached_site(c, cfg),
        spec_caller_matches_site(caller_pre, cfg, stack_len, arena_len, c),
        spec_caller_post_matches_site(caller_pre, caller_post, c),
    ensures
        spec_decoded_trace_ct_sound(c.sub_trace@, caller_pre, caller_post),
{
    assert forall|env1: Seq<u8>, env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
        rel_matches(caller_pre, env1, s1) && rel_matches(caller_pre, env2, s2)
        implies ({
            &&& spec_run_decoded_concrete(c.sub_trace@, s1).is_some()
            &&& spec_run_decoded_concrete(c.sub_trace@, s2).is_some()
            &&& ({
                let (s1_fin, obs1) = spec_run_decoded_concrete(c.sub_trace@, s1).unwrap();
                let (s2_fin, obs2) = spec_run_decoded_concrete(c.sub_trace@, s2).unwrap();
                &&& obs1 == obs2
                &&& s1_fin.rip == s2_fin.rip
                &&& s1_fin.rip == caller_post.rip
                &&& rel_matches(caller_post, env1, s1_fin)
                &&& rel_matches(caller_post, env2, s2_fin)
            })
        })
    by {
        lemma_caller_pre_refines_sandbox_init(caller_pre, cfg, stack_len, arena_len, c, env1, s1);
        lemma_caller_pre_refines_sandbox_init(caller_pre, cfg, stack_len, arena_len, c, env2, s2);
        let s1_sbx = SpecConcreteState {
            mem_readable: c.sbx_init@.mem_readable,
            mem_writable: c.sbx_init@.mem_writable,
            mem_sink: c.sbx_init@.mem_sink,
            ..s1
        };
        let s2_sbx = SpecConcreteState {
            mem_readable: c.sbx_init@.mem_readable,
            mem_writable: c.sbx_init@.mem_writable,
            mem_sink: c.sbx_init@.mem_sink,
            ..s2
        };
        let sbx_env1 = spec_extract_nv_env_with_ymm(s1.regs, s1.ymm);
        let sbx_env2 = spec_extract_nv_env_with_ymm(s2.regs, s2.ymm);
        lemma_decoded_trace_ct_noninterference(
            c.sub_trace@, c.sbx_init@, c.sbx_fin@, sbx_env1, sbx_env2, s1_sbx, s2_sbx,
        );
        lemma_run_decoded_perm_frame(c.sub_trace@, s1_sbx, s1);
        lemma_run_decoded_perm_frame(c.sub_trace@, s2_sbx, s2);
        let (s1_sbx_fin, _o1) = spec_run_decoded_concrete(c.sub_trace@, s1_sbx).unwrap();
        let (s2_sbx_fin, _o2) = spec_run_decoded_concrete(c.sub_trace@, s2_sbx).unwrap();
        lemma_sandbox_fin_refines_caller_post(caller_pre, caller_post, cfg, c, env1, s1, s1_sbx_fin);
        lemma_sandbox_fin_refines_caller_post(caller_pre, caller_post, cfg, c, env2, s2, s2_sbx_fin);
    };
}

fn sec_word_eq(a: SecWord, b: SecWord) -> (eq: bool)
    ensures
        eq <==> (forall|k: int| 0 <= k < 8 ==> #[trigger] a.bytes[k] == b.bytes[k]),
{
    let eq = sec_byte_eq(a.bytes[0], b.bytes[0])
        && sec_byte_eq(a.bytes[1], b.bytes[1])
        && sec_byte_eq(a.bytes[2], b.bytes[2])
        && sec_byte_eq(a.bytes[3], b.bytes[3])
        && sec_byte_eq(a.bytes[4], b.bytes[4])
        && sec_byte_eq(a.bytes[5], b.bytes[5])
        && sec_byte_eq(a.bytes[6], b.bytes[6])
        && sec_byte_eq(a.bytes[7], b.bytes[7]);
    proof {
        if !eq {
            if a.bytes[0] != b.bytes[0] { assert(a.bytes[0] != b.bytes[0]); }
            else if a.bytes[1] != b.bytes[1] { assert(a.bytes[1] != b.bytes[1]); }
            else if a.bytes[2] != b.bytes[2] { assert(a.bytes[2] != b.bytes[2]); }
            else if a.bytes[3] != b.bytes[3] { assert(a.bytes[3] != b.bytes[3]); }
            else if a.bytes[4] != b.bytes[4] { assert(a.bytes[4] != b.bytes[4]); }
            else if a.bytes[5] != b.bytes[5] { assert(a.bytes[5] != b.bytes[5]); }
            else if a.bytes[6] != b.bytes[6] { assert(a.bytes[6] != b.bytes[6]); }
            else { assert(a.bytes[7] != b.bytes[7]); }
        }
    }
    eq
}

fn find_contract(contracts: &[CalleeContract], target: u64) -> (res: Option<CalleeContract>)
    ensures
        res matches Some(c) ==> c.entry_rip == target,
{
    let mut i: usize = 0;
    while i < contracts.len()
        invariant 0 <= i <= contracts@.len(),
        decreases contracts@.len() - i,
    {
        if contracts[i].entry_rip == target {
            return Some(contracts[i]);
        }
        i += 1;
    }
    None
}

fn find_cached_site(
    cache: &[CachedCallSite],
    cache_len: usize,
    cfg: &MemLayout<'_>,
    contract: CalleeContract,
    fallthrough: u64,
    sub_rsp: u64,
    sret_ptr: u64,
    arg1_ptr: u64,
    arg2_ptr: u64,
    arg3_ptr: u64,
) -> (res: Option<CachedCallSite>)
    requires
        cache_len <= cache@.len(),
        forall|i: int| 0 <= i < cache_len ==> #[trigger] spec_valid_cached_site(cache@[i], cfg),
    ensures
        res matches Some(c) ==> (
            c.valid
            && spec_valid_cached_site(c, cfg)
            && c.entry_rip == contract.entry_rip
            && c.fallthrough == fallthrough
            && c.sub_rsp == sub_rsp
            && c.sret_ptr == sret_ptr
            && c.sret_len == contract.sret_len
            && c.arg1_ptr == arg1_ptr
            && c.arg1_len == contract.arg1_len
            && c.arg2_ptr == arg2_ptr
            && c.arg2_len == contract.arg2_len
            && c.arg3_ptr == arg3_ptr
            && c.arg3_len == contract.arg3_len
            && c.stack_frame_bytes == contract.stack_frame_bytes
        ),
{
    let mut i: usize = 0;
    while i < cache_len
        invariant
            0 <= i <= cache_len,
            cache_len <= cache@.len(),
            forall|j: int| 0 <= j < cache_len ==> #[trigger] spec_valid_cached_site(cache@[j], cfg),
        decreases cache_len - i,
    {
        let c = cache[i];
        if c.valid
            && c.entry_rip == contract.entry_rip
            && c.fallthrough == fallthrough
            && c.sub_rsp == sub_rsp
            && c.sret_ptr == sret_ptr
            && c.sret_len == contract.sret_len
            && c.arg1_ptr == arg1_ptr
            && c.arg1_len == contract.arg1_len
            && c.arg2_ptr == arg2_ptr
            && c.arg2_len == contract.arg2_len
            && c.arg3_ptr == arg3_ptr
            && c.arg3_len == contract.arg3_len
            && c.stack_frame_bytes == contract.stack_frame_bytes
        {
            proof {
                assert(spec_valid_cached_site(cache@[i as int], cfg));
            }
            return Some(c);
        }
        i += 1;
    }
    None
}

fn sanitize_sec_byte_exec(b: SecByte) -> (out: SecByte)
    ensures
        out == spec_sanitize_sec_byte(b),
{
    match b {
        SecByte::Param(_) | SecByte::CallerXmm(_) => SecByte::Secret,
        x => x,
    }
}

fn sanitize_return_word(sw: SecWord) -> (out: SecWord)
    ensures
        out == spec_sanitize_return_word(sw),
{
    SecWord {
        bytes: [
            sanitize_sec_byte_exec(sw.bytes[0]),
            sanitize_sec_byte_exec(sw.bytes[1]),
            sanitize_sec_byte_exec(sw.bytes[2]),
            sanitize_sec_byte_exec(sw.bytes[3]),
            sanitize_sec_byte_exec(sw.bytes[4]),
            sanitize_sec_byte_exec(sw.bytes[5]),
            sanitize_sec_byte_exec(sw.bytes[6]),
            sanitize_sec_byte_exec(sw.bytes[7]),
        ],
    }
}

fn check_range_perm(cfg: &MemLayout<'_>, stack_len: usize, arena_len: usize, ptr: u64, len: usize, need_write: bool) -> (ok: bool)
    requires
        cfg.wf(stack_len as nat, arena_len as nat),
    ensures
        ok && len > 0 ==> (ptr as int) + (len as int) <= (u64::MAX as int),
        ok ==> (forall|a: u64| #[trigger] spec_in_range(a, ptr, len) ==> (
            if need_write {
                spec_addr_writable(cfg, a) && spec_addr_readable(cfg, a)
            } else {
                spec_addr_readable(cfg, a)
            }
        )),
{
    if len == 0 {
        return true;
    }
    let len64 = len as u64;
    if ptr > u64::MAX - len64 {
        return false;
    }
    let mut k: usize = 0;
    while k < len
        invariant
            0 <= k <= len,
            (ptr as int) + (len as int) <= (u64::MAX as int),
            cfg.wf(stack_len as nat, arena_len as nat),
            forall|a: u64| #[trigger] spec_in_range(a, ptr, k) ==> (
                if need_write {
                    spec_addr_writable(cfg, a) && spec_addr_readable(cfg, a)
                } else {
                    spec_addr_readable(cfg, a)
                }
            ),
        decreases len - k,
    {
        let ak = ptr + (k as u64);
        let ok = if need_write {
            let w = check_writable_byte(cfg, stack_len, arena_len, ak);
            proof {
                if w {
                    lemma_writable_implies_readable(cfg, stack_len as nat, arena_len as nat, ak);
                }
            }
            w
        } else {
            check_readable_byte(cfg, stack_len, arena_len, ak)
        };
        if !ok {
            return false;
        }
        let ghost prev_k = k;
        k += 1;
        proof {
            assert forall|a: u64| #[trigger] spec_in_range(a, ptr, k) implies (
                if need_write {
                    spec_addr_writable(cfg, a) && spec_addr_readable(cfg, a)
                } else {
                    spec_addr_readable(cfg, a)
                }
            ) by {
                if (a as int) < (ptr as int) + (prev_k as int) {
                    assert(spec_in_range(a, ptr, prev_k));
                } else {
                    assert(a == ak);
                }
            };
        }
    }
    true
}

fn ranges_nonoverlapping_exec(p1: u64, l1: usize, p2: u64, l2: usize) -> (ok: bool)
    ensures
        ok ==> (forall|a: u64| !(#[trigger] spec_in_range(a, p1, l1) && spec_in_range(a, p2, l2))),
{
    let n1 = l1 as u64;
    let n2 = l2 as u64;
    if n1 == 0 || n2 == 0 {
        return true;
    }
    if p1 > u64::MAX - n1 || p2 > u64::MAX - n2 {
        return false;
    }
    p1 + n1 <= p2 || p2 + n2 <= p1
}

fn fill_slice_u8(buf: &mut [u8], val: u8)
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|i: int| 0 <= i < final(buf)@.len() ==> #[trigger] final(buf)@[i] == val,
{
    let n = buf.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == buf@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] buf@[j] == val,
        decreases n - i,
    {
        buf[i] = val;
        i += 1;
    }
}

fn fill_slice_sec_byte(buf: &mut [SecByte], val: SecByte)
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|i: int| 0 <= i < final(buf)@.len() ==> #[trigger] final(buf)@[i] == val,
{
    let n = buf.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == buf@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] buf@[j] == val,
        decreases n - i,
    {
        buf[i] = val;
        i += 1;
    }
}

fn set_sandbox_perm_range(
    cfg: &MemLayout<'_>,
    sbx_stack_perm: &mut [u8],
    sbx_arena_perm: &mut [u8],
    ptr: u64,
    len: usize,
    perm_val: u8,
)
    requires
        perm_val == 1u8 || perm_val == 3u8,
        cfg.wf(old(sbx_stack_perm)@.len(), old(sbx_arena_perm)@.len()),
        len == 0 || (ptr as int) + (len as int) <= (u64::MAX as int),
        forall|i: int| 0 <= i < old(sbx_stack_perm)@.len() ==> (
            #[trigger] old(sbx_stack_perm)@[i] == 0u8
            || old(sbx_stack_perm)@[i] == 1u8
            || old(sbx_stack_perm)@[i] == 3u8
        ),
        forall|i: int| 0 <= i < old(sbx_arena_perm)@.len() ==> (
            #[trigger] old(sbx_arena_perm)@[i] == 0u8
            || old(sbx_arena_perm)@[i] == 1u8
            || old(sbx_arena_perm)@[i] == 3u8
        ),
    ensures
        final(sbx_stack_perm)@.len() == old(sbx_stack_perm)@.len(),
        final(sbx_arena_perm)@.len() == old(sbx_arena_perm)@.len(),
        forall|i: int| 0 <= i < final(sbx_stack_perm)@.len() ==> (
            #[trigger] final(sbx_stack_perm)@[i] == 0u8
            || final(sbx_stack_perm)@[i] == 1u8
            || final(sbx_stack_perm)@[i] == 3u8
        ),
        forall|i: int| 0 <= i < final(sbx_arena_perm)@.len() ==> (
            #[trigger] final(sbx_arena_perm)@[i] == 0u8
            || final(sbx_arena_perm)@[i] == 1u8
            || final(sbx_arena_perm)@[i] == 3u8
        ),
        forall|i: int| 0 <= i < final(sbx_stack_perm)@.len() ==> #[trigger] final(sbx_stack_perm)@[i] == (
            if spec_in_range((cfg.stack_base + i) as u64, ptr, len) {
                perm_val
            } else {
                old(sbx_stack_perm)@[i]
            }
        ),
        forall|i: int| 0 <= i < final(sbx_arena_perm)@.len() ==> #[trigger] final(sbx_arena_perm)@[i] == (
            if spec_in_range((cfg.arena_base + i) as u64, ptr, len) {
                perm_val
            } else {
                old(sbx_arena_perm)@[i]
            }
        ),
{
    let len64 = len as u64;
    if len == 0 || ptr > u64::MAX - len64 {
        return;
    }
    let slen = sbx_stack_perm.len() as u64;
    let alen = sbx_arena_perm.len() as u64;
    let mut k: usize = 0;
    while k < len
        invariant
            0 <= k <= len,
            len > 0,
            perm_val == 1u8 || perm_val == 3u8,
            (ptr as int) + (len as int) <= (u64::MAX as int),
            slen as int == sbx_stack_perm@.len(),
            alen as int == sbx_arena_perm@.len(),
            sbx_stack_perm@.len() == old(sbx_stack_perm)@.len(),
            sbx_arena_perm@.len() == old(sbx_arena_perm)@.len(),
            cfg.wf(sbx_stack_perm@.len(), sbx_arena_perm@.len()),
            forall|i: int| 0 <= i < sbx_stack_perm@.len() ==> (
                #[trigger] sbx_stack_perm@[i] == 0u8
                || sbx_stack_perm@[i] == 1u8
                || sbx_stack_perm@[i] == 3u8
            ),
            forall|i: int| 0 <= i < sbx_arena_perm@.len() ==> (
                #[trigger] sbx_arena_perm@[i] == 0u8
                || sbx_arena_perm@[i] == 1u8
                || sbx_arena_perm@[i] == 3u8
            ),
            forall|i: int| 0 <= i < sbx_stack_perm@.len() ==> #[trigger] sbx_stack_perm@[i] == (
                if (ptr as int) <= (cfg.stack_base as int) + i && (cfg.stack_base as int) + i < (ptr as int) + (k as int) {
                    perm_val
                } else {
                    old(sbx_stack_perm)@[i]
                }
            ),
            forall|i: int| 0 <= i < sbx_arena_perm@.len() ==> #[trigger] sbx_arena_perm@[i] == (
                if (ptr as int) <= (cfg.arena_base as int) + i && (cfg.arena_base as int) + i < (ptr as int) + (k as int) {
                    perm_val
                } else {
                    old(sbx_arena_perm)@[i]
                }
            ),
        decreases len - k,
    {
        let a = ptr + (k as u64);
        if slen > 0 && a >= cfg.stack_base && a - cfg.stack_base < slen {
            let off = (a - cfg.stack_base) as usize;
            sbx_stack_perm[off] = perm_val;
        } else if alen > 0 && a >= cfg.arena_base && a - cfg.arena_base < alen {
            let off = (a - cfg.arena_base) as usize;
            sbx_arena_perm[off] = perm_val;
        }
        k += 1;
    }
}

fn taint_writable_range(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    ptr: u64,
    len: usize,
)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        len == 0 || (ptr as int) + (len as int) <= (u64::MAX as int),
        forall|a: u64| #[trigger] spec_in_range(a, ptr, len) ==> spec_addr_writable(cfg, a),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        forall|a: u64| #[trigger] spec_mem_map(cfg, final(stack)@, final(arena)@)[a] == (
            if spec_in_range(a, ptr, len) {
                SecByte::Secret
            } else {
                spec_mem_map(cfg, old(stack)@, old(arena)@)[a]
            }
        ),
{
    if len == 0 {
        return;
    }
    let mut k: usize = 0;
    while k < len
        invariant
            0 <= k <= len,
            len > 0,
            (ptr as int) + (len as int) <= (u64::MAX as int),
            stack@.len() == old(stack)@.len(),
            arena@.len() == old(arena)@.len(),
            cfg.wf(stack@.len(), arena@.len()),
            forall|a: u64| #[trigger] spec_in_range(a, ptr, len) ==> spec_addr_writable(cfg, a),
            forall|a: u64| #[trigger] spec_mem_map(cfg, stack@, arena@)[a] == (
                if (ptr as int) <= (a as int) && (a as int) < (ptr as int) + (k as int) {
                    SecByte::Secret
                } else {
                    spec_mem_map(cfg, old(stack)@, old(arena)@)[a]
                }
            ),
        decreases len - k,
    {
        let a = ptr + (k as u64);
        proof {
            assert(spec_in_range(a, ptr, len));
            assert(spec_addr_writable(cfg, a));
        }
        write_single_byte(cfg, stack, arena, a, SecByte::Secret);
        let _ = cpu;
        k += 1;
    }
}

#[verifier::rlimit(25)]
proof fn lemma_build_valid_cached_site(
    c: CachedCallSite,
    cfg: &MemLayout<'_>,
    sbx_cfg: &MemLayout<'_>,
    sbx_cpu_pre: RelCpu,
    sbx_stack_pre: Seq<SecByte>,
    sbx_arena_pre: Seq<SecByte>,
    sbx_stack_init: Seq<SecByte>,
    sbx_arena_init: Seq<SecByte>,
)
    requires
        c.valid,
        c.stack_frame_bytes <= 0x1000_0000,
        c.sub_rsp >= c.stack_frame_bytes as u64,
        c.sub_rsp <= u64::MAX - 8,
        cfg.wf(sbx_stack_pre.len(), sbx_arena_pre.len()),
        sbx_cfg.wf(sbx_stack_pre.len(), sbx_arena_pre.len()),
        sbx_cfg.rdata == cfg.rdata && sbx_cfg.rdata_base == cfg.rdata_base,
        sbx_cfg.extra_pub == cfg.extra_pub && sbx_cfg.extra_pub_base == cfg.extra_pub_base,
        sbx_cfg.stack_base == cfg.stack_base && sbx_cfg.arena_base == cfg.arena_base,
        sbx_stack_init.len() == sbx_stack_pre.len(),
        sbx_arena_init.len() == sbx_arena_pre.len(),
        forall|i: int| 0 <= i < sbx_stack_pre.len() ==> #[trigger] sbx_stack_pre[i] == SecByte::Secret,
        forall|i: int| 0 <= i < sbx_arena_pre.len() ==> #[trigger] sbx_arena_pre[i] == SecByte::Secret,
        ({
            let frame_lo = (c.sub_rsp - (c.stack_frame_bytes as u64)) as u64;
            let frame_total = (c.stack_frame_bytes + 8) as usize;
            &&& (forall|i: int| 0 <= i < sbx_cfg.stack_perm@.len() ==> (
                (#[trigger] sbx_cfg.stack_perm@[i] >= 1u8 ==> (
                    spec_in_range((cfg.stack_base + i) as u64, c.arg1_ptr, c.arg1_len)
                    || spec_in_range((cfg.stack_base + i) as u64, c.arg2_ptr, c.arg2_len)
                    || spec_in_range((cfg.stack_base + i) as u64, c.arg3_ptr, c.arg3_len)
                    || spec_in_range((cfg.stack_base + i) as u64, c.sret_ptr, c.sret_len)
                    || spec_in_range((cfg.stack_base + i) as u64, frame_lo, frame_total)
                ))
                && (sbx_cfg.stack_perm@[i] == 3u8 ==> (
                    spec_in_range((cfg.stack_base + i) as u64, c.sret_ptr, c.sret_len)
                    || spec_in_range((cfg.stack_base + i) as u64, frame_lo, frame_total)
                ))
            ))
            &&& (forall|i: int| 0 <= i < sbx_cfg.arena_perm@.len() ==> (
                (#[trigger] sbx_cfg.arena_perm@[i] >= 1u8 ==> (
                    spec_in_range((cfg.arena_base + i) as u64, c.arg1_ptr, c.arg1_len)
                    || spec_in_range((cfg.arena_base + i) as u64, c.arg2_ptr, c.arg2_len)
                    || spec_in_range((cfg.arena_base + i) as u64, c.arg3_ptr, c.arg3_len)
                    || spec_in_range((cfg.arena_base + i) as u64, c.sret_ptr, c.sret_len)
                    || spec_in_range((cfg.arena_base + i) as u64, frame_lo, frame_total)
                ))
                && (sbx_cfg.arena_perm@[i] == 3u8 ==> (
                    spec_in_range((cfg.arena_base + i) as u64, c.sret_ptr, c.sret_len)
                    || spec_in_range((cfg.arena_base + i) as u64, frame_lo, frame_total)
                ))
            ))
        }),
        spec_write_mem_rel(
            spec_to_rel_state(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre),
            c.sub_rsp,
            Width::W64,
            spec_word_from_public(c.fallthrough),
        ).is_some(),
        c.sbx_init@ == (SpecRelState {
            mem: spec_write_mem_rel(
                spec_to_rel_state(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre),
                c.sub_rsp,
                Width::W64,
                spec_word_from_public(c.fallthrough),
            ).unwrap(),
            ..spec_to_rel_state(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre)
        }),
        sbx_cpu_pre.rip == c.entry_rip,
        sbx_cpu_pre.flags == (RelFlags {
            cf: SecBit::Secret,
            pf: SecBit::Secret,
            af: SecBit::Secret,
            zf: SecBit::Secret,
            sf: SecBit::Secret,
            of: SecBit::Secret,
            df: SecBit::Public(false),
        }),
        forall|idx: int| 0 <= idx < 128 ==> #[trigger] sbx_cpu_pre.regs@[idx] == spec_expected_sbx_reg_byte(c, idx),
        spec_run_decoded_ct(c.sub_trace@, c.sbx_init@) == Some(c.sbx_fin@),
        c.sbx_fin@.regs.len() == 128,
        c.sbx_fin@.rip == c.fallthrough,
        spec_ms_x64_exit_abi_ok(c.sbx_fin@.regs, c.sbx_fin@.flags, (c.sub_rsp + 8) as u64),
        c.sbx_init@.ymm == Some(spec_simd_entry_ymm_rel()),
        c.sbx_fin@.ymm == Some(spec_simd_entry_ymm_rel()) || c.sbx_fin@.ymm == Some(spec_simd_exit_ymm_rel()),
        c.ret_rax == spec_sanitize_return_word(spec_read_reg_rel(c.sbx_fin@.regs, 0u8, Width::W64, true)),
    ensures
        spec_valid_cached_site(c, cfg),
{
    let frame_lo = (c.sub_rsp - (c.stack_frame_bytes as u64)) as u64;
    let frame_total = (c.stack_frame_bytes + 8) as usize;
    let pre_rel = spec_to_rel_state(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre);
    let sbx_i = c.sbx_init@;
    reveal(spec_write_mem_rel);

    assert forall|a: u64| #[trigger] sbx_i.mem_readable[a] implies (
        spec_in_rdata(cfg, a)
            || spec_in_extra_pub(cfg, a)
            || spec_in_range(a, c.arg1_ptr, c.arg1_len)
            || spec_in_range(a, c.arg2_ptr, c.arg2_len)
            || spec_in_range(a, c.arg3_ptr, c.arg3_len)
            || spec_in_range(a, c.sret_ptr, c.sret_len)
            || spec_in_range(a, frame_lo, frame_total)
    ) by {
        lemma_rel_mem_lookup(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre, a);
        if !spec_in_rdata(cfg, a) && !spec_in_extra_pub(cfg, a) {
            if (cfg.stack_base as int) <= (a as int) && (a as int) < (cfg.stack_base as int) + sbx_cfg.stack_perm@.len() {
                let off: int = (a as int) - (cfg.stack_base as int);
                assert(((cfg.stack_base + off) as u64) == a);
                assert(sbx_cfg.stack_perm@[off] >= 1u8);
            } else {
                let off: int = (a as int) - (cfg.arena_base as int);
                assert(((cfg.arena_base + off) as u64) == a);
                assert(sbx_cfg.arena_perm@[off] >= 1u8);
            }
        }
    };

    assert forall|a: u64| #[trigger] sbx_i.mem_writable[a] implies (
        spec_in_range(a, c.sret_ptr, c.sret_len)
            || spec_in_range(a, frame_lo, frame_total)
    ) by {
        lemma_rel_mem_lookup(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre, a);
        if (cfg.stack_base as int) <= (a as int) && (a as int) < (cfg.stack_base as int) + sbx_cfg.stack_perm@.len() {
            let off: int = (a as int) - (cfg.stack_base as int);
            assert(((cfg.stack_base + off) as u64) == a);
            assert(sbx_cfg.stack_perm@[off] == 3u8);
        } else {
            let off: int = (a as int) - (cfg.arena_base as int);
            assert(((cfg.arena_base + off) as u64) == a);
            assert(sbx_cfg.arena_perm@[off] == 3u8);
        }
    };

    assert forall|a: u64| #[trigger] sbx_i.mem_readable[a] implies (
        if spec_in_rdata(cfg, a) {
            sbx_i.mem[a] == SecByte::Public(cfg.rdata@[(a as int) - (cfg.rdata_base as int)])
        } else if spec_in_extra_pub(cfg, a) {
            sbx_i.mem[a] == SecByte::Public(cfg.extra_pub@[(a as int) - (cfg.extra_pub_base as int)])
        } else if spec_in_range(a, c.sub_rsp, 8) {
            sbx_i.mem[a] == SecByte::Public(spec_extract_byte(c.fallthrough, (a as int) - (c.sub_rsp as int)))
        } else {
            sbx_i.mem[a] == SecByte::Secret
        }
    ) by {
        lemma_rel_mem_lookup(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre, a);
        if spec_in_rdata(cfg, a) {
            if spec_in_range(a, c.sub_rsp, 8) {
                let k: int = (a as int) - (c.sub_rsp as int);
                assert(0 <= k < 8);
                assert(a == ((c.sub_rsp + k) as u64));
                assert(pre_rel.mem_writable[(c.sub_rsp + k) as u64]);
                lemma_rel_mem_lookup(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre, a);
                lemma_writable_implies_readable(sbx_cfg, sbx_stack_pre.len(), sbx_arena_pre.len(), a);
                assert(false);
            }
        } else if spec_in_extra_pub(cfg, a) {
            if spec_in_range(a, c.sub_rsp, 8) {
                let k: int = (a as int) - (c.sub_rsp as int);
                assert(0 <= k < 8);
                assert(a == ((c.sub_rsp + k) as u64));
                assert(pre_rel.mem_writable[(c.sub_rsp + k) as u64]);
                lemma_rel_mem_lookup(sbx_cpu_pre, sbx_cfg, sbx_stack_pre, sbx_arena_pre, a);
                lemma_writable_implies_readable(sbx_cfg, sbx_stack_pre.len(), sbx_arena_pre.len(), a);
                assert(false);
            }
            assert(a != c.sub_rsp);
            assert(a != ((c.sub_rsp + 1) as u64));
            assert(a != ((c.sub_rsp + 2) as u64));
            assert(a != ((c.sub_rsp + 3) as u64));
            assert(a != ((c.sub_rsp + 4) as u64));
            assert(a != ((c.sub_rsp + 5) as u64));
            assert(a != ((c.sub_rsp + 6) as u64));
            assert(a != ((c.sub_rsp + 7) as u64));
            assert(sbx_i.mem[a] == pre_rel.mem[a]);
        } else if spec_in_range(a, c.sub_rsp, 8) {
            let k: int = (a as int) - (c.sub_rsp as int);
            assert(0 <= k < 8);
            assert(a == ((c.sub_rsp + k) as u64));
        } else {
            assert(a != c.sub_rsp);
            assert(a != ((c.sub_rsp + 1) as u64));
            assert(a != ((c.sub_rsp + 2) as u64));
            assert(a != ((c.sub_rsp + 3) as u64));
            assert(a != ((c.sub_rsp + 4) as u64));
            assert(a != ((c.sub_rsp + 5) as u64));
            assert(a != ((c.sub_rsp + 6) as u64));
            assert(a != ((c.sub_rsp + 7) as u64));
            assert(sbx_i.mem[a] == pre_rel.mem[a]);
        }
    };
}

#[verifier::rlimit(25)]
fn verify_and_build_cached_site(
    cfg: &MemLayout<'_>,
    stack_len: usize,
    arena_len: usize,
    code: &[u8],
    code_base: u64,
    contract: CalleeContract,
    fallthrough: u64,
    sub_rsp: u64,
    sret_ptr: u64,
    arg1_ptr: u64,
    arg2_ptr: u64,
    arg3_ptr: u64,
    sbx_stack: &mut [SecByte],
    sbx_stack_perm: &mut [u8],
    sbx_arena: &mut [SecByte],
    sbx_arena_perm: &mut [u8],
) -> (res: Result<Option<CachedCallSite>, CtViolation>)
    requires
        cfg.wf(stack_len as nat, arena_len as nat),
        old(sbx_stack)@.len() == stack_len,
        old(sbx_stack_perm)@.len() == stack_len,
        old(sbx_arena)@.len() == arena_len,
        old(sbx_arena_perm)@.len() == arena_len,
        contract.stack_frame_bytes <= 0x1000_0000,
        sub_rsp >= contract.stack_frame_bytes as u64,
        sub_rsp <= u64::MAX - 8,
        ({
            let frame_lo = (sub_rsp - (contract.stack_frame_bytes as u64)) as u64;
            let frame_total = (contract.stack_frame_bytes + 8) as usize;
            &&& (frame_lo as int) + (frame_total as int) <= (u64::MAX as int)
            &&& (contract.sret_len == 0 || (sret_ptr as int) + (contract.sret_len as int) <= (u64::MAX as int))
            &&& (contract.arg1_len == 0 || (arg1_ptr as int) + (contract.arg1_len as int) <= (u64::MAX as int))
            &&& (contract.arg2_len == 0 || (arg2_ptr as int) + (contract.arg2_len as int) <= (u64::MAX as int))
            &&& (contract.arg3_len == 0 || (arg3_ptr as int) + (contract.arg3_len as int) <= (u64::MAX as int))
            &&& (forall|a: u64| !(#[trigger] spec_in_range(a, frame_lo, frame_total) && spec_in_range(a, sret_ptr, contract.sret_len)))
            &&& (forall|a: u64| !(#[trigger] spec_in_range(a, frame_lo, frame_total) && spec_in_range(a, arg1_ptr, contract.arg1_len)))
            &&& (forall|a: u64| !(#[trigger] spec_in_range(a, frame_lo, frame_total) && spec_in_range(a, arg2_ptr, contract.arg2_len)))
            &&& (forall|a: u64| !(#[trigger] spec_in_range(a, frame_lo, frame_total) && spec_in_range(a, arg3_ptr, contract.arg3_len)))
            &&& (forall|a: u64| !(#[trigger] spec_in_range(a, sret_ptr, contract.sret_len) && spec_in_range(a, arg1_ptr, contract.arg1_len)))
            &&& (forall|a: u64| !(#[trigger] spec_in_range(a, sret_ptr, contract.sret_len) && spec_in_range(a, arg2_ptr, contract.arg2_len)))
            &&& (forall|a: u64| !(#[trigger] spec_in_range(a, sret_ptr, contract.sret_len) && spec_in_range(a, arg3_ptr, contract.arg3_len)))
        }),
    ensures
        final(sbx_stack)@.len() == stack_len,
        final(sbx_stack_perm)@.len() == stack_len,
        final(sbx_arena)@.len() == arena_len,
        final(sbx_arena_perm)@.len() == arena_len,
        res matches Ok(Some(c)) ==> (
            c.valid
            && spec_valid_cached_site(c, cfg)
            && c.entry_rip == contract.entry_rip
            && c.fallthrough == fallthrough
            && c.sub_rsp == sub_rsp
            && c.sret_ptr == sret_ptr
            && c.sret_len == contract.sret_len
            && c.arg1_ptr == arg1_ptr
            && c.arg1_len == contract.arg1_len
            && c.arg2_ptr == arg2_ptr
            && c.arg2_len == contract.arg2_len
            && c.arg3_ptr == arg3_ptr
            && c.arg3_len == contract.arg3_len
            && c.stack_frame_bytes == contract.stack_frame_bytes
        ),
{
    let frame_lo = sub_rsp - (contract.stack_frame_bytes as u64);
    let frame_total = contract.stack_frame_bytes + 8;

    fill_slice_u8(sbx_stack_perm, 0);
    fill_slice_u8(sbx_arena_perm, 0);
    fill_slice_sec_byte(sbx_stack, SecByte::Secret);
    fill_slice_sec_byte(sbx_arena, SecByte::Secret);

    set_sandbox_perm_range(cfg, sbx_stack_perm, sbx_arena_perm, arg1_ptr, contract.arg1_len, 1);
    set_sandbox_perm_range(cfg, sbx_stack_perm, sbx_arena_perm, arg2_ptr, contract.arg2_len, 1);
    set_sandbox_perm_range(cfg, sbx_stack_perm, sbx_arena_perm, arg3_ptr, contract.arg3_len, 1);
    set_sandbox_perm_range(cfg, sbx_stack_perm, sbx_arena_perm, sret_ptr, contract.sret_len, 3);
    set_sandbox_perm_range(cfg, sbx_stack_perm, sbx_arena_perm, frame_lo, frame_total, 3);

    let mut sbx_cpu = RelCpu {
        regs: [SecByte::Secret; 128],
        ymm: init_ms_x64_ymm(),
        flags: RelFlags {
            cf: SecBit::Secret,
            pf: SecBit::Secret,
            af: SecBit::Secret,
            zf: SecBit::Secret,
            sf: SecBit::Secret,
            of: SecBit::Secret,
            df: SecBit::Public(false),
        },
        rip: contract.entry_rip,
    };
    init_ms_x64_nonvolatile_params(&mut sbx_cpu.regs);
    write_reg_rel_exec(&mut sbx_cpu.regs, 4, Width::W64, true, word_from_public_exec(sub_rsp));
    if contract.sret_len > 0 {
        write_reg_rel_exec(&mut sbx_cpu.regs, 1, Width::W64, true, word_from_public_exec(sret_ptr));
    }
    if contract.arg1_len > 0 {
        write_reg_rel_exec(&mut sbx_cpu.regs, 2, Width::W64, true, word_from_public_exec(arg1_ptr));
    }
    if contract.arg2_len > 0 {
        write_reg_rel_exec(&mut sbx_cpu.regs, 8, Width::W64, true, word_from_public_exec(arg2_ptr));
    }
    if contract.arg3_len > 0 {
        write_reg_rel_exec(&mut sbx_cpu.regs, 9, Width::W64, true, word_from_public_exec(arg3_ptr));
    }

    let sbx_cfg = MemLayout {
        rdata: cfg.rdata,
        rdata_base: cfg.rdata_base,
        extra_pub: cfg.extra_pub,
        extra_pub_base: cfg.extra_pub_base,
        stack_perm: sbx_stack_perm,
        stack_base: cfg.stack_base,
        arena_perm: sbx_arena_perm,
        arena_base: cfg.arena_base,
    };
    if !sbx_cfg.check_wf(sbx_stack.len(), sbx_arena.len()) {
        return Ok(None);
    }
    let sbx_snap = sbx_cpu;
    let ghost sbx_stack_pre = sbx_stack@;
    let ghost sbx_arena_pre = sbx_arena@;
    if !write_mem_rel_exec(&sbx_snap, &sbx_cfg, sbx_stack, sbx_arena, sub_rsp, Width::W64, word_from_public_exec(fallthrough)) {
        return Ok(None);
    }
    let ghost sbx_stack_init = sbx_stack@;
    let ghost sbx_arena_init = sbx_arena@;
    let ghost sbx_init_rel = spec_to_rel_state(sbx_cpu, &sbx_cfg, sbx_stack@, sbx_arena@);
    match verify_function_ct_direct(
        &mut sbx_cpu,
        &sbx_cfg,
        sbx_stack,
        sbx_arena,
        code,
        code_base,
        sub_rsp,
        fallthrough,
        contract.sub_max_steps,
    ) {
        Ok(()) => {}
        Err(v) => return Err(v),
    }
    let ghost sbx_fin_rel = spec_to_rel_state(sbx_cpu, &sbx_cfg, sbx_stack@, sbx_arena@);
    let ghost sub_tr = choose|tr: Seq<(X86Inst, u64)>|
        #[trigger] spec_run_decoded_ct(tr, sbx_init_rel) == Some(sbx_fin_rel);
    let rax_sw = sanitize_return_word(read_reg_rel_exec(&sbx_cpu.regs, 0, Width::W64, true));
    let built = CachedCallSite {
        valid: true,
        entry_rip: contract.entry_rip,
        fallthrough,
        sub_rsp,
        sret_ptr,
        sret_len: contract.sret_len,
        arg1_ptr,
        arg1_len: contract.arg1_len,
        arg2_ptr,
        arg2_len: contract.arg2_len,
        arg3_ptr,
        arg3_len: contract.arg3_len,
        stack_frame_bytes: contract.stack_frame_bytes,
        ret_rax: rax_sw,
        sub_trace: Ghost(sub_tr),
        sbx_init: Ghost(sbx_init_rel),
        sbx_fin: Ghost(sbx_fin_rel),
    };
    proof {
        reveal(spec_write_reg_rel);
        lemma_build_valid_cached_site(
            built,
            cfg,
            &sbx_cfg,
            sbx_snap,
            sbx_stack_pre,
            sbx_arena_pre,
            sbx_stack_init,
            sbx_arena_init,
        );
    }
    Ok(Some(built))
}

#[verifier::rlimit(25)]
fn apply_cached_site_to_caller(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    site_entry: CachedCallSite,
)
    requires
        site_entry.valid,
        spec_valid_cached_site(site_entry, cfg),
        spec_caller_matches_site(
            spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            cfg,
            old(stack)@.len(),
            old(arena)@.len(),
            site_entry,
        ),
        ({
            let frame_lo = (site_entry.sub_rsp - (site_entry.stack_frame_bytes as u64)) as u64;
            let frame_total = (site_entry.stack_frame_bytes + 8) as usize;
            &&& (frame_lo as int) + (frame_total as int) <= (u64::MAX as int)
            &&& (site_entry.sret_len == 0 || (site_entry.sret_ptr as int) + (site_entry.sret_len as int) <= (u64::MAX as int))
        }),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        spec_decoded_trace_ct_sound(
            site_entry.sub_trace@,
            spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@),
        ),
{
    let ghost caller_pre = spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@);
    let frame_lo = site_entry.sub_rsp - (site_entry.stack_frame_bytes as u64);
    let frame_total = site_entry.stack_frame_bytes + 8;

    let cpu_snap = *cpu;
    taint_writable_range(&cpu_snap, cfg, stack, arena, frame_lo, frame_total);
    taint_writable_range(&cpu_snap, cfg, stack, arena, site_entry.sret_ptr, site_entry.sret_len);
    write_reg_rel_exec(&mut cpu.regs, 0, Width::W64, true, site_entry.ret_rax);
    write_reg_rel_exec(&mut cpu.regs, 1, Width::W64, true, word_secret_exec());
    write_reg_rel_exec(&mut cpu.regs, 2, Width::W64, true, word_secret_exec());
    write_reg_rel_exec(&mut cpu.regs, 8, Width::W64, true, word_secret_exec());
    write_reg_rel_exec(&mut cpu.regs, 9, Width::W64, true, word_secret_exec());
    write_reg_rel_exec(&mut cpu.regs, 10, Width::W64, true, word_secret_exec());
    write_reg_rel_exec(&mut cpu.regs, 11, Width::W64, true, word_secret_exec());
    write_reg_rel_exec(&mut cpu.regs, 4, Width::W64, true, word_from_public_exec(site_entry.sub_rsp + 8));
    cpu.flags = RelFlags {
        cf: SecBit::Secret,
        pf: SecBit::Secret,
        af: SecBit::Secret,
        zf: SecBit::Secret,
        sf: SecBit::Secret,
        of: SecBit::Secret,
        df: SecBit::Public(false),
    };
    let mut yi: usize = 0;
    while yi < 512
        invariant
            yi <= 512,
            forall|k: int| 0 <= k < yi ==> #[trigger] cpu.ymm@[k] == (
                if (k / 32) >= 6 && (k % 32) < 16 { old(cpu).ymm@[k] } else { SecByte::Secret }
            ),
            forall|k: int| yi <= k < 512 ==> #[trigger] cpu.ymm@[k] == old(cpu).ymm@[k],
        decreases 512 - yi,
    {
        if (yi / 32) < 6 || (yi % 32) >= 16 {
            cpu.ymm[yi] = SecByte::Secret;
        }
        yi += 1;
    }
    cpu.rip = site_entry.fallthrough;

    proof {
        reveal(spec_write_reg_rel);
        let caller_post = spec_to_rel_state(*cpu, cfg, stack@, arena@);
        assert forall|a: u64| #[trigger] caller_post.mem_readable[a] implies (
            if spec_in_range(a, frame_lo, frame_total) || spec_in_range(a, site_entry.sret_ptr, site_entry.sret_len) {
                caller_post.mem[a] == SecByte::Secret
            } else {
                caller_post.mem[a] == caller_pre.mem[a]
            }
        ) by {
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, a);
            lemma_rel_mem_lookup(*old(cpu), cfg, old(stack)@, old(arena)@, a);
        };
        assert(spec_caller_post_matches_site(caller_pre, caller_post, site_entry));
        lemma_contract_call_ct_sound(caller_pre, caller_post, cfg, old(stack)@.len(), old(arena)@.len(), site_entry);
    }
}

/// Try to apply (or first machine-verify in an isolated sandbox and memoize) a
/// `CalleeContract` right after `X86Inst::Call { target }` has pushed `fallthrough`
/// onto `[sub_rsp .. sub_rsp + 8)` and set `cpu.rip == target`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn try_apply_or_verify_contract(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    code: &[u8],
    code_base: u64,
    contract: CalleeContract,
    fallthrough: u64,
    sbx_stack: &mut [SecByte],
    sbx_stack_perm: &mut [u8],
    sbx_arena: &mut [SecByte],
    sbx_arena_perm: &mut [u8],
    cache: &mut [CachedCallSite],
    cache_len: &mut usize,
) -> (res: Result<Option<Ghost<Seq<(X86Inst, u64)>>>, CtViolation>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        old(sbx_stack)@.len() == old(stack)@.len(),
        old(sbx_stack_perm)@.len() == old(stack)@.len(),
        old(sbx_arena)@.len() == old(arena)@.len(),
        old(sbx_arena_perm)@.len() == old(arena)@.len(),
        *old(cache_len) <= old(cache)@.len(),
        forall|i: int| 0 <= i < *old(cache_len) ==> #[trigger] spec_valid_cached_site(old(cache)@[i], cfg),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        final(sbx_stack)@.len() == old(stack)@.len(),
        final(sbx_stack_perm)@.len() == old(stack)@.len(),
        final(sbx_arena)@.len() == old(arena)@.len(),
        final(sbx_arena_perm)@.len() == old(arena)@.len(),
        final(cache)@.len() == old(cache)@.len(),
        *final(cache_len) <= final(cache)@.len(),
        forall|i: int| 0 <= i < *final(cache_len) ==> #[trigger] spec_valid_cached_site(final(cache)@[i], cfg),
        res matches Ok(None) ==> (
            *final(cpu) == *old(cpu)
            && final(stack)@ == old(stack)@
            && final(arena)@ == old(arena)@
        ),
        res matches Ok(Some(sub_tr)) ==> spec_decoded_trace_ct_sound(
            sub_tr@,
            spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@),
        ),
{
    if cpu.rip != contract.entry_rip || !sec_bit_eq(cpu.flags.df, SecBit::Public(false)) {
        return Ok(None);
    }
    let sub_rsp = match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 4, Width::W64, true), Width::W64) {
        Some(v) => v,
        None => return Ok(None),
    };
    let fbytes = contract.stack_frame_bytes;
    let fbytes64 = fbytes as u64;
    if fbytes > 0x1000_0000 || sub_rsp < fbytes64 || sub_rsp > u64::MAX - 8 {
        return Ok(None);
    }
    match read_mem_rel_exec(cpu, cfg, stack, arena, sub_rsp, Width::W64) {
        Some(ret_sw) => {
            if !sec_word_eq(ret_sw, word_from_public_exec(fallthrough)) {
                return Ok(None);
            }
        }
        None => return Ok(None),
    }
    let frame_lo = sub_rsp - fbytes64;
    let frame_total = fbytes + 8;
    if !check_range_perm(cfg, stack.len(), arena.len(), frame_lo, frame_total, true) {
        return Ok(None);
    }

    let sret_ptr: u64 = if contract.sret_len > 0 {
        match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 1, Width::W64, true), Width::W64) {
            Some(p) => p,
            None => return Ok(None),
        }
    } else {
        0
    };
    let arg1_ptr: u64 = if contract.arg1_len > 0 {
        match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 2, Width::W64, true), Width::W64) {
            Some(p) => p,
            None => return Ok(None),
        }
    } else {
        0
    };
    let arg2_ptr: u64 = if contract.arg2_len > 0 {
        match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 8, Width::W64, true), Width::W64) {
            Some(p) => p,
            None => return Ok(None),
        }
    } else {
        0
    };
    let arg3_ptr: u64 = if contract.arg3_len > 0 {
        match word_to_public_exec(read_reg_rel_exec(&cpu.regs, 9, Width::W64, true), Width::W64) {
            Some(p) => p,
            None => return Ok(None),
        }
    } else {
        0
    };

    if !check_range_perm(cfg, stack.len(), arena.len(), sret_ptr, contract.sret_len, true)
        || !check_range_perm(cfg, stack.len(), arena.len(), arg1_ptr, contract.arg1_len, false)
        || !check_range_perm(cfg, stack.len(), arena.len(), arg2_ptr, contract.arg2_len, false)
        || !check_range_perm(cfg, stack.len(), arena.len(), arg3_ptr, contract.arg3_len, false)
    {
        return Ok(None);
    }

    // Require writable regions (`frame` and `sret`) not to overlap read-only `arg1..3` or each other.
    if !ranges_nonoverlapping_exec(frame_lo, frame_total, sret_ptr, contract.sret_len)
        || !ranges_nonoverlapping_exec(frame_lo, frame_total, arg1_ptr, contract.arg1_len)
        || !ranges_nonoverlapping_exec(frame_lo, frame_total, arg2_ptr, contract.arg2_len)
        || !ranges_nonoverlapping_exec(frame_lo, frame_total, arg3_ptr, contract.arg3_len)
        || !ranges_nonoverlapping_exec(sret_ptr, contract.sret_len, arg1_ptr, contract.arg1_len)
        || !ranges_nonoverlapping_exec(sret_ptr, contract.sret_len, arg2_ptr, contract.arg2_len)
        || !ranges_nonoverlapping_exec(sret_ptr, contract.sret_len, arg3_ptr, contract.arg3_len)
    {
        return Ok(None);
    }

    let site_entry: CachedCallSite = match find_cached_site(
        cache, *cache_len, cfg, contract, fallthrough, sub_rsp,
        sret_ptr, arg1_ptr, arg2_ptr, arg3_ptr,
    ) {
        Some(c) => c,
        None => {
            match verify_and_build_cached_site(
                cfg,
                stack.len(),
                arena.len(),
                code,
                code_base,
                contract,
                fallthrough,
                sub_rsp,
                sret_ptr,
                arg1_ptr,
                arg2_ptr,
                arg3_ptr,
                sbx_stack,
                sbx_stack_perm,
                sbx_arena,
                sbx_arena_perm,
            ) {
                Ok(Some(built)) => {
                    if *cache_len < cache.len() {
                        cache[*cache_len] = built;
                        *cache_len += 1;
                    }
                    built
                }
                Ok(None) => return Ok(None),
                Err(v) => return Err(v),
            }
        }
    };

    proof {
        let caller_pre = spec_to_rel_state(*cpu, cfg, stack@, arena@);
        assert forall|a: u64| #[trigger] spec_in_rdata(cfg, a) implies
            caller_pre.mem[a] == SecByte::Public(cfg.rdata@[(a as int) - (cfg.rdata_base as int)])
        by {
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, a);
        };
        assert forall|a: u64| #[trigger] spec_in_extra_pub(cfg, a) implies
            caller_pre.mem[a] == SecByte::Public(cfg.extra_pub@[(a as int) - (cfg.extra_pub_base as int)])
        by {
            lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, a);
        };
        assert(spec_caller_matches_site(caller_pre, cfg, stack@.len(), arena@.len(), site_entry));
    }

    apply_cached_site_to_caller(cpu, cfg, stack, arena, site_entry);
    Ok(Some(site_entry.sub_trace))
}

/// Whole-function constant-time verifier with optional sandbox-verified callee contracts.
///
/// Proves compositional observational non-interference ([`spec_decoded_trace_ct_sound`])
/// for a concrete decoded `x86_64` instruction trace from `old(cpu)`/`old(stack)`/`old(arena)`
/// all the way to `sentinel_rip`!
pub fn verify_function_ct_with_contracts(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    code: &[u8],
    code_base: u64,
    entry_rsp: u64,
    sentinel_rip: u64,
    max_steps: usize,
    contracts: &[CalleeContract],
    sbx_stack: &mut [SecByte],
    sbx_stack_perm: &mut [u8],
    sbx_arena: &mut [SecByte],
    sbx_arena_perm: &mut [u8],
    cache: &mut [CachedCallSite],
    cache_len: &mut usize,
) -> (res: Result<(), CtViolation>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        entry_rsp <= u64::MAX - 8,
        old(sbx_stack)@.len() == old(stack)@.len(),
        old(sbx_stack_perm)@.len() == old(stack)@.len(),
        old(sbx_arena)@.len() == old(arena)@.len(),
        old(sbx_arena_perm)@.len() == old(arena)@.len(),
        *old(cache_len) <= old(cache)@.len(),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> (
            exists|tr: Seq<(X86Inst, u64)>|
                #[trigger] spec_decoded_trace_ct_sound(
                    tr,
                    spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                    spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@),
                )
        ) && final(cpu).rip == sentinel_rip
          && spec_ms_x64_exit_abi_ok(final(cpu).regs@, final(cpu).flags, (entry_rsp + 8) as u64),
{
    let ghost init_rel = spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@);
    if contracts.len() == 0 {
        let r = verify_function_ct_direct(
            cpu, cfg, stack, arena, code, code_base, entry_rsp, sentinel_rip, max_steps,
        );
        if let Ok(()) = r {
            proof {
                let fin_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                let tr = choose|tr: Seq<(X86Inst, u64)>|
                    #[trigger] spec_run_decoded_ct(tr, init_rel) == Some(fin_rel);
                lemma_decoded_trace_ct_sound_from_direct(tr, init_rel, fin_rel);
            }
        }
        return r;
    }

    *cache_len = 0;
    let ghost mut trace: Seq<(X86Inst, u64)> = Seq::empty();
    proof {
        lemma_decoded_trace_ct_sound_empty(init_rel);
    }
    let mut steps: usize = 0;
    let mut last_rip: u64 = cpu.rip;
    let mut touched_simd: bool = false;

    while steps < max_steps
        invariant
            0 <= steps <= max_steps,
            entry_rsp <= u64::MAX - 8,
            stack@.len() == old(stack)@.len(),
            arena@.len() == old(arena)@.len(),
            sbx_stack@.len() == old(stack)@.len(),
            sbx_stack_perm@.len() == old(stack)@.len(),
            sbx_arena@.len() == old(arena)@.len(),
            sbx_arena_perm@.len() == old(arena)@.len(),
            cache@.len() == old(cache)@.len(),
            *cache_len <= cache@.len(),
            cfg.wf(stack@.len(), arena@.len()),
            forall|i: int| 0 <= i < *cache_len ==> #[trigger] spec_valid_cached_site(cache@[i], cfg),
            init_rel == spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            spec_decoded_trace_ct_sound(trace, init_rel, spec_to_rel_state(*cpu, cfg, stack@, arena@)),
        decreases max_steps - steps,
    {
        if cpu.rip == sentinel_rip {
            if !check_ms_x64_exit_abi(cpu, entry_rsp + 8)
                || (touched_simd && !check_ms_x64_exit_ymm(&cpu.ymm))
            {
                return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
            }
            proof {
                assert(spec_decoded_trace_ct_sound(
                    trace,
                    spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                    spec_to_rel_state(*cpu, cfg, stack@, arena@),
                ));
            }
            return Ok(());
        }
        let curr_rip = cpu.rip;
        last_rip = curr_rip;
        let clen = code.len() as u64;
        if curr_rip < code_base || curr_rip - code_base >= clen {
            return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::DecodeOrTrapError });
        }
        let off = (curr_rip - code_base) as usize;
        let (inst, len) = match decode_x86_64(code, off, curr_rip) {
            Some(x) => x,
            None => return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::DecodeOrTrapError }),
        };
        if matches!(inst, X86Inst::Simd(_)) {
            touched_simd = true;
        }
        let ghost pre_step_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
        match step_inst_ct_exec(cpu, cfg, stack, arena, inst, len) {
            Ok(()) => {
                proof {
                    let post_step_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                    let step_tr = seq![(inst, len as u64)];
                    lemma_decoded_trace_ct_sound_step(inst, len as u64, pre_step_rel, post_step_rel);
                    lemma_decoded_trace_ct_sound_concat(trace, step_tr, init_rel, pre_step_rel, post_step_rel);
                    trace = trace.add(step_tr);
                }
            }
            Err(kind) => return Err(CtViolation { rip: curr_rip, kind }),
        }
        if let X86Inst::Call { target } = inst {
            if let Some(contract) = find_contract(contracts, target) {
                let fallthrough = curr_rip.wrapping_add(len as u64);
                let ghost pre_call_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                if let Some(sub_tr) = try_apply_or_verify_contract(
                    cpu, cfg, stack, arena, code, code_base, contract, fallthrough,
                    sbx_stack, sbx_stack_perm, sbx_arena, sbx_arena_perm, cache, cache_len,
                )? {
                    proof {
                        let post_call_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                        lemma_decoded_trace_ct_sound_concat(trace, sub_tr@, init_rel, pre_call_rel, post_call_rel);
                        trace = trace.add(sub_tr@);
                    }
                }
            }
        }
        steps += 1;
    }

    if cpu.rip == sentinel_rip {
        if !check_ms_x64_exit_abi(cpu, entry_rsp + 8)
            || (touched_simd && !check_ms_x64_exit_ymm(&cpu.ymm))
        {
            return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
        }
        proof {
            assert(spec_decoded_trace_ct_sound(
                trace,
                spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                spec_to_rel_state(*cpu, cfg, stack@, arena@),
            ));
        }
        return Ok(());
    }
    Err(CtViolation { rip: cpu.rip, kind: CtViolationKind::StepBudgetExceeded })
}

/// Named declassification specification for a single verified release boundary
/// (e.g. `mlkem::pke::phase2_release_rho`, releasing public `rho` from `G(d || 3)`).
#[derive(Clone, Copy)]
pub struct NamedReleaseSpec {
    pub callee_rip: u64,
    pub dst_reg: u8,
    pub release_len: usize,
    pub released_bytes: [u8; 32],
}

/// Relational specification of a single named release step: all registers, flags,
/// permissions, and all memory bytes outside `[dst_ptr, dst_ptr + release_len)`
/// are unchanged, and bytes in `[dst_ptr, dst_ptr + release_len)` become
/// `SecByte::Public(release.released_bytes[a - dst_ptr])`.
pub open spec fn spec_named_release_step(
    pre_rel: SpecRelState,
    post_rel: SpecRelState,
    dst_ptr: u64,
    release: NamedReleaseSpec,
) -> bool {
    post_rel.regs == pre_rel.regs
        && post_rel.flags == pre_rel.flags
        && post_rel.if_flag == pre_rel.if_flag
        && post_rel.rip == pre_rel.rip
        && post_rel.irq_handler_rip == pre_rel.irq_handler_rip
        && post_rel.mem_readable == pre_rel.mem_readable
        && post_rel.mem_writable == pre_rel.mem_writable
        && post_rel.mem_sink == pre_rel.mem_sink
        && post_rel.mem_dma == pre_rel.mem_dma
        && release.release_len <= 32
        && (dst_ptr as int) + (release.release_len as int) <= (u64::MAX as int) + 1
        && forall|a: u64|
            if (dst_ptr as int) <= (a as int) && (a as int) < (dst_ptr as int) + (release.release_len as int) {
                #[trigger] post_rel.mem[a] == SecByte::Public(release.released_bytes[(a as int) - (dst_ptr as int)])
            } else {
                #[trigger] post_rel.mem[a] == pre_rel.mem[a]
            }
}

fn apply_named_release_exec(
    cpu: &RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    dst_ptr: u64,
    release: &NamedReleaseSpec,
) -> (res: Result<(), CtViolationKind>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        release.release_len <= 32,
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> spec_named_release_step(
            spec_to_rel_state(*cpu, cfg, old(stack)@, old(arena)@),
            spec_to_rel_state(*cpu, cfg, final(stack)@, final(arena)@),
            dst_ptr,
            *release,
        ),
{
    let rlen = release.release_len as u64;
    let stack_end = cfg.stack_base + (stack.len() as u64);
    let arena_end = cfg.arena_base + (arena.len() as u64);
    let ghost pre_stack = stack@;
    let ghost pre_arena = arena@;

    if dst_ptr >= cfg.stack_base && dst_ptr <= stack_end && rlen <= stack_end - dst_ptr {
        let base_off = (dst_ptr - cfg.stack_base) as usize;
        let mut i: usize = 0;
        while i < release.release_len
            invariant
                0 <= i <= release.release_len <= 32,
                stack@.len() == pre_stack.len(),
                stack@.len() <= 0x4000_0000,
                arena@ == pre_arena,
                base_off as int == (dst_ptr - cfg.stack_base) as int,
                dst_ptr >= cfg.stack_base,
                (dst_ptr as int) + (release.release_len as int) <= (cfg.stack_base as int) + (stack@.len() as int),
                (base_off as int) + (release.release_len as int) <= stack@.len(),
                forall|j: int| 0 <= j < i ==> stack@[base_off + j] == SecByte::Public(release.released_bytes[j]),
                forall|k: int| 0 <= k < stack@.len() && (k < base_off || k >= base_off + i) ==> stack@[k] == pre_stack[k],
            decreases release.release_len - i,
        {
            stack[base_off + i] = SecByte::Public(release.released_bytes[i]);
            i += 1;
        }
        proof {
            let pre_rel = spec_to_rel_state(*cpu, cfg, pre_stack, pre_arena);
            let post_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
            assert forall|a: u64|
                if (dst_ptr as int) <= (a as int) && (a as int) < (dst_ptr as int) + (release.release_len as int) {
                    #[trigger] post_rel.mem[a] == SecByte::Public(release.released_bytes[(a as int) - (dst_ptr as int)])
                } else {
                    #[trigger] post_rel.mem[a] == pre_rel.mem[a]
                }
            by {
                lemma_rel_mem_lookup(*cpu, cfg, pre_stack, pre_arena, a);
                lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, a);
            };
        }
        Ok(())
    } else if dst_ptr >= cfg.arena_base && dst_ptr <= arena_end && rlen <= arena_end - dst_ptr {
        let base_off = (dst_ptr - cfg.arena_base) as usize;
        let mut i: usize = 0;
        while i < release.release_len
            invariant
                0 <= i <= release.release_len <= 32,
                arena@.len() == pre_arena.len(),
                arena@.len() <= 0x4000_0000,
                stack@ == pre_stack,
                base_off as int == (dst_ptr - cfg.arena_base) as int,
                dst_ptr >= cfg.arena_base,
                (dst_ptr as int) + (release.release_len as int) <= (cfg.arena_base as int) + (arena@.len() as int),
                (base_off as int) + (release.release_len as int) <= arena@.len(),
                forall|j: int| 0 <= j < i ==> arena@[base_off + j] == SecByte::Public(release.released_bytes[j]),
                forall|k: int| 0 <= k < arena@.len() && (k < base_off || k >= base_off + i) ==> arena@[k] == pre_arena[k],
            decreases release.release_len - i,
        {
            arena[base_off + i] = SecByte::Public(release.released_bytes[i]);
            i += 1;
        }
        proof {
            let pre_rel = spec_to_rel_state(*cpu, cfg, pre_stack, pre_arena);
            let post_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
            assert forall|a: u64|
                if (dst_ptr as int) <= (a as int) && (a as int) < (dst_ptr as int) + (release.release_len as int) {
                    #[trigger] post_rel.mem[a] == SecByte::Public(release.released_bytes[(a as int) - (dst_ptr as int)])
                } else {
                    #[trigger] post_rel.mem[a] == pre_rel.mem[a]
                }
            by {
                lemma_rel_mem_lookup(*cpu, cfg, pre_stack, pre_arena, a);
                lemma_rel_mem_lookup(*cpu, cfg, stack@, arena@, a);
            };
        }
        Ok(())
    } else {
        Err(CtViolationKind::MemoryAccessViolation)
    }
}

/// Whole-function constant-time verifier with a single named release point
/// (`release.callee_rip`) and optional sandbox-verified callee contracts.
///
/// Steps through `release.callee_rip` directly (proving the release helper itself is CT),
/// declassifies ONLY `dst[0..release.release_len]` upon return from `release.callee_rip`,
/// and proves `spec_decoded_trace_ct_sound` for both the pre-release and post-release traces.
pub fn verify_function_ct_with_release(
    cpu: &mut RelCpu,
    cfg: &MemLayout<'_>,
    stack: &mut [SecByte],
    arena: &mut [SecByte],
    code: &[u8],
    code_base: u64,
    entry_rsp: u64,
    sentinel_rip: u64,
    max_steps: usize,
    contracts: &[CalleeContract],
    release: &NamedReleaseSpec,
    sbx_stack: &mut [SecByte],
    sbx_stack_perm: &mut [u8],
    sbx_arena: &mut [SecByte],
    sbx_arena_perm: &mut [u8],
    cache: &mut [CachedCallSite],
    cache_len: &mut usize,
) -> (res: Result<(), CtViolation>)
    requires
        cfg.wf(old(stack)@.len(), old(arena)@.len()),
        entry_rsp <= u64::MAX - 8,
        release.dst_reg < 16,
        release.release_len <= 32,
        old(sbx_stack)@.len() == old(stack)@.len(),
        old(sbx_stack_perm)@.len() == old(stack)@.len(),
        old(sbx_arena)@.len() == old(arena)@.len(),
        old(sbx_arena_perm)@.len() == old(arena)@.len(),
        *old(cache_len) <= old(cache)@.len(),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        final(arena)@.len() == old(arena)@.len(),
        res matches Ok(()) ==> (
            exists|tr_pre: Seq<(X86Inst, u64)>, tr_post: Seq<(X86Inst, u64)>, pre_rel: SpecRelState, post_rel: SpecRelState, dst_ptr: u64|
                #[trigger] spec_decoded_trace_ct_sound(
                    tr_pre,
                    spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                    pre_rel,
                )
                && #[trigger] spec_decoded_trace_ct_sound(
                    tr_post,
                    post_rel,
                    spec_to_rel_state(*final(cpu), cfg, final(stack)@, final(arena)@),
                )
                && #[trigger] spec_named_release_step(pre_rel, post_rel, dst_ptr, *release)
        ) && final(cpu).rip == sentinel_rip
          && spec_ms_x64_exit_abi_ok(final(cpu).regs@, final(cpu).flags, (entry_rsp + 8) as u64),
{
    let ghost init_rel = spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@);
    *cache_len = 0;

    let mut release_done: bool = false;
    let mut pending_ret_rip: Option<u64> = None;
    let mut pending_ret_rsp: u64 = 0;
    let mut pending_dst_ptr: u64 = 0;

    let ghost mut trace_pre: Seq<(X86Inst, u64)> = Seq::empty();
    let ghost mut trace_post: Seq<(X86Inst, u64)> = Seq::empty();
    let ghost mut saved_pre_rel: SpecRelState = init_rel;
    let ghost mut saved_post_rel: SpecRelState = init_rel;
    let ghost mut saved_dst_ptr: u64 = 0u64;

    proof {
        lemma_decoded_trace_ct_sound_empty(init_rel);
    }

    let mut steps: usize = 0;
    let mut last_rip: u64 = cpu.rip;
    let mut touched_simd: bool = false;

    while steps < max_steps
        invariant
            0 <= steps <= max_steps,
            entry_rsp <= u64::MAX - 8,
            release.dst_reg < 16,
            release.release_len <= 32,
            stack@.len() == old(stack)@.len(),
            arena@.len() == old(arena)@.len(),
            sbx_stack@.len() == old(stack)@.len(),
            sbx_stack_perm@.len() == old(stack)@.len(),
            sbx_arena@.len() == old(arena)@.len(),
            sbx_arena_perm@.len() == old(arena)@.len(),
            cache@.len() == old(cache)@.len(),
            *cache_len <= cache@.len(),
            cfg.wf(stack@.len(), arena@.len()),
            forall|i: int| 0 <= i < *cache_len ==> #[trigger] spec_valid_cached_site(cache@[i], cfg),
            init_rel == spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
            !release_done ==> spec_decoded_trace_ct_sound(trace_pre, init_rel, spec_to_rel_state(*cpu, cfg, stack@, arena@)),
            release_done ==> (
                spec_decoded_trace_ct_sound(trace_pre, init_rel, saved_pre_rel)
                && spec_named_release_step(saved_pre_rel, saved_post_rel, saved_dst_ptr, *release)
                && spec_decoded_trace_ct_sound(trace_post, saved_post_rel, spec_to_rel_state(*cpu, cfg, stack@, arena@))
            ),
        decreases max_steps - steps,
    {
        if let Some(ret_rip) = pending_ret_rip {
            if cpu.rip == ret_rip {
                let rsp_sw = read_reg_rel_exec(&cpu.regs, 4u8, Width::W64, true);
                let cur_rsp = match word_to_public_exec(rsp_sw, Width::W64) {
                    Some(v) => v,
                    None => return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation }),
                };
                if cur_rsp != pending_ret_rsp || release_done {
                    return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
                }
                proof {
                    saved_pre_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                }
                if let Err(kind) = apply_named_release_exec(cpu, cfg, stack, arena, pending_dst_ptr, release) {
                    return Err(CtViolation { rip: cpu.rip, kind });
                }
                proof {
                    saved_post_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                    saved_dst_ptr = pending_dst_ptr;
                    trace_post = Seq::empty();
                    lemma_decoded_trace_ct_sound_empty(saved_post_rel);
                }
                release_done = true;
                pending_ret_rip = None;
            }
        }

        if cpu.rip == sentinel_rip {
            if !release_done || pending_ret_rip.is_some() || !check_ms_x64_exit_abi(cpu, entry_rsp + 8)
                || (touched_simd && !check_ms_x64_exit_ymm(&cpu.ymm))
            {
                return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
            }
            proof {
                assert(spec_decoded_trace_ct_sound(
                    trace_pre,
                    spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                    saved_pre_rel,
                ));
                assert(spec_named_release_step(saved_pre_rel, saved_post_rel, saved_dst_ptr, *release));
                assert(spec_decoded_trace_ct_sound(
                    trace_post,
                    saved_post_rel,
                    spec_to_rel_state(*cpu, cfg, stack@, arena@),
                ));
            }
            return Ok(());
        }

        let curr_rip = cpu.rip;
        last_rip = curr_rip;
        let clen = code.len() as u64;
        if curr_rip < code_base || curr_rip - code_base >= clen {
            return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::DecodeOrTrapError });
        }
        let off = (curr_rip - code_base) as usize;
        let (inst, len) = match decode_x86_64(code, off, curr_rip) {
            Some(x) => x,
            None => return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::DecodeOrTrapError }),
        };
        if matches!(inst, X86Inst::Simd(_)) {
            touched_simd = true;
        }

        let mut dst_ptr_before_call: u64 = 0;
        let mut is_release_call: bool = false;
        if let X86Inst::Call { target } = inst {
            if target == release.callee_rip {
                if release_done || pending_ret_rip.is_some() {
                    return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::AbiViolation });
                }
                let dst_sw = read_reg_rel_exec(&cpu.regs, release.dst_reg, Width::W64, true);
                dst_ptr_before_call = match word_to_public_exec(dst_sw, Width::W64) {
                    Some(v) => v,
                    None => return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::SecretMemoryAddress }),
                };
                is_release_call = true;
            }
        }

        let ghost pre_step_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
        match step_inst_ct_exec(cpu, cfg, stack, arena, inst, len) {
            Ok(()) => {
                proof {
                    let post_step_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                    let step_tr = seq![(inst, len as u64)];
                    lemma_decoded_trace_ct_sound_step(inst, len as u64, pre_step_rel, post_step_rel);
                    if !release_done {
                        lemma_decoded_trace_ct_sound_concat(trace_pre, step_tr, init_rel, pre_step_rel, post_step_rel);
                        trace_pre = trace_pre.add(step_tr);
                    } else {
                        lemma_decoded_trace_ct_sound_concat(trace_post, step_tr, saved_post_rel, pre_step_rel, post_step_rel);
                        trace_post = trace_post.add(step_tr);
                    }
                }
            }
            Err(kind) => return Err(CtViolation { rip: curr_rip, kind }),
        }

        if is_release_call {
            let rsp_sw = read_reg_rel_exec(&cpu.regs, 4u8, Width::W64, true);
            let callee_rsp = match word_to_public_exec(rsp_sw, Width::W64) {
                Some(v) => v,
                None => return Err(CtViolation { rip: curr_rip, kind: CtViolationKind::AbiViolation }),
            };
            pending_ret_rip = Some(curr_rip.wrapping_add(len as u64));
            pending_ret_rsp = callee_rsp.wrapping_add(8);
            pending_dst_ptr = dst_ptr_before_call;
        } else if let X86Inst::Call { target } = inst {
            if let Some(contract) = find_contract(contracts, target) {
                let fallthrough = curr_rip.wrapping_add(len as u64);
                let ghost pre_call_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                if let Some(sub_tr) = try_apply_or_verify_contract(
                    cpu, cfg, stack, arena, code, code_base, contract, fallthrough,
                    sbx_stack, sbx_stack_perm, sbx_arena, sbx_arena_perm, cache, cache_len,
                )? {
                    proof {
                        let post_call_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                        if !release_done {
                            lemma_decoded_trace_ct_sound_concat(trace_pre, sub_tr@, init_rel, pre_call_rel, post_call_rel);
                            trace_pre = trace_pre.add(sub_tr@);
                        } else {
                            lemma_decoded_trace_ct_sound_concat(trace_post, sub_tr@, saved_post_rel, pre_call_rel, post_call_rel);
                            trace_post = trace_post.add(sub_tr@);
                        }
                    }
                }
            }
        }
        steps += 1;
    }

    if let Some(ret_rip) = pending_ret_rip {
        if cpu.rip == ret_rip {
            let rsp_sw = read_reg_rel_exec(&cpu.regs, 4u8, Width::W64, true);
            let cur_rsp = match word_to_public_exec(rsp_sw, Width::W64) {
                Some(v) => v,
                None => return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation }),
            };
            if cur_rsp != pending_ret_rsp || release_done {
                return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
            }
            proof {
                saved_pre_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
            }
            if let Err(kind) = apply_named_release_exec(cpu, cfg, stack, arena, pending_dst_ptr, release) {
                return Err(CtViolation { rip: cpu.rip, kind });
            }
            proof {
                saved_post_rel = spec_to_rel_state(*cpu, cfg, stack@, arena@);
                saved_dst_ptr = pending_dst_ptr;
                trace_post = Seq::empty();
                lemma_decoded_trace_ct_sound_empty(saved_post_rel);
            }
            release_done = true;
            pending_ret_rip = None;
        }
    }

    if cpu.rip == sentinel_rip {
        if !release_done || pending_ret_rip.is_some() || !check_ms_x64_exit_abi(cpu, entry_rsp + 8)
            || (touched_simd && !check_ms_x64_exit_ymm(&cpu.ymm))
        {
            return Err(CtViolation { rip: last_rip, kind: CtViolationKind::AbiViolation });
        }
        proof {
            assert(spec_decoded_trace_ct_sound(
                trace_pre,
                spec_to_rel_state(*old(cpu), cfg, old(stack)@, old(arena)@),
                saved_pre_rel,
            ));
            assert(spec_named_release_step(saved_pre_rel, saved_post_rel, saved_dst_ptr, *release));
            assert(spec_decoded_trace_ct_sound(
                trace_post,
                saved_post_rel,
                spec_to_rel_state(*cpu, cfg, stack@, arena@),
            ));
        }
        return Ok(());
    }
    Err(CtViolation { rip: cpu.rip, kind: CtViolationKind::StepBudgetExceeded })
}


/// Multi-step relational verification of an `x86_64` instruction stream fetched via `fetch`.
pub open spec fn spec_run_ct_trace(
    fetch: spec_fn(u64) -> Option<(X86Inst, u64)>,
    rel: SpecRelState,
    steps: nat,
) -> Option<SpecRelState>
    decreases steps,
{
    if steps == 0 {
        Some(rel)
    } else {
        match fetch(rel.rip) {
            None => None,
            Some((inst, inst_len)) => match spec_step_inst_ct(inst, inst_len, rel) {
                None => None,
                Some(rel_next) => spec_run_ct_trace(fetch, rel_next, (steps - 1) as nat),
            },
        }
    }
}

/// Multi-step concrete `x86_64` execution collecting the complete side-channel leakage trace `Seq<SpecObs>`.
pub open spec fn spec_run_concrete_trace(
    fetch: spec_fn(u64) -> Option<(X86Inst, u64)>,
    s: SpecConcreteState,
    steps: nat,
) -> Option<(SpecConcreteState, Seq<SpecObs>)>
    decreases steps,
{
    if steps == 0 {
        Some((s, Seq::empty()))
    } else {
        match fetch(s.rip) {
            None => None,
            Some((inst, inst_len)) => match eval_inst_spec(inst, inst_len, s) {
                None => None,
                Some((s_next, obs)) => match spec_run_concrete_trace(fetch, s_next, (steps - 1) as nat) {
                    None => None,
                    Some((s_fin, rest_obs)) => Some((s_fin, seq![obs].add(rest_obs))),
                },
            },
        }
    }
}

/// **Whole-Trace `x86_64` Machine-Code Constant-Time Non-Interference Theorem:**
///
/// If the relational constant-time verifier `spec_run_ct_trace` accepts `steps` instructions
/// from `rel_init` yielding `rel_final`, then for **any** two concrete `x86_64` machine states
/// `s1, s2` agreeing on public inputs (`rel_matches(rel_init, env1, s1)` and `rel_matches(rel_init, env2, s2)`):
/// 1. Both concrete `x86_64` executions run all `steps` instructions without faulting or trapping,
/// 2. **Their complete sequences of side-channel observations are bit-for-bit identical (`trace1 == trace2`)**, and
/// 3. Their final architectural states satisfy `rel_matches(rel_final, ...)`.
pub proof fn lemma_trace_ct_noninterference(
    fetch: spec_fn(u64) -> Option<(X86Inst, u64)>,
    rel_init: SpecRelState,
    rel_final: SpecRelState,
    env1: Seq<u8>,
    env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    steps: nat,
)
    requires
        rel_matches(rel_init, env1, s1),
        rel_matches(rel_init, env2, s2),
        spec_run_ct_trace(fetch, rel_init, steps) == Some(rel_final),
    ensures
        spec_run_concrete_trace(fetch, s1, steps).is_some(),
        spec_run_concrete_trace(fetch, s2, steps).is_some(),
        ({
            let (s1_fin, trace1) = spec_run_concrete_trace(fetch, s1, steps).unwrap();
            let (s2_fin, trace2) = spec_run_concrete_trace(fetch, s2, steps).unwrap();
            trace1 == trace2
                && trace1.len() == steps
                && s1_fin.rip == s2_fin.rip
                && rel_matches(rel_final, env1, s1_fin)
                && rel_matches(rel_final, env2, s2_fin)
        }),
    decreases steps,
{
    if steps > 0 {
        let (inst, inst_len) = fetch(rel_init.rip).unwrap();
        let rel_next = spec_step_inst_ct(inst, inst_len, rel_init).unwrap();
        lemma_step_ct_noninterference(inst, inst_len, rel_init, rel_next, env1, env2, s1, s2);
        let (s1_next, obs1) = eval_inst_spec(inst, inst_len, s1).unwrap();
        let (s2_next, obs2) = eval_inst_spec(inst, inst_len, s2).unwrap();
        assert(obs1 == obs2);
        lemma_trace_ct_noninterference(fetch, rel_next, rel_final, env1, env2, s1_next, s2_next, (steps - 1) as nat);
    }
}

// ============================================================================
// Verus-Verified Concrete `x86_64` Instruction Evaluator (`eval_inst_ext_exec`)
// ============================================================================

/// Executable mirror of [`ExtStepInput`] for a single concrete instruction step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExtStepInputExec {
    pub port_in_val: u32,
    pub cpuid_out: (u32, u32, u32, u32),
    pub rdtsc_val: u64,
    pub rng_ok: bool,
    pub irq_deliver: bool,
    pub undef_flags: ArchFlags,
    pub undef_val: u64,
}

impl ExtStepInputExec {
    pub open spec fn spec_view(&self) -> ExtStepInput {
        ExtStepInput {
            port_in_val: self.port_in_val,
            cpuid_out: self.cpuid_out,
            rdtsc_val: self.rdtsc_val,
            rng_ok: self.rng_ok,
            irq_deliver: self.irq_deliver,
            dma_writes: Seq::empty(),
            undef_flags: self.undef_flags,
            undef_val: self.undef_val,
        }
    }

    pub fn default_exec() -> (e: Self)
        ensures
            e.spec_view() == spec_default_ext_input(),
    {
        ExtStepInputExec {
            port_in_val: 0,
            cpuid_out: (0, 0, 0, 0),
            rdtsc_val: 0,
            rng_ok: true,
            irq_deliver: false,
            undef_flags: ArchFlags {
                cf: false,
                pf: false,
                af: false,
                zf: false,
                sf: false,
                of: false,
                df: false,
            },
            undef_val: 0,
        }
    }
}

/// Concrete executable `x86_64` machine state backed by a single flat memory window
/// `[mem_base, mem_base + mem.len())` with byte permissions (`0` = unmapped, `1` = RO,
/// `3` = RW; non-sink, non-DMA) and a slice-backed hardware RNG tape.
pub struct ConcreteExecState<'a> {
    pub regs: [u8; 128],
    pub ymm: [u8; 512],
    pub flags: ArchFlags,
    pub if_flag: bool,
    pub rip: u64,
    pub irq_handler_rip: u64,
    pub mem_base: u64,
    pub mem: &'a mut [u8],
    pub mem_perm: &'a [u8],
    pub rng_tape: &'a [u64],
    pub rng_pos: usize,
}

pub open spec fn spec_flat_mem_map(mem_base: u64, mem: Seq<u8>) -> Map<u64, u8> {
    Map::new(
        spec_all_u64_set(),
        |a: u64| if mem_base <= a && (a as int) < (mem_base as int) + (mem.len() as int) {
            mem[(a - mem_base) as int]
        } else {
            0u8
        },
    )
}

pub open spec fn spec_flat_perm_map(mem_base: u64, mem_perm: Seq<u8>, need_write: bool) -> Map<u64, bool> {
    Map::new(
        spec_all_u64_set(),
        |a: u64| if mem_base <= a && (a as int) < (mem_base as int) + (mem_perm.len() as int) {
            let p = mem_perm[(a - mem_base) as int];
            if need_write { p == 3u8 } else { p == 1u8 || p == 3u8 }
        } else {
            false
        },
    )
}

pub open spec fn spec_flat_false_map() -> Map<u64, bool> {
    Map::new(spec_all_u64_set(), |_a: u64| false)
}

pub open spec fn spec_flat_rng_map(rng_tape: Seq<u64>) -> Map<nat, u64> {
    Map::new(
        Seq::new(rng_tape.len(), |i: int| i as nat).to_set(),
        |i: nat| if i < rng_tape.len() { rng_tape[i as int] } else { 0u64 },
    )
}

impl<'a> ConcreteExecState<'a> {
    pub open spec fn spec_mem_in_bounds(&self, a: u64) -> bool {
        self.mem_base <= a && (a as int) < (self.mem_base as int) + (self.mem@.len() as int)
    }

    pub open spec fn wf(&self) -> bool {
        self.mem@.len() == self.mem_perm@.len()
            && self.mem@.len() <= 0x4000_0000
            && (self.mem_base as int) + (self.mem@.len() as int) <= (u64::MAX as int)
            && self.rng_pos <= self.rng_tape@.len()
            && (forall|i: int| 0 <= i < self.mem_perm@.len() ==> (
                #[trigger] self.mem_perm@[i] == 0u8
                || self.mem_perm@[i] == 1u8
                || self.mem_perm@[i] == 3u8
            ))
    }

    pub open spec fn spec_mem_map(&self) -> Map<u64, u8> {
        spec_flat_mem_map(self.mem_base, self.mem@)
    }

    pub open spec fn spec_perm_map(&self, need_write: bool) -> Map<u64, bool> {
        spec_flat_perm_map(self.mem_base, self.mem_perm@, need_write)
    }

    pub open spec fn spec_view(&self) -> SpecConcreteState {
        SpecConcreteState {
            regs: self.regs@,
            ymm: self.ymm@,
            flags: self.flags,
            if_flag: self.if_flag,
            rip: self.rip,
            irq_handler_rip: self.irq_handler_rip,
            mem_readable: spec_flat_perm_map(self.mem_base, self.mem_perm@, false),
            mem_writable: spec_flat_perm_map(self.mem_base, self.mem_perm@, true),
            mem_sink: spec_flat_false_map(),
            mem_dma: spec_flat_false_map(),
            mem: spec_flat_mem_map(self.mem_base, self.mem@),
            rng_tape: spec_flat_rng_map(self.rng_tape@),
            rng_pos: self.rng_pos as nat,
        }
    }

    pub fn check_wf(&self) -> (ok: bool)
        ensures
            ok == self.wf(),
    {
        if self.mem.len() != self.mem_perm.len()
            || self.mem.len() > 0x4000_0000
            || self.rng_pos > self.rng_tape.len()
        {
            return false;
        }
        let mlen = self.mem.len() as u64;
        if self.mem_base > u64::MAX - mlen {
            return false;
        }
        let mut i: usize = 0;
        while i < self.mem_perm.len()
            invariant
                0 <= i <= self.mem_perm@.len(),
                forall|j: int| 0 <= j < i ==> (
                    #[trigger] self.mem_perm@[j] == 0u8
                    || self.mem_perm@[j] == 1u8
                    || self.mem_perm@[j] == 3u8
                ),
            decreases self.mem_perm@.len() - i,
        {
            let p = self.mem_perm[i];
            if p != 0 && p != 1 && p != 3 {
                return false;
            }
            i += 1;
        }
        true
    }
}

fn obs_base_exec(rip: u64, next_rip: u64) -> (obs: SpecObs)
    ensures
        obs == spec_obs_base(rip, next_rip),
{
    SpecObs {
        rip,
        next_rip,
        mem_read: None,
        mem_write: None,
        dyn_shift: None,
        var_time_operands: None,
        rep_active: None,
        port_io: None,
        sink_write: None,
    }
}

proof fn lemma_flat_false_map_at(a: u64)
    ensures
        spec_flat_false_map()[a] == false,
{
    lemma_all_u64_set_contains(a);
}

proof fn lemma_flat_mem_map_at(mem_base: u64, mem: Seq<u8>, a: u64)
    ensures
        spec_flat_mem_map(mem_base, mem)[a] == (
            if mem_base <= a && (a as int) < (mem_base as int) + (mem.len() as int) {
                mem[(a - mem_base) as int]
            } else {
                0u8
            }
        ),
{
    lemma_all_u64_set_contains(a);
}

proof fn lemma_flat_perm_map_at(mem_base: u64, mem_perm: Seq<u8>, need_write: bool, a: u64)
    ensures
        spec_flat_perm_map(mem_base, mem_perm, need_write)[a] == (
            if mem_base <= a && (a as int) < (mem_base as int) + (mem_perm.len() as int) {
                let p = mem_perm[(a - mem_base) as int];
                if need_write { p == 3u8 } else { p == 1u8 || p == 3u8 }
            } else {
                false
            }
        ),
{
    lemma_all_u64_set_contains(a);
}

proof fn lemma_attach_sink_false_map(
    post_mem: Map<u64, u8>,
    obs: SpecObs,
)
    requires
        obs.sink_write.is_none(),
    ensures
        spec_attach_sink_obs_concrete(spec_flat_false_map(), post_mem, obs) == obs,
{
    reveal(spec_sink_write_obs);
    if let Some((ea, len)) = obs.mem_write {
        if let Some(w) = spec_width_from_u8_obs(len) {
            lemma_flat_false_map_at(ea);
            let a1 = #[verifier::truncate] ((ea + 1) as u64);
            let a2 = #[verifier::truncate] ((ea + 2) as u64);
            let a3 = #[verifier::truncate] ((ea + 3) as u64);
            let a4 = #[verifier::truncate] ((ea + 4) as u64);
            let a5 = #[verifier::truncate] ((ea + 5) as u64);
            let a6 = #[verifier::truncate] ((ea + 6) as u64);
            let a7 = #[verifier::truncate] ((ea + 7) as u64);
            lemma_flat_false_map_at(a1);
            lemma_flat_false_map_at(a2);
            lemma_flat_false_map_at(a3);
            lemma_flat_false_map_at(a4);
            lemma_flat_false_map_at(a5);
            lemma_flat_false_map_at(a6);
            lemma_flat_false_map_at(a7);
            assert(spec_sink_write_obs(spec_flat_false_map(), ea, w, spec_post_mem_word_concrete(post_mem, ea, w)).is_none()) by {
                let m = spec_flat_false_map();
                assert(!m[ea] && !m[a1] && !m[a2] && !m[a3] && !m[a4] && !m[a5] && !m[a6] && !m[a7]);
                assert((0u8 | 0u8 | 0u8 | 0u8 | 0u8 | 0u8 | 0u8 | 0u8) == 0u8) by (bit_vector);
            };
        }
    }
}

#[verifier::rlimit(35)]
proof fn lemma_raw_obs_no_sink(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    s_post: SpecConcreteState,
    obs: SpecObs,
)
    requires
        !matches!(inst, X86Inst::Simd(_)),
        eval_inst_raw_spec_or_ext(inst, inst_len, ext, s) == Some((s_post, obs)),
    ensures
        obs.sink_write.is_none(),
{
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            reveal(eval_inst_raw_spec);
            reveal(eval_mov_basic_spec);
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            reveal(eval_inst_raw_spec);
            reveal(eval_sext_lea_spec);
        }
        X86Inst::AluBin { .. } => {
            reveal(eval_alu_bin_spec);
        }
        X86Inst::AluUnary { .. } => {
            reveal(eval_inst_raw_spec);
            reveal(eval_alu_unary_spec);
        }
        X86Inst::Shift { .. } => {
            reveal(eval_shift_spec);
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            reveal(eval_dshift_bt_spec);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            reveal(eval_mul_div_spec);
        }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
            reveal(eval_inst_raw_spec);
            reveal(eval_bmi2_adx_spec);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            reveal(eval_inst_raw_spec);
            reveal(eval_misc_cond_spec);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            reveal(eval_inst_raw_spec);
            reveal(eval_stack_branch_spec);
        }
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            reveal(eval_inst_raw_spec);
            reveal(eval_rep_spec);
        }
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } => {
            reveal(eval_port_io_spec);
        }
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => {
            reveal(eval_hw_rng_spec);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(eval_inst_raw_spec);
            reveal(eval_rmw_spec);
        }
        X86Inst::Cpuid | X86Inst::Rdtsc => {
            reveal(eval_cpuid_rdtsc_spec);
        }
        X86Inst::Hlt | X86Inst::Iretq => {
            reveal(eval_hlt_iret_spec);
        }
        X86Inst::Ud2 | X86Inst::Simd(_) => {
            reveal(eval_inst_raw_spec);
        }
    }
}

spec fn eval_inst_raw_spec_or_ext(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    match inst {
        X86Inst::AluBin { .. } => eval_alu_bin_spec(inst, inst_len, ext, s),
        X86Inst::Shift { .. } => eval_shift_spec(inst, inst_len, ext, s),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => eval_dshift_bt_spec(inst, inst_len, ext, s),
        X86Inst::Mul { .. } | X86Inst::Div { .. } => eval_mul_div_spec(inst, inst_len, ext, s),
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } => eval_port_io_spec(inst, inst_len, ext, s),
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => eval_hw_rng_spec(inst, inst_len, ext, s),
        X86Inst::Cpuid | X86Inst::Rdtsc => eval_cpuid_rdtsc_spec(inst, inst_len, ext, s),
        X86Inst::Hlt | X86Inst::Iretq => eval_hlt_iret_spec(inst, inst_len, ext, s),
        _ => eval_inst_raw_spec(inst, inst_len, s),
    }
}

pub fn read_reg_concrete_exec(regs: &[u8; 128], reg: u8, w: Width, has_rex: bool) -> (val: u64)
    requires
        reg < 16u8,
    ensures
        val == spec_read_reg_concrete(regs@, reg, w, has_rex),
{
    proof { reveal(spec_read_reg_concrete); }
    let i0 = reg_byte_index_exec(reg, w, has_rex, 0);
    let nb = width_u8_exec(w);
    let base = (reg as usize) * 8;
    let b0 = regs[i0];
    let b1 = if nb >= 2 { regs[base + 1] } else { 0u8 };
    let b2 = if nb >= 4 { regs[base + 2] } else { 0u8 };
    let b3 = if nb >= 4 { regs[base + 3] } else { 0u8 };
    let b4 = if nb >= 8 { regs[base + 4] } else { 0u8 };
    let b5 = if nb >= 8 { regs[base + 5] } else { 0u8 };
    let b6 = if nb >= 8 { regs[base + 6] } else { 0u8 };
    let b7 = if nb >= 8 { regs[base + 7] } else { 0u8 };
    pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)
}

pub fn write_reg_concrete_exec(regs: &mut [u8; 128], reg: u8, w: Width, has_rex: bool, val: u64)
    requires
        reg < 16u8,
    ensures
        final(regs)@ == spec_write_reg_concrete(old(regs)@, reg, w, has_rex, val),
{
    proof { reveal(spec_write_reg_concrete); }
    let base = (reg as usize) * 8;
    match w {
        Width::W8 => {
            let i0 = reg_byte_index_exec(reg, Width::W8, has_rex, 0);
            regs[i0] = extract_byte(val, 0);
        }
        Width::W16 => {
            regs[base] = extract_byte(val, 0);
            regs[base + 1] = extract_byte(val, 1);
        }
        Width::W32 => {
            regs[base] = extract_byte(val, 0);
            regs[base + 1] = extract_byte(val, 1);
            regs[base + 2] = extract_byte(val, 2);
            regs[base + 3] = extract_byte(val, 3);
            regs[base + 4] = 0u8;
            regs[base + 5] = 0u8;
            regs[base + 6] = 0u8;
            regs[base + 7] = 0u8;
        }
        Width::W64 => {
            regs[base] = extract_byte(val, 0);
            regs[base + 1] = extract_byte(val, 1);
            regs[base + 2] = extract_byte(val, 2);
            regs[base + 3] = extract_byte(val, 3);
            regs[base + 4] = extract_byte(val, 4);
            regs[base + 5] = extract_byte(val, 5);
            regs[base + 6] = extract_byte(val, 6);
            regs[base + 7] = extract_byte(val, 7);
        }
    }
}

fn eval_cond_exec(f: ArchFlags, cc: u8) -> (b: bool)
    ensures
        b == spec_eval_cond(f, cc),
{
    let low = cc & 0xfu8;
    if low == 0x0 {
        f.of
    } else if low == 0x1 {
        !f.of
    } else if low == 0x2 {
        f.cf
    } else if low == 0x3 {
        !f.cf
    } else if low == 0x4 {
        f.zf
    } else if low == 0x5 {
        !f.zf
    } else if low == 0x6 {
        f.cf || f.zf
    } else if low == 0x7 {
        !f.cf && !f.zf
    } else if low == 0x8 {
        f.sf
    } else if low == 0x9 {
        !f.sf
    } else if low == 0xa {
        f.pf
    } else if low == 0xb {
        !f.pf
    } else if low == 0xc {
        f.sf != f.of
    } else if low == 0xd {
        f.sf == f.of
    } else if low == 0xe {
        f.zf || (f.sf != f.of)
    } else {
        !f.zf && (f.sf == f.of)
    }
}

fn bswap_concrete_exec(w: Width, v: u64) -> (out: u64)
    ensures
        out == spec_bswap_concrete(w, v),
{
    match w {
        Width::W32 => pack_u64(
            extract_byte(v, 3),
            extract_byte(v, 2),
            extract_byte(v, 1),
            extract_byte(v, 0),
            0, 0, 0, 0,
        ),
        _ => pack_u64(
            extract_byte(v, 7),
            extract_byte(v, 6),
            extract_byte(v, 5),
            extract_byte(v, 4),
            extract_byte(v, 3),
            extract_byte(v, 2),
            extract_byte(v, 1),
            extract_byte(v, 0),
        ),
    }
}

fn pack_rflags_exec(f: ArchFlags, if_flag: bool) -> (rf: u64)
    ensures
        rf == spec_pack_rflags(f, if_flag),
{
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

fn unpack_rflags_exec(rflags: u64) -> (out: (ArchFlags, bool))
    ensures
        out == spec_unpack_rflags(rflags),
{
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

fn check_perm_range_concrete(
    mem_base: u64,
    mem_perm: &[u8],
    addr: u64,
    nb: usize,
    need_write: bool,
) -> (ok: bool)
    requires
        mem_perm@.len() <= 0x4000_0000,
        (mem_base as int) + (mem_perm@.len() as int) <= (u64::MAX as int),
        nb == 1 || nb == 2 || nb == 4 || nb == 8,
    ensures
        ok <==> (
            (addr as int) + (nb as int) <= (u64::MAX as int) + 1
            && addr >= mem_base
            && (addr - mem_base) + (nb as int) <= mem_perm@.len()
            && (forall|k: int| 0 <= k < (nb as int) ==> {
                let p = #[trigger] mem_perm@[(addr - mem_base) + k];
                if need_write { p == 3u8 } else { p == 1u8 || p == 3u8 }
            })
        ),
{
    if addr < mem_base {
        return false;
    }
    let off = addr - mem_base;
    let mlen = mem_perm.len() as u64;
    if off > mlen || (nb as u64) > mlen - off {
        return false;
    }
    let off_u = off as usize;
    let mut k: usize = 0;
    while k < nb
        invariant
            0 <= k <= nb,
            nb == 1 || nb == 2 || nb == 4 || nb == 8,
            off_u as int == (addr - mem_base) as int,
            (off_u as int) + (nb as int) <= mem_perm@.len(),
            mem_perm@.len() <= 0x4000_0000,
            forall|j: int| 0 <= j < k ==> {
                let p = #[trigger] mem_perm@[(addr - mem_base) + j];
                if need_write { p == 3u8 } else { p == 1u8 || p == 3u8 }
            },
        decreases nb - k,
    {
        let p = mem_perm[off_u + k];
        if need_write {
            if p != 3u8 {
                return false;
            }
        } else {
            if p != 1u8 && p != 3u8 {
                return false;
            }
        }
        k += 1;
    }
    true
}

fn read_mem_concrete_exec<'a>(
    s: &ConcreteExecState<'a>,
    addr: u64,
    w: Width,
) -> (res: Option<u64>)
    requires
        s.wf(),
    ensures
        res == spec_read_mem_concrete(s.spec_view(), addr, w),
{
    proof { reveal(spec_read_mem_concrete); }
    let nb = width_u8_exec(w) as usize;
    let ok = check_perm_range_concrete(s.mem_base, s.mem_perm, addr, nb, false);
    if !ok {
        assert(!spec_mem_range_ok(s.spec_view().mem_readable, addr, w)) by {
            if spec_mem_range_ok(s.spec_view().mem_readable, addr, w) {
                let a0 = (addr + 0int) as u64;
                assert(s.spec_view().mem_readable[a0]);
                lemma_flat_perm_map_at(s.mem_base, s.mem_perm@, false, a0);
                let al = (addr + (nb as int - 1int)) as u64;
                assert(s.spec_view().mem_readable[al]);
                lemma_flat_perm_map_at(s.mem_base, s.mem_perm@, false, al);
                assert(addr >= s.mem_base);
                assert((addr - s.mem_base) + (nb as int) <= s.mem_perm@.len());
                assert forall|k: int| 0 <= k < nb as int implies ({
                    let p = #[trigger] s.mem_perm@[(addr - s.mem_base) + k];
                    p == 1u8 || p == 3u8
                }) by {
                    let ak = (addr + k) as u64;
                    assert(s.spec_view().mem_readable[ak]);
                    lemma_flat_perm_map_at(s.mem_base, s.mem_perm@, false, ak);
                    assert((ak - s.mem_base) as int == (addr - s.mem_base) + k);
                }
            }
        };
        return None;
    }
    assert(spec_mem_range_ok(s.spec_view().mem_readable, addr, w)) by {
        assert forall|k: int| 0 <= k < w.spec_bytes() implies #[trigger] s.spec_view().mem_readable[(addr + k) as u64] by {
            let ak = (addr + k) as u64;
            lemma_flat_perm_map_at(s.mem_base, s.mem_perm@, false, ak);
            assert((ak - s.mem_base) as int == (addr - s.mem_base) + k);
            let p = s.mem_perm@[(addr - s.mem_base) + k];
            assert(p == 1u8 || p == 3u8);
        }
    };
    let off = (addr - s.mem_base) as usize;
    proof {
        lemma_flat_mem_map_at(s.mem_base, s.mem@, addr);
        if nb >= 2 { lemma_flat_mem_map_at(s.mem_base, s.mem@, (addr + 1) as u64); }
        if nb >= 4 {
            lemma_flat_mem_map_at(s.mem_base, s.mem@, (addr + 2) as u64);
            lemma_flat_mem_map_at(s.mem_base, s.mem@, (addr + 3) as u64);
        }
        if nb >= 8 {
            lemma_flat_mem_map_at(s.mem_base, s.mem@, (addr + 4) as u64);
            lemma_flat_mem_map_at(s.mem_base, s.mem@, (addr + 5) as u64);
            lemma_flat_mem_map_at(s.mem_base, s.mem@, (addr + 6) as u64);
            lemma_flat_mem_map_at(s.mem_base, s.mem@, (addr + 7) as u64);
        }
    }
    let b0 = s.mem[off];
    let b1 = if nb >= 2 { s.mem[off + 1] } else { 0u8 };
    let b2 = if nb >= 4 { s.mem[off + 2] } else { 0u8 };
    let b3 = if nb >= 4 { s.mem[off + 3] } else { 0u8 };
    let b4 = if nb >= 8 { s.mem[off + 4] } else { 0u8 };
    let b5 = if nb >= 8 { s.mem[off + 5] } else { 0u8 };
    let b6 = if nb >= 8 { s.mem[off + 6] } else { 0u8 };
    let b7 = if nb >= 8 { s.mem[off + 7] } else { 0u8 };
    Some(pack_u64(b0, b1, b2, b3, b4, b5, b6, b7))
}

proof fn lemma_flat_mem_map_update(mem_base: u64, mem: Seq<u8>, addr: u64, b: u8)
    requires
        mem.len() <= 0x4000_0000,
        (mem_base as int) + (mem.len() as int) <= (u64::MAX as int),
        mem_base <= addr,
        (addr - mem_base) < mem.len(),
    ensures
        spec_flat_mem_map(mem_base, mem.update((addr - mem_base) as int, b))
            == spec_flat_mem_map(mem_base, mem).insert(addr, b),
{
    let lhs = spec_flat_mem_map(mem_base, mem.update((addr - mem_base) as int, b));
    let rhs = spec_flat_mem_map(mem_base, mem).insert(addr, b);
    assert(lhs.dom() =~= rhs.dom()) by {
        assert forall|a: u64| #[trigger] lhs.dom().contains(a) <==> #[trigger] rhs.dom().contains(a) by {
            lemma_all_u64_set_contains(a);
            lemma_all_u64_set_contains(addr);
        }
    };
    assert(lhs =~= rhs) by {
        assert forall|a: u64| #[trigger] lhs.dom().contains(a) implies lhs[a] == rhs[a] by {
            lemma_flat_mem_map_at(mem_base, mem.update((addr - mem_base) as int, b), a);
            lemma_flat_mem_map_at(mem_base, mem, a);
        }
    };
}

#[verifier::rlimit(35)]
fn write_mem_concrete_exec<'a>(
    s: &mut ConcreteExecState<'a>,
    addr: u64,
    w: Width,
    val: u64,
) -> (ok: bool)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        final(s).regs == old(s).regs,
        final(s).ymm == old(s).ymm,
        final(s).flags == old(s).flags,
        final(s).if_flag == old(s).if_flag,
        final(s).rip == old(s).rip,
        final(s).irq_handler_rip == old(s).irq_handler_rip,
        final(s).mem_base == old(s).mem_base,
        final(s).mem_perm == old(s).mem_perm,
        final(s).rng_tape == old(s).rng_tape,
        final(s).rng_pos == old(s).rng_pos,
        ok ==> (
            spec_write_mem_concrete(old(s).spec_view(), addr, w, val) == Some(final(s).spec_view().mem)
            && final(s).spec_view() == SpecConcreteState { mem: final(s).spec_view().mem, ..old(s).spec_view() }
        ),
        !ok ==> (
            spec_write_mem_concrete(old(s).spec_view(), addr, w, val).is_none()
            && final(s).spec_view() == old(s).spec_view()
        ),
{
    proof { reveal(spec_write_mem_concrete); }
    let nb = width_u8_exec(w) as usize;
    let can_w = check_perm_range_concrete(s.mem_base, s.mem_perm, addr, nb, true);
    if !can_w {
        assert(!spec_mem_range_ok(s.spec_view().mem_writable, addr, w)) by {
            if spec_mem_range_ok(s.spec_view().mem_writable, addr, w) {
                let a0 = (addr + 0int) as u64;
                assert(s.spec_view().mem_writable[a0]);
                lemma_flat_perm_map_at(s.mem_base, s.mem_perm@, true, a0);
                let al = (addr + (nb as int - 1int)) as u64;
                assert(s.spec_view().mem_writable[al]);
                lemma_flat_perm_map_at(s.mem_base, s.mem_perm@, true, al);
                assert(addr >= s.mem_base);
                assert((addr - s.mem_base) + (nb as int) <= s.mem_perm@.len());
                assert forall|k: int| 0 <= k < nb as int implies
                    #[trigger] s.mem_perm@[(addr - s.mem_base) + k] == 3u8
                by {
                    let ak = (addr + k) as u64;
                    assert(s.spec_view().mem_writable[ak]);
                    lemma_flat_perm_map_at(s.mem_base, s.mem_perm@, true, ak);
                    assert((ak - s.mem_base) as int == (addr - s.mem_base) + k);
                }
            }
        };
        return false;
    }
    assert(spec_mem_range_ok(old(s).spec_view().mem_writable, addr, w)) by {
        assert forall|k: int| 0 <= k < w.spec_bytes() implies #[trigger] old(s).spec_view().mem_writable[(addr + k) as u64] by {
            let ak = (addr + k) as u64;
            lemma_flat_perm_map_at(old(s).mem_base, old(s).mem_perm@, true, ak);
            assert((ak - old(s).mem_base) as int == (addr - old(s).mem_base) + k);
            assert(old(s).mem_perm@[(addr - old(s).mem_base) + k] == 3u8);
        }
    };
    let off = (addr - s.mem_base) as usize;
    let ghost m0 = s.mem@;
    match w {
        Width::W8 => {
            s.mem[off] = extract_byte(val, 0);
            proof {
                lemma_flat_mem_map_update(s.mem_base, m0, addr, spec_extract_byte(val, 0));
            }
        }
        Width::W16 => {
            s.mem[off] = extract_byte(val, 0);
            let ghost m1 = s.mem@;
            s.mem[off + 1] = extract_byte(val, 1);
            proof {
                lemma_flat_mem_map_update(s.mem_base, m0, addr, spec_extract_byte(val, 0));
                lemma_flat_mem_map_update(s.mem_base, m1, (addr + 1) as u64, spec_extract_byte(val, 1));
            }
        }
        Width::W32 => {
            s.mem[off] = extract_byte(val, 0);
            let ghost m1 = s.mem@;
            s.mem[off + 1] = extract_byte(val, 1);
            let ghost m2 = s.mem@;
            s.mem[off + 2] = extract_byte(val, 2);
            let ghost m3 = s.mem@;
            s.mem[off + 3] = extract_byte(val, 3);
            proof {
                lemma_flat_mem_map_update(s.mem_base, m0, addr, spec_extract_byte(val, 0));
                lemma_flat_mem_map_update(s.mem_base, m1, (addr + 1) as u64, spec_extract_byte(val, 1));
                lemma_flat_mem_map_update(s.mem_base, m2, (addr + 2) as u64, spec_extract_byte(val, 2));
                lemma_flat_mem_map_update(s.mem_base, m3, (addr + 3) as u64, spec_extract_byte(val, 3));
            }
        }
        Width::W64 => {
            s.mem[off] = extract_byte(val, 0);
            let ghost m1 = s.mem@;
            s.mem[off + 1] = extract_byte(val, 1);
            let ghost m2 = s.mem@;
            s.mem[off + 2] = extract_byte(val, 2);
            let ghost m3 = s.mem@;
            s.mem[off + 3] = extract_byte(val, 3);
            let ghost m4 = s.mem@;
            s.mem[off + 4] = extract_byte(val, 4);
            let ghost m5 = s.mem@;
            s.mem[off + 5] = extract_byte(val, 5);
            let ghost m6 = s.mem@;
            s.mem[off + 6] = extract_byte(val, 6);
            let ghost m7 = s.mem@;
            s.mem[off + 7] = extract_byte(val, 7);
            proof {
                lemma_flat_mem_map_update(s.mem_base, m0, addr, spec_extract_byte(val, 0));
                lemma_flat_mem_map_update(s.mem_base, m1, (addr + 1) as u64, spec_extract_byte(val, 1));
                lemma_flat_mem_map_update(s.mem_base, m2, (addr + 2) as u64, spec_extract_byte(val, 2));
                lemma_flat_mem_map_update(s.mem_base, m3, (addr + 3) as u64, spec_extract_byte(val, 3));
                lemma_flat_mem_map_update(s.mem_base, m4, (addr + 4) as u64, spec_extract_byte(val, 4));
                lemma_flat_mem_map_update(s.mem_base, m5, (addr + 5) as u64, spec_extract_byte(val, 5));
                lemma_flat_mem_map_update(s.mem_base, m6, (addr + 6) as u64, spec_extract_byte(val, 6));
                lemma_flat_mem_map_update(s.mem_base, m7, (addr + 7) as u64, spec_extract_byte(val, 7));
            }
        }
    }
    assert(s.spec_view().mem == spec_write_mem_concrete(old(s).spec_view(), addr, w, val).unwrap());
    assert(s.spec_view() == SpecConcreteState { mem: s.spec_view().mem, ..old(s).spec_view() });
    true
}

fn eval_addr_concrete_exec<'a>(
    s: &ConcreteExecState<'a>,
    addr: MemAddr,
    next_rip: u64,
) -> (ea: Option<u64>)
    ensures
        ea == spec_eval_addr_concrete(s.spec_view(), addr, next_rip),
{
    let disp_u64 = addr.disp as u64;
    if addr.rip_rel {
        Some(next_rip.wrapping_add(disp_u64))
    } else {
        let bv = match addr.base {
            None => 0u64,
            Some(b) => {
                if b >= 16u8 {
                    return None;
                }
                read_reg_concrete_exec(&s.regs, b, Width::W64, true)
            }
        };
        let iv = match addr.index {
            None => 0u64,
            Some((ix, sc)) => {
                if ix >= 16u8 || (sc != 1u8 && sc != 2u8 && sc != 4u8 && sc != 8u8) {
                    return None;
                }
                read_reg_concrete_exec(&s.regs, ix, Width::W64, true).wrapping_mul(sc as u64)
            }
        };
        Some(bv.wrapping_add(iv).wrapping_add(disp_u64))
    }
}

fn resolve_rm_concrete_exec<'a>(
    s: &ConcreteExecState<'a>,
    rm: RegOrMem,
    w: Width,
    next_rip: u64,
) -> (res: Option<(DstLoc, Option<(u64, u8)>)>)
    ensures
        res == spec_resolve_rm_concrete(s.spec_view(), rm, w, next_rip),
{
    proof { reveal(spec_resolve_rm_concrete); }
    match rm {
        RegOrMem::Reg(r) => {
            if r < 16u8 {
                Some((DstLoc::RegLoc(r), None))
            } else {
                None
            }
        }
        RegOrMem::Mem(addr) => match eval_addr_concrete_exec(s, addr, next_rip) {
            Some(ea) => Some((DstLoc::MemLoc(ea), Some((ea, width_u8_exec(w))))),
            None => None,
        },
    }
}

fn read_loc_concrete_exec<'a>(
    s: &ConcreteExecState<'a>,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
) -> (res: Option<u64>)
    requires
        s.wf(),
        match loc { DstLoc::RegLoc(r) => r < 16u8, DstLoc::MemLoc(_) => true },
    ensures
        res == spec_read_loc_concrete(s.spec_view(), loc, w, has_rex),
{
    proof { reveal(spec_read_loc_concrete); }
    match loc {
        DstLoc::RegLoc(r) => Some(read_reg_concrete_exec(&s.regs, r, w, has_rex)),
        DstLoc::MemLoc(ea) => read_mem_concrete_exec(s, ea, w),
    }
}

fn read_operand_concrete_exec<'a>(
    s: &ConcreteExecState<'a>,
    op: Operand,
    w: Width,
    has_rex: bool,
    next_rip: u64,
) -> (res: Option<(u64, Option<(u64, u8)>)>)
    requires
        s.wf(),
    ensures
        res == spec_read_operand_concrete(s.spec_view(), op, w, has_rex, next_rip),
{
    proof { reveal(spec_read_operand_concrete); }
    match op {
        Operand::Reg(r) => {
            if r < 16u8 {
                Some((read_reg_concrete_exec(&s.regs, r, w, has_rex), None))
            } else {
                None
            }
        }
        Operand::Imm(v) => Some((v & width_mask(w), None)),
        Operand::Mem(addr) => match eval_addr_concrete_exec(s, addr, next_rip) {
            Some(ea) => match read_mem_concrete_exec(s, ea, w) {
                Some(v) => Some((v, Some((ea, width_u8_exec(w))))),
                None => None,
            },
            None => None,
        },
    }
}

fn write_loc_concrete_exec<'a>(
    s: &mut ConcreteExecState<'a>,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    val: u64,
    f_out: ArchFlags,
    next_rip: u64,
) -> (ok: bool)
    requires
        old(s).wf(),
        match loc { DstLoc::RegLoc(r) => r < 16u8, DstLoc::MemLoc(_) => true },
    ensures
        final(s).wf(),
        ok ==> spec_write_loc_concrete(old(s).spec_view(), loc, w, has_rex, val, f_out, next_rip) == Some(final(s).spec_view()),
        !ok ==> (
            spec_write_loc_concrete(old(s).spec_view(), loc, w, has_rex, val, f_out, next_rip).is_none()
            && final(s).spec_view() == old(s).spec_view()
        ),
{
    proof { reveal(spec_write_loc_concrete); }
    match loc {
        DstLoc::RegLoc(r) => {
            write_reg_concrete_exec(&mut s.regs, r, w, has_rex, val);
            s.flags = f_out;
            s.rip = next_rip;
            assert(s.spec_view() == spec_write_loc_concrete(old(s).spec_view(), loc, w, has_rex, val, f_out, next_rip).unwrap());
            true
        }
        DstLoc::MemLoc(ea) => {
            if write_mem_concrete_exec(s, ea, w, val) {
                s.flags = f_out;
                s.rip = next_rip;
                assert(s.spec_view() == spec_write_loc_concrete(old(s).spec_view(), loc, w, has_rex, val, f_out, next_rip).unwrap());
                true
            } else {
                false
            }
        }
    }
}

#[verifier::rlimit(25)]
fn eval_mov_basic_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_mov_basic_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_mov_basic_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_mov_basic_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Nop | X86Inst::Lfence => {
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Cld => {
            s.flags.df = false;
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Std => {
            s.flags.df = true;
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Cli => {
            s.if_flag = false;
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Sti => {
            s.if_flag = true;
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                return None;
            }
            let (loc, mw) = match resolve_rm_concrete_exec(s, dst, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let (val, mr) = match read_operand_concrete_exec(s, src_op, width, has_rex, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let f_keep = s.flags;
            if write_loc_concrete_exec(s, loc, width, has_rex, val, f_keep, fallthrough) {
                Some(SpecObs { mem_read: mr, mem_write: mw, ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                None
            }
        }
        X86Inst::Movzx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16u8 || width_u8_exec(src_width) >= width_u8_exec(dst_width) {
                return None;
            }
            let (loc, mr) = match resolve_rm_concrete_exec(s, src, src_width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let val = match read_loc_concrete_exec(s, loc, src_width, src_has_rex) {
                Some(v) => v,
                None => return None,
            };
            let zval = val & width_mask(src_width);
            write_reg_concrete_exec(&mut s.regs, dst_reg, dst_width, true, zval);
            s.rip = fallthrough;
            Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
        }
        _ => None,
    }
}

#[verifier::rlimit(25)]
fn eval_sext_lea_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_sext_lea_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_sext_lea_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_sext_lea_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Movsx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16u8 || width_u8_exec(src_width) >= width_u8_exec(dst_width) {
                return None;
            }
            let (loc, mr) = match resolve_rm_concrete_exec(s, src, src_width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let val = match read_loc_concrete_exec(s, loc, src_width, src_has_rex) {
                Some(v) => v,
                None => return None,
            };
            let sval = sign_extend_val(val, src_width, dst_width);
            write_reg_concrete_exec(&mut s.regs, dst_reg, dst_width, true, sval);
            s.rip = fallthrough;
            Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
        }
        X86Inst::Cdqe { width } => {
            let src_w = match width {
                Width::W16 => Width::W8,
                Width::W32 => Width::W16,
                Width::W64 => Width::W32,
                Width::W8 => return None,
            };
            let val = read_reg_concrete_exec(&s.regs, 0u8, src_w, true);
            let sval = sign_extend_val(val, src_w, width);
            write_reg_concrete_exec(&mut s.regs, 0u8, width, true, sval);
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Cqo { width } => {
            if matches!(width, Width::W8) {
                return None;
            }
            let val = read_reg_concrete_exec(&s.regs, 0u8, width, true);
            let neg = (val & width_sign_bit(width)) != 0u64;
            let fill = if neg { width_mask(width) } else { 0u64 };
            write_reg_concrete_exec(&mut s.regs, 2u8, width, true, fill);
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Lea { width, dst_reg, addr } => {
            if dst_reg >= 16u8 || (!matches!(width, Width::W32) && !matches!(width, Width::W64)) {
                return None;
            }
            let ea = match eval_addr_concrete_exec(s, addr, fallthrough) {
                Some(a) => a,
                None => return None,
            };
            write_reg_concrete_exec(&mut s.regs, dst_reg, width, true, ea & width_mask(width));
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        _ => None,
    }
}

#[verifier::rlimit(45)]
fn eval_alu_bin_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_alu_bin_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_alu_bin_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_alu_bin_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                return None;
            }
            let (loc, dst_mem) = match resolve_rm_concrete_exec(s, dst, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let (vb, src_mem) = match read_operand_concrete_exec(s, src_op, width, has_rex, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let va = match read_loc_concrete_exec(s, loc, width, has_rex) {
                Some(v) => v,
                None => return None,
            };
            let mr = if dst_mem.is_some() { dst_mem } else { src_mem };
            let is_cmp_test = matches!(bin_op, AluOp::Cmp | AluOp::Test);
            let is_logic = matches!(bin_op, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test);
            let mw = if is_cmp_test { None } else { dst_mem };
            let (res, f_raw) = compute_alu(bin_op, width, va, vb, s.flags.cf, s.flags.df);
            let f_out = if is_logic {
                ArchFlags { af: ext.undef_flags.af, ..f_raw }
            } else {
                f_raw
            };
            if is_cmp_test {
                s.flags = f_out;
                s.rip = fallthrough;
                Some(SpecObs { mem_read: mr, mem_write: None, ..obs_base_exec(curr_rip, fallthrough) })
            } else if write_loc_concrete_exec(s, loc, width, has_rex, res, f_out, fallthrough) {
                Some(SpecObs { mem_read: mr, mem_write: mw, ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                None
            }
        }
        _ => None,
    }
}

#[verifier::rlimit(25)]
fn eval_alu_unary_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_alu_unary_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_alu_unary_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_alu_unary_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluUnary { un_op, width, has_rex, dst } => {
            let (loc, dm) = match resolve_rm_concrete_exec(s, dst, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let va = match read_loc_concrete_exec(s, loc, width, has_rex) {
                Some(v) => v,
                None => return None,
            };
            let (res, f_out) = compute_unary(un_op, width, va, s.flags);
            if write_loc_concrete_exec(s, loc, width, has_rex, res, f_out, fallthrough) {
                Some(SpecObs { mem_read: dm, mem_write: dm, ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                None
            }
        }
        _ => None,
    }
}

#[verifier::rlimit(30)]
fn eval_shift_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_shift_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_shift_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_shift_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Shift { sh_op, width, has_rex, dst, count } => {
            let sm = shift_mask(width);
            let (raw_c, dyn_sh) = match count {
                ShiftCount::Imm(c) => (c, None),
                ShiftCount::Cl => {
                    let cl = (read_reg_concrete_exec(&s.regs, 1u8, Width::W8, true) & 0xffu64) as u8;
                    (cl, Some(cl & sm))
                }
            };
            let (loc, dm) = match resolve_rm_concrete_exec(s, dst, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let va = match read_loc_concrete_exec(s, loc, width, has_rex) {
                Some(v) => v,
                None => return None,
            };
            let (res, f_raw) = compute_shift(sh_op, width, va, raw_c, s.flags);
            let cnt = (raw_c & sm) as u64;
            let bits = width_bits(width);
            let f_out = if cnt == 0u64 {
                f_raw
            } else if matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror) {
                ArchFlags {
                    of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                    ..f_raw
                }
            } else {
                ArchFlags {
                    cf: if cnt > bits { ext.undef_flags.cf } else { f_raw.cf },
                    af: ext.undef_flags.af,
                    of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                    ..f_raw
                }
            };
            if write_loc_concrete_exec(s, loc, width, has_rex, res, f_out, fallthrough) {
                Some(SpecObs { mem_read: dm, mem_write: dm, dyn_shift: dyn_sh, ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                None
            }
        }
        _ => None,
    }
}

#[verifier::rlimit(35)]
fn eval_dshift_bt_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_dshift_bt_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_dshift_bt_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_dshift_bt_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::DoubleShift { left, width, dst, src_reg, count } => {
            if src_reg >= 16u8 || matches!(width, Width::W8) {
                return None;
            }
            let sm = shift_mask(width);
            let (raw_c, dyn_sh) = match count {
                ShiftCount::Imm(c) => (c, None),
                ShiftCount::Cl => {
                    let cl = (read_reg_concrete_exec(&s.regs, 1u8, Width::W8, true) & 0xffu64) as u8;
                    (cl, Some(cl & sm))
                }
            };
            let vs = read_reg_concrete_exec(&s.regs, src_reg, width, true);
            let (loc, dm) = match resolve_rm_concrete_exec(s, dst, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let vd = match read_loc_concrete_exec(s, loc, width, true) {
                Some(v) => v,
                None => return None,
            };
            let cnt = (raw_c & sm) as u64;
            let bits = width_bits(width);
            let (res, f_out) = if cnt == 0u64 {
                compute_double_shift(left, width, vd, vs, raw_c, s.flags)
            } else if cnt > bits {
                (
                    ext.undef_val & width_mask(width),
                    ArchFlags {
                        cf: ext.undef_flags.cf,
                        pf: ext.undef_flags.pf,
                        af: ext.undef_flags.af,
                        zf: ext.undef_flags.zf,
                        sf: ext.undef_flags.sf,
                        of: ext.undef_flags.of,
                        df: s.flags.df,
                    },
                )
            } else {
                let (r, f_raw) = compute_double_shift(left, width, vd, vs, raw_c, s.flags);
                (
                    r,
                    ArchFlags {
                        af: ext.undef_flags.af,
                        of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                        ..f_raw
                    },
                )
            };
            if write_loc_concrete_exec(s, loc, width, true, res, f_out, fallthrough) {
                Some(SpecObs { mem_read: dm, mem_write: dm, dyn_shift: dyn_sh, ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                None
            }
        }
        X86Inst::BitTest { set_bit, width, base, bit_off } => {
            if matches!(width, Width::W8) || (matches!(base, RegOrMem::Mem(_)) && !matches!(bit_off, Operand::Imm(_))) {
                return None;
            }
            let (loc, dm) = match resolve_rm_concrete_exec(s, base, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let (vb, bit_mem) = match read_operand_concrete_exec(s, bit_off, width, true, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            if bit_mem.is_some() {
                return None;
            }
            let va = match read_loc_concrete_exec(s, loc, width, true) {
                Some(v) => v,
                None => return None,
            };
            let bits = width_bits(width);
            let bidx = vb & (bits - 1u64);
            assert(bidx < 64u64) by (bit_vector)
                requires bidx == (vb & sub(bits, 1u64)), bits == 8u64 || bits == 16u64 || bits == 32u64 || bits == 64u64;
            let cf = ((va >> bidx) & 1u64) != 0u64;
            let f_out = ArchFlags {
                cf,
                pf: ext.undef_flags.pf,
                af: ext.undef_flags.af,
                zf: s.flags.zf,
                sf: ext.undef_flags.sf,
                of: ext.undef_flags.of,
                df: s.flags.df,
            };
            if set_bit {
                let res = (va | (1u64 << bidx)) & width_mask(width);
                if write_loc_concrete_exec(s, loc, width, true, res, f_out, fallthrough) {
                    Some(SpecObs { mem_read: dm, mem_write: dm, ..obs_base_exec(curr_rip, fallthrough) })
                } else {
                    None
                }
            } else {
                s.flags = f_out;
                s.rip = fallthrough;
                Some(SpecObs { mem_read: dm, ..obs_base_exec(curr_rip, fallthrough) })
            }
        }
        _ => None,
    }
}

#[verifier::rlimit(35)]
fn eval_mul_div_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_mul_div_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_mul_div_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_mul_div_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mul { signed, width, form } => match form {
            MulForm::OneOp { src } => {
                let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                    Some(x) => x,
                    None => return None,
                };
                let vb = match read_loc_concrete_exec(s, loc, width, true) {
                    Some(v) => v,
                    None => return None,
                };
                let va = read_reg_concrete_exec(&s.regs, 0u8, width, true);
                let (lo, hi, ovf) = compute_mul128(signed, width, va, vb);
                let f_out = ArchFlags {
                    cf: ovf,
                    pf: ext.undef_flags.pf,
                    af: ext.undef_flags.af,
                    zf: ext.undef_flags.zf,
                    sf: ext.undef_flags.sf,
                    of: ovf,
                    df: s.flags.df,
                };
                if matches!(width, Width::W8) {
                    write_reg_concrete_exec(&mut s.regs, 0u8, Width::W16, true, lo);
                } else {
                    write_reg_concrete_exec(&mut s.regs, 0u8, width, true, lo);
                    write_reg_concrete_exec(&mut s.regs, 2u8, width, true, hi);
                }
                s.flags = f_out;
                s.rip = fallthrough;
                Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
            }
            MulForm::TwoOp { dst_reg, src } => {
                if dst_reg >= 16u8 || matches!(width, Width::W8) || !signed {
                    return None;
                }
                let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                    Some(x) => x,
                    None => return None,
                };
                let vb = match read_loc_concrete_exec(s, loc, width, true) {
                    Some(v) => v,
                    None => return None,
                };
                let va = read_reg_concrete_exec(&s.regs, dst_reg, width, true);
                let (lo, _hi, ovf) = compute_mul128(true, width, va, vb);
                let f_out = ArchFlags {
                    cf: ovf,
                    pf: ext.undef_flags.pf,
                    af: ext.undef_flags.af,
                    zf: ext.undef_flags.zf,
                    sf: ext.undef_flags.sf,
                    of: ovf,
                    df: s.flags.df,
                };
                write_reg_concrete_exec(&mut s.regs, dst_reg, width, true, lo);
                s.flags = f_out;
                s.rip = fallthrough;
                Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
            }
            MulForm::ThreeOp { dst_reg, src, imm } => {
                if dst_reg >= 16u8 || matches!(width, Width::W8) || !signed {
                    return None;
                }
                let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                    Some(x) => x,
                    None => return None,
                };
                let va = match read_loc_concrete_exec(s, loc, width, true) {
                    Some(v) => v,
                    None => return None,
                };
                let (lo, _hi, ovf) = compute_mul128(true, width, va, imm);
                let f_out = ArchFlags {
                    cf: ovf,
                    pf: ext.undef_flags.pf,
                    af: ext.undef_flags.af,
                    zf: ext.undef_flags.zf,
                    sf: ext.undef_flags.sf,
                    of: ovf,
                    df: s.flags.df,
                };
                write_reg_concrete_exec(&mut s.regs, dst_reg, width, true, lo);
                s.flags = f_out;
                s.rip = fallthrough;
                Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
            }
        },
        X86Inst::Div { signed, width, src } => {
            let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let div_v = match read_loc_concrete_exec(s, loc, width, true) {
                Some(v) => v,
                None => return None,
            };
            let mask = width_mask(width);
            let lo = if matches!(width, Width::W8) {
                read_reg_concrete_exec(&s.regs, 0u8, Width::W16, true)
            } else {
                read_reg_concrete_exec(&s.regs, 0u8, width, true)
            };
            let hi = if matches!(width, Width::W8) {
                0u64
            } else {
                read_reg_concrete_exec(&s.regs, 2u8, width, true)
            };
            let (q, r) = match compute_div(signed, width, lo, hi, div_v) {
                Some(x) => x,
                None => return None,
            };
            if matches!(width, Width::W8) {
                write_reg_concrete_exec(&mut s.regs, 0u8, Width::W16, true, (q & 0xffu64) | ((r & 0xffu64) << 8u64));
            } else {
                write_reg_concrete_exec(&mut s.regs, 0u8, width, true, q);
                write_reg_concrete_exec(&mut s.regs, 2u8, width, true, r);
            }
            s.flags = ArchFlags {
                cf: ext.undef_flags.cf,
                pf: ext.undef_flags.pf,
                af: ext.undef_flags.af,
                zf: ext.undef_flags.zf,
                sf: ext.undef_flags.sf,
                of: ext.undef_flags.of,
                df: s.flags.df,
            };
            s.rip = fallthrough;
            Some(SpecObs {
                mem_read: mr,
                var_time_operands: Some((lo, hi, div_v & mask)),
                ..obs_base_exec(curr_rip, fallthrough)
            })
        }
        _ => None,
    }
}

#[verifier::rlimit(25)]
fn eval_bmi2_adx_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_bmi2_adx_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_bmi2_adx_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_bmi2_adx_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, dst_hi, dst_lo, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_hi >= 16u8 || dst_lo >= 16u8 {
                return None;
            }
            let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let vb = match read_loc_concrete_exec(s, loc, width, true) {
                Some(v) => v,
                None => return None,
            };
            let va = read_reg_concrete_exec(&s.regs, 2u8, width, true);
            let (lo, hi, _ovf) = compute_mul128(false, width, va, vb);
            write_reg_concrete_exec(&mut s.regs, dst_lo, width, true, lo);
            write_reg_concrete_exec(&mut s.regs, dst_hi, width, true, hi);
            s.rip = fallthrough;
            Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
        }
        X86Inst::Adcx { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16u8 {
                return None;
            }
            let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let vb = match read_loc_concrete_exec(s, loc, width, true) {
                Some(v) => v,
                None => return None,
            };
            let va = read_reg_concrete_exec(&s.regs, dst_reg, width, true);
            let (res, cf_out) = compute_adcx_adox_exec(va, vb, s.flags.cf, width);
            write_reg_concrete_exec(&mut s.regs, dst_reg, width, true, res);
            s.flags.cf = cf_out;
            s.rip = fallthrough;
            Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
        }
        X86Inst::Adox { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16u8 {
                return None;
            }
            let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let vb = match read_loc_concrete_exec(s, loc, width, true) {
                Some(v) => v,
                None => return None,
            };
            let va = read_reg_concrete_exec(&s.regs, dst_reg, width, true);
            let (res, of_out) = compute_adcx_adox_exec(va, vb, s.flags.of, width);
            write_reg_concrete_exec(&mut s.regs, dst_reg, width, true, res);
            s.flags.of = of_out;
            s.rip = fallthrough;
            Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
        }
        _ => None,
    }
}

#[verifier::rlimit(25)]
fn eval_misc_cond_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_misc_cond_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_misc_cond_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_misc_cond_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Bswap { width, reg } => {
            if reg >= 16u8 || (!matches!(width, Width::W32) && !matches!(width, Width::W64)) {
                return None;
            }
            let v = read_reg_concrete_exec(&s.regs, reg, width, true);
            let out_v = bswap_concrete_exec(width, v);
            write_reg_concrete_exec(&mut s.regs, reg, width, true, out_v);
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        X86Inst::Setcc { cc, has_rex, dst } => {
            let (loc, mw) = match resolve_rm_concrete_exec(s, dst, Width::W8, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let b: u64 = if eval_cond_exec(s.flags, cc) { 1u64 } else { 0u64 };
            let f_keep = s.flags;
            if write_loc_concrete_exec(s, loc, Width::W8, has_rex, b, f_keep, fallthrough) {
                Some(SpecObs { mem_write: mw, ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                None
            }
        }
        X86Inst::Cmovcc { cc, width, dst_reg, src } => {
            if dst_reg >= 16u8 || matches!(width, Width::W8) {
                return None;
            }
            let (loc, mr) = match resolve_rm_concrete_exec(s, src, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let vs = match read_loc_concrete_exec(s, loc, width, true) {
                Some(v) => v,
                None => return None,
            };
            let vd = read_reg_concrete_exec(&s.regs, dst_reg, width, true);
            let chosen = if eval_cond_exec(s.flags, cc) { vs } else { vd };
            write_reg_concrete_exec(&mut s.regs, dst_reg, width, true, chosen);
            s.rip = fallthrough;
            Some(SpecObs { mem_read: mr, ..obs_base_exec(curr_rip, fallthrough) })
        }
        _ => None,
    }
}

#[verifier::rlimit(30)]
fn eval_stack_branch_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_stack_branch_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_stack_branch_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_stack_branch_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            let (val, mr) = match read_operand_concrete_exec(s, src_op, Width::W64, true, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let rsp = read_reg_concrete_exec(&s.regs, 4u8, Width::W64, true);
            let new_rsp = rsp.wrapping_sub(8u64);
            if write_mem_concrete_exec(s, new_rsp, Width::W64, val) {
                write_reg_concrete_exec(&mut s.regs, 4u8, Width::W64, true, new_rsp);
                s.rip = fallthrough;
                Some(SpecObs { mem_read: mr, mem_write: Some((new_rsp, 8u8)), ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                None
            }
        }
        X86Inst::Pop { dst_reg } => {
            if dst_reg >= 16u8 {
                return None;
            }
            let rsp = read_reg_concrete_exec(&s.regs, 4u8, Width::W64, true);
            let val = match read_mem_concrete_exec(s, rsp, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            let new_rsp = rsp.wrapping_add(8u64);
            write_reg_concrete_exec(&mut s.regs, 4u8, Width::W64, true, new_rsp);
            write_reg_concrete_exec(&mut s.regs, dst_reg, Width::W64, true, val);
            s.rip = fallthrough;
            Some(SpecObs { mem_read: Some((rsp, 8u8)), ..obs_base_exec(curr_rip, fallthrough) })
        }
        X86Inst::Leave => {
            let rbp = read_reg_concrete_exec(&s.regs, 5u8, Width::W64, true);
            let saved_rbp = match read_mem_concrete_exec(s, rbp, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            let new_rsp = rbp.wrapping_add(8u64);
            write_reg_concrete_exec(&mut s.regs, 4u8, Width::W64, true, new_rsp);
            write_reg_concrete_exec(&mut s.regs, 5u8, Width::W64, true, saved_rbp);
            s.rip = fallthrough;
            Some(SpecObs { mem_read: Some((rbp, 8u8)), ..obs_base_exec(curr_rip, fallthrough) })
        }
        X86Inst::Jmp { target } => {
            s.rip = target;
            Some(obs_base_exec(curr_rip, target))
        }
        X86Inst::Jcc { cc, target } => {
            let next = if eval_cond_exec(s.flags, cc) { target } else { fallthrough };
            s.rip = next;
            Some(obs_base_exec(curr_rip, next))
        }
        X86Inst::Call { target } => {
            let rsp = read_reg_concrete_exec(&s.regs, 4u8, Width::W64, true);
            let new_rsp = rsp.wrapping_sub(8u64);
            if write_mem_concrete_exec(s, new_rsp, Width::W64, fallthrough) {
                write_reg_concrete_exec(&mut s.regs, 4u8, Width::W64, true, new_rsp);
                s.rip = target;
                Some(SpecObs { mem_write: Some((new_rsp, 8u8)), ..obs_base_exec(curr_rip, target) })
            } else {
                None
            }
        }
        X86Inst::Ret => {
            let rsp = read_reg_concrete_exec(&s.regs, 4u8, Width::W64, true);
            let ret_addr = match read_mem_concrete_exec(s, rsp, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            let new_rsp = rsp.wrapping_add(8u64);
            write_reg_concrete_exec(&mut s.regs, 4u8, Width::W64, true, new_rsp);
            s.rip = ret_addr;
            Some(SpecObs { mem_read: Some((rsp, 8u8)), ..obs_base_exec(curr_rip, ret_addr) })
        }
        _ => None,
    }
}

#[verifier::rlimit(30)]
fn eval_rep_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_rep_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_rep_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_rep_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::RepMovs { width } => {
            let rcx = read_reg_concrete_exec(&s.regs, 1u8, Width::W64, true);
            let df = s.flags.df;
            if rcx == 0u64 {
                s.rip = fallthrough;
                Some(SpecObs { rep_active: Some((false, df)), ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                let rsi = read_reg_concrete_exec(&s.regs, 6u8, Width::W64, true);
                let rdi = read_reg_concrete_exec(&s.regs, 7u8, Width::W64, true);
                let nb = width_u8_exec(width);
                let step = if df { 0u64.wrapping_sub(nb as u64) } else { nb as u64 };
                let val = match read_mem_concrete_exec(s, rsi, width) {
                    Some(v) => v,
                    None => return None,
                };
                if write_mem_concrete_exec(s, rdi, width, val) {
                    write_reg_concrete_exec(&mut s.regs, 6u8, Width::W64, true, rsi.wrapping_add(step));
                    write_reg_concrete_exec(&mut s.regs, 7u8, Width::W64, true, rdi.wrapping_add(step));
                    write_reg_concrete_exec(&mut s.regs, 1u8, Width::W64, true, rcx.wrapping_sub(1u64));
                    s.rip = curr_rip;
                    Some(SpecObs {
                        mem_read: Some((rsi, nb)),
                        mem_write: Some((rdi, nb)),
                        rep_active: Some((true, df)),
                        ..obs_base_exec(curr_rip, curr_rip)
                    })
                } else {
                    None
                }
            }
        }
        X86Inst::RepStos { width } => {
            let rcx = read_reg_concrete_exec(&s.regs, 1u8, Width::W64, true);
            let df = s.flags.df;
            if rcx == 0u64 {
                s.rip = fallthrough;
                Some(SpecObs { rep_active: Some((false, df)), ..obs_base_exec(curr_rip, fallthrough) })
            } else {
                let rax = read_reg_concrete_exec(&s.regs, 0u8, width, true);
                let rdi = read_reg_concrete_exec(&s.regs, 7u8, Width::W64, true);
                let nb = width_u8_exec(width);
                let step = if df { 0u64.wrapping_sub(nb as u64) } else { nb as u64 };
                if write_mem_concrete_exec(s, rdi, width, rax) {
                    write_reg_concrete_exec(&mut s.regs, 7u8, Width::W64, true, rdi.wrapping_add(step));
                    write_reg_concrete_exec(&mut s.regs, 1u8, Width::W64, true, rcx.wrapping_sub(1u64));
                    s.rip = curr_rip;
                    Some(SpecObs {
                        mem_write: Some((rdi, nb)),
                        rep_active: Some((true, df)),
                        ..obs_base_exec(curr_rip, curr_rip)
                    })
                } else {
                    None
                }
            }
        }
        _ => None,
    }
}

fn eval_port_io_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_port_io_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_port_io_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_port_io_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::PortIn { width, port } => {
            if matches!(width, Width::W64) {
                return None;
            }
            let port_u16 = match port {
                PortOperand::Imm(imm) => imm as u16,
                PortOperand::Dx => (read_reg_concrete_exec(&s.regs, 2u8, Width::W16, true) & 0xffffu64) as u16,
            };
            let in_val = (ext.port_in_val as u64) & width_mask(width);
            write_reg_concrete_exec(&mut s.regs, 0u8, width, true, in_val);
            s.rip = fallthrough;
            Some(SpecObs {
                port_io: Some(PortIoObs::In { port: port_u16, width }),
                ..obs_base_exec(curr_rip, fallthrough)
            })
        }
        X86Inst::PortOut { width, port } => {
            if matches!(width, Width::W64) {
                return None;
            }
            let port_u16 = match port {
                PortOperand::Imm(imm) => imm as u16,
                PortOperand::Dx => (read_reg_concrete_exec(&s.regs, 2u8, Width::W16, true) & 0xffffu64) as u16,
            };
            let out_val = (read_reg_concrete_exec(&s.regs, 0u8, width, true) & width_mask(width)) as u32;
            s.rip = fallthrough;
            Some(SpecObs {
                port_io: Some(PortIoObs::Out { port: port_u16, width, val: out_val }),
                ..obs_base_exec(curr_rip, fallthrough)
            })
        }
        _ => None,
    }
}

fn eval_hw_rng_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
        old(s).rng_pos < old(s).rng_tape@.len(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_hw_rng_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_hw_rng_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_hw_rng_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
            if matches!(width, Width::W8) || dst_reg >= 16u8 {
                return None;
            }
            let pos = s.rng_pos;
            let _tlen = s.rng_tape.len();
            let raw_val = if ext.rng_ok {
                s.rng_tape[pos] & width_mask(width)
            } else {
                0u64
            };
            proof {
                let seq_nats = Seq::new(s.rng_tape@.len(), |i: int| i as nat);
                assert(seq_nats[pos as int] == pos as nat);
                assert(seq_nats.to_set().contains(pos as nat));
                assert(s.spec_view().rng_tape[pos as nat] == s.rng_tape@[pos as int]);
            }
            write_reg_concrete_exec(&mut s.regs, dst_reg, width, true, raw_val);
            s.flags = ArchFlags {
                cf: ext.rng_ok,
                pf: false,
                af: false,
                zf: false,
                sf: false,
                of: false,
                df: s.flags.df,
            };
            s.rip = fallthrough;
            s.rng_pos = pos + 1;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        _ => None,
    }
}

fn eval_cpuid_rdtsc_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_cpuid_rdtsc_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_cpuid_rdtsc_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_cpuid_rdtsc_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Cpuid => {
            let leaf = (read_reg_concrete_exec(&s.regs, 0u8, Width::W32, true) & 0xffff_ffffu64) as u32;
            let subleaf = if cpuid_leaf_uses_ecx(leaf) {
                (read_reg_concrete_exec(&s.regs, 1u8, Width::W32, true) & 0xffff_ffffu64) as u32
            } else {
                0u32
            };
            write_reg_concrete_exec(&mut s.regs, 0u8, Width::W32, true, ext.cpuid_out.0 as u64);
            write_reg_concrete_exec(&mut s.regs, 3u8, Width::W32, true, ext.cpuid_out.1 as u64);
            write_reg_concrete_exec(&mut s.regs, 1u8, Width::W32, true, ext.cpuid_out.2 as u64);
            write_reg_concrete_exec(&mut s.regs, 2u8, Width::W32, true, ext.cpuid_out.3 as u64);
            s.rip = fallthrough;
            Some(SpecObs {
                var_time_operands: Some((leaf as u64, subleaf as u64, 0u64)),
                ..obs_base_exec(curr_rip, fallthrough)
            })
        }
        X86Inst::Rdtsc => {
            let lo = ext.rdtsc_val & 0xffff_ffffu64;
            let hi = (ext.rdtsc_val >> 32u64) & 0xffff_ffffu64;
            write_reg_concrete_exec(&mut s.regs, 0u8, Width::W32, true, lo);
            write_reg_concrete_exec(&mut s.regs, 2u8, Width::W32, true, hi);
            s.rip = fallthrough;
            Some(obs_base_exec(curr_rip, fallthrough))
        }
        _ => None,
    }
}

#[verifier::rlimit(60)]
fn eval_rmw_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_rmw_spec(inst, inst_len, old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_rmw_spec(inst, inst_len, old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_rmw_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Xchg { width, has_rex, reg, rm } => {
            if reg >= 16u8 {
                return None;
            }
            let (loc, dm) = match resolve_rm_concrete_exec(s, rm, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let v_rm = match read_loc_concrete_exec(s, loc, width, has_rex) {
                Some(v) => v,
                None => return None,
            };
            let v_reg = read_reg_concrete_exec(&s.regs, reg, width, has_rex);
            match loc {
                DstLoc::RegLoc(r2) => {
                    write_reg_concrete_exec(&mut s.regs, r2, width, has_rex, v_reg);
                    write_reg_concrete_exec(&mut s.regs, reg, width, has_rex, v_rm);
                    s.rip = fallthrough;
                    Some(obs_base_exec(curr_rip, fallthrough))
                }
                DstLoc::MemLoc(ea) => {
                    if write_mem_concrete_exec(s, ea, width, v_reg) {
                        write_reg_concrete_exec(&mut s.regs, reg, width, has_rex, v_rm);
                        s.rip = fallthrough;
                        proof {
                            reveal(spec_write_loc_concrete);
                            reveal(spec_write_mem_concrete);
                        }
                        assert(s.spec_view() == eval_rmw_spec(inst, inst_len, old(s).spec_view()).unwrap().0);
                        Some(SpecObs { mem_read: dm, mem_write: dm, ..obs_base_exec(curr_rip, fallthrough) })
                    } else {
                        proof {
                            reveal(spec_write_loc_concrete);
                            reveal(spec_write_mem_concrete);
                        }
                        None
                    }
                }
            }
        }
        X86Inst::Xadd { width, has_rex, dst, src_reg } => {
            if src_reg >= 16u8 {
                return None;
            }
            let (loc, dm) = match resolve_rm_concrete_exec(s, dst, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let vd = match read_loc_concrete_exec(s, loc, width, has_rex) {
                Some(v) => v,
                None => return None,
            };
            let vs = read_reg_concrete_exec(&s.regs, src_reg, width, has_rex);
            let (sum, f_out) = compute_alu(AluOp::Add, width, vd, vs, false, s.flags.df);
            match loc {
                DstLoc::RegLoc(r) => {
                    write_reg_concrete_exec(&mut s.regs, src_reg, width, has_rex, vd);
                    write_reg_concrete_exec(&mut s.regs, r, width, has_rex, sum);
                    s.flags = f_out;
                    s.rip = fallthrough;
                    proof { reveal(spec_write_loc_concrete); }
                    Some(SpecObs { mem_read: dm, mem_write: dm, ..obs_base_exec(curr_rip, fallthrough) })
                }
                DstLoc::MemLoc(ea) => {
                    if write_mem_concrete_exec(s, ea, width, sum) {
                        write_reg_concrete_exec(&mut s.regs, src_reg, width, has_rex, vd);
                        s.flags = f_out;
                        s.rip = fallthrough;
                        proof {
                            reveal(spec_write_loc_concrete);
                            reveal(spec_write_mem_concrete);
                        }
                        assert(s.spec_view() == eval_rmw_spec(inst, inst_len, old(s).spec_view()).unwrap().0);
                        Some(SpecObs { mem_read: dm, mem_write: dm, ..obs_base_exec(curr_rip, fallthrough) })
                    } else {
                        proof {
                            reveal(spec_write_loc_concrete);
                            reveal(spec_write_mem_concrete);
                        }
                        None
                    }
                }
            }
        }
        X86Inst::Cmpxchg { width, has_rex, dst, src_reg } => {
            if src_reg >= 16u8 {
                return None;
            }
            let (loc, dm) = match resolve_rm_concrete_exec(s, dst, width, fallthrough) {
                Some(x) => x,
                None => return None,
            };
            let vd = match read_loc_concrete_exec(s, loc, width, has_rex) {
                Some(v) => v,
                None => return None,
            };
            let vs = read_reg_concrete_exec(&s.regs, src_reg, width, has_rex);
            let v_acc = read_reg_concrete_exec(&s.regs, 0u8, width, true);
            let (_, f_out) = compute_alu(AluOp::Cmp, width, v_acc, vd, false, s.flags.df);
            let eq = f_out.zf;
            let wval = if eq { vs } else { vd };
            match loc {
                DstLoc::MemLoc(ea) => {
                    if write_mem_concrete_exec(s, ea, width, wval) {
                        if !eq {
                            write_reg_concrete_exec(&mut s.regs, 0u8, width, true, vd);
                        }
                        s.flags = f_out;
                        s.rip = fallthrough;
                        proof {
                            reveal(spec_write_loc_concrete);
                            reveal(spec_write_mem_concrete);
                        }
                        assert(s.spec_view() == eval_rmw_spec(inst, inst_len, old(s).spec_view()).unwrap().0);
                        Some(SpecObs { mem_read: dm, mem_write: dm, ..obs_base_exec(curr_rip, fallthrough) })
                    } else {
                        proof {
                            reveal(spec_write_loc_concrete);
                            reveal(spec_write_mem_concrete);
                        }
                        None
                    }
                }
                DstLoc::RegLoc(r) => {
                    if eq {
                        write_reg_concrete_exec(&mut s.regs, r, width, has_rex, vs);
                    } else {
                        write_reg_concrete_exec(&mut s.regs, 0u8, width, true, vd);
                    }
                    s.flags = f_out;
                    s.rip = fallthrough;
                    proof { reveal(spec_write_loc_concrete); }
                    Some(obs_base_exec(curr_rip, fallthrough))
                }
            }
        }
        _ => None,
    }
}

#[verifier::rlimit(60)]
fn eval_hlt_iret_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) => eval_hlt_iret_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()) == Some((final(s).spec_view(), o)),
            None => eval_hlt_iret_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none() && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof { reveal(eval_hlt_iret_spec); }
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Hlt => {
            if !s.if_flag || !ext.irq_deliver {
                return Some(obs_base_exec(curr_rip, curr_rip));
            }
            let old_rsp = read_reg_concrete_exec(&s.regs, 4u8, Width::W64, true);
            let aligned_rsp = old_rsp & !0xfu64;
            if aligned_rsp < 40u64 {
                return None;
            }
            let frame_rsp = aligned_rsp - 40u64;
            if frame_rsp > u64::MAX - 40u64
                || frame_rsp < s.mem_base
                || (frame_rsp - s.mem_base) > (s.mem.len() as u64)
                || 40u64 > (s.mem.len() as u64) - (frame_rsp - s.mem_base)
            {
                assert(spec_deliver_hlt_interrupt(old(s).spec_view(), fallthrough).is_none()) by {
                    if frame_rsp <= u64::MAX - 40u64 {
                        lemma_flat_perm_map_at(old(s).mem_base, old(s).mem_perm@, true, (frame_rsp + 0) as u64);
                        lemma_flat_perm_map_at(old(s).mem_base, old(s).mem_perm@, true, (frame_rsp + 39) as u64);
                        assert(!old(s).spec_view().mem_writable[(frame_rsp + 0) as u64] || !old(s).spec_view().mem_writable[(frame_rsp + 39) as u64]);
                    }
                };
                return None;
            }
            let mbase = s.mem_base;
            let perm = s.mem_perm;
            let off = (frame_rsp - mbase) as usize;
            let mut k: usize = 0;
            let mut all_ok: bool = true;
            let mut bad_k: usize = 0;
            while k < 40 && all_ok
                invariant
                    0 <= k <= 40,
                    off as int == (frame_rsp - mbase) as int,
                    (off as int) + 40 <= perm@.len(),
                    perm@.len() <= 0x4000_0000,
                    mbase == old(s).mem_base,
                    perm == old(s).mem_perm,
                    frame_rsp >= mbase,
                    frame_rsp <= u64::MAX - 40u64,
                    all_ok ==> forall|j: int| 0 <= j < k ==> #[trigger] perm@[(frame_rsp - mbase) + j] == 3u8,
                    !all_ok ==> (bad_k < 40 && perm@[(frame_rsp - mbase) + (bad_k as int)] != 3u8),
                decreases 40 - k,
            {
                if perm[off + k] != 3u8 {
                    all_ok = false;
                    bad_k = k;
                }
                k += 1;
            }
            if !all_ok {
                let ak = frame_rsp + (bad_k as u64);
                proof {
                    lemma_flat_perm_map_at(old(s).mem_base, old(s).mem_perm@, true, ak);
                    assert((ak - old(s).mem_base) as int == (frame_rsp - mbase) + (bad_k as int));
                }
                assert(!old(s).spec_view().mem_writable[ak]);
                return None;
            }
            assert(forall|j: int| 0 <= j < 40 ==> #[trigger] old(s).spec_view().mem_writable[(frame_rsp + j) as u64]) by {
                assert forall|j: int| 0 <= j < 40 implies #[trigger] old(s).spec_view().mem_writable[(frame_rsp + j) as u64] by {
                    let aj = (frame_rsp + j) as u64;
                    lemma_flat_perm_map_at(old(s).mem_base, old(s).mem_perm@, true, aj);
                    assert((aj - old(s).mem_base) as int == (frame_rsp - mbase) + j);
                    assert(perm@[(frame_rsp - mbase) + j] == 3u8);
                }
            };
            assert(forall|j: int| 0 <= j < 40 ==> !#[trigger] old(s).spec_view().mem_sink[(frame_rsp + j) as u64]) by {
                assert forall|j: int| 0 <= j < 40 implies !#[trigger] old(s).spec_view().mem_sink[(frame_rsp + j) as u64] by {
                    lemma_flat_false_map_at((frame_rsp + j) as u64);
                }
            };
            assert(spec_mem_range_ok(old(s).spec_view().mem_writable, frame_rsp, Width::W64)) by {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] old(s).spec_view().mem_writable[(frame_rsp + j) as u64] by {
                    assert(0 <= j < 40);
                }
            };
            assert(spec_mem_range_ok(old(s).spec_view().mem_writable, (frame_rsp + 8) as u64, Width::W64)) by {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] old(s).spec_view().mem_writable[((frame_rsp + 8) as u64 + j) as u64] by {
                    assert(0 <= 8 + j < 40);
                    assert(((frame_rsp + 8) as u64 + j) as u64 == (frame_rsp + (8 + j)) as u64);
                }
            };
            assert(spec_mem_range_ok(old(s).spec_view().mem_writable, (frame_rsp + 16) as u64, Width::W64)) by {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] old(s).spec_view().mem_writable[((frame_rsp + 16) as u64 + j) as u64] by {
                    assert(0 <= 16 + j < 40);
                    assert(((frame_rsp + 16) as u64 + j) as u64 == (frame_rsp + (16 + j)) as u64);
                }
            };
            assert(spec_mem_range_ok(old(s).spec_view().mem_writable, (frame_rsp + 24) as u64, Width::W64)) by {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] old(s).spec_view().mem_writable[((frame_rsp + 24) as u64 + j) as u64] by {
                    assert(0 <= 24 + j < 40);
                    assert(((frame_rsp + 24) as u64 + j) as u64 == (frame_rsp + (24 + j)) as u64);
                }
            };
            assert(spec_mem_range_ok(old(s).spec_view().mem_writable, (frame_rsp + 32) as u64, Width::W64)) by {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] old(s).spec_view().mem_writable[((frame_rsp + 32) as u64 + j) as u64] by {
                    assert(0 <= 32 + j < 40);
                    assert(((frame_rsp + 32) as u64 + j) as u64 == (frame_rsp + (32 + j)) as u64);
                }
            };
            let rflags = pack_rflags_exec(s.flags, true);
            let ok0 = write_mem_concrete_exec(s, frame_rsp, Width::W64, fallthrough);
            proof { reveal(spec_write_mem_concrete); }
            assert(ok0);
            let ok1 = write_mem_concrete_exec(s, frame_rsp + 8, Width::W64, KERNEL_CS_SEL);
            assert(ok1);
            let ok2 = write_mem_concrete_exec(s, frame_rsp + 16, Width::W64, rflags);
            assert(ok2);
            let ok3 = write_mem_concrete_exec(s, frame_rsp + 24, Width::W64, old_rsp);
            assert(ok3);
            let ok4 = write_mem_concrete_exec(s, frame_rsp + 32, Width::W64, KERNEL_SS_SEL);
            assert(ok4);
            write_reg_concrete_exec(&mut s.regs, 4u8, Width::W64, true, frame_rsp);
            s.if_flag = false;
            s.rip = s.irq_handler_rip;
            assert(s.spec_view() == eval_hlt_iret_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).unwrap().0);
            Some(SpecObs { mem_write: Some((frame_rsp, 40u8)), ..obs_base_exec(curr_rip, s.irq_handler_rip) })
        }
        X86Inst::Iretq => {
            let rsp = read_reg_concrete_exec(&s.regs, 4u8, Width::W64, true);
            if rsp > u64::MAX - 39u64 {
                return None;
            }
            let new_rip = match read_mem_concrete_exec(s, rsp, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            let new_cs = match read_mem_concrete_exec(s, rsp + 8, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            let new_rflags = match read_mem_concrete_exec(s, rsp + 16, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            let new_rsp = match read_mem_concrete_exec(s, rsp + 24, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            let new_ss = match read_mem_concrete_exec(s, rsp + 32, Width::W64) {
                Some(v) => v,
                None => return None,
            };
            if new_cs != KERNEL_CS_SEL || new_ss != KERNEL_SS_SEL {
                return None;
            }
            let (next_flags, next_if) = unpack_rflags_exec(new_rflags);
            write_reg_concrete_exec(&mut s.regs, 4u8, Width::W64, true, new_rsp);
            s.flags = next_flags;
            s.if_flag = next_if;
            s.rip = new_rip;
            Some(SpecObs { mem_read: Some((rsp, 40u8)), ..obs_base_exec(curr_rip, new_rip) })
        }
        _ => None,
    }
}

/// Verus-verified concrete `x86_64` single-instruction executor proving exact
/// equivalence with [`eval_inst_ext_spec`] across ALL scalar, BMI2/ADX, atomic RMW,
/// port I/O, hardware RNG, `CPUID`/`RDTSC`, interrupt/control, and trap opcodes.
///
/// `X86Inst::Simd(_)` is excluded (use the SIMD differential harness).
#[verifier::rlimit(30)]
pub fn eval_inst_ext_exec<'a>(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInputExec,
    s: &mut ConcreteExecState<'a>,
) -> (obs: Option<SpecObs>)
    requires
        old(s).wf(),
        !matches!(inst, X86Inst::Simd(_)),
        matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. })
            ==> old(s).rng_pos < old(s).rng_tape@.len(),
    ensures
        final(s).wf(),
        match obs {
            Some(o) =>
                eval_inst_ext_spec(inst, inst_len, ext.spec_view(), old(s).spec_view())
                    == Some((final(s).spec_view(), o)),
            None =>
                eval_inst_ext_spec(inst, inst_len, ext.spec_view(), old(s).spec_view()).is_none()
                && final(s).spec_view() == old(s).spec_view(),
        },
{
    proof {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
    }
    let raw = match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } =>
            eval_mov_basic_exec(inst, inst_len, s),
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } =>
            eval_sext_lea_exec(inst, inst_len, s),
        X86Inst::AluBin { .. } =>
            eval_alu_bin_exec(inst, inst_len, ext, s),
        X86Inst::AluUnary { .. } =>
            eval_alu_unary_exec(inst, inst_len, s),
        X86Inst::Shift { .. } =>
            eval_shift_exec(inst, inst_len, ext, s),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } =>
            eval_dshift_bt_exec(inst, inst_len, ext, s),
        X86Inst::Mul { .. } | X86Inst::Div { .. } =>
            eval_mul_div_exec(inst, inst_len, ext, s),
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } =>
            eval_bmi2_adx_exec(inst, inst_len, s),
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } =>
            eval_misc_cond_exec(inst, inst_len, s),
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret =>
            eval_stack_branch_exec(inst, inst_len, s),
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } =>
            eval_rep_exec(inst, inst_len, s),
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } =>
            eval_port_io_exec(inst, inst_len, ext, s),
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } =>
            eval_hw_rng_exec(inst, inst_len, ext, s),
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } =>
            eval_rmw_exec(inst, inst_len, s),
        X86Inst::Cpuid | X86Inst::Rdtsc =>
            eval_cpuid_rdtsc_exec(inst, inst_len, ext, s),
        X86Inst::Hlt | X86Inst::Iretq =>
            eval_hlt_iret_exec(inst, inst_len, ext, s),
        X86Inst::Ud2 | X86Inst::Simd(_) => None,
    };
    match raw {
        Some(obs) => {
            proof {
                lemma_raw_obs_no_sink(inst, inst_len, ext.spec_view(), old(s).spec_view(), s.spec_view(), obs);
                lemma_attach_sink_false_map(s.spec_view().mem, obs);
            }
            Some(obs)
        }
        None => None,
    }
}

} // verus!
