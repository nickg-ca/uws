//! Symbolic instruction step state, hints, well-formedness, word/reg, and condition helpers.

use crate::isa::model::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use vstd::prelude::*;

verus! {

/// Maximum number of byte-level memory overrides tracked per basic block.
pub const MAX_OVERRIDES: usize = 2048;

/// Copyable symbolic core CPU state (`16` 64-bit GPRs as `128` `AbsByte`s, `SymFlags`, and `RIP`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SymCoreState {
    pub regs: [AbsByte; 128],
    pub flags: SymFlags,
    pub rip: u64,
}

/// Hint binding an operand word to a public `SymNode` index (optionally via a proven `Eq` step).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PubOpHint {
    pub node: u16,
    pub eq_step: Option<u16>,
}

/// Block-level invariant and fresh-variable context passed into `step_sym_inst`.
#[derive(Clone, Copy)]
pub struct StepBlockCtx<'a> {
    pub num_entry_vars: u16,
    pub fresh_vars: &'a [FreshVarDecl],
    pub region_invs: &'a [RegionValInv],
}

/// Optional subrange witness `[lo, hi)` for dynamic-offset accesses (`const_off == None`),
/// allowing stores to weaken only tracked overrides inside `[lo, hi)` (`P3.1`) and prove
/// disjointness from `RegionValInv` ranges (`P3.2`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemSubRangeCert {
    pub lo: u32,
    pub hi: u32,
    pub lo_const_node: u16,
    pub hi_const_node: u16,
    pub lo_step: Option<u16>,
    pub hi_step: u16,
}

/// Optional strided-array slot witness `start_off + q * stride + field_off` (`0 <= q < max_count`)
/// for dynamic struct-array accesses (`CONN_TABLE[idx].field`, Virtio rings).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemStrideSlotCert {
    pub start_off: u32,
    pub stride: u32,
    pub field_off: u32,
    pub max_count: u32,
    pub idx_node: u16,
    pub idx_bound_step: u16,
    pub mul_node: u16,
    pub mul_eq_step: Option<u16>,
}

/// Optional proof witness that a stored symbolic value satisfies a target `RegionValInv`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreInvValCert {
    pub val_node: u16,
    pub lo_const_node: u16,
    pub hi_const_node: u16,
    pub lo_step: Option<u16>,
    pub hi_step: Option<u16>,
    pub ptr_off_node: u16,
    pub ptr_end_node: u16,
    pub no_ovf_step: Option<u16>,
}

/// Certificate witness for a single memory read or write (`MemAddr` or stack push/pop/leave).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemAccessCert {
    pub base_node: Option<u16>,
    pub index_node: Option<u16>,
    pub raw_addr_node: u16,
    pub addr_node: u16,
    pub addr_eq_step: Option<u16>,
    pub region_idx: u8,
    pub const_off: Option<u32>,
    pub off_node: u16,
    pub off_add_node: u16,
    pub off_eq_step: Option<u16>,
    pub wb_add_node: u16,
    pub no_ovf_step: Option<u16>,
    pub bound_step: Option<u16>,
    pub load_pub_node: Option<u16>,
    pub sub_range: Option<MemSubRangeCert>,
    pub stride_slot: Option<MemStrideSlotCert>,
    pub inv_val_cert: Option<StoreInvValCert>,
}

/// Single-trace M2-only pre-step promotion (`single_trace == true`, `s1 == s2`).
/// Binds a `Secret` status flag or register low-width slice to a fresh unconstrained public
/// variable `Var(fv)` right before `step_sym_inst` executes. Rejected whenever `single_trace == false`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SingleTracePromote {
    Flag { which: FlagId, var_node: u16 },
    Reg { reg: u8, width: Width, var_node: u16 },
}

/// Per-instruction certificate hints for `step_sym_inst`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InstCertHint {
    pub mem_dst: Option<MemAccessCert>,
    pub mem_src: Option<MemAccessCert>,
    pub op1_pub: Option<PubOpHint>,
    pub op2_pub: Option<PubOpHint>,
    pub op3_pub: Option<PubOpHint>,
    pub res_node: Option<u16>,
    pub res_hi_node: Option<u16>,
    pub aux_node: Option<u16>,
    pub aux_step: Option<u16>,
    pub flag_nodes: [Option<u16>; 6],
    pub st_promote: Option<SingleTracePromote>,
}

pub open spec fn spec_step_env_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    overrides: Seq<TrackedMemByte>,
    bound: Option<FreshLoadBind>,
    env: PubEnv,
) -> bool {
    spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
        && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
        && spec_fresh_load_env_ok(nodes, regions, overrides, bound, env)
}

pub open spec fn spec_rel_step_preserves_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env_pre: PubEnv,
    env_post: PubEnv,
    rel_pre: SpecRelState,
    rel_step: SpecRelState,
    inst: X86Inst,
    inst_len: u64,
) -> bool {
    forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
        #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
        spec_region_invs_hold(nodes, regions, region_invs, env_pre, s_pre)
        && rel_matches(rel_pre, param_env, s_pre)
        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
        && rel_matches(rel_step, param_env, s_post)
    ==> spec_region_invs_hold(nodes, regions, region_invs, env_post, s_post)
}

// ============================================================================
// Symbolic State Well-Formedness & Word / Register Primitives
// ============================================================================

pub open spec fn spec_sym_flags_wf(sf: SymFlags, num_nodes: int) -> bool {
    spec_abs_flag_wf(sf.cf, num_nodes)
        && spec_abs_flag_wf(sf.pf, num_nodes)
        && spec_abs_flag_wf(sf.af, num_nodes)
        && spec_abs_flag_wf(sf.zf, num_nodes)
        && spec_abs_flag_wf(sf.sf, num_nodes)
        && spec_abs_flag_wf(sf.of, num_nodes)
        && spec_abs_flag_wf(sf.df, num_nodes)
        && spec_abs_flag_wf(sf.if_flag, num_nodes)
}

pub fn check_sym_flags_wf(sf: SymFlags, num_nodes: usize) -> (ok: bool)
    ensures
        ok == spec_sym_flags_wf(sf, num_nodes as int),
{
    check_abs_flag_wf(sf.cf, num_nodes)
        && check_abs_flag_wf(sf.pf, num_nodes)
        && check_abs_flag_wf(sf.af, num_nodes)
        && check_abs_flag_wf(sf.zf, num_nodes)
        && check_abs_flag_wf(sf.sf, num_nodes)
        && check_abs_flag_wf(sf.of, num_nodes)
        && check_abs_flag_wf(sf.df, num_nodes)
        && check_abs_flag_wf(sf.if_flag, num_nodes)
}

pub open spec fn spec_abs_regs_wf(regs: Seq<AbsByte>, num_nodes: int) -> bool {
    regs.len() == 128
        && (forall|i: int| 0 <= i < 128 ==> #[trigger] spec_abs_byte_wf(regs[i], num_nodes))
}

pub fn check_abs_regs_wf(regs: &[AbsByte; 128], num_nodes: usize) -> (ok: bool)
    ensures
        ok == spec_abs_regs_wf(regs@, num_nodes as int),
{
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            regs@.len() == 128,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_abs_byte_wf(regs@[j], num_nodes as int),
        decreases 128 - i,
    {
        if !check_abs_byte_wf(regs[i], num_nodes) {
            proof {
                assert(!spec_abs_byte_wf(regs@[i as int], num_nodes as int));
            }
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_abs_word_wf(aw: AbsWord, num_nodes: int) -> bool {
    forall|k: int| 0 <= k < 8 ==> #[trigger] spec_abs_byte_wf(aw.bytes[k], num_nodes)
}

pub fn word_secret_abs() -> (aw: AbsWord)
    ensures
        forall|n: int| #[trigger] spec_abs_word_wf(aw, n),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_word(nodes, aw, env) == spec_word_secret(),
{
    AbsWord { bytes: [AbsByte::Secret; 8] }
}

pub fn word_secret_width_abs(w: Width) -> (aw: AbsWord)
    ensures
        forall|n: int| #[trigger] spec_abs_word_wf(aw, n),
        forall|nodes: Seq<SymNode>, env: PubEnv, k: int|
            0 <= k < w.spec_bytes() ==>
                #[trigger] spec_instantiate_word(nodes, aw, env).bytes[k] == SecByte::Secret,
        forall|nodes: Seq<SymNode>, env: PubEnv, k: int|
            w.spec_bytes() <= k < 8 ==>
                #[trigger] spec_instantiate_word(nodes, aw, env).bytes[k] == SecByte::Public(0u8),
{
    let nb = w.byte_len();
    AbsWord {
        bytes: [
            AbsByte::Secret,
            if nb >= 2 { AbsByte::Secret } else { AbsByte::Const(0) },
            if nb >= 4 { AbsByte::Secret } else { AbsByte::Const(0) },
            if nb >= 4 { AbsByte::Secret } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::Secret } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::Secret } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::Secret } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::Secret } else { AbsByte::Const(0) },
        ],
    }
}

pub fn word_from_const_u64(v: u64) -> (aw: AbsWord)
    ensures
        forall|n: int| #[trigger] spec_abs_word_wf(aw, n),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_word(nodes, aw, env) == spec_word_from_public(v),
{
    AbsWord {
        bytes: [
            AbsByte::Const(extract_byte(v, 0)),
            AbsByte::Const(extract_byte(v, 1)),
            AbsByte::Const(extract_byte(v, 2)),
            AbsByte::Const(extract_byte(v, 3)),
            AbsByte::Const(extract_byte(v, 4)),
            AbsByte::Const(extract_byte(v, 5)),
            AbsByte::Const(extract_byte(v, 6)),
            AbsByte::Const(extract_byte(v, 7)),
        ],
    }
}

pub fn word_from_node_abs(node: u16, num_nodes: usize) -> (aw: AbsWord)
    requires
        (node as usize) < num_nodes,
    ensures
        spec_abs_word_wf(aw, num_nodes as int),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_word(nodes, aw, env)
                == spec_word_from_public(spec_eval_node(nodes, node as nat, env)),
{
    AbsWord {
        bytes: [
            AbsByte::PubExpr { node, byte_idx: 0 },
            AbsByte::PubExpr { node, byte_idx: 1 },
            AbsByte::PubExpr { node, byte_idx: 2 },
            AbsByte::PubExpr { node, byte_idx: 3 },
            AbsByte::PubExpr { node, byte_idx: 4 },
            AbsByte::PubExpr { node, byte_idx: 5 },
            AbsByte::PubExpr { node, byte_idx: 6 },
            AbsByte::PubExpr { node, byte_idx: 7 },
        ],
    }
}

pub fn word_from_node_width_abs(node: u16, w: Width, num_nodes: usize) -> (aw: AbsWord)
    requires
        (node as usize) < num_nodes,
    ensures
        spec_abs_word_wf(aw, num_nodes as int),
        forall|nodes: Seq<SymNode>, env: PubEnv, k: int|
            0 <= k < w.spec_bytes() ==>
                #[trigger] spec_instantiate_word(nodes, aw, env).bytes[k]
                    == SecByte::Public(spec_extract_byte(spec_eval_node(nodes, node as nat, env), k)),
        forall|nodes: Seq<SymNode>, env: PubEnv, k: int|
            w.spec_bytes() <= k < 8 ==>
                #[trigger] spec_instantiate_word(nodes, aw, env).bytes[k] == SecByte::Public(0u8),
{
    let nb = w.byte_len();
    AbsWord {
        bytes: [
            AbsByte::PubExpr { node, byte_idx: 0 },
            if nb >= 2 { AbsByte::PubExpr { node, byte_idx: 1 } } else { AbsByte::Const(0) },
            if nb >= 4 { AbsByte::PubExpr { node, byte_idx: 2 } } else { AbsByte::Const(0) },
            if nb >= 4 { AbsByte::PubExpr { node, byte_idx: 3 } } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::PubExpr { node, byte_idx: 4 } } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::PubExpr { node, byte_idx: 5 } } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::PubExpr { node, byte_idx: 6 } } else { AbsByte::Const(0) },
            if nb >= 8 { AbsByte::PubExpr { node, byte_idx: 7 } } else { AbsByte::Const(0) },
        ],
    }
}

pub fn zero_extend_abs(aw: AbsWord, src_w: Width, Ghost(num_nodes): Ghost<int>) -> (out: AbsWord)
    requires
        spec_abs_word_wf(aw, num_nodes),
    ensures
        spec_abs_word_wf(out, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_word(nodes, out, env)
                == spec_zero_extend_rel(spec_instantiate_word(nodes, aw, env), src_w),
{
    let nb = src_w.byte_len();
    AbsWord {
        bytes: [
            aw.bytes[0],
            if nb >= 2 { aw.bytes[1] } else { AbsByte::Const(0) },
            if nb >= 4 { aw.bytes[2] } else { AbsByte::Const(0) },
            if nb >= 4 { aw.bytes[3] } else { AbsByte::Const(0) },
            if nb >= 8 { aw.bytes[4] } else { AbsByte::Const(0) },
            if nb >= 8 { aw.bytes[5] } else { AbsByte::Const(0) },
            if nb >= 8 { aw.bytes[6] } else { AbsByte::Const(0) },
            if nb >= 8 { aw.bytes[7] } else { AbsByte::Const(0) },
        ],
    }
}

pub fn bswap_abs(w: Width, aw: AbsWord, Ghost(num_nodes): Ghost<int>) -> (out: AbsWord)
    requires
        spec_abs_word_wf(aw, num_nodes),
    ensures
        spec_abs_word_wf(out, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_word(nodes, out, env)
                == spec_bswap_rel(w, spec_instantiate_word(nodes, aw, env)),
{
    match w {
        Width::W32 => AbsWord {
            bytes: [
                aw.bytes[3], aw.bytes[2], aw.bytes[1], aw.bytes[0],
                AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0),
            ],
        },
        _ => AbsWord {
            bytes: [
                aw.bytes[7], aw.bytes[6], aw.bytes[5], aw.bytes[4],
                aw.bytes[3], aw.bytes[2], aw.bytes[1], aw.bytes[0],
            ],
        },
    }
}

pub open spec fn spec_read_reg_abs(regs: Seq<AbsByte>, reg: u8, w: Width, has_rex: bool) -> AbsWord {
    let n = w.spec_bytes();
    let base = (reg as int) * 8;
    let b0 = regs[spec_reg_byte_index(reg, w, has_rex, 0)];
    let b1 = if n >= 2 { regs[base + 1] } else { AbsByte::Const(0) };
    let b2 = if n >= 4 { regs[base + 2] } else { AbsByte::Const(0) };
    let b3 = if n >= 4 { regs[base + 3] } else { AbsByte::Const(0) };
    let b4 = if n >= 8 { regs[base + 4] } else { AbsByte::Const(0) };
    let b5 = if n >= 8 { regs[base + 5] } else { AbsByte::Const(0) };
    let b6 = if n >= 8 { regs[base + 6] } else { AbsByte::Const(0) };
    let b7 = if n >= 8 { regs[base + 7] } else { AbsByte::Const(0) };
    AbsWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] }
}

pub fn read_reg_abs_exec(
    regs: &[AbsByte; 128],
    reg: u8,
    w: Width,
    has_rex: bool,
    Ghost(num_nodes): Ghost<int>,
) -> (aw: AbsWord)
    requires
        reg < 16,
        spec_abs_regs_wf(regs@, num_nodes),
    ensures
        aw == spec_read_reg_abs(regs@, reg, w, has_rex),
        spec_abs_word_wf(aw, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_word(nodes, aw, env)
                == spec_read_reg_rel(spec_instantiate_regs(nodes, regs@, env), reg, w, has_rex),
{
    let n = w.byte_len();
    let base = (reg as usize) * 8;
    let idx0 = reg_byte_index_exec(reg, w, has_rex, 0);
    let b0 = regs[idx0];
    let b1 = if n >= 2 { regs[base + 1] } else { AbsByte::Const(0) };
    let b2 = if n >= 4 { regs[base + 2] } else { AbsByte::Const(0) };
    let b3 = if n >= 4 { regs[base + 3] } else { AbsByte::Const(0) };
    let b4 = if n >= 8 { regs[base + 4] } else { AbsByte::Const(0) };
    let b5 = if n >= 8 { regs[base + 5] } else { AbsByte::Const(0) };
    let b6 = if n >= 8 { regs[base + 6] } else { AbsByte::Const(0) };
    let b7 = if n >= 8 { regs[base + 7] } else { AbsByte::Const(0) };
    let aw = AbsWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] };
    proof {
        reveal(spec_read_reg_rel);
        assert(spec_abs_byte_wf(regs@[idx0 as int], num_nodes));
        if n >= 2 { assert(spec_abs_byte_wf(regs@[(base + 1) as int], num_nodes)); }
        if n >= 4 {
            assert(spec_abs_byte_wf(regs@[(base + 2) as int], num_nodes));
            assert(spec_abs_byte_wf(regs@[(base + 3) as int], num_nodes));
        }
        if n >= 8 {
            assert(spec_abs_byte_wf(regs@[(base + 4) as int], num_nodes));
            assert(spec_abs_byte_wf(regs@[(base + 5) as int], num_nodes));
            assert(spec_abs_byte_wf(regs@[(base + 6) as int], num_nodes));
            assert(spec_abs_byte_wf(regs@[(base + 7) as int], num_nodes));
        }
    }
    aw
}

pub fn write_reg_abs_exec(
    regs: &mut [AbsByte; 128],
    reg: u8,
    w: Width,
    has_rex: bool,
    aw: AbsWord,
    Ghost(num_nodes): Ghost<int>,
)
    requires
        reg < 16,
        spec_abs_regs_wf(old(regs)@, num_nodes),
        spec_abs_word_wf(aw, num_nodes),
    ensures
        spec_abs_regs_wf(final(regs)@, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_regs(nodes, final(regs)@, env)
                == spec_write_reg_rel(
                    spec_instantiate_regs(nodes, old(regs)@, env),
                    reg,
                    w,
                    has_rex,
                    spec_instantiate_word(nodes, aw, env),
                ),
{
    let base = (reg as usize) * 8;
    match w {
        Width::W8 => {
            let idx = reg_byte_index_exec(reg, Width::W8, has_rex, 0);
            regs[idx] = aw.bytes[0];
        }
        Width::W16 => {
            regs[base] = aw.bytes[0];
            regs[base + 1] = aw.bytes[1];
        }
        Width::W32 => {
            regs[base] = aw.bytes[0];
            regs[base + 1] = aw.bytes[1];
            regs[base + 2] = aw.bytes[2];
            regs[base + 3] = aw.bytes[3];
            regs[base + 4] = AbsByte::Const(0);
            regs[base + 5] = AbsByte::Const(0);
            regs[base + 6] = AbsByte::Const(0);
            regs[base + 7] = AbsByte::Const(0);
        }
        Width::W64 => {
            regs[base] = aw.bytes[0];
            regs[base + 1] = aw.bytes[1];
            regs[base + 2] = aw.bytes[2];
            regs[base + 3] = aw.bytes[3];
            regs[base + 4] = aw.bytes[4];
            regs[base + 5] = aw.bytes[5];
            regs[base + 6] = aw.bytes[6];
            regs[base + 7] = aw.bytes[7];
        }
    }
    proof {
        reveal(spec_write_reg_rel);
        assert forall|i: int| 0 <= i < 128 implies #[trigger] spec_abs_byte_wf(final(regs)@[i], num_nodes) by {
            assert(spec_abs_byte_wf(old(regs)@[i], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[0], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[1], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[2], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[3], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[4], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[5], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[6], num_nodes));
            assert(spec_abs_byte_wf(aw.bytes[7], num_nodes));
        };
        assert forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] spec_instantiate_regs(nodes, final(regs)@, env)
                == spec_write_reg_rel(
                    spec_instantiate_regs(nodes, old(regs)@, env),
                    reg,
                    w,
                    has_rex,
                    spec_instantiate_word(nodes, aw, env),
                )
        by {
            assert(spec_instantiate_regs(nodes, final(regs)@, env)
                =~= spec_write_reg_rel(
                    spec_instantiate_regs(nodes, old(regs)@, env),
                    reg,
                    w,
                    has_rex,
                    spec_instantiate_word(nodes, aw, env),
                ));
        };
    }
}

pub proof fn lemma_write_reg_rel_subsumes(
    regs_gen: Seq<SecByte>,
    regs_spec: Seq<SecByte>,
    reg: u8,
    w: Width,
    has_rex: bool,
    sw_gen: SecWord,
    sw_spec: SecWord,
)
    requires
        regs_gen.len() == 128,
        regs_spec.len() == 128,
        reg < 16u8,
        forall|i: int| 0 <= i < 128 ==> #[trigger] sec_byte_subsumes(regs_gen[i], regs_spec[i]),
        sec_word_subsumes(sw_gen, sw_spec, w),
    ensures
        spec_write_reg_rel(regs_gen, reg, w, has_rex, sw_gen).len() == 128,
        spec_write_reg_rel(regs_spec, reg, w, has_rex, sw_spec).len() == 128,
        forall|i: int| 0 <= i < 128 ==> #[trigger] sec_byte_subsumes(
            spec_write_reg_rel(regs_gen, reg, w, has_rex, sw_gen)[i],
            spec_write_reg_rel(regs_spec, reg, w, has_rex, sw_spec)[i],
        ),
{
    reveal(spec_write_reg_rel);
    let out_g = spec_write_reg_rel(regs_gen, reg, w, has_rex, sw_gen);
    let out_s = spec_write_reg_rel(regs_spec, reg, w, has_rex, sw_spec);
    assert forall|i: int| 0 <= i < 128 implies #[trigger] sec_byte_subsumes(out_g[i], out_s[i]) by {
        assert(sec_byte_subsumes(regs_gen[i], regs_spec[i]));
        assert(sec_byte_subsumes(sw_gen.bytes[0], sw_spec.bytes[0]));
        if w.spec_bytes() >= 2 {
            assert(sec_byte_subsumes(sw_gen.bytes[1], sw_spec.bytes[1]));
        }
        if w.spec_bytes() >= 4 {
            assert(sec_byte_subsumes(sw_gen.bytes[2], sw_spec.bytes[2]));
            assert(sec_byte_subsumes(sw_gen.bytes[3], sw_spec.bytes[3]));
        }
        if w.spec_bytes() >= 8 {
            assert(sec_byte_subsumes(sw_gen.bytes[4], sw_spec.bytes[4]));
            assert(sec_byte_subsumes(sw_gen.bytes[5], sw_spec.bytes[5]));
            assert(sec_byte_subsumes(sw_gen.bytes[6], sw_spec.bytes[6]));
            assert(sec_byte_subsumes(sw_gen.bytes[7], sw_spec.bytes[7]));
        }
    };
}

// ============================================================================
// Byte-Wise Bitwise / CMOV Abstract Word Helpers & Subsumption Lemmas
// ============================================================================

pub fn and_abs_byte(a: AbsByte, b: AbsByte) -> (out: AbsByte)
    ensures
        forall|n: int| spec_abs_byte_wf(a, n) && spec_abs_byte_wf(b, n) ==> #[trigger] spec_abs_byte_wf(out, n),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] sec_byte_subsumes(
                spec_instantiate_byte(nodes, out, env),
                spec_and_sec_byte(spec_instantiate_byte(nodes, a, env), spec_instantiate_byte(nodes, b, env)),
            ),
{
    let out = match (a, b) {
        (AbsByte::Const(0), _) | (_, AbsByte::Const(0)) => AbsByte::Const(0),
        (AbsByte::Const(va), AbsByte::Const(vb)) => AbsByte::Const(va & vb),
        (AbsByte::Const(0xff), x) | (x, AbsByte::Const(0xff)) => x,
        _ => AbsByte::Secret,
    };
    proof {
        assert forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] sec_byte_subsumes(
                spec_instantiate_byte(nodes, out, env),
                spec_and_sec_byte(spec_instantiate_byte(nodes, a, env), spec_instantiate_byte(nodes, b, env)),
            )
        by {
            if let SecByte::Public(u) = spec_instantiate_byte(nodes, a, env) {
                assert((0xffu8 & u) == u && (u & 0xffu8) == u && (0u8 & u) == 0u8 && (u & 0u8) == 0u8) by (bit_vector);
            }
            if let SecByte::Public(u) = spec_instantiate_byte(nodes, b, env) {
                assert((0xffu8 & u) == u && (u & 0xffu8) == u && (0u8 & u) == 0u8 && (u & 0u8) == 0u8) by (bit_vector);
            }
        };
    }
    out
}

pub fn or_abs_byte(a: AbsByte, b: AbsByte) -> (out: AbsByte)
    ensures
        forall|n: int| spec_abs_byte_wf(a, n) && spec_abs_byte_wf(b, n) ==> #[trigger] spec_abs_byte_wf(out, n),
        forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] sec_byte_subsumes(
                spec_instantiate_byte(nodes, out, env),
                spec_or_sec_byte(spec_instantiate_byte(nodes, a, env), spec_instantiate_byte(nodes, b, env)),
            ),
{
    let out = match (a, b) {
        (AbsByte::Const(0xff), _) | (_, AbsByte::Const(0xff)) => AbsByte::Const(0xff),
        (AbsByte::Const(va), AbsByte::Const(vb)) => AbsByte::Const(va | vb),
        (AbsByte::Const(0), x) | (x, AbsByte::Const(0)) => x,
        _ => AbsByte::Secret,
    };
    proof {
        assert forall|nodes: Seq<SymNode>, env: PubEnv|
            #[trigger] sec_byte_subsumes(
                spec_instantiate_byte(nodes, out, env),
                spec_or_sec_byte(spec_instantiate_byte(nodes, a, env), spec_instantiate_byte(nodes, b, env)),
            )
        by {
            if let SecByte::Public(u) = spec_instantiate_byte(nodes, a, env) {
                assert((0u8 | u) == u && (u | 0u8) == u && (0xffu8 | u) == 0xffu8 && (u | 0xffu8) == 0xffu8) by (bit_vector);
            }
            if let SecByte::Public(u) = spec_instantiate_byte(nodes, b, env) {
                assert((0u8 | u) == u && (u | 0u8) == u && (0xffu8 | u) == 0xffu8 && (u | 0xffu8) == 0xffu8) by (bit_vector);
            }
        };
    }
    out
}

pub fn cmov_merge_abs_byte(d: AbsByte, s: AbsByte) -> (out: AbsByte)
    ensures
        forall|n: int| spec_abs_byte_wf(d, n) && spec_abs_byte_wf(s, n) ==> #[trigger] spec_abs_byte_wf(out, n),
        forall|nodes: Seq<SymNode>, env: PubEnv| ({
            let bo = #[trigger] spec_instantiate_byte(nodes, out, env);
            let bd = spec_instantiate_byte(nodes, d, env);
            let bs = spec_instantiate_byte(nodes, s, env);
            sec_byte_subsumes(bo, bd)
                && sec_byte_subsumes(bo, bs)
                && sec_byte_subsumes(bo, if bd == bs { bd } else { SecByte::Secret })
        }),
{
    if abs_byte_eq_exec(d, s) { d } else { AbsByte::Secret }
}

pub proof fn lemma_extract_byte_width_mask(v: u64, w: Width, k: int)
    requires
        0 <= k < w.spec_bytes(),
    ensures
        spec_extract_byte(v & spec_width_mask(w), k) == spec_extract_byte(v, k),
{
    let mask = spec_width_mask(w);
    if k == 0 {
        assert((((v & mask) & 0xffu64) as u8) == ((v & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64;
    } else if k == 1 {
        assert(((((v & mask) >> 8u64) & 0xffu64) as u8) == (((v >> 8u64) & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64;
    } else if k == 2 {
        assert(((((v & mask) >> 16u64) & 0xffu64) as u8) == (((v >> 16u64) & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64;
    } else if k == 3 {
        assert(((((v & mask) >> 24u64) & 0xffu64) as u8) == (((v >> 24u64) & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64;
    } else if k == 4 {
        assert(((((v & mask) >> 32u64) & 0xffu64) as u8) == (((v >> 32u64) & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffff_ffff_ffff_ffffu64;
    } else if k == 5 {
        assert(((((v & mask) >> 40u64) & 0xffu64) as u8) == (((v >> 40u64) & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffff_ffff_ffff_ffffu64;
    } else if k == 6 {
        assert(((((v & mask) >> 48u64) & 0xffu64) as u8) == (((v >> 48u64) & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffff_ffff_ffff_ffffu64;
    } else {
        assert(((((v & mask) >> 56u64) & 0xffu64) as u8) == (((v >> 56u64) & 0xffu64) as u8)) by (bit_vector)
            requires mask == 0xffff_ffff_ffff_ffffu64;
    }
}

proof fn lemma_bv_extract_and_or(va: u64, vb: u64, k: int)
    requires
        0 <= k < 8,
    ensures
        spec_extract_byte(va & vb, k) == (spec_extract_byte(va, k) & spec_extract_byte(vb, k)),
        spec_extract_byte(va | vb, k) == (spec_extract_byte(va, k) | spec_extract_byte(vb, k)),
{
    if k == 0 {
        assert((((va & vb) & 0xffu64) as u8) == (((va & 0xffu64) as u8) & ((vb & 0xffu64) as u8))
            && (((va | vb) & 0xffu64) as u8) == (((va & 0xffu64) as u8) | ((vb & 0xffu64) as u8))) by (bit_vector);
    } else if k == 1 {
        assert(((((va & vb) >> 8u64) & 0xffu64) as u8) == ((((va >> 8u64) & 0xffu64) as u8) & (((vb >> 8u64) & 0xffu64) as u8))
            && ((((va | vb) >> 8u64) & 0xffu64) as u8) == ((((va >> 8u64) & 0xffu64) as u8) | (((vb >> 8u64) & 0xffu64) as u8))) by (bit_vector);
    } else if k == 2 {
        assert(((((va & vb) >> 16u64) & 0xffu64) as u8) == ((((va >> 16u64) & 0xffu64) as u8) & (((vb >> 16u64) & 0xffu64) as u8))
            && ((((va | vb) >> 16u64) & 0xffu64) as u8) == ((((va >> 16u64) & 0xffu64) as u8) | (((vb >> 16u64) & 0xffu64) as u8))) by (bit_vector);
    } else if k == 3 {
        assert(((((va & vb) >> 24u64) & 0xffu64) as u8) == ((((va >> 24u64) & 0xffu64) as u8) & (((vb >> 24u64) & 0xffu64) as u8))
            && ((((va | vb) >> 24u64) & 0xffu64) as u8) == ((((va >> 24u64) & 0xffu64) as u8) | (((vb >> 24u64) & 0xffu64) as u8))) by (bit_vector);
    } else if k == 4 {
        assert(((((va & vb) >> 32u64) & 0xffu64) as u8) == ((((va >> 32u64) & 0xffu64) as u8) & (((vb >> 32u64) & 0xffu64) as u8))
            && ((((va | vb) >> 32u64) & 0xffu64) as u8) == ((((va >> 32u64) & 0xffu64) as u8) | (((vb >> 32u64) & 0xffu64) as u8))) by (bit_vector);
    } else if k == 5 {
        assert(((((va & vb) >> 40u64) & 0xffu64) as u8) == ((((va >> 40u64) & 0xffu64) as u8) & (((vb >> 40u64) & 0xffu64) as u8))
            && ((((va | vb) >> 40u64) & 0xffu64) as u8) == ((((va >> 40u64) & 0xffu64) as u8) | (((vb >> 40u64) & 0xffu64) as u8))) by (bit_vector);
    } else if k == 6 {
        assert(((((va & vb) >> 48u64) & 0xffu64) as u8) == ((((va >> 48u64) & 0xffu64) as u8) & (((vb >> 48u64) & 0xffu64) as u8))
            && ((((va | vb) >> 48u64) & 0xffu64) as u8) == ((((va >> 48u64) & 0xffu64) as u8) | (((vb >> 48u64) & 0xffu64) as u8))) by (bit_vector);
    } else {
        assert(((((va & vb) >> 56u64) & 0xffu64) as u8) == ((((va >> 56u64) & 0xffu64) as u8) & (((vb >> 56u64) & 0xffu64) as u8))
            && ((((va | vb) >> 56u64) & 0xffu64) as u8) == ((((va >> 56u64) & 0xffu64) as u8) | (((vb >> 56u64) & 0xffu64) as u8))) by (bit_vector);
    }
}

pub(crate) proof fn lemma_and_or_sec_word_public_equiv(sw_a: SecWord, sw_b: SecWord, va: u64, vb: u64, w: Width)
    requires
        spec_word_to_public(sw_a, w) == Some(va),
        spec_word_to_public(sw_b, w) == Some(vb),
    ensures
        forall|k: int| 0 <= k < w.spec_bytes() ==>
            #[trigger] spec_and_sec_word(sw_a, sw_b).bytes[k]
                == spec_word_from_public((va & spec_width_mask(w)) & (vb & spec_width_mask(w))).bytes[k],
        forall|k: int| 0 <= k < w.spec_bytes() ==>
            #[trigger] spec_or_sec_word(sw_a, sw_b).bytes[k]
                == spec_word_from_public((va & spec_width_mask(w)) | (vb & spec_width_mask(w))).bytes[k],
        sec_word_subsumes(
            spec_and_sec_word(sw_a, sw_b),
            spec_word_from_public((va & spec_width_mask(w)) & (vb & spec_width_mask(w))),
            w,
        ),
        sec_word_subsumes(
            spec_or_sec_word(sw_a, sw_b),
            spec_word_from_public((va & spec_width_mask(w)) | (vb & spec_width_mask(w))),
            w,
        ),
{
    reveal(spec_word_to_public);
    let mask = spec_width_mask(w);
    let ra = (va & mask) & (vb & mask);
    let ro = (va & mask) | (vb & mask);
    assert(((va & mask) & (vb & mask)) == ((va & vb) & mask)
        && ((va & mask) | (vb & mask)) == ((va | vb) & mask)) by (bit_vector);

    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] spec_and_sec_word(sw_a, sw_b).bytes[k] == spec_word_from_public(ra).bytes[k]
    by {
        match w {
            Width::W8 => {
                if let (SecByte::Public(a0), SecByte::Public(b0)) = (sw_a.bytes[0], sw_b.bytes[0]) {
                    lemma_pack_extract_roundtrip(a0, 0, 0, 0, 0, 0, 0, 0);
                    lemma_pack_extract_roundtrip(b0, 0, 0, 0, 0, 0, 0, 0);
                }
            }
            Width::W16 => {
                if let (
                    SecByte::Public(a0), SecByte::Public(a1),
                    SecByte::Public(b0), SecByte::Public(b1),
                ) = (sw_a.bytes[0], sw_a.bytes[1], sw_b.bytes[0], sw_b.bytes[1]) {
                    lemma_pack_extract_roundtrip(a0, a1, 0, 0, 0, 0, 0, 0);
                    lemma_pack_extract_roundtrip(b0, b1, 0, 0, 0, 0, 0, 0);
                }
            }
            Width::W32 => {
                if let (
                    SecByte::Public(a0), SecByte::Public(a1), SecByte::Public(a2), SecByte::Public(a3),
                    SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3),
                ) = (
                    sw_a.bytes[0], sw_a.bytes[1], sw_a.bytes[2], sw_a.bytes[3],
                    sw_b.bytes[0], sw_b.bytes[1], sw_b.bytes[2], sw_b.bytes[3],
                ) {
                    lemma_pack_extract_roundtrip(a0, a1, a2, a3, 0, 0, 0, 0);
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, 0, 0, 0, 0);
                }
            }
            Width::W64 => {
                if let (
                    SecByte::Public(a0), SecByte::Public(a1), SecByte::Public(a2), SecByte::Public(a3),
                    SecByte::Public(a4), SecByte::Public(a5), SecByte::Public(a6), SecByte::Public(a7),
                ) = (
                    sw_a.bytes[0], sw_a.bytes[1], sw_a.bytes[2], sw_a.bytes[3],
                    sw_a.bytes[4], sw_a.bytes[5], sw_a.bytes[6], sw_a.bytes[7],
                ) {
                    lemma_pack_extract_roundtrip(a0, a1, a2, a3, a4, a5, a6, a7);
                }
                if let (
                    SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3),
                    SecByte::Public(b4), SecByte::Public(b5), SecByte::Public(b6), SecByte::Public(b7),
                ) = (
                    sw_b.bytes[0], sw_b.bytes[1], sw_b.bytes[2], sw_b.bytes[3],
                    sw_b.bytes[4], sw_b.bytes[5], sw_b.bytes[6], sw_b.bytes[7],
                ) {
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
                }
            }
        }
        let ca = spec_extract_byte(va, k);
        let cb = spec_extract_byte(vb, k);
        lemma_u8_and_zero_or_ff(ca);
        lemma_u8_and_zero_or_ff(cb);
        lemma_extract_byte_width_mask(va & vb, w, k);
        lemma_bv_extract_and_or(va, vb, k);
        if k == 0 {
            assert(sw_a.bytes[0] == SecByte::Public(ca) && sw_b.bytes[0] == SecByte::Public(cb));
        } else if k == 1 {
            assert(sw_a.bytes[1] == SecByte::Public(ca) && sw_b.bytes[1] == SecByte::Public(cb));
        } else if k == 2 {
            assert(sw_a.bytes[2] == SecByte::Public(ca) && sw_b.bytes[2] == SecByte::Public(cb));
        } else if k == 3 {
            assert(sw_a.bytes[3] == SecByte::Public(ca) && sw_b.bytes[3] == SecByte::Public(cb));
        } else if k == 4 {
            assert(sw_a.bytes[4] == SecByte::Public(ca) && sw_b.bytes[4] == SecByte::Public(cb));
        } else if k == 5 {
            assert(sw_a.bytes[5] == SecByte::Public(ca) && sw_b.bytes[5] == SecByte::Public(cb));
        } else if k == 6 {
            assert(sw_a.bytes[6] == SecByte::Public(ca) && sw_b.bytes[6] == SecByte::Public(cb));
        } else {
            assert(sw_a.bytes[7] == SecByte::Public(ca) && sw_b.bytes[7] == SecByte::Public(cb));
        }
    };

    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] spec_or_sec_word(sw_a, sw_b).bytes[k] == spec_word_from_public(ro).bytes[k]
    by {
        match w {
            Width::W8 => {
                if let (SecByte::Public(a0), SecByte::Public(b0)) = (sw_a.bytes[0], sw_b.bytes[0]) {
                    lemma_pack_extract_roundtrip(a0, 0, 0, 0, 0, 0, 0, 0);
                    lemma_pack_extract_roundtrip(b0, 0, 0, 0, 0, 0, 0, 0);
                }
            }
            Width::W16 => {
                if let (
                    SecByte::Public(a0), SecByte::Public(a1),
                    SecByte::Public(b0), SecByte::Public(b1),
                ) = (sw_a.bytes[0], sw_a.bytes[1], sw_b.bytes[0], sw_b.bytes[1]) {
                    lemma_pack_extract_roundtrip(a0, a1, 0, 0, 0, 0, 0, 0);
                    lemma_pack_extract_roundtrip(b0, b1, 0, 0, 0, 0, 0, 0);
                }
            }
            Width::W32 => {
                if let (
                    SecByte::Public(a0), SecByte::Public(a1), SecByte::Public(a2), SecByte::Public(a3),
                    SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3),
                ) = (
                    sw_a.bytes[0], sw_a.bytes[1], sw_a.bytes[2], sw_a.bytes[3],
                    sw_b.bytes[0], sw_b.bytes[1], sw_b.bytes[2], sw_b.bytes[3],
                ) {
                    lemma_pack_extract_roundtrip(a0, a1, a2, a3, 0, 0, 0, 0);
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, 0, 0, 0, 0);
                }
            }
            Width::W64 => {
                if let (
                    SecByte::Public(a0), SecByte::Public(a1), SecByte::Public(a2), SecByte::Public(a3),
                    SecByte::Public(a4), SecByte::Public(a5), SecByte::Public(a6), SecByte::Public(a7),
                ) = (
                    sw_a.bytes[0], sw_a.bytes[1], sw_a.bytes[2], sw_a.bytes[3],
                    sw_a.bytes[4], sw_a.bytes[5], sw_a.bytes[6], sw_a.bytes[7],
                ) {
                    lemma_pack_extract_roundtrip(a0, a1, a2, a3, a4, a5, a6, a7);
                }
                if let (
                    SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3),
                    SecByte::Public(b4), SecByte::Public(b5), SecByte::Public(b6), SecByte::Public(b7),
                ) = (
                    sw_b.bytes[0], sw_b.bytes[1], sw_b.bytes[2], sw_b.bytes[3],
                    sw_b.bytes[4], sw_b.bytes[5], sw_b.bytes[6], sw_b.bytes[7],
                ) {
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
                }
            }
        }
        let ca = spec_extract_byte(va, k);
        let cb = spec_extract_byte(vb, k);
        lemma_u8_and_zero_or_ff(ca);
        lemma_u8_and_zero_or_ff(cb);
        lemma_extract_byte_width_mask(va | vb, w, k);
        lemma_bv_extract_and_or(va, vb, k);
        if k == 0 {
            assert(sw_a.bytes[0] == SecByte::Public(ca) && sw_b.bytes[0] == SecByte::Public(cb));
        } else if k == 1 {
            assert(sw_a.bytes[1] == SecByte::Public(ca) && sw_b.bytes[1] == SecByte::Public(cb));
        } else if k == 2 {
            assert(sw_a.bytes[2] == SecByte::Public(ca) && sw_b.bytes[2] == SecByte::Public(cb));
        } else if k == 3 {
            assert(sw_a.bytes[3] == SecByte::Public(ca) && sw_b.bytes[3] == SecByte::Public(cb));
        } else if k == 4 {
            assert(sw_a.bytes[4] == SecByte::Public(ca) && sw_b.bytes[4] == SecByte::Public(cb));
        } else if k == 5 {
            assert(sw_a.bytes[5] == SecByte::Public(ca) && sw_b.bytes[5] == SecByte::Public(cb));
        } else if k == 6 {
            assert(sw_a.bytes[6] == SecByte::Public(ca) && sw_b.bytes[6] == SecByte::Public(cb));
        } else {
            assert(sw_a.bytes[7] == SecByte::Public(ca) && sw_b.bytes[7] == SecByte::Public(cb));
        }
    };

    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(spec_and_sec_word(sw_a, sw_b).bytes[k], spec_word_from_public(ra).bytes[k])
    by {
        assert(spec_and_sec_word(sw_a, sw_b).bytes[k] == spec_word_from_public(ra).bytes[k]);
    };
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(spec_or_sec_word(sw_a, sw_b).bytes[k], spec_word_from_public(ro).bytes[k])
    by {
        assert(spec_or_sec_word(sw_a, sw_b).bytes[k] == spec_word_from_public(ro).bytes[k]);
    };
}

pub fn and_abs_word(aw_a: AbsWord, aw_b: AbsWord, Ghost(num_nodes): Ghost<int>) -> (out: AbsWord)
    requires
        spec_abs_word_wf(aw_a, num_nodes),
        spec_abs_word_wf(aw_b, num_nodes),
    ensures
        spec_abs_word_wf(out, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv, w: Width|
            #[trigger] sec_word_subsumes(
                spec_instantiate_word(nodes, out, env),
                spec_and_sec_word(spec_instantiate_word(nodes, aw_a, env), spec_instantiate_word(nodes, aw_b, env)),
                w,
            ),
{
    let b0 = and_abs_byte(aw_a.bytes[0], aw_b.bytes[0]);
    let b1 = and_abs_byte(aw_a.bytes[1], aw_b.bytes[1]);
    let b2 = and_abs_byte(aw_a.bytes[2], aw_b.bytes[2]);
    let b3 = and_abs_byte(aw_a.bytes[3], aw_b.bytes[3]);
    let b4 = and_abs_byte(aw_a.bytes[4], aw_b.bytes[4]);
    let b5 = and_abs_byte(aw_a.bytes[5], aw_b.bytes[5]);
    let b6 = and_abs_byte(aw_a.bytes[6], aw_b.bytes[6]);
    let b7 = and_abs_byte(aw_a.bytes[7], aw_b.bytes[7]);
    proof {
        for_all_8_wf(aw_a, aw_b, num_nodes);
    }
    AbsWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] }
}

proof fn for_all_8_wf(a: AbsWord, b: AbsWord, n: int)
    requires
        spec_abs_word_wf(a, n),
        spec_abs_word_wf(b, n),
    ensures
        spec_abs_byte_wf(a.bytes[0], n) && spec_abs_byte_wf(b.bytes[0], n),
        spec_abs_byte_wf(a.bytes[1], n) && spec_abs_byte_wf(b.bytes[1], n),
        spec_abs_byte_wf(a.bytes[2], n) && spec_abs_byte_wf(b.bytes[2], n),
        spec_abs_byte_wf(a.bytes[3], n) && spec_abs_byte_wf(b.bytes[3], n),
        spec_abs_byte_wf(a.bytes[4], n) && spec_abs_byte_wf(b.bytes[4], n),
        spec_abs_byte_wf(a.bytes[5], n) && spec_abs_byte_wf(b.bytes[5], n),
        spec_abs_byte_wf(a.bytes[6], n) && spec_abs_byte_wf(b.bytes[6], n),
        spec_abs_byte_wf(a.bytes[7], n) && spec_abs_byte_wf(b.bytes[7], n),
{
}

pub fn or_abs_word(aw_a: AbsWord, aw_b: AbsWord, Ghost(num_nodes): Ghost<int>) -> (out: AbsWord)
    requires
        spec_abs_word_wf(aw_a, num_nodes),
        spec_abs_word_wf(aw_b, num_nodes),
    ensures
        spec_abs_word_wf(out, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv, w: Width|
            #[trigger] sec_word_subsumes(
                spec_instantiate_word(nodes, out, env),
                spec_or_sec_word(spec_instantiate_word(nodes, aw_a, env), spec_instantiate_word(nodes, aw_b, env)),
                w,
            ),
{
    let b0 = or_abs_byte(aw_a.bytes[0], aw_b.bytes[0]);
    let b1 = or_abs_byte(aw_a.bytes[1], aw_b.bytes[1]);
    let b2 = or_abs_byte(aw_a.bytes[2], aw_b.bytes[2]);
    let b3 = or_abs_byte(aw_a.bytes[3], aw_b.bytes[3]);
    let b4 = or_abs_byte(aw_a.bytes[4], aw_b.bytes[4]);
    let b5 = or_abs_byte(aw_a.bytes[5], aw_b.bytes[5]);
    let b6 = or_abs_byte(aw_a.bytes[6], aw_b.bytes[6]);
    let b7 = or_abs_byte(aw_a.bytes[7], aw_b.bytes[7]);
    proof {
        for_all_8_wf(aw_a, aw_b, num_nodes);
    }
    AbsWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] }
}

pub fn cmov_merge_abs_word(aw_d: AbsWord, aw_s: AbsWord, Ghost(num_nodes): Ghost<int>) -> (out: AbsWord)
    requires
        spec_abs_word_wf(aw_d, num_nodes),
        spec_abs_word_wf(aw_s, num_nodes),
    ensures
        spec_abs_word_wf(out, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv, w: Width|
            #[trigger] sec_word_subsumes(
                spec_instantiate_word(nodes, out, env),
                spec_instantiate_word(nodes, aw_d, env),
                w,
            ),
        forall|nodes: Seq<SymNode>, env: PubEnv, w: Width|
            #[trigger] sec_word_subsumes(
                spec_instantiate_word(nodes, out, env),
                spec_instantiate_word(nodes, aw_s, env),
                w,
            ),
        forall|nodes: Seq<SymNode>, env: PubEnv, w: Width|
            #[trigger] sec_word_subsumes(
                spec_instantiate_word(nodes, out, env),
                spec_cmov_merge_word(
                    spec_instantiate_word(nodes, aw_d, env),
                    spec_instantiate_word(nodes, aw_s, env),
                ),
                w,
            ),
{
    let b0 = cmov_merge_abs_byte(aw_d.bytes[0], aw_s.bytes[0]);
    let b1 = cmov_merge_abs_byte(aw_d.bytes[1], aw_s.bytes[1]);
    let b2 = cmov_merge_abs_byte(aw_d.bytes[2], aw_s.bytes[2]);
    let b3 = cmov_merge_abs_byte(aw_d.bytes[3], aw_s.bytes[3]);
    let b4 = cmov_merge_abs_byte(aw_d.bytes[4], aw_s.bytes[4]);
    let b5 = cmov_merge_abs_byte(aw_d.bytes[5], aw_s.bytes[5]);
    let b6 = cmov_merge_abs_byte(aw_d.bytes[6], aw_s.bytes[6]);
    let b7 = cmov_merge_abs_byte(aw_d.bytes[7], aw_s.bytes[7]);
    proof {
        for_all_8_wf(aw_d, aw_s, num_nodes);
    }
    AbsWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] }
}

// ============================================================================
// Public Word & Condition Extraction Checkers + ISA Masking Equivalence Lemmas
// ============================================================================

proof fn lemma_pack_extract_width_mask(v: u64, w: Width)
    ensures
        match w {
            Width::W8 => spec_pack_u64(spec_extract_byte(v, 0), 0, 0, 0, 0, 0, 0, 0) == (v & spec_width_mask(w)),
            Width::W16 => spec_pack_u64(spec_extract_byte(v, 0), spec_extract_byte(v, 1), 0, 0, 0, 0, 0, 0) == (v & spec_width_mask(w)),
            Width::W32 => spec_pack_u64(
                spec_extract_byte(v, 0), spec_extract_byte(v, 1),
                spec_extract_byte(v, 2), spec_extract_byte(v, 3),
                0, 0, 0, 0,
            ) == (v & spec_width_mask(w)),
            Width::W64 => spec_pack_u64(
                spec_extract_byte(v, 0), spec_extract_byte(v, 1),
                spec_extract_byte(v, 2), spec_extract_byte(v, 3),
                spec_extract_byte(v, 4), spec_extract_byte(v, 5),
                spec_extract_byte(v, 6), spec_extract_byte(v, 7),
            ) == (v & spec_width_mask(w)) && (v & spec_width_mask(w)) == v,
        },
{
    lemma_extract_pack_roundtrip_u64(v);
    assert((v & 0xffff_ffff_ffff_ffffu64) == v) by (bit_vector);
}

fn abs_byte_to_pub_opt(b: AbsByte) -> (out: Option<AbsBytePub>)
    ensures
        match out {
            None => true,
            Some(AbsBytePub::Const(c)) => b == AbsByte::Const(c),
            Some(AbsBytePub::SymByte { node, byte_idx }) => b == (AbsByte::PubExpr { node, byte_idx }),
        },
{
    match b {
        AbsByte::Const(c) => Some(AbsBytePub::Const(c)),
        AbsByte::PubExpr { node, byte_idx } => Some(AbsBytePub::SymByte { node, byte_idx }),
        _ => None,
    }
}

pub fn check_step_proves_eq(steps: &[VerifiedStep], eq_step: Option<u16>, n1: u16, n2: u16) -> (ok: bool)
    ensures
        ok ==> (
            n1 == n2
            || (eq_step.is_some()
                && (eq_step.unwrap() as int) < steps@.len()
                && (steps@[eq_step.unwrap() as int].out == (Constraint::Eq { a: n1, b: n2 })
                    || steps@[eq_step.unwrap() as int].out == (Constraint::Eq { a: n2, b: n1 })))
        ),
{
    if n1 == n2 {
        return true;
    }
    match eq_step {
        None => false,
        Some(si) => {
            if (si as usize) >= steps.len() {
                return false;
            }
            match steps[si as usize].out {
                Constraint::Eq { a, b } => (a == n1 && b == n2) || (a == n2 && b == n1),
                _ => false,
            }
        }
    }
}

#[verifier::rlimit(25)]
fn check_word_raw_node(
    nodes: &[SymNode],
    num_vars: u16,
    aw: AbsWord,
    w: Width,
    raw_node: u16,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_word_wf(aw, nodes@.len() as int),
        (raw_node as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv| ({
            let sw = #[trigger] spec_instantiate_word(nodes@, aw, env);
            let vn = spec_eval_node(nodes@, raw_node as nat, env);
            spec_word_to_public(sw, w).is_some()
                && (spec_word_to_public(sw, w).unwrap() & spec_width_mask(w)) == (vn & spec_width_mask(w))
                && (w == Width::W64 ==> spec_word_to_public(sw, w) == Some(vn))
        }),
{
    let nb = w.byte_len();
    // Fast Path 1: low `nb` bytes are `PubExpr { node: raw_node, byte_idx: k }`.
    let mut same_node = true;
    let mut k: usize = 0;
    while k < nb
        invariant
            0 <= k <= nb,
            nb == w.spec_bytes(),
            same_node ==> forall|j: int| 0 <= j < k ==>
                aw.bytes[j] == (AbsByte::PubExpr { node: raw_node, byte_idx: j as u8 }),
        decreases nb - k,
    {
        if !abs_byte_eq_exec(aw.bytes[k], AbsByte::PubExpr { node: raw_node, byte_idx: k as u8 }) {
            same_node = false;
        }
        k += 1;
    }
    if same_node {
        proof {
            assert forall|env: PubEnv| ({
                let sw = #[trigger] spec_instantiate_word(nodes@, aw, env);
                let vn = spec_eval_node(nodes@, raw_node as nat, env);
                spec_word_to_public(sw, w).is_some()
                    && (spec_word_to_public(sw, w).unwrap() & spec_width_mask(w)) == (vn & spec_width_mask(w))
                    && (w == Width::W64 ==> spec_word_to_public(sw, w) == Some(vn))
            }) by {
                reveal(spec_word_to_public);
                let vn = spec_eval_node(nodes@, raw_node as nat, env);
                lemma_pack_extract_width_mask(vn, w);
                let wm = spec_width_mask(w);
                assert(((vn & wm) & wm) == (vn & wm)) by (bit_vector);
                assert(aw.bytes[0] == (AbsByte::PubExpr { node: raw_node, byte_idx: 0u8 }));
                if nb >= 2 { assert(aw.bytes[1] == (AbsByte::PubExpr { node: raw_node, byte_idx: 1u8 })); }
                if nb >= 4 {
                    assert(aw.bytes[2] == (AbsByte::PubExpr { node: raw_node, byte_idx: 2u8 }));
                    assert(aw.bytes[3] == (AbsByte::PubExpr { node: raw_node, byte_idx: 3u8 }));
                }
                if nb >= 8 {
                    assert(aw.bytes[4] == (AbsByte::PubExpr { node: raw_node, byte_idx: 4u8 }));
                    assert(aw.bytes[5] == (AbsByte::PubExpr { node: raw_node, byte_idx: 5u8 }));
                    assert(aw.bytes[6] == (AbsByte::PubExpr { node: raw_node, byte_idx: 6u8 }));
                    assert(aw.bytes[7] == (AbsByte::PubExpr { node: raw_node, byte_idx: 7u8 }));
                }
            };
        }
        return true;
    }

    // Fast Path 2: low `nb` bytes are `Const(ck)` and `nodes[raw_node] == SymNode::Const(packed)`.
    let b0_opt = abs_byte_to_pub_opt(aw.bytes[0]);
    let b1_opt = if nb >= 2 { abs_byte_to_pub_opt(aw.bytes[1]) } else { Some(AbsBytePub::Const(0)) };
    let b2_opt = if nb >= 4 { abs_byte_to_pub_opt(aw.bytes[2]) } else { Some(AbsBytePub::Const(0)) };
    let b3_opt = if nb >= 4 { abs_byte_to_pub_opt(aw.bytes[3]) } else { Some(AbsBytePub::Const(0)) };
    let b4_opt = if nb >= 8 { abs_byte_to_pub_opt(aw.bytes[4]) } else { Some(AbsBytePub::Const(0)) };
    let b5_opt = if nb >= 8 { abs_byte_to_pub_opt(aw.bytes[5]) } else { Some(AbsBytePub::Const(0)) };
    let b6_opt = if nb >= 8 { abs_byte_to_pub_opt(aw.bytes[6]) } else { Some(AbsBytePub::Const(0)) };
    let b7_opt = if nb >= 8 { abs_byte_to_pub_opt(aw.bytes[7]) } else { Some(AbsBytePub::Const(0)) };

    let (Some(pb0), Some(pb1), Some(pb2), Some(pb3), Some(pb4), Some(pb5), Some(pb6), Some(pb7)) =
        (b0_opt, b1_opt, b2_opt, b3_opt, b4_opt, b5_opt, b6_opt, b7_opt)
    else {
        return false;
    };

    if let (
        AbsBytePub::Const(c0), AbsBytePub::Const(c1), AbsBytePub::Const(c2), AbsBytePub::Const(c3),
        AbsBytePub::Const(c4), AbsBytePub::Const(c5), AbsBytePub::Const(c6), AbsBytePub::Const(c7),
    ) = (pb0, pb1, pb2, pb3, pb4, pb5, pb6, pb7)
    {
        let packed = pack_u64(c0, c1, c2, c3, c4, c5, c6, c7);
        if sym_node_eq(nodes[raw_node as usize], SymNode::Const(packed)) {
            proof {
                assert forall|env: PubEnv| ({
                    let sw = #[trigger] spec_instantiate_word(nodes@, aw, env);
                    let vn = spec_eval_node(nodes@, raw_node as nat, env);
                    spec_word_to_public(sw, w).is_some()
                        && (spec_word_to_public(sw, w).unwrap() & spec_width_mask(w)) == (vn & spec_width_mask(w))
                        && (w == Width::W64 ==> spec_word_to_public(sw, w) == Some(vn))
                }) by {
                    reveal(spec_word_to_public);
                    lemma_eval_const_node(nodes@, raw_node as nat, packed, env);
                };
            }
            return true;
        }
    }

    // Fast Path 3: `nodes[raw_node] == SymNode::PackBytes { b0: pb0, ..., b7: pb7 }`.
    if sym_node_eq(
        nodes[raw_node as usize],
        SymNode::PackBytes { b0: pb0, b1: pb1, b2: pb2, b3: pb3, b4: pb4, b5: pb5, b6: pb6, b7: pb7 },
    ) {
        proof {
            assert(spec_node_wf(nodes@[raw_node as int], raw_node as int, num_vars as int));
            assert forall|env: PubEnv| ({
                let sw = #[trigger] spec_instantiate_word(nodes@, aw, env);
                let vn = spec_eval_node(nodes@, raw_node as nat, env);
                spec_word_to_public(sw, w).is_some()
                    && (spec_word_to_public(sw, w).unwrap() & spec_width_mask(w)) == (vn & spec_width_mask(w))
                    && (w == Width::W64 ==> spec_word_to_public(sw, w) == Some(vn))
            }) by {
                reveal(spec_word_to_public);
                reveal(spec_eval_node);
                reveal(spec_eval_pack_bytes_u64);
            };
        }
        return true;
    }
    false
}

/// Checks that `aw` evaluates to a public `w`-bit word whose masked value equals `nodes[hint.node]`
/// (either directly or via a proven equality step `hint.eq_step`).
pub fn check_word_pub_masked(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    aw: AbsWord,
    w: Width,
    hint: PubOpHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_word_wf(aw, nodes@.len() as int),
    ensures
        ok ==> (
            (hint.node as nat) < nodes@.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                    let sw = #[trigger] spec_instantiate_word(nodes@, aw, env);
                    let vn = spec_eval_node(nodes@, hint.node as nat, env);
                    spec_word_to_public(sw, w).is_some()
                        && (spec_word_to_public(sw, w).unwrap() & spec_width_mask(w)) == (vn & spec_width_mask(w))
                        && (w == Width::W64 ==> spec_word_to_public(sw, w) == Some(vn))
                }))
        ),
{
    if (hint.node as usize) >= nodes.len() {
        return false;
    }
    match hint.eq_step {
        None => check_word_raw_node(nodes, num_vars, aw, w, hint.node),
        Some(si) => {
            if (si as usize) >= steps.len() {
                return false;
            }
            let raw_n = match steps[si as usize].out {
                Constraint::Eq { a, b } => {
                    if b == hint.node { a } else if a == hint.node { b } else { return false; }
                }
                _ => return false,
            };
            if (raw_n as usize) >= nodes.len() {
                return false;
            }
            if !check_word_raw_node(nodes, num_vars, aw, w, raw_n) {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies ({
                        let sw = #[trigger] spec_instantiate_word(nodes@, aw, env);
                        let vn = spec_eval_node(nodes@, hint.node as nat, env);
                        spec_word_to_public(sw, w).is_some()
                            && (spec_word_to_public(sw, w).unwrap() & spec_width_mask(w)) == (vn & spec_width_mask(w))
                            && (w == Width::W64 ==> spec_word_to_public(sw, w) == Some(vn))
                    })
                by {
                    assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                };
            }
            true
        }
    }
}

pub(crate) proof fn lemma_isa_width_mask_invariance(
    w: Width,
    a1: u64,
    a2: u64,
    b1: u64,
    b2: u64,
)
    requires
        (a1 & spec_width_mask(w)) == (a2 & spec_width_mask(w)),
        (b1 & spec_width_mask(w)) == (b2 & spec_width_mask(w)),
    ensures
        forall|op: AluOp, cf: bool, df: bool|
            #[trigger] spec_compute_alu(op, w, a1, b1, cf, df) == spec_compute_alu(op, w, a2, b2, cf, df),
        forall|uop: UnaryOp, f: ArchFlags|
            #[trigger] spec_compute_unary(uop, w, a1, f) == spec_compute_unary(uop, w, a2, f),
        forall|sop: ShiftOp, rc: u8, f: ArchFlags|
            #[trigger] spec_compute_shift(sop, w, a1, rc, f) == spec_compute_shift(sop, w, a2, rc, f),
        forall|left: bool, rc: u8, f: ArchFlags|
            #[trigger] spec_compute_double_shift(left, w, a1, b1, rc, f) == spec_compute_double_shift(left, w, a2, b2, rc, f),
        forall|signed: bool|
            #[trigger] spec_compute_mul128(signed, w, a1, b1) == spec_compute_mul128(signed, w, a2, b2),
        forall|dst_w: Width|
            #[trigger] spec_sign_extend(a1, w, dst_w) == spec_sign_extend(a2, w, dst_w),
        ((a1 & spec_width_sign_bit(w)) != 0u64) == ((a2 & spec_width_sign_bit(w)) != 0u64),
{
    reveal(spec_compute_alu);
    reveal(spec_compute_unary);
    reveal(spec_compute_shift);
    reveal(spec_compute_double_shift);
    reveal(spec_compute_mul128);
    let mask = spec_width_mask(w);
    let sb = spec_width_sign_bit(w);
    assert((sb & mask) == sb && ((a1 & sb) == ((a1 & mask) & sb)) && ((a2 & sb) == ((a2 & mask) & sb))) by (bit_vector)
        requires
            (mask == 0xffu64 && sb == 0x80u64)
            || (mask == 0xffffu64 && sb == 0x8000u64)
            || (mask == 0xffff_ffffu64 && sb == 0x8000_0000u64)
            || (mask == 0xffff_ffff_ffff_ffffu64 && sb == 0x8000_0000_0000_0000u64);
}

pub(crate) proof fn lemma_bt_width_mask_invariance(w: Width, a1: u64, a2: u64, b1: u64, b2: u64)
    requires
        w != Width::W8,
        (a1 & spec_width_mask(w)) == (a2 & spec_width_mask(w)),
        (b1 & spec_width_mask(w)) == (b2 & spec_width_mask(w)),
    ensures
        ({
            let bits = spec_width_bits(w);
            let bidx1 = b1 & bits.wrapping_sub(1u64);
            let bidx2 = b2 & bits.wrapping_sub(1u64);
            bidx1 == bidx2
                && (((a1 >> bidx1) & 1u64) != 0u64) == (((a2 >> bidx2) & 1u64) != 0u64)
                && ((a1 | (1u64 << bidx1)) & spec_width_mask(w)) == ((a2 | (1u64 << bidx2)) & spec_width_mask(w))
        }),
{
    let mask = spec_width_mask(w);
    let bm = spec_width_bits(w).wrapping_sub(1u64);
    assert(
        (b1 & bm) == ((b1 & mask) & bm)
        && (b2 & bm) == ((b2 & mask) & bm)
        && (((a1 >> (b1 & bm)) & 1u64) == (((a1 & mask) >> (b1 & bm)) & 1u64))
        && (((a2 >> (b2 & bm)) & 1u64) == (((a2 & mask) >> (b2 & bm)) & 1u64))
        && (((a1 | (1u64 << (b1 & bm))) & mask) == (((a1 & mask) | (1u64 << (b1 & bm))) & mask))
        && (((a2 | (1u64 << (b2 & bm))) & mask) == (((a2 & mask) | (1u64 << (b2 & bm))) & mask))
    ) by (bit_vector)
        requires
            (mask == 0xffffu64 && bm == 15u64)
            || (mask == 0xffff_ffffu64 && bm == 31u64)
            || (mask == 0xffff_ffff_ffff_ffffu64 && bm == 63u64);
}

proof fn lemma_cond_non_secret_implies_public(
    cc: u8,
    cf: AbsFlag,
    pf: AbsFlag,
    zf: AbsFlag,
    sf: AbsFlag,
    of: AbsFlag,
    rf: RelFlags,
)
    requires
        spec_cond_flags_non_secret(cc, cf, pf, zf, sf, of),
        !matches!(cf, AbsFlag::Secret) ==> !matches!(rf.cf, SecBit::Secret),
        !matches!(pf, AbsFlag::Secret) ==> !matches!(rf.pf, SecBit::Secret),
        !matches!(zf, AbsFlag::Secret) ==> !matches!(rf.zf, SecBit::Secret),
        !matches!(sf, AbsFlag::Secret) ==> !matches!(rf.sf, SecBit::Secret),
        !matches!(of, AbsFlag::Secret) ==> !matches!(rf.of, SecBit::Secret),
    ensures
        !matches!(spec_eval_cond_ct(rf, cc), SecBit::Secret),
        spec_eval_cond_ct(rf, cc) == SecBit::Public(spec_eval_cond_node(cc, rf.cf, rf.pf, rf.zf, rf.sf, rf.of) != 0u64),
        spec_eval_cond_node(cc, rf.cf, rf.pf, rf.zf, rf.sf, rf.of) == 0u64
            || spec_eval_cond_node(cc, rf.cf, rf.pf, rf.zf, rf.sf, rf.of) == 1u64,
{
    reveal(spec_eval_cond_node);
    let low = cc & 0xfu8;
    assert(low < 16u8) by (bit_vector)
        requires low == (cc & 0xfu8);
}

pub proof fn lemma_cond_code_node_is_public(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    sf: SymFlags,
    cc: u8,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::CondCode {
            cc, cf: sf.cf, pf: sf.pf, zf: sf.zf, sf: sf.sf, of: sf.of,
        }),
    ensures
        spec_eval_cond_ct(spec_instantiate_flags(nodes, sf, env), cc)
            == SecBit::Public(spec_eval_node(nodes, idx, env) != 0u64),
        spec_eval_node(nodes, idx, env) == 0u64 || spec_eval_node(nodes, idx, env) == 1u64,
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    let rf = spec_instantiate_flags(nodes, sf, env);
    lemma_eval_cond_code_node(nodes, idx, cc, sf.cf, sf.pf, sf.zf, sf.sf, sf.of, env);
    assert(spec_eval_node(nodes, idx, env) == spec_eval_cond_node(cc, rf.cf, rf.pf, rf.zf, rf.sf, rf.of));
    lemma_cond_non_secret_implies_public(cc, sf.cf, sf.pf, sf.zf, sf.sf, sf.of, rf);
}

pub fn eval_sym_cond_pub(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    sf: SymFlags,
    cc: u8,
    cond_node_opt: Option<u16>,
    flag_eq_step: Option<u16>,
) -> (out: Option<AbsFlagPub>)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_sym_flags_wf(sf, nodes@.len() as int),
    ensures
        match out {
            None => true,
            Some(cp) => (
                spec_abs_flag_pub_wf(cp, nodes@.len() as int)
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                        #[trigger] spec_eval_cond_ct(spec_instantiate_flags(nodes@, sf, env), cc)
                            == SecBit::Public(spec_eval_abs_flag_pub(nodes@, cp, env)))
            ),
        },
{
    // First check if `sf` already resolves `cc` to a concrete constant `bool`.
    let rf_const = RelFlags {
        cf: match sf.cf { AbsFlag::Const(b) => SecBit::Public(b), _ => SecBit::Secret },
        pf: match sf.pf { AbsFlag::Const(b) => SecBit::Public(b), _ => SecBit::Secret },
        af: SecBit::Secret,
        zf: match sf.zf { AbsFlag::Const(b) => SecBit::Public(b), _ => SecBit::Secret },
        sf: match sf.sf { AbsFlag::Const(b) => SecBit::Public(b), _ => SecBit::Secret },
        of: match sf.of { AbsFlag::Const(b) => SecBit::Public(b), _ => SecBit::Secret },
        df: SecBit::Secret,
    };
    let c_eval = eval_cond_ct(rf_const, cc);
    if let SecBit::Public(cb) = c_eval {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies #[trigger] spec_eval_cond_ct(spec_instantiate_flags(nodes@, sf, env), cc)
                    == SecBit::Public(cb)
            by {
                lemma_eval_cond_ct_approx(rf_const, spec_instantiate_flags(nodes@, sf, env), cc, cb);
            };
        }
        return Some(AbsFlagPub::Const(cb));
    }

    let Some(cn) = cond_node_opt else { return None; };
    if (cn as usize) >= nodes.len() {
        return None;
    }
    if !sym_node_eq(
        nodes[cn as usize],
        SymNode::CondCode { cc, cf: sf.cf, pf: sf.pf, zf: sf.zf, sf: sf.sf, of: sf.of },
    ) {
        return None;
    }
    if let Some(si) = flag_eq_step {
        if (si as usize) >= steps.len() {
            return None;
        }
        if let Constraint::FlagEq { flag_node, val } = steps[si as usize].out {
            if flag_node == cn {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies #[trigger] spec_eval_cond_ct(spec_instantiate_flags(nodes@, sf, env), cc)
                            == SecBit::Public(val)
                    by {
                        lemma_cond_code_node_is_public(nodes@, num_vars as int, cn as nat, sf, cc, env);
                        assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                    };
                }
                return Some(AbsFlagPub::Const(val));
            }
        }
        return None;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies #[trigger] spec_eval_cond_ct(spec_instantiate_flags(nodes@, sf, env), cc)
                == SecBit::Public(spec_eval_abs_flag_pub(nodes@, AbsFlagPub::Sym(cn), env))
        by {
            lemma_cond_code_node_is_public(nodes@, num_vars as int, cn as nat, sf, cc, env);
        };
    }
    Some(AbsFlagPub::Sym(cn))
}

} // verus!
