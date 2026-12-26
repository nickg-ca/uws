//! Constraints, `ProofRule` AST, bitvector lemmas, `spec_eval_node` lemmas, and flag bridges.

use super::dag::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Constraints, Bitvector Lemmas, & Verus-Verified Proof-Step Checker
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Constraint {
    Eq { a: u16, b: u16 },
    Ne { a: u16, b: u16 },
    Ule { a: u16, b: u16 },
    Ult { a: u16, b: u16 },
    NoOverflowAdd { a: u16, b: u16 },
    RegionValid { base: u16, len: u16 },
    Disjoint { b1: u16, l1: u16, b2: u16, l2: u16 },
    FlagEq { flag_node: u16, val: bool },
    DivValid { signed: bool, w: Width, lo: u16, hi: u16, div: u16 },
}

#[allow(inconsistent_fields)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofRule {
    Premise { idx: u16 },
    CopyStep { idx: u16 },
    EqRefl,
    EqSym { idx: u16 },
    EqTrans { idx1: u16, idx2: u16 },
    NeSym { idx: u16 },
    SubstConstraint { c_idx: u16, eq_idx: u16 },
    Congruence { eq1: Option<u16>, eq2: Option<u16>, eq3: Option<u16>, feq: Option<u16> },
    EvalConst { eq1: Option<u16>, eq2: Option<u16>, eq3: Option<u16> },
    OrderBasic { p1: Option<u16>, p2: Option<u16> },
    SuccPredOrder { p_idx: u16, const_node: u16 },
    OverflowAndRegion { p1: u16, p2: Option<u16>, p3: Option<u16>, p4: Option<u16> },
    AddSubOrder { p1: u16, p2: Option<u16>, p3: Option<u16> },
    BitwiseShiftMul { p1: Option<u16>, p2: Option<u16> },
    RingAddrId { aux_node: Option<u16> },
    SubEqAddIff { p_idx: u16 },
    DisjointRule { p1: u16, p2: Option<u16>, p3: Option<u16>, p4: Option<u16>, p5: Option<u16> },
    FlagBridge { p_idx: Option<u16>, ule_a: Option<u16>, ule_b: Option<u16> },
    /// Finite case-split over concrete `.rdata` bytes: if `limit_step` proves `Ult(var_node, Const(N))`
    /// (`1 <= N <= 64`) and `out` (`Ule`/`Ult`/`NoOverflowAdd`) evaluates to `true` for every
    /// `var_node in 0..N` using concrete `rdata`, then `out` holds for all `env` matching `rdata`.
    RdataFiniteCheck { var_node: u16, limit_step: u16 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedStep {
    pub out: Constraint,
    pub rule: ProofRule,
}

pub fn constraint_eq_exec(x: Constraint, y: Constraint) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (Constraint::Eq { a: a1, b: b1 }, Constraint::Eq { a: a2, b: b2 }) => a1 == a2 && b1 == b2,
        (Constraint::Ne { a: a1, b: b1 }, Constraint::Ne { a: a2, b: b2 }) => a1 == a2 && b1 == b2,
        (Constraint::Ule { a: a1, b: b1 }, Constraint::Ule { a: a2, b: b2 }) => a1 == a2 && b1 == b2,
        (Constraint::Ult { a: a1, b: b1 }, Constraint::Ult { a: a2, b: b2 }) => a1 == a2 && b1 == b2,
        (Constraint::NoOverflowAdd { a: a1, b: b1 }, Constraint::NoOverflowAdd { a: a2, b: b2 }) => a1 == a2 && b1 == b2,
        (Constraint::RegionValid { base: a1, len: b1 }, Constraint::RegionValid { base: a2, len: b2 }) => a1 == a2 && b1 == b2,
        (
            Constraint::Disjoint { b1: x1, l1: y1, b2: x2, l2: y2 },
            Constraint::Disjoint { b1: u1, l1: v1, b2: u2, l2: v2 },
        ) => x1 == u1 && y1 == v1 && x2 == u2 && y2 == v2,
        (Constraint::FlagEq { flag_node: f1, val: v1 }, Constraint::FlagEq { flag_node: f2, val: v2 }) => f1 == f2 && v1 == v2,
        (
            Constraint::DivValid { signed: s1, w: w1, lo: l1, hi: h1, div: d1 },
            Constraint::DivValid { signed: s2, w: w2, lo: l2, hi: h2, div: d2 },
        ) => s1 == s2 && width_eq_exec(w1, w2) && l1 == l2 && h1 == h2 && d1 == d2,
        _ => false,
    }
}

pub open spec fn spec_constraint_wf(c: Constraint, num_nodes: int) -> bool {
    match c {
        Constraint::Eq { a, b }
        | Constraint::Ne { a, b }
        | Constraint::Ule { a, b }
        | Constraint::Ult { a, b }
        | Constraint::NoOverflowAdd { a, b }
        | Constraint::RegionValid { base: a, len: b } =>
            (a as int) < num_nodes && (b as int) < num_nodes,
        Constraint::Disjoint { b1, l1, b2, l2 } =>
            (b1 as int) < num_nodes
            && (l1 as int) < num_nodes
            && (b2 as int) < num_nodes
            && (l2 as int) < num_nodes,
        Constraint::FlagEq { flag_node, .. } => (flag_node as int) < num_nodes,
        Constraint::DivValid { lo, hi, div, .. } =>
            (lo as int) < num_nodes && (hi as int) < num_nodes && (div as int) < num_nodes,
    }
}

pub fn check_constraint_wf(c: Constraint, num_nodes: usize) -> (ok: bool)
    ensures ok == spec_constraint_wf(c, num_nodes as int),
{
    match c {
        Constraint::Eq { a, b }
        | Constraint::Ne { a, b }
        | Constraint::Ule { a, b }
        | Constraint::Ult { a, b }
        | Constraint::NoOverflowAdd { a, b }
        | Constraint::RegionValid { base: a, len: b } =>
            (a as usize) < num_nodes && (b as usize) < num_nodes,
        Constraint::Disjoint { b1, l1, b2, l2 } =>
            (b1 as usize) < num_nodes
            && (l1 as usize) < num_nodes
            && (b2 as usize) < num_nodes
            && (l2 as usize) < num_nodes,
        Constraint::FlagEq { flag_node, .. } => (flag_node as usize) < num_nodes,
        Constraint::DivValid { lo, hi, div, .. } =>
            (lo as usize) < num_nodes && (hi as usize) < num_nodes && (div as usize) < num_nodes,
    }
}

pub open spec fn spec_constraints_wf(cs: Seq<Constraint>, num_nodes: int) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> #[trigger] spec_constraint_wf(cs[i], num_nodes)
}

pub fn check_constraints_wf(cs: &[Constraint], num_nodes: usize) -> (ok: bool)
    ensures ok == spec_constraints_wf(cs@, num_nodes as int),
{
    let mut i: usize = 0;
    while i < cs.len()
        invariant
            0 <= i <= cs@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] spec_constraint_wf(cs@[j], num_nodes as int),
        decreases cs@.len() - i,
    {
        if !check_constraint_wf(cs[i], num_nodes) {
            proof {
                assert(!spec_constraint_wf(cs@[i as int], num_nodes as int));
            }
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_eval_constraint(nodes: Seq<SymNode>, c: Constraint, env: PubEnv) -> bool {
    match c {
        Constraint::Eq { a, b } =>
            spec_eval_node(nodes, a as nat, env) == spec_eval_node(nodes, b as nat, env),
        Constraint::Ne { a, b } =>
            spec_eval_node(nodes, a as nat, env) != spec_eval_node(nodes, b as nat, env),
        Constraint::Ule { a, b } =>
            spec_eval_node(nodes, a as nat, env) <= spec_eval_node(nodes, b as nat, env),
        Constraint::Ult { a, b } =>
            spec_eval_node(nodes, a as nat, env) < spec_eval_node(nodes, b as nat, env),
        Constraint::NoOverflowAdd { a, b } =>
            (spec_eval_node(nodes, a as nat, env) as int)
                + (spec_eval_node(nodes, b as nat, env) as int) <= (u64::MAX as int),
        Constraint::RegionValid { base, len } =>
            (spec_eval_node(nodes, base as nat, env) as int)
                + (spec_eval_node(nodes, len as nat, env) as int) <= (u64::MAX as int) + 1,
        Constraint::Disjoint { b1, l1, b2, l2 } =>
            spec_ranges_disjoint(
                spec_eval_node(nodes, b1 as nat, env),
                spec_eval_node(nodes, l1 as nat, env) as nat,
                spec_eval_node(nodes, b2 as nat, env),
                spec_eval_node(nodes, l2 as nat, env) as nat,
            ),
        Constraint::FlagEq { flag_node, val } =>
            spec_eval_flag_node(nodes, flag_node as nat, env) == val,
        Constraint::DivValid { signed, w, lo, hi, div } =>
            spec_compute_div(
                signed,
                w,
                spec_eval_node(nodes, lo as nat, env),
                spec_eval_node(nodes, hi as nat, env),
                spec_eval_node(nodes, div as nat, env),
            ).is_some(),
    }
}

pub open spec fn spec_all_constraints_hold(nodes: Seq<SymNode>, cs: Seq<Constraint>, env: PubEnv) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> #[trigger] spec_eval_constraint(nodes, cs[i], env)
}

pub open spec fn spec_steps_hold_prefix(
    nodes: Seq<SymNode>,
    steps: Seq<VerifiedStep>,
    bound: int,
    env: PubEnv,
) -> bool {
    forall|i: int| 0 <= i < bound ==> #[trigger] spec_eval_constraint(nodes, steps[i].out, env)
}

pub open spec fn spec_steps_wf_prefix(
    steps: Seq<VerifiedStep>,
    bound: int,
    num_nodes: int,
) -> bool {
    forall|i: int| 0 <= i < bound ==> #[trigger] spec_constraint_wf(steps[i].out, num_nodes)
}

pub open spec fn spec_map_constraint(c: Constraint, node_map: Seq<u16>) -> Constraint {
    match c {
        Constraint::Eq { a, b } => Constraint::Eq { a: node_map[a as int], b: node_map[b as int] },
        Constraint::Ne { a, b } => Constraint::Ne { a: node_map[a as int], b: node_map[b as int] },
        Constraint::Ule { a, b } => Constraint::Ule { a: node_map[a as int], b: node_map[b as int] },
        Constraint::Ult { a, b } => Constraint::Ult { a: node_map[a as int], b: node_map[b as int] },
        Constraint::NoOverflowAdd { a, b } =>
            Constraint::NoOverflowAdd { a: node_map[a as int], b: node_map[b as int] },
        Constraint::RegionValid { base, len } =>
            Constraint::RegionValid { base: node_map[base as int], len: node_map[len as int] },
        Constraint::Disjoint { b1, l1, b2, l2 } => Constraint::Disjoint {
            b1: node_map[b1 as int],
            l1: node_map[l1 as int],
            b2: node_map[b2 as int],
            l2: node_map[l2 as int],
        },
        Constraint::FlagEq { flag_node, val } =>
            Constraint::FlagEq { flag_node: node_map[flag_node as int], val },
        Constraint::DivValid { signed, w, lo, hi, div } => Constraint::DivValid {
            signed,
            w,
            lo: node_map[lo as int],
            hi: node_map[hi as int],
            div: node_map[div as int],
        },
    }
}

pub fn map_constraint_exec(c: Constraint, node_map: &[u16]) -> (mc: Constraint)
    requires
        spec_constraint_wf(c, node_map@.len() as int),
    ensures
        mc == spec_map_constraint(c, node_map@),
{
    match c {
        Constraint::Eq { a, b } => Constraint::Eq { a: node_map[a as usize], b: node_map[b as usize] },
        Constraint::Ne { a, b } => Constraint::Ne { a: node_map[a as usize], b: node_map[b as usize] },
        Constraint::Ule { a, b } => Constraint::Ule { a: node_map[a as usize], b: node_map[b as usize] },
        Constraint::Ult { a, b } => Constraint::Ult { a: node_map[a as usize], b: node_map[b as usize] },
        Constraint::NoOverflowAdd { a, b } =>
            Constraint::NoOverflowAdd { a: node_map[a as usize], b: node_map[b as usize] },
        Constraint::RegionValid { base, len } =>
            Constraint::RegionValid { base: node_map[base as usize], len: node_map[len as usize] },
        Constraint::Disjoint { b1, l1, b2, l2 } => Constraint::Disjoint {
            b1: node_map[b1 as usize],
            l1: node_map[l1 as usize],
            b2: node_map[b2 as usize],
            l2: node_map[l2 as usize],
        },
        Constraint::FlagEq { flag_node, val } =>
            Constraint::FlagEq { flag_node: node_map[flag_node as usize], val },
        Constraint::DivValid { signed, w, lo, hi, div } => Constraint::DivValid {
            signed,
            w,
            lo: node_map[lo as usize],
            hi: node_map[hi as usize],
            div: node_map[div as usize],
        },
    }
}

pub proof fn lemma_mapped_constraint_sound(
    dst_nodes: Seq<SymNode>,
    dst_len: nat,
    dst_num_vars: nat,
    src_nodes: Seq<SymNode>,
    src_num_vars: nat,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
    env_src: PubEnv,
    c_dst: Constraint,
)
    requires
        spec_nodes_wf(dst_nodes, dst_num_vars as int),
        spec_nodes_wf(src_nodes, src_num_vars as int),
        dst_len <= dst_nodes.len(),
        node_map.len() == dst_len,
        var_subst.len() == dst_num_vars,
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map[j] as nat) < src_nodes.len()
            && spec_node_embed_step_ok(dst_nodes[j], j, src_nodes, var_subst, node_map),
        spec_constraint_wf(c_dst, dst_len as int),
    ensures
        spec_eval_constraint(dst_nodes, c_dst, spec_subst_env(src_nodes, var_subst, env_src))
            == spec_eval_constraint(src_nodes, spec_map_constraint(c_dst, node_map), env_src),
{
    match c_dst {
        Constraint::Eq { a, b }
        | Constraint::Ne { a, b }
        | Constraint::Ule { a, b }
        | Constraint::Ult { a, b }
        | Constraint::NoOverflowAdd { a, b }
        | Constraint::RegionValid { base: a, len: b } => {
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, a as nat);
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, b as nat);
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, b1 as nat);
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, l1 as nat);
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, b2 as nat);
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, l2 as nat);
        }
        Constraint::FlagEq { flag_node, .. } => {
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, flag_node as nat);
        }
        Constraint::DivValid { lo, hi, div, .. } => {
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, lo as nat);
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, hi as nat);
            lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, div as nat);
        }
    }
}

pub fn check_mapped_constraints_proven(
    dst_cs: &[Constraint],
    dst_len: usize,
    node_map: &[u16],
    src_steps: &[VerifiedStep],
    proof_indices: &[u16],
) -> (ok: bool)
    requires
        node_map@.len() == dst_len,
    ensures
        ok ==> (
            proof_indices@.len() == dst_cs@.len()
            && spec_constraints_wf(dst_cs@, dst_len as int)
            && (forall|i: int| 0 <= i < dst_cs@.len() ==> {
                let pidx = #[trigger] proof_indices@[i] as int;
                0 <= pidx < src_steps@.len()
                    && src_steps@[pidx].out == spec_map_constraint(dst_cs@[i], node_map@)
            })
        ),
{
    if proof_indices.len() != dst_cs.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < dst_cs.len()
        invariant
            0 <= i <= dst_cs@.len(),
            proof_indices@.len() == dst_cs@.len(),
            node_map@.len() == dst_len,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_constraint_wf(dst_cs@[j], dst_len as int),
            forall|j: int| 0 <= j < i ==> {
                let pidx = #[trigger] proof_indices@[j] as int;
                0 <= pidx < src_steps@.len()
                    && src_steps@[pidx].out == spec_map_constraint(dst_cs@[j], node_map@)
            },
        decreases dst_cs@.len() - i,
    {
        let c = dst_cs[i];
        if !check_constraint_wf(c, dst_len) {
            return false;
        }
        let pidx = proof_indices[i] as usize;
        if pidx >= src_steps.len() {
            return false;
        }
        let mc = map_constraint_exec(c, node_map);
        if !constraint_eq_exec(src_steps[pidx].out, mc) {
            return false;
        }
        i += 1;
    }
    true
}

// ----------------------------------------------------------------------------
// Standalone Isolated Bitvector & Modular Arithmetic Lemmas (`by (bit_vector)`)
// ----------------------------------------------------------------------------

pub proof fn lemma_extract_pack_roundtrip_u64(v: u64)
    ensures
        spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 3),
            spec_extract_byte(v, 4),
            spec_extract_byte(v, 5),
            spec_extract_byte(v, 6),
            spec_extract_byte(v, 7),
        ) == v,
        spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 3),
            0u8, 0u8, 0u8, 0u8,
        ) == (v & 0xffff_ffffu64),
        spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        ) == (v & 0xffffu64),
        spec_pack_u64(
            spec_extract_byte(v, 0),
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        ) == (v & 0xffu64),
{
    assert(
        spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 3),
            spec_extract_byte(v, 4),
            spec_extract_byte(v, 5),
            spec_extract_byte(v, 6),
            spec_extract_byte(v, 7),
        ) == v
        && spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 3),
            0u8, 0u8, 0u8, 0u8,
        ) == (v & 0xffff_ffffu64)
        && spec_pack_u64(
            spec_extract_byte(v, 0),
            spec_extract_byte(v, 1),
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        ) == (v & 0xffffu64)
        && spec_pack_u64(
            spec_extract_byte(v, 0),
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        ) == (v & 0xffu64)
    ) by (bit_vector);
}

pub(crate) proof fn lemma_u64_add_sub_eq_wrapping(a: u64, b: u64)
    ensures
        add(a, b) == a.wrapping_add(b),
        sub(a, b) == a.wrapping_sub(b),
{
    let ua: u128 = a as u128;
    let ub: u128 = b as u128;
    let s: u128 = add(ua, ub);
    let r_add: u128 = if s >= 0x1_0000_0000_0000_0000u128 {
        sub(s, 0x1_0000_0000_0000_0000u128)
    } else {
        s
    };
    let r_sub: u128 = if ua >= ub {
        sub(ua, ub)
    } else {
        sub(add(ua, 0x1_0000_0000_0000_0000u128), ub)
    };
    assert(
        r_add < 0x1_0000_0000_0000_0000u128
        && r_sub < 0x1_0000_0000_0000_0000u128
        && add(a, b) == (r_add as u64)
        && sub(a, b) == (r_sub as u64)
    ) by (bit_vector)
        requires
            ua == (a as u128),
            ub == (b as u128),
            s == add(ua, ub),
            r_add == (if s >= 0x1_0000_0000_0000_0000u128 { sub(s, 0x1_0000_0000_0000_0000u128) } else { s }),
            r_sub == (if ua >= ub { sub(ua, ub) } else { sub(add(ua, 0x1_0000_0000_0000_0000u128), ub) });
}

pub(crate) proof fn lemma_u64_mul_eq_wrapping(a: u64, b: u64)
    ensures
        mul(a, b) == a.wrapping_mul(b),
{
    let ua: u128 = a as u128;
    let ub: u128 = b as u128;
    assert((ua as int) * (ub as int) <= (u128::MAX as int)) by (nonlinear_arith)
        requires
            ua <= (u64::MAX as u128),
            ub <= (u64::MAX as u128);
    let p: u128 = mul(ua, ub);
    assert((p as int) == (a as int) * (b as int));
    let rem: u128 = p % 0x1_0000_0000_0000_0000u128;
    assert(rem < 0x1_0000_0000_0000_0000u128 && (rem as u64) == mul(a, b)) by (bit_vector)
        requires
            ua == (a as u128),
            ub == (b as u128),
            p == mul(ua, ub),
            rem == p % 0x1_0000_0000_0000_0000u128;
    assert((rem as int) == ((a as int) * (b as int)) % 0x1_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            (p as int) == (a as int) * (b as int),
            (rem as int) == (p as int) % 0x1_0000_0000_0000_0000;
}

pub(crate) proof fn lemma_bv_ring_basic(a: u64, b: u64, c: u64)
    ensures
        a.wrapping_add(0u64) == a,
        0u64.wrapping_add(a) == a,
        a.wrapping_sub(0u64) == a,
        a.wrapping_add(b) == b.wrapping_add(a),
        a.wrapping_mul(1u64) == a,
        1u64.wrapping_mul(a) == a,
        a.wrapping_mul(0u64) == 0u64,
        (a.wrapping_add(b)).wrapping_sub(b) == a,
        (a.wrapping_sub(b)).wrapping_add(b) == a,
        a.wrapping_add(0u64.wrapping_sub(b)) == a.wrapping_sub(b),
        (0u64.wrapping_sub(b)).wrapping_add(a) == a.wrapping_sub(b),
        (a.wrapping_add(b)).wrapping_add(c) == a.wrapping_add(b.wrapping_add(c)),
        (a.wrapping_sub(b)).wrapping_sub(c) == a.wrapping_sub(b.wrapping_add(c)),
        (a.wrapping_add(b)).wrapping_sub(c) == a.wrapping_add(b.wrapping_sub(c)),
        (a.wrapping_sub(b)).wrapping_add(c) == a.wrapping_sub(b.wrapping_sub(c)),
        (a.wrapping_sub(b)).wrapping_add(c) == (a.wrapping_add(c)).wrapping_sub(b),
        (a.wrapping_add(b)).wrapping_mul(c) == (a.wrapping_mul(c)).wrapping_add(b.wrapping_mul(c)),
        (a.wrapping_sub(b)).wrapping_mul(c) == (a.wrapping_mul(c)).wrapping_sub(b.wrapping_mul(c)),
        (a & u64::MAX) == a,
{
    lemma_u64_mul_eq_wrapping(a, 1u64);
    lemma_u64_mul_eq_wrapping(1u64, a);
    lemma_u64_mul_eq_wrapping(a, 0u64);
    lemma_u64_add_sub_eq_wrapping(a, b);
    lemma_u64_mul_eq_wrapping(a.wrapping_add(b), c);
    lemma_u64_mul_eq_wrapping(a.wrapping_sub(b), c);
    lemma_u64_mul_eq_wrapping(a, c);
    lemma_u64_mul_eq_wrapping(b, c);
    lemma_u64_add_sub_eq_wrapping(a.wrapping_mul(c), b.wrapping_mul(c));
    assert(
        mul(a, 1u64) == a
        && mul(1u64, a) == a
        && mul(a, 0u64) == 0u64
        && mul(add(a, b), c) == add(mul(a, c), mul(b, c))
        && mul(sub(a, b), c) == sub(mul(a, c), mul(b, c))
        && (a & 0xffff_ffff_ffff_ffffu64) == a
    ) by (bit_vector);
}

pub(crate) proof fn lemma_bv_sub_eq_add_iff(x: u64, y: u64, k: u64)
    ensures
        (x.wrapping_sub(y) == k) == (x == y.wrapping_add(k)),
        ((0u64.wrapping_sub(y)).wrapping_add(x) == k) == (x == y.wrapping_add(k)),
        (x.wrapping_add(0u64.wrapping_sub(y)) == k) == (x == y.wrapping_add(k)),
        (x.wrapping_add(k) == y.wrapping_add(k)) == (x == y),
{
    lemma_u64_add_sub_eq_wrapping(x, y);
    lemma_u64_add_sub_eq_wrapping(y, k);
    lemma_u64_add_sub_eq_wrapping(x, k);
    lemma_u64_add_sub_eq_wrapping(0u64, y);
    lemma_u64_add_sub_eq_wrapping(0u64.wrapping_sub(y), x);
    lemma_u64_add_sub_eq_wrapping(x, 0u64.wrapping_sub(y));
    assert(
        (sub(x, y) == k) == (x == add(y, k))
        && (add(sub(0u64, y), x) == k) == (x == add(y, k))
        && (add(x, sub(0u64, y)) == k) == (x == add(y, k))
        && (add(x, k) == add(y, k)) == (x == y)
    ) by (bit_vector);
}

pub(crate) proof fn lemma_bv_lsr_neg_props(x: u64, y: u64)
    ensures
        0u64.wrapping_sub(0u64) == 0u64,
        (0u64.wrapping_sub(x)).wrapping_sub(1u64) == 0u64.wrapping_sub(x.wrapping_add(1u64)),
        x.wrapping_sub(y) == 0u64.wrapping_sub(y.wrapping_sub(x)),
        (0u64.wrapping_sub(x) == 0u64.wrapping_sub(y)) == (x == y),
{
    lemma_u64_add_sub_eq_wrapping(0u64, 0u64);
    lemma_u64_add_sub_eq_wrapping(0u64, x);
    lemma_u64_add_sub_eq_wrapping(0u64, y);
    lemma_u64_add_sub_eq_wrapping(0u64.wrapping_sub(x), 1u64);
    lemma_u64_add_sub_eq_wrapping(x, 1u64);
    lemma_u64_add_sub_eq_wrapping(0u64, x.wrapping_add(1u64));
    lemma_u64_add_sub_eq_wrapping(x, y);
    lemma_u64_add_sub_eq_wrapping(y, x);
    lemma_u64_add_sub_eq_wrapping(0u64, y.wrapping_sub(x));
    assert(
        sub(0u64, 0u64) == 0u64
        && sub(sub(0u64, x), 1u64) == sub(0u64, add(x, 1u64))
        && sub(x, y) == sub(0u64, sub(y, x))
        && (sub(0u64, x) == sub(0u64, y)) == (x == y)
    ) by (bit_vector);
}

pub(crate) proof fn lemma_bv_and_split_sum(x: u64, m: u64)
    ensures
        ((x & (!m)) as int) + ((x & m) as int) == (x as int),
        (x & (!m)).wrapping_add(x & m) == x,
        (x & m) <= x,
        (m & x) <= x,
        (x & m) <= m,
{
    let a = x & (!m);
    let b = x & m;
    lemma_u64_add_sub_eq_wrapping(a, b);
    assert(
        add(a as u128, b as u128) == (x as u128)
        && add(a, b) == x
        && a <= x
        && b <= x
        && (m & x) <= x
        && b <= m
    ) by (bit_vector)
        requires
            a == (x & (!m)),
            b == (x & m);
}

pub(crate) proof fn lemma_bv_disjoint_mask_sum(x: u64, m1: u64, m2: u64)
    requires
        (m1 & m2) == 0u64,
    ensures
        ((x & m1) as int) + ((x & m2) as int) == ((x & (m1 | m2)) as int),
        ((x & m1) as int) + ((x & m2) as int) <= (u64::MAX as int),
        (x & m1).wrapping_add(x & m2) == (x & (m1 | m2)),
{
    let a = x & m1;
    let b = x & m2;
    let c = x & (m1 | m2);
    lemma_u64_add_sub_eq_wrapping(a, b);
    assert(
        add(a as u128, b as u128) == (c as u128)
        && (c as u128) <= 0xffff_ffff_ffff_ffffu128
        && add(a, b) == c
    ) by (bit_vector)
        requires
            (m1 & m2) == 0u64,
            a == (x & m1),
            b == (x & m2),
            c == (x & (m1 | m2));
}

pub(crate) proof fn lemma_bv_shr_shl_mul(x: u64, b: u64, k: u64)
    requires
        k < 64u64,
    ensures
        x <= b ==> (x >> k) <= (b >> k),
        ((x >> k) << k) == (x & (!((1u64 << k).wrapping_sub(1u64)))),
        (x << k) == x.wrapping_mul(1u64 << k),
        (x >> k).wrapping_mul(1u64 << k) == (x & (!((1u64 << k).wrapping_sub(1u64)))),
{
    let pow = 1u64 << k;
    lemma_u64_add_sub_eq_wrapping(pow, 1u64);
    lemma_u64_mul_eq_wrapping(x, pow);
    lemma_u64_mul_eq_wrapping(x >> k, pow);
    assert(
        (x <= b ==> (x >> k) <= (b >> k))
        && ((x >> k) << k) == (x & (!sub(pow, 1u64)))
        && (x << k) == mul(x, pow)
        && mul(x >> k, pow) == (x & (!sub(pow, 1u64)))
    ) by (bit_vector)
        requires
            k < 64u64,
            pow == (1u64 << k);
}

pub(crate) proof fn lemma_bv_mask_upper(v: u64, mask: u64)
    ensures
        (v & mask) <= mask,
{
    assert((v & mask) <= mask) by (bit_vector);
}

pub proof fn lemma_bv_width_mask_bound(v: u64, mask: u64)
    requires
        (mask < u64::MAX && (mask & add(mask, 1u64)) == 0u64) || mask == u64::MAX,
    ensures
        (v & mask) <= mask,
        v <= mask ==> (v & mask) == v,
{
    assert(((v & mask) <= mask) && (v <= mask ==> (v & mask) == v)) by (bit_vector)
        requires
            (mask < u64::MAX && (mask & add(mask, 1u64)) == 0u64) || mask == u64::MAX;
}

pub proof fn lemma_mul128_w64_lo(signed: bool, a: u64, b: u64)
    ensures
        spec_eval_mul_lo(signed, Width::W64, a, b) == a.wrapping_mul(b),
{
    reveal(spec_eval_mul_lo);
    reveal(spec_compute_mul128);
    lemma_u64_mul_eq_wrapping(a, b);
    let ua: u128 = (a & u64::MAX) as u128;
    let ub: u128 = (b & u64::MAX) as u128;
    assert(((mul(ua, ub)) & 0xffff_ffff_ffff_ffffu128) as u64 == mul(a, b)) by (bit_vector)
        requires
            ua == ((a & 0xffff_ffff_ffff_ffffu64) as u128),
            ub == ((b & 0xffff_ffff_ffff_ffffu64) as u128);
    if signed {
        assert(
            (a & 0xffff_ffff_ffff_ffffu64) == a
            && (b & 0xffff_ffff_ffff_ffffu64) == b
            && (!0xffff_ffff_ffff_ffffu64) == 0u64
            && (a | 0u64) == a
            && (b | 0u64) == b
            && ((((mul((a as i64) as i128, (b as i64) as i128)) as u128) & 0xffff_ffff_ffff_ffffu128) as u64) == mul(a, b)
        ) by (bit_vector);
    }
}

pub proof fn lemma_no_overflow_u64_mul_mono(vx: u64, cb: u64, ck: u64)
    requires
        vx <= cb,
        (cb as int) * (ck as int) <= (u64::MAX as int),
    ensures
        vx.wrapping_mul(ck) == (((vx as int) * (ck as int)) as u64),
        (vx.wrapping_mul(ck) as int) == (vx as int) * (ck as int),
        vx.wrapping_mul(ck) <= (((cb as int) * (ck as int)) as u64),
{
    assert(
        0 <= (vx as int) * (ck as int)
        && (vx as int) * (ck as int) <= (cb as int) * (ck as int)
        && ((vx as int) * (ck as int)) % 0x1_0000_0000_0000_0000 == (vx as int) * (ck as int)
    ) by (nonlinear_arith)
        requires
            0 <= (vx as int) <= (cb as int),
            0 <= (ck as int),
            (cb as int) * (ck as int) <= 0xffff_ffff_ffff_ffff;
}

#[verifier::spinoff_prover]
pub proof fn lemma_bv_add_scaled_self(x: u64, sc: u64)
    ensures
        x.wrapping_add(x.wrapping_mul(sc)).wrapping_add(0u64) == x.wrapping_mul(sc.wrapping_add(1u64)),
        sc.wrapping_mul(x) == x.wrapping_mul(sc),
{
    lemma_u64_add_sub_eq_wrapping(x, x.wrapping_mul(sc));
    lemma_u64_add_sub_eq_wrapping(x.wrapping_add(x.wrapping_mul(sc)), 0u64);
    lemma_u64_add_sub_eq_wrapping(sc, 1u64);
    lemma_u64_mul_eq_wrapping(x, sc);
    lemma_u64_mul_eq_wrapping(sc, x);
    lemma_u64_mul_eq_wrapping(x, sc.wrapping_add(1u64));
    assert(
        add(add(x, mul(x, sc)), 0u64) == mul(x, add(sc, 1u64))
        && mul(sc, x) == mul(x, sc)
    ) by (bit_vector);
}

#[verifier::spinoff_prover]
pub proof fn lemma_div_quot_w64_eval(vx: u64, cd: u64)
    requires
        cd > 0u64,
    ensures
        spec_compute_div(false, Width::W64, vx, 0u64, cd) == Some((vx / cd, vx % cd)),
        ((vx / cd) as int) == (vx as int) / (cd as int),
{
    reveal(spec_compute_div);
    let d128: u128 = cd as u128;
    let x128: u128 = vx as u128;
    assert((cd & 0xffff_ffff_ffff_ffffu64) == cd) by (bit_vector);
    assert(((vx as u128) | ((0u64 as u128) << 64u128)) == x128) by (bit_vector)
        requires x128 == (vx as u128);
    assert(
        (x128 as int) / (d128 as int) == (vx as int) / (cd as int)
        && (x128 as int) % (d128 as int) == (vx as int) % (cd as int)
        && 0 <= (vx as int) / (cd as int) <= (vx as int) <= 0xffff_ffff_ffff_ffff
        && 0 <= (vx as int) % (cd as int) < (cd as int)
    ) by (nonlinear_arith)
        requires
            (x128 as int) == (vx as int),
            (d128 as int) == (cd as int),
            (cd as int) > 0,
            0 <= (vx as int) <= 0xffff_ffff_ffff_ffff;
}

#[verifier::spinoff_prover]
pub proof fn lemma_magic_div3_u64_mul_hi(vx: u64)
    ensures
        spec_eval_shift_val(
            ShiftOp::Shr,
            Width::W64,
            spec_eval_mul_hi(false, Width::W64, vx, 0xaaaa_aaaa_aaaa_aaabu64),
            1u64,
        ) == vx / 3u64,
        spec_eval_mul_hi(false, Width::W64, 0xaaaa_aaaa_aaaa_aaabu64, vx)
            == spec_eval_mul_hi(false, Width::W64, vx, 0xaaaa_aaaa_aaaa_aaabu64),
{
    reveal(spec_eval_mul_hi);
    reveal(spec_compute_mul128);
    reveal(spec_eval_shift_val);
    reveal(spec_compute_shift);
    let m: u64 = 0xaaaa_aaaa_aaaa_aaabu64;
    assert(
        (vx & 0xffff_ffff_ffff_ffffu64) == vx
        && (m & 0xffff_ffff_ffff_ffffu64) == m
        && mul(m as u128, vx as u128) == mul(vx as u128, m as u128)
    ) by (bit_vector)
        requires m == 0xaaaa_aaaa_aaaa_aaabu64;
    let p: u128 = mul(vx as u128, m as u128);
    assert((p as int) == (vx as int) * (m as int)) by {
        assert(
            0 <= (vx as int) * (m as int)
            && (vx as int) * (m as int) <= 0xffff_ffff_ffff_ffff * 0xaaaa_aaaa_aaaa_aaab
        ) by (nonlinear_arith)
            requires
                0 <= (vx as int) <= 0xffff_ffff_ffff_ffff,
                (m as int) == 0xaaaa_aaaa_aaaa_aaab;
        assert((mul(vx as u128, m as u128) as int) == (vx as int) * (m as int)) by (nonlinear_arith)
            requires
                0 <= (vx as int) <= 0xffff_ffff_ffff_ffff,
                (m as int) == 0xaaaa_aaaa_aaaa_aaab;
    };
    #[verifier::truncate]
    let hi: u64 = (p >> 64u128) as u64;
    assert((hi as int) == (p as int) / 0x1_0000_0000_0000_0000) by {
        assert(((p >> 64u128) as u64) as u128 == (p / 0x1_0000_0000_0000_0000u128)) by (bit_vector);
    };
    lemma_bv_ring_basic(hi, 0u64, 0u64);
    lemma_bv_ring_basic(hi >> 1u64, 0u64, 0u64);
    assert(
        (spec_extract_byte(1u64, 0) & 63u8) as u64 == 1u64
        && (hi >> 1u64) == (hi / 2u64)
    ) by (bit_vector);
    assert(spec_eval_shift_val(ShiftOp::Shr, Width::W64, hi, 1u64) == (hi / 2u64));
    let x: int = vx as int;
    let q: int = x / 3;
    let r: int = x % 3;
    assert(
        x == 3 * q + r
        && 0 <= r < 3
        && 0 <= q <= 0x5555_5555_5555_5555
        && (r >= 1 ==> q <= 0x5555_5555_5555_5554)
        && x * 0xaaaa_aaaa_aaaa_aaab == (2 * q) * 0x1_0000_0000_0000_0000 + (q + r * 0xaaaa_aaaa_aaaa_aaab)
        && 0 <= q + r * 0xaaaa_aaaa_aaaa_aaab < 2 * 0x1_0000_0000_0000_0000
        && ((x * 0xaaaa_aaaa_aaaa_aaab) / 0x1_0000_0000_0000_0000) / 2 == q
    ) by (nonlinear_arith)
        requires
            0 <= x <= 0xffff_ffff_ffff_ffff,
            q == x / 3,
            r == x % 3;
}

#[verifier::spinoff_prover]
pub proof fn lemma_magic_div3_u32_mul_lo(signed: bool, vx: u64)
    requires
        vx <= 0xffff_ffffu64,
    ensures
        spec_eval_shift_val(
            ShiftOp::Shr,
            Width::W64,
            spec_eval_mul_lo(signed, Width::W64, vx, 0xaaaa_aaabu64),
            33u64,
        ) == vx / 3u64,
        spec_eval_mul_lo(signed, Width::W64, 0xaaaa_aaabu64, vx)
            == spec_eval_mul_lo(signed, Width::W64, vx, 0xaaaa_aaabu64),
{
    reveal(spec_eval_shift_val);
    reveal(spec_compute_shift);
    let m: u64 = 0xaaaa_aaabu64;
    lemma_mul128_w64_lo(signed, vx, m);
    lemma_mul128_w64_lo(signed, m, vx);
    lemma_bv_add_scaled_self(vx, m);
    lemma_no_overflow_u64_mul_mono(vx, 0xffff_ffffu64, m);
    let prod: u64 = vx.wrapping_mul(m);
    lemma_bv_ring_basic(prod, 0u64, 0u64);
    lemma_bv_ring_basic(prod >> 33u64, 0u64, 0u64);
    assert(
        (spec_extract_byte(33u64, 0) & 63u8) as u64 == 33u64
        && (prod >> 33u64) == (prod / 0x2_0000_0000u64)
    ) by (bit_vector);
    assert(spec_eval_shift_val(ShiftOp::Shr, Width::W64, prod, 33u64) == (prod / 0x2_0000_0000u64));
    let x: int = vx as int;
    let q: int = x / 3;
    let r: int = x % 3;
    assert(
        x == 3 * q + r
        && 0 <= r < 3
        && 0 <= q <= 0x5555_5555
        && (r >= 1 ==> q <= 0x5555_5554)
        && x * 0xaaaa_aaab == q * 0x2_0000_0001 + r * 0xaaaa_aaab
        && x * 0xaaaa_aaab == q * 0x2_0000_0000 + (q + r * 0xaaaa_aaab)
        && 0 <= q + r * 0xaaaa_aaab < 0x2_0000_0000
        && (x * 0xaaaa_aaab) / 0x2_0000_0000 == q
    ) by (nonlinear_arith)
        requires
            0 <= x <= 0xffff_ffff,
            q == x / 3,
            r == x % 3;
}

#[verifier::spinoff_prover]
pub proof fn lemma_div_quot_w64_bounds(vx: u64, vy: u64, cd: u64)
    requires
        cd > 0u64,
    ensures
        (vx / cd).wrapping_mul(cd) <= vx,
        cd.wrapping_mul(vx / cd) == (vx / cd).wrapping_mul(cd),
        ((vx / cd).wrapping_mul(cd) as int) == ((vx / cd) as int) * (cd as int),
        ((vx as int) <= (u64::MAX as int) - ((cd - 1) as int)
            ==> vx <= (vx / cd).wrapping_mul(cd).wrapping_add((cd - 1) as u64)),
        (vx <= vy ==> (vx / cd) <= (vy / cd)),
        (1u64 <= vx ==> (vx / cd) <= ((vx.wrapping_add(u64::MAX)) / cd).wrapping_add(1u64)),
{
    lemma_bv_add_scaled_self(vx / cd, cd);
    let x: int = vx as int;
    let y: int = vy as int;
    let d: int = cd as int;
    let q: int = x / d;
    assert(
        0 <= q * d <= x <= 0xffff_ffff_ffff_ffff
        && (q * d) % 0x1_0000_0000_0000_0000 == q * d
        && x <= q * d + (d - 1)
    ) by (nonlinear_arith)
        requires
            0 <= x <= 0xffff_ffff_ffff_ffff,
            d > 0,
            q == x / d;
    if (vx as int) <= (u64::MAX as int) - ((cd - 1) as int) {
        assert(
            0 <= q * d + (d - 1) <= 0xffff_ffff_ffff_ffff
            && (q * d + (d - 1)) % 0x1_0000_0000_0000_0000 == q * d + (d - 1)
        ) by (nonlinear_arith)
            requires
                0 <= q * d <= x,
                d >= 1,
                x <= 0xffff_ffff_ffff_ffff - (d - 1);
    }
    if vx <= vy {
        assert((x / d) <= (y / d)) by (nonlinear_arith)
            requires 0 <= x <= y, d > 0;
    }
    if 1u64 <= vx {
        lemma_u64_add_sub_eq_wrapping(vx, 1u64);
        assert(vx.wrapping_add(0xffff_ffff_ffff_ffffu64) == sub(vx, 1u64)) by (bit_vector);
        let xm1: u64 = vx.wrapping_add(u64::MAX);
        assert((xm1 as int) == x - 1) by {
            assert(sub(vx, 1u64) == (vx - 1u64)) by (bit_vector) requires 1u64 <= vx;
        };
        let qm1: int = (xm1 as int) / d;
        assert(
            0 <= qm1 <= x - 1 < 0xffff_ffff_ffff_ffff
            && x == (x - 1) + 1
            && (x - 1) <= qm1 * d + (d - 1)
            && x <= (qm1 + 1) * d
            && q <= qm1 + 1
            && (qm1 + 1) % 0x1_0000_0000_0000_0000 == qm1 + 1
        ) by (nonlinear_arith)
            requires
                1 <= x <= 0xffff_ffff_ffff_ffff,
                d >= 1,
                (xm1 as int) == x - 1,
                q == x / d,
                qm1 == (xm1 as int) / d;
    }
}

pub open spec fn spec_sec_bit_approx(approx: SecBit, exact: SecBit) -> bool {
    approx == SecBit::Secret || approx == exact
}

pub proof fn lemma_eval_cond_ct_approx(approx: RelFlags, exact: RelFlags, cc: u8, b: bool)
    requires
        spec_sec_bit_approx(approx.cf, exact.cf),
        spec_sec_bit_approx(approx.pf, exact.pf),
        spec_sec_bit_approx(approx.zf, exact.zf),
        spec_sec_bit_approx(approx.sf, exact.sf),
        spec_sec_bit_approx(approx.of, exact.of),
        spec_eval_cond_ct(approx, cc) == SecBit::Public(b),
    ensures
        spec_eval_cond_ct(exact, cc) == SecBit::Public(b),
{
}

pub proof fn lemma_eval_const_node(nodes: Seq<SymNode>, idx: nat, c: u64, env: PubEnv)
    requires
        idx < nodes.len(),
        nodes[idx as int] == SymNode::Const(c),
    ensures
        spec_eval_node(nodes, idx, env) == c,
{
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_alu_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    bin_op: AluOp,
    w: Width,
    a: u16,
    b: u16,
    cf_b: bool,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::AluVal { bin_op, w, a, b, cf_in: AbsFlagPub::Const(cf_b) }),
    ensures
        (a as nat) < idx,
        (b as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_eval_alu_val(
                bin_op,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, b as nat, env),
                cf_b,
            ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_unary_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    un_op: UnaryOp,
    w: Width,
    a: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::UnaryVal { un_op, w, a }),
    ensures
        (a as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_eval_unary_val(un_op, w, spec_eval_node(nodes, a as nat, env)),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_shift_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    sh_op: ShiftOp,
    w: Width,
    a: u16,
    cnt: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::ShiftVal { sh_op, w, a, cnt }),
    ensures
        (a as nat) < idx,
        (cnt as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_eval_shift_val(
                sh_op,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, cnt as nat, env),
            ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_addr_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    base: Option<u16>,
    index: Option<u16>,
    scale: u8,
    disp: u64,
    mask: u64,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::AddrVal { base, index, scale, disp, mask }),
    ensures
        spec_eval_node(nodes, idx, env) == ({
            let bv = match base {
                None => 0u64,
                Some(bn) => spec_eval_node(nodes, bn as nat, env),
            };
            let iv = match index {
                None => 0u64,
                Some(ixn) => spec_eval_node(nodes, ixn as nat, env).wrapping_mul(scale as u64),
            };
            (bv.wrapping_add(iv).wrapping_add(disp)) & mask
        }),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_mul_lo_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    a: u16,
    b: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::MulLo { signed, w, a, b }),
    ensures
        (a as nat) < idx,
        (b as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_eval_mul_lo(
                signed,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, b as nat, env),
            ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_mul_hi_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    a: u16,
    b: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::MulHi { signed, w, a, b }),
    ensures
        (a as nat) < idx,
        (b as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_eval_mul_hi(
                signed,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, b as nat, env),
            ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_div_quot_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    lo: u16,
    hi: u16,
    div: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::DivQuot { signed, w, lo, hi, div }),
    ensures
        (lo as nat) < idx,
        (hi as nat) < idx,
        (div as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == match spec_compute_div(
                signed,
                w,
                spec_eval_node(nodes, lo as nat, env),
                spec_eval_node(nodes, hi as nat, env),
                spec_eval_node(nodes, div as nat, env),
            ) {
                Some((q, _)) => q,
                None => 0u64,
            },
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_div_rem_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    lo: u16,
    hi: u16,
    div: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::DivRem { signed, w, lo, hi, div }),
    ensures
        (lo as nat) < idx,
        (hi as nat) < idx,
        (div as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == match spec_compute_div(
                signed,
                w,
                spec_eval_node(nodes, lo as nat, env),
                spec_eval_node(nodes, hi as nat, env),
                spec_eval_node(nodes, div as nat, env),
            ) {
                Some((_, r)) => r,
                None => 0u64,
            },
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_alu_flag_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    bin_op: AluOp,
    w: Width,
    a: u16,
    b: u16,
    cf_in: AbsFlagPub,
    which: FlagId,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::AluFlag { bin_op, w, a, b, cf_in, which }),
    ensures
        (a as nat) < idx,
        (b as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_eval_alu_flag(
                bin_op,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, b as nat, env),
                spec_eval_abs_flag_pub(nodes, cf_in, env),
                which,
            ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    match cf_in {
        AbsFlagPub::Const(_) => {}
        AbsFlagPub::Sym(fn_idx) => {
            assert((fn_idx as nat) < idx);
        }
    }
}

pub proof fn lemma_eval_unary_flag_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    un_op: UnaryOp,
    w: Width,
    a: u16,
    which: FlagId,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::UnaryFlag { un_op, w, a, which }),
    ensures
        (a as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_eval_unary_flag(un_op, w, spec_eval_node(nodes, a as nat, env), which),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_sign_ext_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    src_w: Width,
    dst_w: Width,
    a: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::SignExt { src_w, dst_w, a }),
    ensures
        (a as nat) < idx,
        spec_eval_node(nodes, idx, env)
            == spec_sign_extend(spec_eval_node(nodes, a as nat, env), src_w, dst_w),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub proof fn lemma_eval_pack_const_bytes_node(
    nodes: Seq<SymNode>,
    idx: nat,
    c0: u8,
    c1: u8,
    c2: u8,
    c3: u8,
    c4: u8,
    c5: u8,
    c6: u8,
    c7: u8,
    env: PubEnv,
)
    requires
        idx < nodes.len(),
        nodes[idx as int]
            == (SymNode::PackBytes {
                b0: AbsBytePub::Const(c0),
                b1: AbsBytePub::Const(c1),
                b2: AbsBytePub::Const(c2),
                b3: AbsBytePub::Const(c3),
                b4: AbsBytePub::Const(c4),
                b5: AbsBytePub::Const(c5),
                b6: AbsBytePub::Const(c6),
                b7: AbsBytePub::Const(c7),
            }),
    ensures
        spec_eval_node(nodes, idx, env) == spec_pack_u64(c0, c1, c2, c3, c4, c5, c6, c7),
{
    reveal(spec_eval_node);
    reveal(spec_eval_pack_bytes_u64);
}

pub proof fn lemma_eval_cond_code_node(
    nodes: Seq<SymNode>,
    idx: nat,
    cc: u8,
    cf: AbsFlag,
    pf: AbsFlag,
    zf: AbsFlag,
    sf: AbsFlag,
    of: AbsFlag,
    env: PubEnv,
)
    requires
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::CondCode { cc, cf, pf, zf, sf, of }),
    ensures
        spec_eval_node(nodes, idx, env)
            == spec_eval_cond_node(
                cc,
                match cf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < idx { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } },
                match pf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < idx { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } },
                match zf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < idx { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } },
                match sf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < idx { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } },
                match of { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < idx { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } },
            ),
{
    reveal(spec_eval_node);
}

pub proof fn lemma_alu_w64_val_props(a: u64, b: u64)
    ensures
        spec_eval_alu_val(AluOp::Add, Width::W64, a, b, false) == a.wrapping_add(b),
        spec_eval_alu_val(AluOp::Sub, Width::W64, a, b, false) == a.wrapping_sub(b),
        spec_eval_alu_val(AluOp::And, Width::W64, a, b, false) == (a & b),
        spec_eval_alu_val(AluOp::Or, Width::W64, a, b, false) == (a | b),
        spec_eval_alu_val(AluOp::Xor, Width::W64, a, b, false) == (a ^ b),
        spec_eval_unary_val(UnaryOp::Neg, Width::W64, a) == 0u64.wrapping_sub(a),
        spec_eval_unary_val(UnaryOp::Not, Width::W64, a) == !a,
        spec_eval_unary_val(UnaryOp::Dec, Width::W64, a) == a.wrapping_sub(1u64),
        spec_eval_unary_val(UnaryOp::Inc, Width::W64, a) == a.wrapping_add(1u64),
{
    reveal(spec_eval_alu_val);
    reveal(spec_eval_unary_val);
    reveal(spec_compute_alu);
    reveal(spec_compute_unary);
    assert forall|u: u64| #[trigger] (u & u64::MAX) == u by {
        assert((u & 0xffff_ffff_ffff_ffffu64) == u) by (bit_vector);
    };
}

pub(crate) proof fn lemma_flag_bridge_cmp_sub(op: AluOp, w: Width, a: u64, b: u64, cf_in: bool)
    requires
        op == AluOp::Cmp || op == AluOp::Sub,
    ensures
        spec_eval_alu_flag(op, w, a, b, cf_in, FlagId::Cf) != 0u64
            <==> (a & spec_width_mask(w)) < (b & spec_width_mask(w)),
        spec_eval_alu_flag(op, w, a, b, cf_in, FlagId::Zf) != 0u64
            <==> (a & spec_width_mask(w)) == (b & spec_width_mask(w)),
{
    reveal(spec_eval_alu_flag);
    reveal(spec_compute_alu);
    let mask = spec_width_mask(w);
    let ua = a & mask;
    let ub = b & mask;
    lemma_u64_add_sub_eq_wrapping(ua, ub);
    assert(((sub(ua, ub) & mask) == 0u64) == (ua == ub)) by (bit_vector)
        requires
            mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64,
            ua == (a & mask),
            ub == (b & mask);
}

pub(crate) proof fn lemma_flag_bridge_test_and(op: AluOp, w: Width, a: u64, b: u64, cf_in: bool)
    requires
        op == AluOp::Test || op == AluOp::And,
    ensures
        spec_eval_alu_flag(op, w, a, b, cf_in, FlagId::Zf) != 0u64
            <==> ((a & spec_width_mask(w)) & (b & spec_width_mask(w))) == 0u64,
        spec_eval_alu_flag(op, w, a, b, cf_in, FlagId::Cf) == 0u64,
        spec_eval_alu_flag(op, w, a, b, cf_in, FlagId::Of) == 0u64,
{
    reveal(spec_eval_alu_flag);
    reveal(spec_compute_alu);
}

pub(crate) proof fn lemma_flag_bridge_or_zf(w: Width, a: u64, b: u64, cf_in: bool)
    ensures
        spec_eval_alu_flag(AluOp::Or, w, a, b, cf_in, FlagId::Zf) != 0u64
            <==> ((a & spec_width_mask(w)) == 0u64 && (b & spec_width_mask(w)) == 0u64),
{
    reveal(spec_eval_alu_flag);
    reveal(spec_compute_alu);
    let mask = spec_width_mask(w);
    let ua = a & mask;
    let ub = b & mask;
    assert(((ua | ub) == 0u64) <==> (ua == 0u64 && ub == 0u64)) by (bit_vector);
}

pub(crate) proof fn lemma_flag_bridge_add_minus1(a: u64)
    ensures
        spec_eval_alu_flag(AluOp::Add, Width::W64, a, u64::MAX, false, FlagId::Cf) != 0u64
            <==> (0u64 < a),
        spec_eval_alu_flag(AluOp::Add, Width::W64, a, u64::MAX, false, FlagId::Cf) == 0u64
            <==> (a == 0u64),
        spec_eval_alu_flag(AluOp::Add, Width::W64, a, u64::MAX, false, FlagId::Zf) != 0u64
            <==> (a == 1u64),
{
    reveal(spec_eval_alu_flag);
    reveal(spec_compute_alu);
    let ua = a & u64::MAX;
    let ub = u64::MAX & u64::MAX;
    lemma_u64_add_sub_eq_wrapping(ua, ub);
    assert(
        ((add(ua, ub) & 0xffff_ffff_ffff_ffffu64) < ua) == (0u64 < a)
        && (((add(ua, ub) & 0xffff_ffff_ffff_ffffu64) < ua) == false <==> (a == 0u64))
        && (((add(ua, ub) & 0xffff_ffff_ffff_ffffu64) == 0u64) == (a == 1u64))
    ) by (bit_vector)
        requires
            ua == (a & 0xffff_ffff_ffff_ffffu64),
            ub == (0xffff_ffff_ffff_ffffu64 & 0xffff_ffff_ffff_ffffu64);
}

pub(crate) proof fn lemma_flag_bridge_add_zf(a: u64, b: u64)
    ensures
        spec_eval_alu_flag(AluOp::Add, Width::W64, a, b, false, FlagId::Zf) != 0u64
            <==> (spec_eval_alu_val(AluOp::Add, Width::W64, a, b, false) == 0u64),
{
    reveal(spec_eval_alu_flag);
    reveal(spec_eval_alu_val);
    reveal(spec_compute_alu);
}

pub(crate) proof fn lemma_flag_bridge_dec_zf(w: Width, a: u64)
    ensures
        spec_eval_unary_flag(UnaryOp::Dec, w, a, FlagId::Zf) != 0u64
            <==> ((a & spec_width_mask(w)) == 1u64),
{
    reveal(spec_eval_unary_flag);
    reveal(spec_compute_unary);
    let mask = spec_width_mask(w);
    let ua = a & mask;
    lemma_u64_add_sub_eq_wrapping(ua, 1u64);
    assert(((sub(ua, 1u64) & mask) == 0u64) == (ua == 1u64)) by (bit_vector)
        requires
            mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64,
            ua == (a & mask);
}

} // verus!
