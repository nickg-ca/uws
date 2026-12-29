//! Variable bounds, fresh-load env binding, embedding subsumption,
//! `PubMemRange` edge/prefix subsumption, and unified `EdgeCert` verification.

use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use crate::symbolic::term::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Embedded Symbolic Byte, Flag, Core, & Override Subsumption Checkers
// ============================================================================

pub(crate) proof fn lemma_lookup_override_in_seq(
    ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
)
    ensures
        spec_lookup_override_abs(ovs, r_idx, off) == AbsByte::Secret
        || (exists|i: int|
            0 <= i < ovs.len()
            && (#[trigger] ovs[i]).region_idx == r_idx
            && (ovs[i].off as int) == off
            && spec_lookup_override_abs(ovs, r_idx, off) == ovs[i].val),
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        let last_i = ovs.len() - 1;
        let last = ovs[last_i];
        if last.region_idx == r_idx && (last.off as int) == off {
            assert(ovs[last_i].region_idx == r_idx && (ovs[last_i].off as int) == off);
        } else {
            lemma_lookup_override_in_seq(ovs.drop_last(), r_idx, off);
            if spec_lookup_override_abs(ovs.drop_last(), r_idx, off) != AbsByte::Secret {
                let k = choose|k: int|
                    0 <= k < ovs.drop_last().len()
                    && (#[trigger] ovs.drop_last()[k]).region_idx == r_idx
                    && (ovs.drop_last()[k].off as int) == off
                    && spec_lookup_override_abs(ovs.drop_last(), r_idx, off) == ovs.drop_last()[k].val;
                assert(ovs[k] == ovs.drop_last()[k]);
            }
        }
    }
}

pub(crate) fn check_step_proves_const(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    eq_step: Option<u16>,
    n: u16,
) -> (res: Option<u64>)
    requires
        (n as usize) < nodes.len(),
    ensures
        match res {
            None => true,
            Some(cv) => forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                ==> #[trigger] spec_eval_node(nodes@, n as nat, env) == cv,
        },
{
    if let SymNode::Const(cv) = nodes[n as usize] {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies #[trigger] spec_eval_node(nodes@, n as nat, env) == cv
            by {
                lemma_eval_const_node(nodes@, n as nat, cv, env);
            };
        }
        return Some(cv);
    }
    let Some(si) = eq_step else { return None; };
    if (si as usize) >= steps.len() {
        return None;
    }
    let cn = match steps[si as usize].out {
        Constraint::Eq { a, b } => if a == n { b } else if b == n { a } else { return None; },
        _ => return None,
    };
    if (cn as usize) >= nodes.len() {
        return None;
    }
    if let SymNode::Const(cv) = nodes[cn as usize] {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies #[trigger] spec_eval_node(nodes@, n as nat, env) == cv
            by {
                assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                lemma_eval_const_node(nodes@, cn as nat, cv, env);
            };
        }
        return Some(cv);
    }
    None
}

/// Checks that `dst_byte` (evaluated in `dst_nodes` under `spec_subst_env(src_nodes, var_subst[0..dst_num_vars], env)`)
/// subsumes `src_byte` (evaluated in `src_nodes` under `env`).
pub fn check_abs_byte_embed_subsumes(
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    src_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
    steps: &[VerifiedStep],
    dst_byte: AbsByte,
    src_byte: AbsByte,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        dst_len <= dst_nodes@.len(),
        spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        dst_len <= node_map@.len(),
        (dst_num_vars as nat) <= var_subst@.len(),
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map@[j] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(
                dst_nodes@[j],
                j,
                src_nodes@,
                var_subst@.subrange(0, dst_num_vars as int),
                node_map@.subrange(0, dst_len as int),
            ),
        spec_abs_byte_wf(dst_byte, dst_len as int),
        spec_abs_byte_wf(src_byte, src_nodes@.len() as int),
    ensures
        ok ==> forall|env_src: PubEnv|
            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
            ==> sec_byte_subsumes(
                spec_instantiate_byte(
                    dst_nodes@,
                    dst_byte,
                    spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                ),
                #[trigger] spec_instantiate_byte(src_nodes@, src_byte, env_src),
            ),
{
    match dst_byte {
        AbsByte::Secret => true,
        AbsByte::Param(dp) => match src_byte {
            AbsByte::Param(sp) => dp == sp,
            _ => false,
        },
        AbsByte::CallerXmm(dp) => match src_byte {
            AbsByte::CallerXmm(sp) => dp == sp,
            _ => false,
        },
        AbsByte::Const(dc) => match src_byte {
            AbsByte::Const(sc) => dc == sc,
            AbsByte::PubExpr { node: sn, byte_idx: sbi } => {
                match check_step_proves_const(src_nodes, steps, eq_step, sn) {
                    Some(cv) => extract_byte(cv, sbi as usize) == dc,
                    None => false,
                }
            }
            _ => false,
        },
        AbsByte::PubExpr { node: dn, byte_idx: dbi } => {
            let mapped_dn = node_map[dn as usize];
            proof {
                assert((node_map@[dn as int] as nat) < src_nodes@.len());
            }
            // Fast path: if `mapped_dn` is `SymNode::PackBytes`, extract its `dbi`-th
            // component directly without requiring full 64-bit equality!
            if let SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } = src_nodes[mapped_dn as usize] {
                let pb = match dbi {
                    0 => b0,
                    1 => b1,
                    2 => b2,
                    3 => b3,
                    4 => b4,
                    5 => b5,
                    6 => b6,
                    _ => b7,
                };
                let pack_ok = match (pb, src_byte) {
                    (AbsBytePub::Const(pc), AbsByte::Const(sc)) => pc == sc,
                    (
                        AbsBytePub::SymByte { node: bn, byte_idx: bbi },
                        AbsByte::PubExpr { node: sn, byte_idx: sbi },
                    ) => bbi == sbi && check_step_proves_eq(steps, eq_step, sn, bn),
                    _ => false,
                };
                if pack_ok {
                    proof {
                        let dsub = dst_nodes@.subrange(0, dst_len as int);
                        let vs = var_subst@.subrange(0, dst_num_vars as int);
                        let nm = node_map@.subrange(0, dst_len as int);
                        assert forall|j: int| 0 <= j < dst_len implies
                            (#[trigger] nm[j] as nat) < src_nodes@.len()
                            && spec_node_embed_step_ok(dsub[j], j, src_nodes@, vs, nm)
                        by {
                            assert(dsub[j] == dst_nodes@[j]);
                            assert(nm[j] == node_map@[j]);
                        };
                        assert(spec_node_wf(src_nodes@[mapped_dn as int], mapped_dn as int, src_num_vars as int));
                        assert forall|env_src: PubEnv|
                            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                            implies sec_byte_subsumes(
                                spec_instantiate_byte(dst_nodes@, dst_byte, spec_subst_env(src_nodes@, vs, env_src)),
                                #[trigger] spec_instantiate_byte(src_nodes@, src_byte, env_src),
                            )
                        by {
                            lemma_node_embedding_sound(
                                dsub, dst_len as nat, dst_num_vars as nat,
                                src_nodes@, src_num_vars as nat, vs, nm, env_src, dn as nat,
                            );
                            lemma_eval_node_prefix(dsub, dst_nodes@, dn as nat, spec_subst_env(src_nodes@, vs, env_src));
                            assert(nm[dn as int] == mapped_dn);
                            reveal(spec_eval_node);
                            reveal(spec_eval_pack_bytes_u64);
                            assert(dbi < 8);
                            let id = mapped_dn as nat;
                            let v0 = match b0 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            let v1 = match b1 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            let v2 = match b2 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            let v3 = match b3 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            let v4 = match b4 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            let v5 = match b5 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            let v6 = match b6 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            let v7 = match b7 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(src_nodes@, node as nat, env_src), byte_idx as int) } else { 0u8 } };
                            lemma_pack_extract_roundtrip(v0, v1, v2, v3, v4, v5, v6, v7);
                            if let (
                                AbsBytePub::SymByte { node: bn, byte_idx: _ },
                                AbsByte::PubExpr { node: sn, byte_idx: _ },
                            ) = (pb, src_byte) {
                                if sn != bn {
                                    assert(spec_eval_constraint(src_nodes@, steps@[eq_step.unwrap() as int].out, env_src));
                                }
                            }
                        };
                    }
                    return true;
                }
            }
            match src_byte {
                AbsByte::PubExpr { node: sn, byte_idx: sbi } => {
                    if dbi != sbi || !check_step_proves_eq(steps, eq_step, sn, mapped_dn) {
                        return false;
                    }
                    proof {
                        let dsub = dst_nodes@.subrange(0, dst_len as int);
                        let vs = var_subst@.subrange(0, dst_num_vars as int);
                        let nm = node_map@.subrange(0, dst_len as int);
                        assert forall|j: int| 0 <= j < dst_len implies
                            (#[trigger] nm[j] as nat) < src_nodes@.len()
                            && spec_node_embed_step_ok(dsub[j], j, src_nodes@, vs, nm)
                        by {
                            assert(dsub[j] == dst_nodes@[j]);
                            assert(nm[j] == node_map@[j]);
                        };
                        assert forall|env_src: PubEnv|
                            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                            implies sec_byte_subsumes(
                                spec_instantiate_byte(dst_nodes@, dst_byte, spec_subst_env(src_nodes@, vs, env_src)),
                                #[trigger] spec_instantiate_byte(src_nodes@, src_byte, env_src),
                            )
                        by {
                            lemma_node_embedding_sound(
                                dsub, dst_len as nat, dst_num_vars as nat,
                                src_nodes@, src_num_vars as nat, vs, nm, env_src, dn as nat,
                            );
                            lemma_eval_node_prefix(dsub, dst_nodes@, dn as nat, spec_subst_env(src_nodes@, vs, env_src));
                            assert(nm[dn as int] == mapped_dn);
                            if sn != mapped_dn {
                                assert(spec_eval_constraint(src_nodes@, steps@[eq_step.unwrap() as int].out, env_src));
                            }
                        };
                    }
                    true
                }
                AbsByte::Const(sc) => {
                    match check_step_proves_const(src_nodes, steps, eq_step, mapped_dn) {
                        Some(cv) => {
                            if extract_byte(cv, dbi as usize) != sc {
                                return false;
                            }
                            proof {
                                let dsub = dst_nodes@.subrange(0, dst_len as int);
                                let vs = var_subst@.subrange(0, dst_num_vars as int);
                                let nm = node_map@.subrange(0, dst_len as int);
                                assert forall|j: int| 0 <= j < dst_len implies
                                    (#[trigger] nm[j] as nat) < src_nodes@.len()
                                    && spec_node_embed_step_ok(dsub[j], j, src_nodes@, vs, nm)
                                by {
                                    assert(dsub[j] == dst_nodes@[j]);
                                    assert(nm[j] == node_map@[j]);
                                };
                                assert forall|env_src: PubEnv|
                                    spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                                    implies sec_byte_subsumes(
                                        spec_instantiate_byte(dst_nodes@, dst_byte, spec_subst_env(src_nodes@, vs, env_src)),
                                        #[trigger] spec_instantiate_byte(src_nodes@, src_byte, env_src),
                                    )
                                by {
                                    lemma_node_embedding_sound(
                                        dsub, dst_len as nat, dst_num_vars as nat,
                                        src_nodes@, src_num_vars as nat, vs, nm, env_src, dn as nat,
                                    );
                                    lemma_eval_node_prefix(dsub, dst_nodes@, dn as nat, spec_subst_env(src_nodes@, vs, env_src));
                                    assert(nm[dn as int] == mapped_dn);
                                };
                            }
                            true
                        }
                        None => false,
                    }
                }
                _ => false,
            }
        }
    }
}

pub fn check_abs_flag_embed_subsumes(
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    src_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
    steps: &[VerifiedStep],
    dst_flag: AbsFlag,
    src_flag: AbsFlag,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        dst_len <= dst_nodes@.len(),
        spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        dst_len <= node_map@.len(),
        (dst_num_vars as nat) <= var_subst@.len(),
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map@[j] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(
                dst_nodes@[j],
                j,
                src_nodes@,
                var_subst@.subrange(0, dst_num_vars as int),
                node_map@.subrange(0, dst_len as int),
            ),
        spec_abs_flag_wf(dst_flag, dst_len as int),
        spec_abs_flag_wf(src_flag, src_nodes@.len() as int),
    ensures
        ok ==> forall|env_src: PubEnv|
            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
            ==> sec_bit_subsumes(
                spec_instantiate_flag(
                    dst_nodes@,
                    dst_flag,
                    spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                ),
                #[trigger] spec_instantiate_flag(src_nodes@, src_flag, env_src),
            ),
{
    match dst_flag {
        AbsFlag::Secret => true,
        AbsFlag::Const(db) => match src_flag {
            AbsFlag::Const(sb) => db == sb,
            AbsFlag::Sym(sn) => {
                let Some(si) = eq_step else { return false; };
                if (si as usize) >= steps.len() {
                    return false;
                }
                if constraint_eq_exec(steps[si as usize].out, Constraint::FlagEq { flag_node: sn, val: db }) {
                    proof {
                        assert forall|env_src: PubEnv|
                            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                            implies sec_bit_subsumes(
                                spec_instantiate_flag(
                                    dst_nodes@,
                                    dst_flag,
                                    spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                                ),
                                #[trigger] spec_instantiate_flag(src_nodes@, src_flag, env_src),
                            )
                        by {
                            assert(spec_eval_constraint(src_nodes@, steps@[si as int].out, env_src));
                        };
                    }
                    true
                } else {
                    false
                }
            }
            _ => false,
        },
        AbsFlag::Sym(dn) => {
            let mapped_dn = node_map[dn as usize];
            proof {
                assert((node_map@[dn as int] as nat) < src_nodes@.len());
            }
            match src_flag {
                AbsFlag::Sym(sn) => {
                    if check_step_proves_eq(steps, eq_step, sn, mapped_dn) {
                        proof {
                            let dsub = dst_nodes@.subrange(0, dst_len as int);
                            let vs = var_subst@.subrange(0, dst_num_vars as int);
                            let nm = node_map@.subrange(0, dst_len as int);
                            assert forall|j: int| 0 <= j < dst_len implies
                                (#[trigger] nm[j] as nat) < src_nodes@.len()
                                && spec_node_embed_step_ok(dsub[j], j, src_nodes@, vs, nm)
                            by {
                                assert(dsub[j] == dst_nodes@[j]);
                                assert(nm[j] == node_map@[j]);
                            };
                            assert forall|env_src: PubEnv|
                                spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                                implies sec_bit_subsumes(
                                    spec_instantiate_flag(dst_nodes@, dst_flag, spec_subst_env(src_nodes@, vs, env_src)),
                                    #[trigger] spec_instantiate_flag(src_nodes@, src_flag, env_src),
                                )
                            by {
                                lemma_node_embedding_sound(
                                    dsub, dst_len as nat, dst_num_vars as nat,
                                    src_nodes@, src_num_vars as nat, vs, nm, env_src, dn as nat,
                                );
                                lemma_eval_node_prefix(dsub, dst_nodes@, dn as nat, spec_subst_env(src_nodes@, vs, env_src));
                                assert(nm[dn as int] == mapped_dn);
                                if sn != mapped_dn {
                                    assert(spec_eval_constraint(src_nodes@, steps@[eq_step.unwrap() as int].out, env_src));
                                }
                            };
                        }
                        return true;
                    }
                    false
                }
                AbsFlag::Const(sb) => {
                    if let Some(si) = eq_step {
                        if (si as usize) < steps.len()
                            && constraint_eq_exec(steps[si as usize].out, Constraint::FlagEq { flag_node: mapped_dn, val: sb })
                        {
                            proof {
                                let dsub = dst_nodes@.subrange(0, dst_len as int);
                                let vs = var_subst@.subrange(0, dst_num_vars as int);
                                let nm = node_map@.subrange(0, dst_len as int);
                                assert forall|j: int| 0 <= j < dst_len implies
                                    (#[trigger] nm[j] as nat) < src_nodes@.len()
                                    && spec_node_embed_step_ok(dsub[j], j, src_nodes@, vs, nm)
                                by {
                                    assert(dsub[j] == dst_nodes@[j]);
                                    assert(nm[j] == node_map@[j]);
                                };
                                assert forall|env_src: PubEnv|
                                    spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                                    implies sec_bit_subsumes(
                                        spec_instantiate_flag(dst_nodes@, dst_flag, spec_subst_env(src_nodes@, vs, env_src)),
                                        #[trigger] spec_instantiate_flag(src_nodes@, src_flag, env_src),
                                    )
                                by {
                                    lemma_node_embedding_sound(
                                        dsub, dst_len as nat, dst_num_vars as nat,
                                        src_nodes@, src_num_vars as nat, vs, nm, env_src, dn as nat,
                                    );
                                    lemma_eval_node_prefix(dsub, dst_nodes@, dn as nat, spec_subst_env(src_nodes@, vs, env_src));
                                    assert(nm[dn as int] == mapped_dn);
                                    assert(spec_eval_constraint(src_nodes@, steps@[si as int].out, env_src));
                                };
                            }
                            return true;
                        }
                        return false;
                    }
                    if let SymNode::Const(cv) = src_nodes[mapped_dn as usize] {
                        if (cv != 0) == sb {
                            proof {
                                let dsub = dst_nodes@.subrange(0, dst_len as int);
                                let vs = var_subst@.subrange(0, dst_num_vars as int);
                                let nm = node_map@.subrange(0, dst_len as int);
                                assert forall|j: int| 0 <= j < dst_len implies
                                    (#[trigger] nm[j] as nat) < src_nodes@.len()
                                    && spec_node_embed_step_ok(dsub[j], j, src_nodes@, vs, nm)
                                by {
                                    assert(dsub[j] == dst_nodes@[j]);
                                    assert(nm[j] == node_map@[j]);
                                };
                                assert forall|env_src: PubEnv|
                                    spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                                    implies sec_bit_subsumes(
                                        spec_instantiate_flag(dst_nodes@, dst_flag, spec_subst_env(src_nodes@, vs, env_src)),
                                        #[trigger] spec_instantiate_flag(src_nodes@, src_flag, env_src),
                                    )
                                by {
                                    lemma_node_embedding_sound(
                                        dsub, dst_len as nat, dst_num_vars as nat,
                                        src_nodes@, src_num_vars as nat, vs, nm, env_src, dn as nat,
                                    );
                                    lemma_eval_node_prefix(dsub, dst_nodes@, dn as nat, spec_subst_env(src_nodes@, vs, env_src));
                                    assert(nm[dn as int] == mapped_dn);
                                    lemma_eval_const_node(src_nodes@, mapped_dn as nat, cv, env_src);
                                };
                            }
                            return true;
                        }
                    }
                    false
                }
                _ => false,
            }
        }
    }
}

pub fn check_sym_flags_embed_subsumes(
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    src_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
    steps: &[VerifiedStep],
    dst_flags: SymFlags,
    src_flags: SymFlags,
    eq_steps: [Option<u16>; 8],
) -> (ok: bool)
    requires
        dst_len <= dst_nodes@.len(),
        spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        dst_len <= node_map@.len(),
        (dst_num_vars as nat) <= var_subst@.len(),
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map@[j] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(
                dst_nodes@[j],
                j,
                src_nodes@,
                var_subst@.subrange(0, dst_num_vars as int),
                node_map@.subrange(0, dst_len as int),
            ),
        spec_sym_flags_wf(dst_flags, dst_len as int),
        spec_sym_flags_wf(src_flags, src_nodes@.len() as int),
    ensures
        ok ==> forall|env_src: PubEnv|
            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
            ==> (
                rel_flags_subsumes(
                    spec_instantiate_flags(
                        dst_nodes@,
                        dst_flags,
                        spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                    ),
                    #[trigger] spec_instantiate_flags(src_nodes@, src_flags, env_src),
                )
                && sec_bit_subsumes(
                    spec_instantiate_flag(
                        dst_nodes@,
                        dst_flags.if_flag,
                        spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                    ),
                    spec_instantiate_flag(src_nodes@, src_flags.if_flag, env_src),
                )
            ),
{
    check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.cf, src_flags.cf, eq_steps[0])
        && check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.pf, src_flags.pf, eq_steps[1])
        && check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.af, src_flags.af, eq_steps[2])
        && check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.zf, src_flags.zf, eq_steps[3])
        && check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.sf, src_flags.sf, eq_steps[4])
        && check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.of, src_flags.of, eq_steps[5])
        && check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.df, src_flags.df, eq_steps[6])
        && check_abs_flag_embed_subsumes(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, steps, dst_flags.if_flag, src_flags.if_flag, eq_steps[7])
}

pub fn check_regs_embed_subsumes(
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    src_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
    steps: &[VerifiedStep],
    dst_regs: &[AbsByte; 128],
    src_regs: &[AbsByte; 128],
    reg_eq_steps: &[Option<u16>; 128],
) -> (ok: bool)
    requires
        dst_len <= dst_nodes@.len(),
        spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        dst_len <= node_map@.len(),
        (dst_num_vars as nat) <= var_subst@.len(),
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map@[j] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(
                dst_nodes@[j],
                j,
                src_nodes@,
                var_subst@.subrange(0, dst_num_vars as int),
                node_map@.subrange(0, dst_len as int),
            ),
        spec_abs_regs_wf(dst_regs@, dst_len as int),
        spec_abs_regs_wf(src_regs@, src_nodes@.len() as int),
    ensures
        ok ==> forall|env_src: PubEnv, i: int|
            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                && 0 <= i < 128
            ==> sec_byte_subsumes(
                spec_instantiate_regs(
                    dst_nodes@,
                    dst_regs@,
                    spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                )[i],
                #[trigger] spec_instantiate_regs(src_nodes@, src_regs@, env_src)[i],
            ),
{
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            dst_len <= dst_nodes@.len(),
            dst_len <= node_map@.len(),
            (dst_num_vars as nat) <= var_subst@.len(),
            spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
            spec_nodes_wf(src_nodes@, src_num_vars as int),
            spec_abs_regs_wf(dst_regs@, dst_len as int),
            spec_abs_regs_wf(src_regs@, src_nodes@.len() as int),
            forall|j: int| 0 <= j < dst_len ==>
                (#[trigger] node_map@[j] as nat) < src_nodes@.len()
                && spec_node_embed_step_ok(
                    dst_nodes@[j],
                    j,
                    src_nodes@,
                    var_subst@.subrange(0, dst_num_vars as int),
                    node_map@.subrange(0, dst_len as int),
                ),
            forall|env_src: PubEnv, k: int|
                spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                    && 0 <= k < i
                ==> sec_byte_subsumes(
                    spec_instantiate_byte(
                        dst_nodes@,
                        dst_regs@[k],
                        spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                    ),
                    #[trigger] spec_instantiate_byte(src_nodes@, src_regs@[k], env_src),
                ),
        decreases 128 - i,
    {
        proof {
            assert(spec_abs_byte_wf(dst_regs@[i as int], dst_len as int));
            assert(spec_abs_byte_wf(src_regs@[i as int], src_nodes@.len() as int));
        }
        if !check_abs_byte_embed_subsumes(
            dst_nodes,
            dst_len,
            dst_num_vars,
            src_nodes,
            src_num_vars,
            var_subst,
            node_map,
            steps,
            dst_regs[i],
            src_regs[i],
            reg_eq_steps[i],
        ) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn check_overrides_embed_subsumes(
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    src_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
    steps: &[VerifiedStep],
    num_regions: usize,
    dst_ovs: &[TrackedMemByte],
    src_ovs: &[TrackedMemByte],
    src_ov_len: usize,
    ov_eq_steps: &[Option<u16>],
) -> (ok: bool)
    requires
        dst_len <= dst_nodes@.len(),
        spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        dst_len <= node_map@.len(),
        (dst_num_vars as nat) <= var_subst@.len(),
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map@[j] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(
                dst_nodes@[j],
                j,
                src_nodes@,
                var_subst@.subrange(0, dst_num_vars as int),
                node_map@.subrange(0, dst_len as int),
            ),
        spec_overrides_wf(dst_ovs@, num_regions as int, dst_len as int),
        src_ov_len <= src_ovs@.len(),
        spec_overrides_wf(src_ovs@.subrange(0, src_ov_len as int), num_regions as int, src_nodes@.len() as int),
    ensures
        ok ==> forall|env_src: PubEnv, r_idx: u8, off: int|
            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
            ==> sec_byte_subsumes(
                #[trigger] spec_instantiate_byte(
                    dst_nodes@,
                    spec_lookup_override_abs(dst_ovs@, r_idx, off),
                    spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                ),
                spec_instantiate_byte(
                    src_nodes@,
                    spec_lookup_override_abs(src_ovs@.subrange(0, src_ov_len as int), r_idx, off),
                    env_src,
                ),
            ),
{
    if ov_eq_steps.len() != dst_ovs.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < dst_ovs.len()
        invariant
            0 <= i <= dst_ovs@.len(),
            ov_eq_steps@.len() == dst_ovs@.len(),
            dst_len <= dst_nodes@.len(),
            dst_len <= node_map@.len(),
            (dst_num_vars as nat) <= var_subst@.len(),
            src_ov_len <= src_ovs@.len(),
            spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
            spec_nodes_wf(src_nodes@, src_num_vars as int),
            spec_overrides_wf(dst_ovs@, num_regions as int, dst_len as int),
            spec_overrides_wf(src_ovs@.subrange(0, src_ov_len as int), num_regions as int, src_nodes@.len() as int),
            forall|j: int| 0 <= j < dst_len ==>
                (#[trigger] node_map@[j] as nat) < src_nodes@.len()
                && spec_node_embed_step_ok(
                    dst_nodes@[j],
                    j,
                    src_nodes@,
                    var_subst@.subrange(0, dst_num_vars as int),
                    node_map@.subrange(0, dst_len as int),
                ),
            forall|env_src: PubEnv, k: int|
                spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
                    && 0 <= k < i
                ==> sec_byte_subsumes(
                    #[trigger] spec_instantiate_byte(
                        dst_nodes@,
                        dst_ovs@[k].val,
                        spec_subst_env(src_nodes@, var_subst@.subrange(0, dst_num_vars as int), env_src),
                    ),
                    spec_instantiate_byte(
                        src_nodes@,
                        spec_lookup_override_abs(
                            src_ovs@.subrange(0, src_ov_len as int),
                            dst_ovs@[k].region_idx,
                            dst_ovs@[k].off as int,
                        ),
                        env_src,
                    ),
                ),
        decreases dst_ovs@.len() - i,
    {
        let dov = dst_ovs[i];
        let src_val = lookup_override_abs_exec(src_ovs, src_ov_len, dov.region_idx, dov.off);
        proof {
            assert(spec_override_wf(dst_ovs@[i as int], num_regions as int, dst_len as int));
            lemma_lookup_override_wf(
                src_ovs@.subrange(0, src_ov_len as int),
                num_regions as int,
                src_nodes@.len() as int,
                dov.region_idx,
                dov.off as int,
            );
        }
        if !check_abs_byte_embed_subsumes(
            dst_nodes,
            dst_len,
            dst_num_vars,
            src_nodes,
            src_num_vars,
            var_subst,
            node_map,
            steps,
            dov.val,
            src_val,
            ov_eq_steps[i],
        ) {
            return false;
        }
        i += 1;
    }

    proof {
        let sovs = src_ovs@.subrange(0, src_ov_len as int);
        let vs = var_subst@.subrange(0, dst_num_vars as int);
        assert forall|env_src: PubEnv, r_idx: u8, off: int|
            spec_steps_hold_prefix(src_nodes@, steps@, steps@.len() as int, env_src)
            implies sec_byte_subsumes(
                #[trigger] spec_instantiate_byte(
                    dst_nodes@,
                    spec_lookup_override_abs(dst_ovs@, r_idx, off),
                    spec_subst_env(src_nodes@, vs, env_src),
                ),
                spec_instantiate_byte(
                    src_nodes@,
                    spec_lookup_override_abs(sovs, r_idx, off),
                    env_src,
                ),
            )
        by {
            lemma_lookup_override_in_seq(dst_ovs@, r_idx, off);
            if spec_lookup_override_abs(dst_ovs@, r_idx, off) != AbsByte::Secret {
                let k = choose|k: int|
                    0 <= k < dst_ovs@.len()
                    && (#[trigger] dst_ovs@[k]).region_idx == r_idx
                    && (dst_ovs@[k].off as int) == off
                    && spec_lookup_override_abs(dst_ovs@, r_idx, off) == dst_ovs@[k].val;
                assert(sec_byte_subsumes(
                    spec_instantiate_byte(dst_nodes@, dst_ovs@[k].val, spec_subst_env(src_nodes@, vs, env_src)),
                    spec_instantiate_byte(src_nodes@, spec_lookup_override_abs(sovs, r_idx, off), env_src),
                ));
            }
        };
    }
    true
}

/// Core memory + register + flag relational subsumption lemma across shared `entry_func_nodes`
/// (supporting `Secret`, `PubUnknown`, and `StridedPubPrefix` region defaults via `spec_sync_rw_pub_mem`).
pub(crate) proof fn lemma_shared_func_rel_subsumes(
    entry_func_nodes: Seq<SymNode>,
    num_func_vars: nat,
    dst_nodes: Seq<SymNode>,
    src_nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    dst_regs: Seq<AbsByte>,
    dst_flags: SymFlags,
    src_regs: Seq<AbsByte>,
    src_flags: SymFlags,
    rip: u64,
    dst_ovs: Seq<TrackedMemByte>,
    src_ovs: Seq<TrackedMemByte>,
    env_dst: PubEnv,
    env_src: PubEnv,
)
    requires
        spec_nodes_wf(entry_func_nodes, num_func_vars as int),
        spec_regions_wf(regions, entry_func_nodes.len() as int),
        entry_func_nodes.len() <= dst_nodes.len(),
        entry_func_nodes.len() <= src_nodes.len(),
        forall|i: int| 0 <= i < entry_func_nodes.len() ==> #[trigger] dst_nodes[i] == entry_func_nodes[i],
        forall|i: int| 0 <= i < entry_func_nodes.len() ==> #[trigger] src_nodes[i] == entry_func_nodes[i],
        spec_env_agrees_func_prefix(num_func_vars, env_dst, env_src),
        spec_regions_env_valid(src_nodes, regions, rdata_base, rdata, env_src),
        spec_overrides_default_compat(regions, dst_ovs),
        spec_overrides_default_compat(regions, src_ovs),
        forall|a: u64| match spec_instantiate_rel(src_nodes, regions, src_regs, src_flags, rip, src_ovs, env_src).mem[a] {
            SecByte::Public(v) => #[trigger] env_dst.rw_pub_mem[a] == v,
            _ => true,
        },
        dst_regs.len() == 128,
        src_regs.len() == 128,
        rel_flags_subsumes(
            spec_instantiate_flags(dst_nodes, dst_flags, env_dst),
            spec_instantiate_flags(src_nodes, src_flags, env_src),
        ),
        sec_bit_subsumes(
            spec_instantiate_flag(dst_nodes, dst_flags.if_flag, env_dst),
            spec_instantiate_flag(src_nodes, src_flags.if_flag, env_src),
        ),
        forall|i: int| 0 <= i < 128 ==> sec_byte_subsumes(
            spec_instantiate_regs(dst_nodes, dst_regs, env_dst)[i],
            #[trigger] spec_instantiate_regs(src_nodes, src_regs, env_src)[i],
        ),
        forall|r_idx: u8, off: int| sec_byte_subsumes(
            spec_instantiate_byte(dst_nodes, #[trigger] spec_lookup_override_abs(dst_ovs, r_idx, off), env_dst),
            spec_instantiate_byte(src_nodes, spec_lookup_override_abs(src_ovs, r_idx, off), env_src),
        ),
    ensures
        spec_regions_env_valid(dst_nodes, regions, rdata_base, rdata, env_dst),
        rel_subsumes(
            spec_instantiate_rel(dst_nodes, regions, dst_regs, dst_flags, rip, dst_ovs, env_dst),
            spec_instantiate_rel(src_nodes, regions, src_regs, src_flags, rip, src_ovs, env_src),
        ),
{
    lemma_regions_prefix_env_invariant(
        entry_func_nodes,
        num_func_vars,
        dst_nodes,
        src_nodes,
        regions,
        rdata_base,
        rdata,
        env_dst,
        env_src,
    );
    let rel_dst = spec_instantiate_rel(dst_nodes, regions, dst_regs, dst_flags, rip, dst_ovs, env_dst);
    let rel_src = spec_instantiate_rel(src_nodes, regions, src_regs, src_flags, rip, src_ovs, env_src);
    assert forall|a: u64| #[trigger] rel_src.mem_readable[a] implies
        sec_byte_subsumes(rel_dst.mem[a], rel_src.mem[a])
    by {
        lemma_all_u64_contains(a);
        let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(
            spec_region_base(src_nodes, #[trigger] regions[r], env_src),
            spec_region_len(src_nodes, regions[r], env_src),
            a,
        );
        assert(spec_region_base(dst_nodes, regions[r], env_dst) == spec_region_base(src_nodes, regions[r], env_src));
        assert(spec_region_len(dst_nodes, regions[r], env_dst) == spec_region_len(src_nodes, regions[r], env_src));
        lemma_scan_region_byte_exact(src_nodes, regions, rdata_base, rdata, src_ovs, env_src, r, a, 0);
        lemma_scan_region_byte_exact(dst_nodes, regions, rdata_base, rdata, dst_ovs, env_dst, r, a, 0);
        let reg = regions[r];
        let base = spec_region_base(src_nodes, reg, env_src);
        let off = (a as int) - (base as int);
        match reg.kind {
            RegionKind::StackRetAddr { ret_node } => {
                assert(spec_region_wf(reg, entry_func_nodes.len() as int));
                lemma_eval_node_prefix(entry_func_nodes, dst_nodes, ret_node as nat, env_dst);
                lemma_eval_node_prefix(entry_func_nodes, src_nodes, ret_node as nat, env_src);
                lemma_eval_node_env_prefix(entry_func_nodes, num_func_vars, ret_node as nat, env_dst, env_src);
            }
            RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                lemma_lookup_override_opt_vs_abs(dst_ovs, r as u8, off);
                lemma_lookup_override_opt_vs_abs(src_ovs, r as u8, off);
                assert(sec_byte_subsumes(
                    spec_instantiate_byte(dst_nodes, spec_lookup_override_abs(dst_ovs, r as u8, off), env_dst),
                    spec_instantiate_byte(src_nodes, spec_lookup_override_abs(src_ovs, r as u8, off), env_src),
                ));
                match spec_lookup_override_opt(dst_ovs, r as u8, off) {
                    Some(dab) => {
                        if dab != AbsByte::Secret {
                            assert(spec_instantiate_byte(dst_nodes, dab, env_dst) != SecByte::Secret);
                            assert(spec_lookup_override_opt(src_ovs, r as u8, off).is_some());
                        }
                    }
                    None => {
                        if spec_region_default_is_pub(reg.default_class, off) {
                            lemma_region_one_byte_default_pub_is_public(src_nodes, regions, r as u8, src_ovs, env_src, a);
                            assert(match rel_src.mem[a] {
                                SecByte::Public(v) => env_dst.rw_pub_mem[a] == v,
                                _ => true,
                            });
                            assert(env_dst.rw_pub_mem[a] == spec_pub_byte_or_zero(rel_src.mem[a]));
                        }
                    }
                }
            }
            _ => {}
        }
    };
}


// ============================================================================
// Hypothesis Deduction, Fresh-Var Canonical Witnesses, & `EdgeCert` Checker
// ============================================================================

pub(crate) fn find_constraint_in_slice(cs: &[Constraint], target: Constraint) -> (found: bool)
    ensures
        found ==> exists|k: int| 0 <= k < cs@.len() && #[trigger] cs@[k] == target,
{
    let mut i: usize = 0;
    while i < cs.len()
        invariant
            0 <= i <= cs@.len(),
        decreases cs@.len() - i,
    {
        if constraint_eq_exec(cs[i], target) {
            proof {
                assert(cs@[i as int] == target);
            }
            return true;
        }
        i += 1;
    }
    false
}

pub(crate) fn check_hyp_list_valid(
    nodes: &[SymNode],
    num_vars: u16,
    base_steps: &[VerifiedStep],
    arm_hyp: Option<Constraint>,
    extra_hyps: &[Constraint],
    hyps: &[Constraint],
    hyp_sources: &[Option<u16>],
    deduced_steps: &[VerifiedStep],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, base_steps@, base_steps@.len() as int, env)
                && (match arm_hyp {
                    None => true,
                    Some(ah) => spec_eval_constraint(nodes@, ah, env),
                })
                && spec_all_constraints_hold(nodes@, extra_hyps@, env)
            ==> #[trigger] spec_steps_hold_prefix(nodes@, deduced_steps@, deduced_steps@.len() as int, env),
{
    if hyps.len() != hyp_sources.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < hyps.len()
        invariant
            0 <= i <= hyps@.len(),
            hyps@.len() == hyp_sources@.len(),
            forall|j: int, env: PubEnv|
                0 <= j < i
                    && spec_steps_hold_prefix(nodes@, base_steps@, base_steps@.len() as int, env)
                    && (match arm_hyp {
                        None => true,
                        Some(ah) => spec_eval_constraint(nodes@, ah, env),
                    })
                    && spec_all_constraints_hold(nodes@, extra_hyps@, env)
                ==> #[trigger] spec_eval_constraint(nodes@, hyps@[j], env),
        decreases hyps@.len() - i,
    {
        let h = hyps[i];
        match hyp_sources[i] {
            Some(si) => {
                if (si as usize) >= base_steps.len() || !constraint_eq_exec(base_steps[si as usize].out, h) {
                    return false;
                }
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, base_steps@, base_steps@.len() as int, env)
                            && (match arm_hyp {
                                None => true,
                                Some(ah) => spec_eval_constraint(nodes@, ah, env),
                            })
                            && spec_all_constraints_hold(nodes@, extra_hyps@, env)
                        implies #[trigger] spec_eval_constraint(nodes@, h, env)
                    by {
                        assert(spec_eval_constraint(nodes@, base_steps@[si as int].out, env));
                    };
                }
            }
            None => {
                let arm_match = match arm_hyp {
                    Some(ah) => constraint_eq_exec(ah, h),
                    None => false,
                };
                if !arm_match {
                    if !find_constraint_in_slice(extra_hyps, h) {
                        return false;
                    }
                    proof {
                        let k = choose|k: int| 0 <= k < extra_hyps@.len() && #[trigger] extra_hyps@[k] == h;
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, base_steps@, base_steps@.len() as int, env)
                                && (match arm_hyp {
                                    None => true,
                                    Some(ah) => spec_eval_constraint(nodes@, ah, env),
                                })
                                && spec_all_constraints_hold(nodes@, extra_hyps@, env)
                            implies #[trigger] spec_eval_constraint(nodes@, h, env)
                        by {
                            assert(spec_eval_constraint(nodes@, extra_hyps@[k], env));
                        };
                    }
                }
            }
        }
        i += 1;
    }

    if !check_proof_steps(nodes, num_vars, hyps, deduced_steps) {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, base_steps@, base_steps@.len() as int, env)
                && (match arm_hyp {
                    None => true,
                    Some(ah) => spec_eval_constraint(nodes@, ah, env),
                })
                && spec_all_constraints_hold(nodes@, extra_hyps@, env)
            implies #[trigger] spec_steps_hold_prefix(nodes@, deduced_steps@, deduced_steps@.len() as int, env)
        by {
            assert forall|j: int| 0 <= j < hyps@.len() implies #[trigger] spec_eval_constraint(nodes@, hyps@[j], env) by {};
            assert(spec_all_constraints_hold(nodes@, hyps@, env));
        };
    }
    true
}


pub(crate) fn check_edge_cert(
    func: &FuncCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    src_nodes: &[SymNode],
    src_num_vars: u16,
    src_steps: &[VerifiedStep],
    arm_hyp: Option<Constraint>,
    extra_hyps: &[Constraint],
    src_core: &SymCoreState,
    src_ovs: &[TrackedMemByte],
    src_ov_len: usize,
    edge: &EdgeCert<'_>,
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        src_num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= src_nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] src_nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        spec_abs_regs_wf(src_core.regs@, src_nodes@.len() as int),
        spec_sym_flags_wf(src_core.flags, src_nodes@.len() as int),
        src_ov_len <= src_ovs@.len(),
        spec_overrides_wf(src_ovs@.subrange(0, src_ov_len as int), func.regions@.len() as int, src_nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, src_ovs@.subrange(0, src_ov_len as int)),
    ensures
        ok ==> (
            (edge.target_block as int) < func.blocks@.len()
            && (forall|env_src: PubEnv|
                env_src.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_src)
                    && spec_regions_env_valid(src_nodes@, func.regions@, rdata_base, rdata@, env_src)
                    && spec_steps_hold_prefix(src_nodes@, src_steps@, src_steps@.len() as int, env_src)
                    && (match arm_hyp {
                        None => true,
                        Some(ah) => spec_eval_constraint(src_nodes@, ah, env_src),
                    })
                    && spec_all_constraints_hold(src_nodes@, extra_hyps@, env_src)
                ==> ({
                    let dst = func.blocks@[edge.target_block as int];
                    let rel_src = #[trigger] spec_instantiate_rel(
                        src_nodes@,
                        func.regions@,
                        src_core.regs@,
                        src_core.flags,
                        src_core.rip,
                        src_ovs@.subrange(0, src_ov_len as int),
                        env_src,
                    );
                    let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
                    let env_dst = spec_canonical_block_env(*func, dst, spec_subst_env(src_nodes@, edge.var_subst@, env_src_s));
                    env_dst.vars.len() == (dst.num_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_src)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                        && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                        && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata@, env_dst)
                        && rel_subsumes(
                            spec_block_entry_rel(*func, dst, env_dst),
                            rel_src,
                        )
                }))
        ),
{
    let tb = edge.target_block as usize;
    if tb >= func.blocks.len() {
        return false;
    }
    let dst = &func.blocks[tb];
    proof {
        assert(spec_block_header_wf(*func, func.blocks@[tb as int]));
    }
    if src_core.rip != dst.entry_core.rip {
        return false;
    }
    let dst_len = dst.entry_node_len as usize;

    // 1. Check `var_subst` embeds `dst.nodes[0..dst_len]` (`dst.num_entry_vars`) and preserves `0..func.num_func_vars` as identity `SymNode::Var(v)`.
    if edge.node_map.len() != dst_len || edge.var_subst.len() != (dst.num_entry_vars as usize) {
        return false;
    }
    if !check_node_prefix_embedding(
        dst.nodes,
        dst_len,
        dst.num_entry_vars,
        src_nodes,
        src_num_vars,
        edge.var_subst,
        edge.node_map,
    ) {
        return false;
    }

    let mut fv: usize = 0;
    while fv < (func.num_func_vars as usize)
        invariant
            0 <= fv <= (func.num_func_vars as usize),
            (func.num_func_vars as usize) <= edge.var_subst@.len(),
            edge.var_subst@.len() == (dst.num_entry_vars as nat),
            forall|k: int| 0 <= k < edge.var_subst@.len() ==> (#[trigger] edge.var_subst@[k] as nat) < src_nodes@.len(),
            forall|k: int| 0 <= k < fv ==> src_nodes@[(#[trigger] edge.var_subst@[k]) as int] == (SymNode::Var(k as u16)),
        decreases (func.num_func_vars as usize) - fv,
    {
        let sv = edge.var_subst[fv] as usize;
        if !sym_node_eq(src_nodes[sv], SymNode::Var(fv as u16)) {
            return false;
        }
        fv += 1;
    }

    // 2. Deduce `edge.edge_steps` from `src_steps` + `arm_hyp` + `extra_hyps` and check mapped `dst.assumptions[0..num_entry_assumptions]`.
    if !check_hyp_list_valid(
        src_nodes,
        src_num_vars,
        src_steps,
        arm_hyp,
        extra_hyps,
        edge.edge_hyps,
        edge.edge_hyp_sources,
        edge.edge_steps,
    ) {
        return false;
    }
    if !check_mapped_constraints_prefix_proven(
        dst.assumptions,
        dst.num_entry_assumptions as usize,
        dst_len,
        edge.node_map,
        edge.edge_steps,
        edge.assumption_proofs,
    ) {
        return false;
    }

    if !check_sym_flags_embed_subsumes(
        dst.nodes,
        dst_len,
        dst.num_entry_vars,
        src_nodes,
        src_num_vars,
        edge.var_subst,
        edge.node_map,
        edge.edge_steps,
        dst.entry_core.flags,
        src_core.flags,
        edge.flag_eq_steps,
    ) {
        return false;
    }
    if !check_regs_embed_subsumes(
        dst.nodes,
        dst_len,
        dst.num_entry_vars,
        src_nodes,
        src_num_vars,
        edge.var_subst,
        edge.node_map,
        edge.edge_steps,
        &dst.entry_core.regs,
        &src_core.regs,
        edge.reg_eq_steps,
    ) {
        return false;
    }
    if !check_overrides_embed_subsumes(
        dst.nodes,
        dst_len,
        dst.num_entry_vars,
        src_nodes,
        src_num_vars,
        edge.var_subst,
        edge.node_map,
        edge.edge_steps,
        func.regions.len(),
        dst.entry_overrides,
        src_ovs,
        src_ov_len,
        edge.ov_eq_steps,
    ) {
        return false;
    }

    proof {
        assert(edge.var_subst@.subrange(0, dst.num_entry_vars as int) =~= edge.var_subst@);
        assert(edge.node_map@.subrange(0, dst_len as int) =~= edge.node_map@);
        let dst_b = func.blocks@[tb as int];
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let dst_ent = dst_b.nodes@.subrange(0, dst_len as int);
        assert forall|j: int| 0 <= j < dst_len as int implies
            (#[trigger] edge.node_map@[j] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(dst_ent[j], j, src_nodes@, edge.var_subst@, edge.node_map@)
        by {
            assert(dst_ent[j] == dst_b.nodes@[j]);
        };

        assert forall|env_src: PubEnv|
            env_src.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_src)
                && spec_regions_env_valid(src_nodes@, func.regions@, rdata_base, rdata@, env_src)
                && spec_steps_hold_prefix(src_nodes@, src_steps@, src_steps@.len() as int, env_src)
                && (match arm_hyp {
                    None => true,
                    Some(ah) => spec_eval_constraint(src_nodes@, ah, env_src),
                })
                && spec_all_constraints_hold(src_nodes@, extra_hyps@, env_src)
            implies ({
                let rel_src = #[trigger] spec_instantiate_rel(
                    src_nodes@,
                    func.regions@,
                    src_core.regs@,
                    src_core.flags,
                    src_core.rip,
                    src_ovs@.subrange(0, src_ov_len as int),
                    env_src,
                );
                let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
                let env_dst = spec_canonical_block_env(*func, dst_b, spec_subst_env(src_nodes@, edge.var_subst@, env_src_s));
                env_dst.vars.len() == (dst_b.num_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_src)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                    && spec_all_constraints_hold(dst_b.nodes@, dst_b.assumptions@, env_dst)
                    && spec_regions_env_valid(dst_b.nodes@, func.regions@, rdata_base, rdata@, env_dst)
                    && rel_subsumes(
                        spec_block_entry_rel(*func, dst_b, env_dst),
                        rel_src,
                    )
            })
        by {
            let sovs = src_ovs@.subrange(0, src_ov_len as int);
            let rel_src = spec_instantiate_rel(
                src_nodes@, func.regions@, src_core.regs@, src_core.flags, src_core.rip, sovs, env_src,
            );
            let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
            lemma_sync_rw_pub_mem_unchanged(
                src_nodes@, func.regions@, src_core.regs@, src_core.flags, src_core.rip,
                src_core.regs@, src_core.flags, src_core.rip, sovs, env_src,
            );
            lemma_constraints_and_steps_same_sym(src_nodes@, extra_hyps@, src_steps@, env_src_s, env_src);
            if let Some(ah) = arm_hyp {
                lemma_constraint_same_sym(src_nodes@, ah, env_src_s, env_src);
            }
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, src_nodes@, src_nodes@, func.regions@, rdata_base, rdata@, env_src_s, env_src,
            );
            assert(spec_steps_hold_prefix(src_nodes@, edge.edge_steps@, edge.edge_steps@.len() as int, env_src_s));

            let env_dst_in = spec_subst_env(src_nodes@, edge.var_subst@, env_src_s);
            assert forall|v: int| 0 <= v < (func.num_func_vars as int) implies #[trigger] env_dst_in.vars[v] == env_src_s.vars[v] by {
                reveal(spec_eval_node);
                assert(src_nodes@[edge.var_subst@[v] as int] == SymNode::Var(v as u16));
            };
            lemma_constraints_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, func.func_nodes@, func.func_nodes@, func.preconditions@, env_dst_in, env_src,
            );
            assert forall|ci: int| 0 <= ci < (dst_b.num_entry_assumptions as int) implies
                #[trigger] spec_eval_constraint(dst_b.nodes@, dst_b.assumptions@.subrange(0, dst_b.num_entry_assumptions as int)[ci], env_dst_in)
            by {
                let c = dst_b.assumptions@[ci];
                assert(dst_b.assumptions@.subrange(0, dst_b.num_entry_assumptions as int)[ci] == c);
                let pidx = edge.assumption_proofs@[ci] as int;
                assert(spec_eval_constraint(src_nodes@, edge.edge_steps@[pidx].out, env_src_s));
                assert(spec_constraint_wf(c, dst_len as int));
                lemma_mapped_constraint_sound(
                    dst_ent, dst_len as nat, dst_b.num_entry_vars as nat,
                    src_nodes@, src_num_vars as nat, edge.var_subst@, edge.node_map@,
                    env_src_s, c,
                );
                lemma_constraints_prefix_env_invariant(
                    dst_ent, dst_b.num_entry_vars as nat, dst_b.nodes@, dst_ent, seq![c], env_dst_in, env_dst_in,
                );
                assert(spec_eval_constraint(dst_b.nodes@, seq![c][0], env_dst_in) == spec_eval_constraint(dst_ent, seq![c][0], env_dst_in));
            };

            assert forall|a: u64| match spec_instantiate_rel(
                src_nodes@, func.regions@, src_core.regs@, src_core.flags, src_core.rip, sovs, env_src_s,
            ).mem[a] {
                SecByte::Public(v) => #[trigger] env_dst_in.rw_pub_mem[a] == v,
                _ => true,
            } by {
                lemma_all_u64_contains(a);
            };
            lemma_shared_func_rel_subsumes(
                entry_fn,
                func.num_func_vars as nat,
                dst_b.nodes@,
                src_nodes@,
                func.regions@,
                rdata_base,
                rdata@,
                dst_b.entry_core.regs@,
                dst_b.entry_core.flags,
                src_core.regs@,
                src_core.flags,
                src_core.rip,
                dst_b.entry_overrides@,
                sovs,
                env_dst_in,
                env_src_s,
            );
            lemma_canonical_fresh_vars_witness(*func, dst_b, rdata_base, rdata@, env_dst_in);
            let env_dst = spec_canonical_block_env(*func, dst_b, env_dst_in);
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, dst_b.nodes@, dst_b.nodes@, func.regions@, rdata_base, rdata@, env_dst, env_dst_in,
            );
        };
    }
    true
}


pub(crate) fn check_prefix_byte_subsumes(
    prefix_nodes: &[SymNode],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    dst_b: AbsByte,
    src_b: AbsByte,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        prefix_nodes@.len() <= nodes@.len(),
        forall|i: int| 0 <= i < prefix_nodes@.len() ==> #[trigger] nodes@[i] == prefix_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_byte_wf(dst_b, prefix_nodes@.len() as int),
        spec_abs_byte_wf(src_b, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            ==> sec_byte_subsumes(
                spec_instantiate_byte(prefix_nodes@, dst_b, env),
                #[trigger] spec_instantiate_byte(nodes@, src_b, env),
            ),
{
    match dst_b {
        AbsByte::Secret => true,
        AbsByte::Param(dp) => match src_b {
            AbsByte::Param(sp) => dp == sp,
            _ => false,
        },
        AbsByte::CallerXmm(dp) => match src_b {
            AbsByte::CallerXmm(sp) => dp == sp,
            _ => false,
        },
        AbsByte::Const(dc) => match src_b {
            AbsByte::Const(sc) => dc == sc,
            AbsByte::PubExpr { node: sn, byte_idx: sbi } => {
                match check_step_proves_const(nodes, steps, eq_step, sn) {
                    Some(cv) => extract_byte(cv, sbi as usize) == dc,
                    None => false,
                }
            }
            _ => false,
        },
        AbsByte::PubExpr { node: dn, byte_idx: dbi } => match src_b {
            AbsByte::PubExpr { node: sn, byte_idx: sbi } => {
                if dbi != sbi || !check_step_proves_eq(steps, eq_step, sn, dn) {
                    return false;
                }
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies sec_byte_subsumes(
                            spec_instantiate_byte(prefix_nodes@, dst_b, env),
                            #[trigger] spec_instantiate_byte(nodes@, src_b, env),
                        )
                    by {
                        lemma_eval_node_prefix(prefix_nodes@, nodes@, dn as nat, env);
                        if sn != dn {
                            assert(spec_eval_constraint(nodes@, steps@[eq_step.unwrap() as int].out, env));
                        }
                    };
                }
                true
            }
            AbsByte::Const(sc) => match check_step_proves_const(nodes, steps, eq_step, dn) {
                Some(cv) => {
                    if extract_byte(cv, dbi as usize) != sc {
                        return false;
                    }
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            implies sec_byte_subsumes(
                                spec_instantiate_byte(prefix_nodes@, dst_b, env),
                                #[trigger] spec_instantiate_byte(nodes@, src_b, env),
                            )
                        by {
                            lemma_eval_node_prefix(prefix_nodes@, nodes@, dn as nat, env);
                        };
                    }
                    true
                }
                None => false,
            },
            _ => false,
        },
    }
}

pub(crate) fn check_prefix_flag_subsumes(
    prefix_nodes: &[SymNode],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    dst_f: AbsFlag,
    src_f: AbsFlag,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        prefix_nodes@.len() <= nodes@.len(),
        forall|i: int| 0 <= i < prefix_nodes@.len() ==> #[trigger] nodes@[i] == prefix_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_flag_wf(dst_f, prefix_nodes@.len() as int),
        spec_abs_flag_wf(src_f, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            ==> sec_bit_subsumes(
                spec_instantiate_flag(prefix_nodes@, dst_f, env),
                #[trigger] spec_instantiate_flag(nodes@, src_f, env),
            ),
{
    match dst_f {
        AbsFlag::Secret => true,
        AbsFlag::Const(db) => match src_f {
            AbsFlag::Const(sb) => db == sb,
            AbsFlag::Sym(sn) => {
                let Some(si) = eq_step else { return false; };
                if (si as usize) >= steps.len() {
                    return false;
                }
                if constraint_eq_exec(steps[si as usize].out, Constraint::FlagEq { flag_node: sn, val: db }) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            implies sec_bit_subsumes(
                                spec_instantiate_flag(prefix_nodes@, dst_f, env),
                                #[trigger] spec_instantiate_flag(nodes@, src_f, env),
                            )
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                        };
                    }
                    true
                } else {
                    false
                }
            }
            _ => false,
        },
        AbsFlag::Sym(dn) => match src_f {
            AbsFlag::Sym(sn) => {
                if !check_step_proves_eq(steps, eq_step, sn, dn) {
                    return false;
                }
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies sec_bit_subsumes(
                            spec_instantiate_flag(prefix_nodes@, dst_f, env),
                            #[trigger] spec_instantiate_flag(nodes@, src_f, env),
                        )
                    by {
                        lemma_eval_node_prefix(prefix_nodes@, nodes@, dn as nat, env);
                        if sn != dn {
                            assert(spec_eval_constraint(nodes@, steps@[eq_step.unwrap() as int].out, env));
                        }
                    };
                }
                true
            }
            AbsFlag::Const(sb) => {
                if let Some(si) = eq_step {
                    if (si as usize) < steps.len()
                        && constraint_eq_exec(steps[si as usize].out, Constraint::FlagEq { flag_node: dn, val: sb })
                    {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                implies sec_bit_subsumes(
                                    spec_instantiate_flag(prefix_nodes@, dst_f, env),
                                    #[trigger] spec_instantiate_flag(nodes@, src_f, env),
                                )
                            by {
                                lemma_eval_node_prefix(prefix_nodes@, nodes@, dn as nat, env);
                                assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                            };
                        }
                        return true;
                    }
                    return false;
                }
                if let SymNode::Const(cv) = nodes[dn as usize] {
                    if (cv != 0) == sb {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                implies sec_bit_subsumes(
                                    spec_instantiate_flag(prefix_nodes@, dst_f, env),
                                    #[trigger] spec_instantiate_flag(nodes@, src_f, env),
                                )
                            by {
                                lemma_eval_node_prefix(prefix_nodes@, nodes@, dn as nat, env);
                                lemma_eval_const_node(nodes@, dn as nat, cv, env);
                            };
                        }
                        return true;
                    }
                }
                false
            }
            _ => false,
        },
    }
}

pub(crate) fn check_exit_flags_prefix_subsumes(
    prefix_nodes: &[SymNode],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    dst_sf: SymFlags,
    src_sf: SymFlags,
    eq_steps: [Option<u16>; 8],
) -> (ok: bool)
    requires
        prefix_nodes@.len() <= nodes@.len(),
        forall|i: int| 0 <= i < prefix_nodes@.len() ==> #[trigger] nodes@[i] == prefix_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_sym_flags_wf(dst_sf, prefix_nodes@.len() as int),
        spec_sym_flags_wf(src_sf, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            ==> (
                rel_flags_subsumes(
                    spec_instantiate_flags(prefix_nodes@, dst_sf, env),
                    #[trigger] spec_instantiate_flags(nodes@, src_sf, env),
                )
                && sec_bit_subsumes(
                    spec_instantiate_flag(prefix_nodes@, dst_sf.if_flag, env),
                    spec_instantiate_flag(nodes@, src_sf.if_flag, env),
                )
            ),
{
    check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.cf, src_sf.cf, eq_steps[0])
        && check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.pf, src_sf.pf, eq_steps[1])
        && check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.af, src_sf.af, eq_steps[2])
        && check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.zf, src_sf.zf, eq_steps[3])
        && check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.sf, src_sf.sf, eq_steps[4])
        && check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.of, src_sf.of, eq_steps[5])
        && check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.df, src_sf.df, eq_steps[6])
        && check_prefix_flag_subsumes(prefix_nodes, nodes, num_vars, steps, dst_sf.if_flag, src_sf.if_flag, eq_steps[7])
}

pub(crate) fn check_exit_regs_prefix_subsumes(
    prefix_nodes: &[SymNode],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    dst_regs: &[AbsByte; 128],
    src_regs: &[AbsByte; 128],
    eq_steps: &[Option<u16>; 128],
) -> (ok: bool)
    requires
        prefix_nodes@.len() <= nodes@.len(),
        forall|i: int| 0 <= i < prefix_nodes@.len() ==> #[trigger] nodes@[i] == prefix_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(dst_regs@, prefix_nodes@.len() as int),
        spec_abs_regs_wf(src_regs@, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv, i: int|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && 0 <= i < 128
            ==> sec_byte_subsumes(
                spec_instantiate_regs(prefix_nodes@, dst_regs@, env)[i],
                #[trigger] spec_instantiate_regs(nodes@, src_regs@, env)[i],
            ),
{
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            prefix_nodes@.len() <= nodes@.len(),
            forall|k: int| 0 <= k < prefix_nodes@.len() ==> #[trigger] nodes@[k] == prefix_nodes@[k],
            spec_nodes_wf(nodes@, num_vars as int),
            spec_abs_regs_wf(dst_regs@, prefix_nodes@.len() as int),
            spec_abs_regs_wf(src_regs@, nodes@.len() as int),
            forall|env: PubEnv, k: int|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && 0 <= k < i
                ==> sec_byte_subsumes(
                    spec_instantiate_byte(prefix_nodes@, dst_regs@[k], env),
                    #[trigger] spec_instantiate_byte(nodes@, src_regs@[k], env),
                ),
        decreases 128 - i,
    {
        proof {
            assert(spec_abs_byte_wf(dst_regs@[i as int], prefix_nodes@.len() as int));
            assert(spec_abs_byte_wf(src_regs@[i as int], nodes@.len() as int));
        }
        if !check_prefix_byte_subsumes(prefix_nodes, nodes, num_vars, steps, dst_regs[i], src_regs[i], eq_steps[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn check_exit_ovs_prefix_subsumes(
    prefix_nodes: &[SymNode],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    num_regions: usize,
    dst_ovs: &[TrackedMemByte],
    src_ovs: &[TrackedMemByte],
    src_ov_len: usize,
    eq_steps: &[Option<u16>],
) -> (ok: bool)
    requires
        prefix_nodes@.len() <= nodes@.len(),
        forall|i: int| 0 <= i < prefix_nodes@.len() ==> #[trigger] nodes@[i] == prefix_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_overrides_wf(dst_ovs@, num_regions as int, prefix_nodes@.len() as int),
        src_ov_len <= src_ovs@.len(),
        spec_overrides_wf(src_ovs@.subrange(0, src_ov_len as int), num_regions as int, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv, r_idx: u8, off: int|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            ==> sec_byte_subsumes(
                #[trigger] spec_instantiate_byte(
                    prefix_nodes@,
                    spec_lookup_override_abs(dst_ovs@, r_idx, off),
                    env,
                ),
                spec_instantiate_byte(
                    nodes@,
                    spec_lookup_override_abs(src_ovs@.subrange(0, src_ov_len as int), r_idx, off),
                    env,
                ),
            ),
{
    if eq_steps.len() != dst_ovs.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < dst_ovs.len()
        invariant
            0 <= i <= dst_ovs@.len(),
            eq_steps@.len() == dst_ovs@.len(),
            prefix_nodes@.len() <= nodes@.len(),
            src_ov_len <= src_ovs@.len(),
            forall|k: int| 0 <= k < prefix_nodes@.len() ==> #[trigger] nodes@[k] == prefix_nodes@[k],
            spec_nodes_wf(nodes@, num_vars as int),
            spec_overrides_wf(dst_ovs@, num_regions as int, prefix_nodes@.len() as int),
            spec_overrides_wf(src_ovs@.subrange(0, src_ov_len as int), num_regions as int, nodes@.len() as int),
            forall|env: PubEnv, k: int|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && 0 <= k < i
                ==> sec_byte_subsumes(
                    #[trigger] spec_instantiate_byte(prefix_nodes@, dst_ovs@[k].val, env),
                    spec_instantiate_byte(
                        nodes@,
                        spec_lookup_override_abs(src_ovs@.subrange(0, src_ov_len as int), dst_ovs@[k].region_idx, dst_ovs@[k].off as int),
                        env,
                    ),
                ),
        decreases dst_ovs@.len() - i,
    {
        let dov = dst_ovs[i];
        let src_val = lookup_override_abs_exec(src_ovs, src_ov_len, dov.region_idx, dov.off);
        proof {
            assert(spec_override_wf(dst_ovs@[i as int], num_regions as int, prefix_nodes@.len() as int));
            lemma_lookup_override_wf(
                src_ovs@.subrange(0, src_ov_len as int),
                num_regions as int,
                nodes@.len() as int,
                dov.region_idx,
                dov.off as int,
            );
        }
        if !check_prefix_byte_subsumes(prefix_nodes, nodes, num_vars, steps, dov.val, src_val, eq_steps[i]) {
            return false;
        }
        i += 1;
    }
    proof {
        let sovs = src_ovs@.subrange(0, src_ov_len as int);
        assert forall|env: PubEnv, r_idx: u8, off: int|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies sec_byte_subsumes(
                #[trigger] spec_instantiate_byte(prefix_nodes@, spec_lookup_override_abs(dst_ovs@, r_idx, off), env),
                spec_instantiate_byte(nodes@, spec_lookup_override_abs(sovs, r_idx, off), env),
            )
        by {
            lemma_lookup_override_in_seq(dst_ovs@, r_idx, off);
            if spec_lookup_override_abs(dst_ovs@, r_idx, off) != AbsByte::Secret {
                let k = choose|k: int|
                    0 <= k < dst_ovs@.len()
                    && (#[trigger] dst_ovs@[k]).region_idx == r_idx
                    && (dst_ovs@[k].off as int) == off
                    && spec_lookup_override_abs(dst_ovs@, r_idx, off) == dst_ovs@[k].val;
                assert(sec_byte_subsumes(
                    spec_instantiate_byte(prefix_nodes@, dst_ovs@[k].val, env),
                    spec_instantiate_byte(nodes@, spec_lookup_override_abs(sovs, r_idx, off), env),
                ));
            }
        };
    }
    true
}


// ============================================================================
// Mid-Block Fresh-Variable State Framing (`check_state_var_bounds_exec`)
// ============================================================================

pub open spec fn spec_block_fresh_invs_ok(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    env: PubEnv,
) -> bool {
    forall|j: int| 0 <= j < b.fresh_vars@.len() ==> ({
        let fv = (b.num_entry_vars as int) + j;
        match #[trigger] b.fresh_vars@[j] {
            FreshVarDecl::Unconstrained => true,
            FreshVarDecl::RegionInv { inv_idx, .. } =>
                spec_inv_value_ok(
                    b.nodes@,
                    func.regions@,
                    func.region_invs@[inv_idx as int],
                    env,
                    env.vars[fv],
                ),
        }
    })
}

pub open spec fn spec_abs_byte_var_bound_ok(nodes: Seq<SymNode>, ab: AbsByte, bound: u16) -> bool {
    match ab {
        AbsByte::PubExpr { node, .. } => spec_node_var_bound(nodes, node as nat) <= bound,
        _ => true,
    }
}

pub open spec fn spec_abs_flag_var_bound_ok(nodes: Seq<SymNode>, af: AbsFlag, bound: u16) -> bool {
    match af {
        AbsFlag::Sym(n) => spec_node_var_bound(nodes, n as nat) <= bound,
        _ => true,
    }
}

pub open spec fn spec_state_var_bounds_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    core: SymCoreState,
    overrides: Seq<TrackedMemByte>,
    bound: u16,
) -> bool {
    (forall|i: int| 0 <= i < 128 ==> #[trigger] spec_abs_byte_var_bound_ok(nodes, core.regs@[i], bound))
        && spec_abs_flag_var_bound_ok(nodes, core.flags.cf, bound)
        && spec_abs_flag_var_bound_ok(nodes, core.flags.pf, bound)
        && spec_abs_flag_var_bound_ok(nodes, core.flags.af, bound)
        && spec_abs_flag_var_bound_ok(nodes, core.flags.zf, bound)
        && spec_abs_flag_var_bound_ok(nodes, core.flags.sf, bound)
        && spec_abs_flag_var_bound_ok(nodes, core.flags.of, bound)
        && spec_abs_flag_var_bound_ok(nodes, core.flags.df, bound)
        && spec_abs_flag_var_bound_ok(nodes, core.flags.if_flag, bound)
        && (forall|k: int| 0 <= k < overrides.len() ==> #[trigger] spec_abs_byte_var_bound_ok(nodes, overrides[k].val, bound))
        && (forall|r: int| 0 <= r < regions.len() ==> (
            spec_node_var_bound(nodes, (#[trigger] regions[r]).base_node as nat) <= bound
            && spec_node_var_bound(nodes, regions[r].len_node as nat) <= bound
            && (match regions[r].kind {
                RegionKind::StackRetAddr { ret_node } => spec_node_var_bound(nodes, ret_node as nat) <= bound,
                _ => true,
            })
        ))
}

pub(crate) fn check_state_var_bounds_exec(
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound: u16,
) -> (ok: bool)
    requires
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        ok == spec_state_var_bounds_ok(nodes@, regions@, *core, overrides@.subrange(0, ov_len as int), bound),
{
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            nodes@.len() <= MAX_BLOCK_NODES,
            forall|m: int| 0 <= m < nodes@.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(nodes@, m as nat),
            spec_abs_regs_wf(core.regs@, nodes@.len() as int),
            forall|k: int| 0 <= k < i ==> #[trigger] spec_abs_byte_var_bound_ok(nodes@, core.regs@[k], bound),
        decreases 128 - i,
    {
        proof { assert(spec_abs_byte_wf(core.regs@[i as int], nodes@.len() as int)); }
        if let AbsByte::PubExpr { node, .. } = core.regs[i] {
            if var_bounds[node as usize] > bound {
                proof { assert(!spec_abs_byte_var_bound_ok(nodes@, core.regs@[i as int], bound)); }
                return false;
            }
        }
        i += 1;
    }
    let chk_f = |f: AbsFlag| -> (r: bool)
        requires
            nodes@.len() <= MAX_BLOCK_NODES,
            spec_abs_flag_wf(f, nodes@.len() as int),
            forall|m: int| 0 <= m < nodes@.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(nodes@, m as nat),
        ensures
            r == spec_abs_flag_var_bound_ok(nodes@, f, bound),
    {
        match f {
            AbsFlag::Sym(n) => var_bounds[n as usize] <= bound,
            _ => true,
        }
    };
    if !chk_f(core.flags.cf)
        || !chk_f(core.flags.pf)
        || !chk_f(core.flags.af)
        || !chk_f(core.flags.zf)
        || !chk_f(core.flags.sf)
        || !chk_f(core.flags.of)
        || !chk_f(core.flags.df)
        || !chk_f(core.flags.if_flag)
    {
        return false;
    }
    let mut k: usize = 0;
    while k < ov_len
        invariant
            0 <= k <= ov_len,
            ov_len <= overrides@.len(),
            nodes@.len() <= MAX_BLOCK_NODES,
            forall|m: int| 0 <= m < nodes@.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(nodes@, m as nat),
            spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
            forall|j: int| 0 <= j < k ==>
                #[trigger] spec_abs_byte_var_bound_ok(nodes@, overrides@.subrange(0, ov_len as int)[j].val, bound),
        decreases ov_len - k,
    {
        let ov = overrides[k];
        proof {
            assert(overrides@.subrange(0, ov_len as int)[k as int] == ov);
            assert(spec_override_wf(ov, regions@.len() as int, nodes@.len() as int));
        }
        if let AbsByte::PubExpr { node, .. } = ov.val {
            if var_bounds[node as usize] > bound {
                proof { assert(!spec_abs_byte_var_bound_ok(nodes@, overrides@.subrange(0, ov_len as int)[k as int].val, bound)); }
                return false;
            }
        }
        k += 1;
    }
    let mut r: usize = 0;
    while r < regions.len()
        invariant
            0 <= r <= regions@.len(),
            nodes@.len() <= MAX_BLOCK_NODES,
            forall|m: int| 0 <= m < nodes@.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(nodes@, m as nat),
            spec_regions_wf(regions@, nodes@.len() as int),
            forall|j: int| 0 <= j < r ==> (
                spec_node_var_bound(nodes@, (#[trigger] regions@[j]).base_node as nat) <= bound
                && spec_node_var_bound(nodes@, regions@[j].len_node as nat) <= bound
                && (match regions@[j].kind {
                    RegionKind::StackRetAddr { ret_node } => spec_node_var_bound(nodes@, ret_node as nat) <= bound,
                    _ => true,
                })
            ),
        decreases regions@.len() - r,
    {
        let reg = regions[r];
        proof { assert(spec_region_wf(reg, nodes@.len() as int)); }
        if var_bounds[reg.base_node as usize] > bound || var_bounds[reg.len_node as usize] > bound {
            return false;
        }
        if let RegionKind::StackRetAddr { ret_node } = reg.kind {
            if var_bounds[ret_node as usize] > bound {
                return false;
            }
        }
        r += 1;
    }
    true
}

pub(crate) proof fn lemma_scan_region_byte_var_bound_eq(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    bound: u16,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_overrides_wf(overrides, regions.len() as int, nodes.len() as int),
        forall|k: int| 0 <= k < overrides.len() ==> #[trigger] spec_abs_byte_var_bound_ok(nodes, overrides[k].val, bound),
        forall|r: int| 0 <= r < regions.len() ==> (
            spec_node_var_bound(nodes, (#[trigger] regions[r]).base_node as nat) <= bound
            && spec_node_var_bound(nodes, regions[r].len_node as nat) <= bound
            && (match regions[r].kind {
                RegionKind::StackRetAddr { ret_node } => spec_node_var_bound(nodes, ret_node as nat) <= bound,
                _ => true,
            })
        ),
        env1.vars.len() >= (bound as nat),
        env2.vars.len() >= (bound as nat),
        forall|v: int| 0 <= v < (bound as int) ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
        env1.rw_pub_mem == env2.rw_pub_mem,
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env1, a, idx)
            == spec_scan_region_byte(nodes, regions, overrides, env2, a, idx),
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        let reg = regions[idx as int];
        assert(spec_region_wf(reg, nodes.len() as int));
        lemma_eval_node_var_bound(nodes, num_vars, reg.base_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, reg.len_node as nat, bound as nat, env1, env2);
        let base = spec_region_base(nodes, reg, env1);
        let len = spec_region_len(nodes, reg, env1);
        if spec_region_contains(base, len, a) {
            match reg.kind {
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_var_bound(nodes, num_vars, ret_node as nat, bound as nat, env1, env2);
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    let off = (a as int) - (base as int);
                    if let Some(ab) = spec_lookup_override_opt(overrides, idx as u8, off) {
                        lemma_lookup_override_some_in_seq(overrides, idx as u8, off, ab);
                        let oi = choose|oi: int| 0 <= oi < overrides.len()
                            && (#[trigger] overrides[oi]).region_idx == (idx as u8)
                            && (overrides[oi].off as int) == off
                            && overrides[oi].val == ab;
                        assert(spec_override_wf(overrides[oi], regions.len() as int, nodes.len() as int));
                        assert(spec_abs_byte_var_bound_ok(nodes, overrides[oi].val, bound));
                        if let AbsByte::PubExpr { node, .. } = ab {
                            lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound as nat, env1, env2);
                        }
                    }
                }
                _ => {}
            }
        } else {
            lemma_scan_region_byte_var_bound_eq(nodes, num_vars, regions, overrides, bound, env1, env2, a, idx + 1);
        }
    }
}

pub(crate) proof fn lemma_instantiate_rel_var_bound_eq(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    core: SymCoreState,
    overrides: Seq<TrackedMemByte>,
    bound: u16,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_abs_regs_wf(core.regs@, nodes.len() as int),
        spec_sym_flags_wf(core.flags, nodes.len() as int),
        spec_overrides_wf(overrides, regions.len() as int, nodes.len() as int),
        spec_state_var_bounds_ok(nodes, regions, core, overrides, bound),
        env1.vars.len() >= (bound as nat),
        env2.vars.len() >= (bound as nat),
        forall|v: int| 0 <= v < (bound as int) ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
        env1.rw_pub_mem == env2.rw_pub_mem,
    ensures
        spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env1)
            == spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env2),
{
    let r1 = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env1);
    let r2 = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env2);
    assert forall|i: int| 0 <= i < 128 implies #[trigger] r1.regs[i] == r2.regs[i] by {
        assert(spec_abs_byte_wf(core.regs@[i], nodes.len() as int));
        assert(spec_abs_byte_var_bound_ok(nodes, core.regs@[i], bound));
        if let AbsByte::PubExpr { node, .. } = core.regs@[i] {
            lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound as nat, env1, env2);
        }
    };
    if let AbsFlag::Sym(n) = core.flags.cf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.pf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.af { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.zf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.sf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.of { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.df { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.if_flag { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env1) == spec_region_base(nodes, regions[r], env2)
        && spec_region_len(nodes, regions[r], env1) == spec_region_len(nodes, regions[r], env2)
    ) by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_var_bound(nodes, num_vars, regions[r].base_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, regions[r].len_node as nat, bound as nat, env1, env2);
    };
    assert forall|a: u64|
        spec_region_addr_readable(nodes, regions, env1, a) == spec_region_addr_readable(nodes, regions, env2, a)
        && spec_region_addr_writable(nodes, regions, env1, a) == spec_region_addr_writable(nodes, regions, env2, a)
        && spec_region_addr_sink(nodes, regions, env1, a) == spec_region_addr_sink(nodes, regions, env2, a)
        && spec_region_addr_dma(nodes, regions, env1, a) == spec_region_addr_dma(nodes, regions, env2, a)
    by {
        if spec_region_addr_readable(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_readable(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if spec_region_addr_writable(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_writable(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if spec_region_addr_sink(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_sink(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if spec_region_addr_dma(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_dma(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
    };
    assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies
        spec_scan_region_byte(nodes, regions, overrides, env1, a, 0)
            == spec_scan_region_byte(nodes, regions, overrides, env2, a, 0)
    by {
        lemma_scan_region_byte_var_bound_eq(nodes, num_vars, regions, overrides, bound, env1, env2, a, 0);
    };
    assert(r1.regs =~= r2.regs);
    assert(r1.mem_readable =~= r2.mem_readable);
    assert(r1.mem_writable =~= r2.mem_writable);
    assert(r1.mem_sink =~= r2.mem_sink);
    assert(r1.mem_dma =~= r2.mem_dma);
    assert(r1.mem =~= r2.mem);
}

pub open spec fn spec_bind_fresh_load_env(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    flb: FreshLoadBind,
    env: PubEnv,
) -> PubEnv {
    let ea = spec_eval_node(nodes, flb.addr_node as nat, env);
    let val = spec_mem_pub_word_at(nodes, regions, overrides, env, ea, flb.width);
    PubEnv {
        vars: env.vars.update(flb.var_idx as int, val),
        ..env
    }
}

/// Core fresh-load witness update lemma:
/// Updating `env.vars[flb.var_idx]` to the concrete public memory word loaded at `flb.addr_node`
/// preserves all block assumptions (`RegionValInv` included!), pre-step symbolic state, and region invariants!
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_bind_fresh_load_preserves_block_env(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    steps: Seq<VerifiedStep>,
    core: SymCoreState,
    overrides: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    new_cur_var: u16,
    flb: FreshLoadBind,
    env: PubEnv,
    param_env1: Seq<u8>,
    s1: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, b),
        b.num_vars < 65535,
        spec_regions_wf(func.regions@, b.nodes@.len() as int),
        spec_abs_regs_wf(core.regs@, b.nodes@.len() as int),
        spec_sym_flags_wf(core.flags, b.nodes@.len() as int),
        spec_overrides_wf(overrides, func.regions@.len() as int, b.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides),
        env.vars.len() == (b.num_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_all_constraints_hold(b.nodes@, b.assumptions@, env),
        spec_block_fresh_invs_ok(func, b, env),
        spec_regions_env_valid(b.nodes@, func.regions@, rdata_base, rdata, env),
        spec_steps_hold_prefix(b.nodes@, steps, steps.len() as int, env),
        spec_load_bind_step_ok(
            b.nodes@,
            func.regions@,
            rdata_base,
            rdata,
            steps,
            overrides,
            StepBlockCtx {
                num_entry_vars: b.num_entry_vars,
                fresh_vars: b.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var,
            new_cur_var,
            None,
            Some(flb),
        ),
        spec_node_var_bound(b.nodes@, flb.addr_node as nat) <= pre_cur_var,
        spec_state_var_bounds_ok(b.nodes@, func.regions@, core, overrides, pre_cur_var),
        rel_matches(
            spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env),
            param_env1,
            s1,
        ),
        spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env, s1),
    ensures
        ({
            let env_ld = spec_bind_fresh_load_env(b.nodes@, func.regions@, overrides, flb, env);
            env_ld.vars.len() == (b.num_vars as nat)
                && env_ld.pub_mem == env.pub_mem
                && env_ld.rw_pub_mem == env.rw_pub_mem
                && (forall|v: int| 0 <= v < (pre_cur_var as int) ==> #[trigger] env_ld.vars[v] == env.vars[v])
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ld, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ld)
                && spec_all_constraints_hold(b.nodes@, b.assumptions@, env_ld)
                && spec_block_fresh_invs_ok(func, b, env_ld)
                && spec_regions_env_valid(b.nodes@, func.regions@, rdata_base, rdata, env_ld)
                && spec_fresh_load_env_ok(b.nodes@, func.regions@, overrides, Some(flb), env_ld)
                && spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env_ld)
                    == spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env)
                && (forall|s: SpecConcreteState|
                    #[trigger] spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env_ld, s)
                        == spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env, s))
        }),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let b_ent_nodes = b.nodes@.subrange(0, b.entry_node_len as int);
    let env_ld = spec_bind_fresh_load_env(b.nodes@, func.regions@, overrides, flb, env);
    assert(flb.var_idx == pre_cur_var);
    assert((b.num_entry_vars as int) <= (pre_cur_var as int));
    let fi = (flb.var_idx - b.num_entry_vars) as int;
    assert(0 <= fi && fi < b.fresh_vars@.len());
    assert((flb.var_idx as int) < (b.num_vars as int));
    assert forall|v: int| 0 <= v < (pre_cur_var as int) implies #[trigger] env_ld.vars[v] == env.vars[v] by {};

    lemma_eval_node_var_bound(b.nodes@, b.num_vars as int, flb.addr_node as nat, pre_cur_var as nat, env_ld, env);
    let ea = spec_eval_node(b.nodes@, flb.addr_node as nat, env);
    assert(spec_eval_node(b.nodes@, flb.addr_node as nat, env_ld) == ea);
    lemma_instantiate_rel_var_bound_eq(
        b.nodes@, b.num_vars as int, func.regions@, core, overrides, pre_cur_var, env_ld, env,
    );
    assert forall|k: int| 0 <= k < 8 implies
        spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, #[trigger] ((ea + k) as u64), 0)
            == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + k) as u64, 0)
    by {
        lemma_scan_region_byte_var_bound_eq(
            b.nodes@, b.num_vars as int, func.regions@, overrides, pre_cur_var, env_ld, env, (ea + k) as u64, 0,
        );
    };
    assert((ea + 0) as u64 == ea);
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 0) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 0) as u64, 0));
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 1) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 1) as u64, 0));
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 2) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 2) as u64, 0));
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 3) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 3) as u64, 0));
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 4) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 4) as u64, 0));
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 5) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 5) as u64, 0));
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 6) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 6) as u64, 0));
    assert(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env_ld, (ea + 7) as u64, 0) == spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + 7) as u64, 0));
    let val_loaded = spec_mem_pub_word_at(b.nodes@, func.regions@, overrides, env, ea, flb.width);
    assert(spec_mem_pub_word_at(b.nodes@, func.regions@, overrides, env_ld, ea, flb.width) == val_loaded);
    assert(env_ld.vars[flb.var_idx as int] == val_loaded);
    assert(spec_fresh_load_env_ok(b.nodes@, func.regions@, overrides, Some(flb), env_ld));

    lemma_constraints_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, func.func_nodes@, func.func_nodes@, func.preconditions@, env_ld, env,
    );
    assert(spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ld));
    assert(spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env_ld));

    lemma_constraints_prefix_env_invariant(
        b_ent_nodes, b.num_entry_vars as nat, b.nodes@, b.nodes@,
        b.assumptions@.subrange(0, b.num_entry_assumptions as int), env_ld, env,
    );
    lemma_regions_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, b.nodes@, b.nodes@, func.regions@, rdata_base, rdata, env_ld, env,
    );
    assert forall|s: SpecConcreteState|
        #[trigger] spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env_ld, s)
            == spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env, s)
    by {
        lemma_region_invs_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, b.nodes@, b.nodes@,
            func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_ld, env, s,
        );
    };

    // Prove `spec_block_fresh_invs_ok(func, b, env_ld)`:
    let rel_pre = spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env);
    assert forall|j: int| 0 <= j < b.fresh_vars@.len() implies ({
        let fv = (b.num_entry_vars as int) + j;
        match #[trigger] b.fresh_vars@[j] {
            FreshVarDecl::Unconstrained => true,
            FreshVarDecl::RegionInv { inv_idx, .. } =>
                spec_inv_value_ok(
                    b.nodes@,
                    func.regions@,
                    func.region_invs@[inv_idx as int],
                    env_ld,
                    env_ld.vars[fv],
                ),
        }
    }) by {
        let fv = (b.num_entry_vars as int) + j;
        if let FreshVarDecl::RegionInv { inv_idx, .. } = b.fresh_vars@[j] {
            lemma_fresh_var_decl_has_valid_inv(func, b, j as nat, 0, b.num_entry_assumptions as nat);
            let inv = func.region_invs@[inv_idx as int];
            assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
            if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                let treg = func.regions@[target_region as int];
                assert(spec_region_wf(treg, entry_fn.len() as int));
                lemma_eval_node_prefix(entry_fn, b.nodes@, treg.base_node as nat, env_ld);
                lemma_eval_node_prefix(entry_fn, b.nodes@, treg.base_node as nat, env);
                lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.base_node as nat, env_ld, env);
                lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env_ld);
                lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env);
                lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.len_node as nat, env_ld, env);
            }
            if j != fi {
                assert(env_ld.vars[fv] == env.vars[fv]);
                assert(spec_inv_value_ok(b.nodes@, func.regions@, inv, env, env.vars[fv]));
            } else {
                assert(flb.inv_idx == Some(inv_idx));
                assert(inv.region_idx == flb.region_idx);
                assert(inv.spec_width() == flb.width);
                let reg = func.regions@[flb.region_idx as int];
                let rbase = spec_region_base(b.nodes@, reg, env);
                let rlen = spec_region_len(b.nodes@, reg, env);
                let off = (ea as int) - (rbase as int);
                assert(spec_inv_slot_active(inv, rlen, off));
                assert(spec_single_region_inv_holds(b.nodes@, func.regions@, inv, env, s1));
                assert(((rbase + off) as u64) == ea);
                assert forall|k: int| 0 <= k < flb.width.spec_bytes() implies
                    #[trigger] s1.mem[((ea + k) as u64)]
                        == spec_pub_byte_or_zero(spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, (ea + k) as u64, 0))
                by {
                    let ak = (ea + k) as u64;
                    lemma_all_u64_contains(ak);
                    assert(spec_region_contains(rbase, rlen, ak));
                    assert(spec_region_addr_readable(b.nodes@, func.regions@, env, ak));
                    assert(rel_pre.mem_readable[ak]);
                    let sb = spec_scan_region_byte(b.nodes@, func.regions@, overrides, env, ak, 0);
                    assert(sb == SecByte::Public(spec_pub_byte_or_zero(sb)));
                    assert(rel_pre.mem[ak] == sb);
                    assert(sec_byte_matches(rel_pre.mem[ak], param_env1, s1.mem[ak]));
                };
                assert(((ea + 0) as u64) == ea);
                assert(val_loaded == spec_post_mem_word_concrete(s1.mem, ea, flb.width));
                assert(spec_inv_value_ok(b.nodes@, func.regions@, inv, env, val_loaded));
            }
        }
    };

    lemma_fresh_vars_assumptions_hold_rec(func, b, 0, b.num_entry_assumptions as nat, env_ld);
    assert forall|k: int| 0 <= k < b.assumptions@.len() implies
        #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env_ld)
    by {
        if k < (b.num_entry_assumptions as int) {
            assert(b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k] == b.assumptions@[k]);
            assert(spec_eval_constraint(b.nodes@, b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k], env_ld));
        }
    };
}

/// Helper proving `spec_read_mem_rel` and `spec_write_mem_rel` both succeed on `rel_pre`
/// when `rep_bound_load == Some(flb)` in `RepMovs`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_rep_flb_rw_some(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    core: SymCoreState,
    env: PubEnv,
    flb: FreshLoadBind,
    mc_dst: MemAccessCert,
    vrsi: u64,
    vrdi: u64,
    width: Width,
)
    requires
        (flb.region_idx as int) < regions.len(),
        (mc_dst.region_idx as int) < regions.len(),
        spec_region_is_writable(regions[mc_dst.region_idx as int].kind),
        (vrsi as int) + width.spec_bytes() <= (u64::MAX as int) + 1,
        (vrdi as int) + width.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < width.spec_bytes() ==> (
            spec_region_contains(
                spec_region_base(nodes, regions[flb.region_idx as int], env),
                spec_region_len(nodes, regions[flb.region_idx as int], env),
                #[trigger] ((vrsi + k) as u64),
            )
            && ({
                let sb = spec_scan_region_byte(nodes, regions, ovs, env, (vrsi + k) as u64, 0);
                sb == SecByte::Public(spec_pub_byte_or_zero(sb))
            })
        ),
        forall|k: int| 0 <= k < width.spec_bytes() ==>
            spec_region_contains(
                spec_region_base(nodes, regions[mc_dst.region_idx as int], env),
                spec_region_len(nodes, regions[mc_dst.region_idx as int], env),
                #[trigger] ((vrdi + k) as u64),
            ),
    ensures
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env);
            spec_read_mem_rel(rel_pre, vrsi, width).is_some()
                && spec_write_mem_rel(rel_pre, vrdi, width, spec_read_mem_rel(rel_pre, vrsi, width).unwrap()).is_some()
        }),
{
    let rel_pre = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env);
    reveal(spec_read_mem_rel);
    reveal(spec_write_mem_rel);
    let reg_s = regions[flb.region_idx as int];
    assert forall|k: int| 0 <= k < width.spec_bytes() implies #[trigger] rel_pre.mem_readable[(vrsi + k) as u64] by {
        let ak = (vrsi + k) as u64;
        lemma_all_u64_contains(ak);
        assert(spec_region_contains(spec_region_base(nodes, reg_s, env), spec_region_len(nodes, reg_s, env), ak));
        assert(spec_region_addr_readable(nodes, regions, env, ak));
    };
    lemma_trigger_mem_readable_8(rel_pre.mem_readable, vrsi, width);
    let sw_ex = spec_read_mem_rel(rel_pre, vrsi, width).unwrap();
    let reg_d = regions[mc_dst.region_idx as int];
    assert forall|k: int| 0 <= k < width.spec_bytes() implies #[trigger] rel_pre.mem_writable[(vrdi + k) as u64] by {
        let ak = (vrdi + k) as u64;
        lemma_all_u64_contains(ak);
        assert(spec_region_contains(spec_region_base(nodes, reg_d, env), spec_region_len(nodes, reg_d, env), ak));
        assert(spec_region_addr_writable(nodes, regions, env, ak));
    };
    lemma_trigger_mem_readable_8(rel_pre.mem_writable, vrdi, width);
    assert forall|k: int| 0 <= k < width.spec_bytes() && #[trigger] rel_pre.mem_sink[(vrdi + k) as u64] implies
        match sw_ex.bytes[k] { SecByte::Public(_) => true, _ => false }
    by {
        let ak = (vrsi + k) as u64;
        lemma_all_u64_contains(ak);
        let sb = spec_scan_region_byte(nodes, regions, ovs, env, ak, 0);
        assert(sb == SecByte::Public(spec_pub_byte_or_zero(sb)));
        assert(sw_ex.bytes[k] == sb);
    };
    if rel_pre.mem_sink[(vrdi + 0) as u64] { assert(match sw_ex.bytes[0] { SecByte::Public(_) => true, _ => false }); }
    if width.spec_bytes() >= 2 && rel_pre.mem_sink[(vrdi + 1) as u64] { assert(match sw_ex.bytes[1] { SecByte::Public(_) => true, _ => false }); }
    if width.spec_bytes() >= 4 {
        if rel_pre.mem_sink[(vrdi + 2) as u64] { assert(match sw_ex.bytes[2] { SecByte::Public(_) => true, _ => false }); }
        if rel_pre.mem_sink[(vrdi + 3) as u64] { assert(match sw_ex.bytes[3] { SecByte::Public(_) => true, _ => false }); }
    }
    if width.spec_bytes() >= 8 {
        if rel_pre.mem_sink[(vrdi + 4) as u64] { assert(match sw_ex.bytes[4] { SecByte::Public(_) => true, _ => false }); }
        if rel_pre.mem_sink[(vrdi + 5) as u64] { assert(match sw_ex.bytes[5] { SecByte::Public(_) => true, _ => false }); }
        if rel_pre.mem_sink[(vrdi + 6) as u64] { assert(match sw_ex.bytes[6] { SecByte::Public(_) => true, _ => false }); }
        if rel_pre.mem_sink[(vrdi + 7) as u64] { assert(match sw_ex.bytes[7] { SecByte::Public(_) => true, _ => false }); }
    }
}

/// Executes the symbolic body of `RepMovs` / `RepStos` for the `rcx != 0` arm
/// (prior to checking `rc.loop_edge`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]

pub(crate) proof fn lemma_region_invs_hold_eq_mem(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env: PubEnv,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        s1.mem == s2.mem,
    ensures
        spec_region_invs_hold(nodes, regions, region_invs, env, s1)
            == spec_region_invs_hold(nodes, regions, region_invs, env, s2),
{
    if spec_region_invs_hold(nodes, regions, region_invs, env, s1) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s2)
        by {
            assert(spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s1));
        };
    }
    if spec_region_invs_hold(nodes, regions, region_invs, env, s2) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s1)
        by {
            assert(spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s2));
        };
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_bind_unconstrained_vars_preserves_block_env(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    overrides: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    vals: Seq<u64>,
    env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, b),
        b.num_vars < 65535,
        spec_regions_wf(func.regions@, b.nodes@.len() as int),
        spec_abs_regs_wf(core.regs@, b.nodes@.len() as int),
        spec_sym_flags_wf(core.flags, b.nodes@.len() as int),
        spec_overrides_wf(overrides, func.regions@.len() as int, b.nodes@.len() as int),
        env.vars.len() == (b.num_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_all_constraints_hold(b.nodes@, b.assumptions@, env),
        spec_block_fresh_invs_ok(func, b, env),
        spec_regions_env_valid(b.nodes@, func.regions@, rdata_base, rdata, env),
        spec_ext_vars_decl_ok(
            StepBlockCtx {
                num_entry_vars: b.num_entry_vars,
                fresh_vars: b.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var,
            post_cur_var,
        ),
        vals.len() == ((post_cur_var as int) - (pre_cur_var as int)) as nat,
        (post_cur_var > pre_cur_var) ==> spec_state_var_bounds_ok(b.nodes@, func.regions@, core, overrides, pre_cur_var),
    ensures
        ({
            let env_ext = spec_bind_ext_vars_env(env, pre_cur_var, vals);
            env_ext.vars.len() == (b.num_vars as nat)
                && env_ext.pub_mem == env.pub_mem
                && env_ext.rw_pub_mem == env.rw_pub_mem
                && ((post_cur_var as int) <= (b.num_vars as int) || post_cur_var == pre_cur_var)
                && ((post_cur_var > pre_cur_var) ==> ((post_cur_var as int) <= (b.num_vars as int)))
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ext, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ext)
                && spec_all_constraints_hold(b.nodes@, b.assumptions@, env_ext)
                && spec_block_fresh_invs_ok(func, b, env_ext)
                && spec_regions_env_valid(b.nodes@, func.regions@, rdata_base, rdata, env_ext)
                && spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env_ext)
                    == spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env)
                && (forall|s: SpecConcreteState|
                    #[trigger] spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env_ext, s)
                        == spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env, s))
        }),
{
    let env_ext = spec_bind_ext_vars_env(env, pre_cur_var, vals);
    if post_cur_var == pre_cur_var {
        assert(vals.len() == 0);
        assert(env_ext.vars =~= env.vars);
        assert(env_ext == env);
    } else {
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let b_ent_nodes = b.nodes@.subrange(0, b.entry_node_len as int);
        assert((b.num_entry_vars as int) <= (pre_cur_var as int));
        assert((post_cur_var as int) <= (b.num_vars as int));
        assert forall|v: int| 0 <= v < (pre_cur_var as int) implies #[trigger] env_ext.vars[v] == env.vars[v] by {};

        lemma_instantiate_rel_var_bound_eq(
            b.nodes@, b.num_vars as int, func.regions@, core, overrides, pre_cur_var, env_ext, env,
        );
        lemma_constraints_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, func.func_nodes@, func.func_nodes@, func.preconditions@, env_ext, env,
        );
        assert(spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ext));
        lemma_constraints_prefix_env_invariant(
            b_ent_nodes, b.num_entry_vars as nat, b.nodes@, b.nodes@,
            b.assumptions@.subrange(0, b.num_entry_assumptions as int), env_ext, env,
        );
        lemma_regions_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, b.nodes@, b.nodes@, func.regions@, rdata_base, rdata, env_ext, env,
        );
        assert forall|s: SpecConcreteState|
            #[trigger] spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env_ext, s)
                == spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env, s)
        by {
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, b.nodes@, b.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_ext, env, s,
            );
        };
        assert forall|j: int| 0 <= j < b.fresh_vars@.len() implies ({
            let fv = (b.num_entry_vars as int) + j;
            match #[trigger] b.fresh_vars@[j] {
                FreshVarDecl::Unconstrained => true,
                FreshVarDecl::RegionInv { inv_idx, .. } =>
                    spec_inv_value_ok(b.nodes@, func.regions@, func.region_invs@[inv_idx as int], env_ext, env_ext.vars[fv]),
            }
        }) by {
            let fv = (b.num_entry_vars as int) + j;
            if let FreshVarDecl::RegionInv { inv_idx, .. } = b.fresh_vars@[j] {
                if (pre_cur_var as int) <= fv && fv < (post_cur_var as int) {
                    let t = fv - (pre_cur_var as int);
                    assert(0 <= t && t < (post_cur_var as int) - (pre_cur_var as int));
                    assert(j == (pre_cur_var as int) - (b.num_entry_vars as int) + t);
                    assert(b.fresh_vars@[(pre_cur_var as int) - (b.num_entry_vars as int) + t] == FreshVarDecl::Unconstrained);
                    assert(false);
                }
                assert(env_ext.vars[fv] == env.vars[fv]);
                lemma_fresh_var_decl_has_valid_inv(func, b, j as nat, 0, b.num_entry_assumptions as nat);
                let inv = func.region_invs@[inv_idx as int];
                assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
                if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                    let treg = func.regions@[target_region as int];
                    assert(spec_region_wf(treg, entry_fn.len() as int));
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.base_node as nat, env_ext);
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.base_node as nat, env);
                    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.base_node as nat, env_ext, env);
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env_ext);
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env);
                    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.len_node as nat, env_ext, env);
                }
                assert(spec_inv_value_ok(b.nodes@, func.regions@, inv, env, env.vars[fv]));
            }
        };
        lemma_fresh_vars_assumptions_hold_rec(func, b, 0, b.num_entry_assumptions as nat, env_ext);
        assert forall|k: int| 0 <= k < b.assumptions@.len() implies
            #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env_ext)
        by {
            if k < (b.num_entry_assumptions as int) {
                assert(b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k] == b.assumptions@[k]);
                assert(spec_eval_constraint(b.nodes@, b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k], env_ext));
            }
        };
    }
}

#[verifier::spinoff_prover]

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_m3_bind_unconstrained_vars(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    overrides: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    pre_cur_var: u16,
    post_cur_var: u16,
    vals: Seq<u64>,
    env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, b),
        b.num_vars < 65535,
        spec_regions_wf(func.regions@, b.nodes@.len() as int),
        spec_abs_regs_wf(core.regs@, b.nodes@.len() as int),
        spec_sym_flags_wf(core.flags, b.nodes@.len() as int),
        spec_overrides_wf(overrides, func.regions@.len() as int, b.nodes@.len() as int),
        spec_pub_ranges_wf(prs, func.regions@, b.nodes@.len() as int),
        env.vars.len() == (b.num_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_all_constraints_hold(b.nodes@, b.assumptions@, env),
        spec_block_fresh_invs_ok(func, b, env),
        spec_regions_env_valid(b.nodes@, func.regions@, rdata_base, rdata, env),
        (pre_cur_var as int) <= (post_cur_var as int),
        vals.len() == ((post_cur_var as int) - (pre_cur_var as int)) as nat,
        (post_cur_var > pre_cur_var) ==> (
            (b.num_entry_vars as int) <= (pre_cur_var as int)
            && (post_cur_var as int) <= (b.num_entry_vars as int) + (b.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((post_cur_var as int) - (pre_cur_var as int)) ==>
                #[trigger] b.fresh_vars@[(pre_cur_var as int) - (b.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
            && spec_state_var_bounds_ok(b.nodes@, func.regions@, core, overrides, pre_cur_var)
            && spec_pub_ranges_var_bounds_ok(b.nodes@, prs, pre_cur_var)
        ),
    ensures
        ({
            let env_ext = spec_bind_ext_vars_env(env, pre_cur_var, vals);
            let rel_pre = spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env);
            let rel_ext = spec_instantiate_rel(b.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides, env_ext);
            env_ext.vars.len() == (b.num_vars as nat)
                && env_ext.pub_mem == env.pub_mem
                && env_ext.rw_pub_mem == env.rw_pub_mem
                && (forall|t: int| 0 <= t < ((post_cur_var as int) - (pre_cur_var as int)) ==>
                    #[trigger] env_ext.vars[(pre_cur_var as int) + t] == vals[t])
                && ((post_cur_var > pre_cur_var) ==> ((post_cur_var as int) <= (b.num_vars as int)))
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ext, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ext)
                && spec_all_constraints_hold(b.nodes@, b.assumptions@, env_ext)
                && spec_block_fresh_invs_ok(func, b, env_ext)
                && spec_regions_env_valid(b.nodes@, func.regions@, rdata_base, rdata, env_ext)
                && rel_ext == rel_pre
                && spec_with_pub_ranges(b.nodes@, func.regions@, prs, env_ext, rel_ext)
                    == spec_with_pub_ranges(b.nodes@, func.regions@, prs, env, rel_pre)
                && (forall|s: SpecConcreteState|
                    #[trigger] spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env_ext, s)
                        == spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env, s))
        }),
{
    let env_ext = spec_bind_ext_vars_env(env, pre_cur_var, vals);
    if post_cur_var == pre_cur_var {
        assert(vals.len() == 0);
        assert(env_ext.vars =~= env.vars);
        assert(env_ext == env);
    } else {
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let b_ent_nodes = b.nodes@.subrange(0, b.entry_node_len as int);
        assert((b.num_entry_vars as int) <= (pre_cur_var as int));
        assert((post_cur_var as int) <= (b.num_vars as int));
        assert forall|v: int| 0 <= v < (pre_cur_var as int) implies #[trigger] env_ext.vars[v] == env.vars[v] by {};

        lemma_m3_instantiate_rel_var_bound_eq(
            b.nodes@, b.num_vars as int, func.regions@, prs, core, overrides, pre_cur_var, env_ext, env,
        );
        lemma_constraints_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, func.func_nodes@, func.func_nodes@, func.preconditions@, env_ext, env,
        );
        assert(spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ext));
        lemma_constraints_prefix_env_invariant(
            b_ent_nodes, b.num_entry_vars as nat, b.nodes@, b.nodes@,
            b.assumptions@.subrange(0, b.num_entry_assumptions as int), env_ext, env,
        );
        lemma_regions_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, b.nodes@, b.nodes@, func.regions@, rdata_base, rdata, env_ext, env,
        );
        assert forall|s: SpecConcreteState|
            #[trigger] spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env_ext, s)
                == spec_region_invs_hold(b.nodes@, func.regions@, func.region_invs@, env, s)
        by {
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, b.nodes@, b.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_ext, env, s,
            );
        };
        assert forall|j: int| 0 <= j < b.fresh_vars@.len() implies ({
            let fv = (b.num_entry_vars as int) + j;
            match #[trigger] b.fresh_vars@[j] {
                FreshVarDecl::Unconstrained => true,
                FreshVarDecl::RegionInv { inv_idx, .. } =>
                    spec_inv_value_ok(b.nodes@, func.regions@, func.region_invs@[inv_idx as int], env_ext, env_ext.vars[fv]),
            }
        }) by {
            let fv = (b.num_entry_vars as int) + j;
            if let FreshVarDecl::RegionInv { inv_idx, .. } = b.fresh_vars@[j] {
                if (pre_cur_var as int) <= fv && fv < (post_cur_var as int) {
                    let t = fv - (pre_cur_var as int);
                    assert(0 <= t && t < (post_cur_var as int) - (pre_cur_var as int));
                    assert(j == (pre_cur_var as int) - (b.num_entry_vars as int) + t);
                    assert(b.fresh_vars@[(pre_cur_var as int) - (b.num_entry_vars as int) + t] == FreshVarDecl::Unconstrained);
                    assert(false);
                }
                assert(env_ext.vars[fv] == env.vars[fv]);
                lemma_fresh_var_decl_has_valid_inv(func, b, j as nat, 0, b.num_entry_assumptions as nat);
                let inv = func.region_invs@[inv_idx as int];
                assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
                if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                    let treg = func.regions@[target_region as int];
                    assert(spec_region_wf(treg, entry_fn.len() as int));
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.base_node as nat, env_ext);
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.base_node as nat, env);
                    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.base_node as nat, env_ext, env);
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env_ext);
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env);
                    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.len_node as nat, env_ext, env);
                }
                assert(spec_inv_value_ok(b.nodes@, func.regions@, inv, env, env.vars[fv]));
            }
        };
        lemma_fresh_vars_assumptions_hold_rec(func, b, 0, b.num_entry_assumptions as nat, env_ext);
        assert forall|k: int| 0 <= k < b.assumptions@.len() implies
            #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env_ext)
        by {
            if k < (b.num_entry_assumptions as int) {
                assert(b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k] == b.assumptions@[k]);
                assert(spec_eval_constraint(b.nodes@, b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k], env_ext));
            }
        };
    }
}

// ============================================================================
// 6. CFG Edge `PubMemRange` Subsumption (`check_m3_edge_ranges_exec`)
// ============================================================================

/// Verifies that every target `dst_prs[j]` is covered (under `node_map` + `edge_steps`)
/// by `src_prs[maps[j].src_idx]` in the same region, preserving `spec_addr_in_pub_ranges`
/// across CFG transitions.
#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
pub fn check_m3_edge_ranges_exec(
    src_nodes: &[SymNode],
    src_num_vars: u16,
    regions: &[MemRegionSpec],
    edge_steps: &[VerifiedStep],
    src_prs: &[PubMemRange; MAX_PUB_RANGES],
    src_pr_len: usize,
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
    dst_prs: &[PubMemRange],
    maps: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        dst_len <= dst_nodes@.len(),
        spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
        node_map@.len() == dst_len,
        var_subst@.len() == (dst_num_vars as nat),
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map@[j] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(
                dst_nodes@[j],
                j,
                src_nodes@,
                var_subst@,
                node_map@,
            ),
        spec_regions_wf(regions@, dst_len as int),
        spec_regions_wf(regions@, src_nodes@.len() as int),
        src_pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(src_prs@.subrange(0, src_pr_len as int), regions@, src_nodes@.len() as int),
    ensures
        ok ==> (
            spec_pub_ranges_wf(dst_prs@, regions@, dst_len as int)
            && (forall|env_src: PubEnv, a: u64|
                spec_steps_hold_prefix(src_nodes@, edge_steps@, edge_steps@.len() as int, env_src)
                    && spec_addr_in_pub_ranges(
                        dst_nodes@.subrange(0, dst_len as int),
                        regions@,
                        dst_prs@,
                        spec_subst_env(src_nodes@, var_subst@, env_src),
                        a,
                    )
                ==> #[trigger] spec_addr_in_pub_ranges(
                    src_nodes@,
                    regions@,
                    src_prs@.subrange(0, src_pr_len as int),
                    env_src,
                    a,
                ))
        ),
{
    if maps.len() != dst_prs.len() {
        return false;
    }
    if !check_pub_ranges_wf(dst_prs, regions, dst_len) {
        return false;
    }
    let ghost dst_sub = dst_nodes@.subrange(0, dst_len as int);
    let ghost src_sub = src_prs@.subrange(0, src_pr_len as int);
    let mut j: usize = 0;
    while j < dst_prs.len()
        invariant
            0 <= j <= dst_prs@.len(),
            maps@.len() == dst_prs@.len(),
            spec_nodes_wf(src_nodes@, src_num_vars as int),
            dst_len <= dst_nodes@.len(),
            dst_sub == dst_nodes@.subrange(0, dst_len as int),
            spec_nodes_wf(dst_sub, dst_num_vars as int),
            node_map@.len() == dst_len,
            var_subst@.len() == (dst_num_vars as nat),
            forall|k: int| 0 <= k < dst_len ==>
                (#[trigger] node_map@[k] as nat) < src_nodes@.len()
                && spec_node_embed_step_ok(dst_nodes@[k], k, src_nodes@, var_subst@, node_map@),
            spec_regions_wf(regions@, dst_len as int),
            spec_regions_wf(regions@, src_nodes@.len() as int),
            src_pr_len <= MAX_PUB_RANGES,
            src_sub == src_prs@.subrange(0, src_pr_len as int),
            spec_pub_ranges_wf(src_sub, regions@, src_nodes@.len() as int),
            spec_pub_ranges_wf(dst_prs@, regions@, dst_len as int),
            forall|m: int, env_src: PubEnv, a: u64|
                0 <= m < j
                    && spec_steps_hold_prefix(src_nodes@, edge_steps@, edge_steps@.len() as int, env_src)
                    && spec_addr_in_pub_range(
                        dst_sub, regions@, #[trigger] dst_prs@[m],
                        spec_subst_env(src_nodes@, var_subst@, env_src), a,
                    )
                ==> #[trigger] spec_addr_in_pub_ranges(src_nodes@, regions@, src_sub, env_src, a),
        decreases dst_prs@.len() - j,
    {
        let dpr = dst_prs[j];
        let map = maps[j];
        if map.src_idx == u8::MAX {
            let m_len = node_map[dpr.len_node as usize];
            if sym_node_eq(src_nodes[m_len as usize], SymNode::Const(0)) {
                proof {
                    assert(spec_pub_range_wf(dpr, regions@, dst_len as int));
                    assert forall|env_src: PubEnv, a: u64|
                        spec_steps_hold_prefix(src_nodes@, edge_steps@, edge_steps@.len() as int, env_src)
                            && spec_addr_in_pub_range(
                                dst_sub, regions@, dpr,
                                spec_subst_env(src_nodes@, var_subst@, env_src), a,
                            )
                        implies #[trigger] spec_addr_in_pub_ranges(src_nodes@, regions@, src_sub, env_src, a)
                    by {
                        lemma_node_embedding_sound(
                            dst_sub, dst_len as nat, dst_num_vars as nat,
                            src_nodes@, src_num_vars as nat, var_subst@, node_map@, env_src,
                            dpr.len_node as nat,
                        );
                        lemma_eval_const_node(src_nodes@, m_len as nat, 0u64, env_src);
                        assert(false);
                    };
                }
            } else {
                let Some(st_idx) = map.lo_ule_step else {
                    return false;
                };
                if (st_idx as usize) >= edge_steps.len() {
                    return false;
                }
                let goal = edge_steps[st_idx as usize].out;
                let zero_n = match goal {
                    Constraint::Eq { a, b } if a == m_len => b,
                    Constraint::Eq { a, b } if b == m_len => a,
                    Constraint::Ule { a, b } if a == m_len => b,
                    _ => return false,
                };
                if (zero_n as usize) >= src_nodes.len()
                    || !sym_node_eq(src_nodes[zero_n as usize], SymNode::Const(0))
                {
                    return false;
                }
                proof {
                    assert(spec_pub_range_wf(dpr, regions@, dst_len as int));
                    assert forall|env_src: PubEnv, a: u64|
                        spec_steps_hold_prefix(src_nodes@, edge_steps@, edge_steps@.len() as int, env_src)
                            && spec_addr_in_pub_range(
                                dst_sub, regions@, dpr,
                                spec_subst_env(src_nodes@, var_subst@, env_src), a,
                            )
                        implies #[trigger] spec_addr_in_pub_ranges(src_nodes@, regions@, src_sub, env_src, a)
                    by {
                        lemma_node_embedding_sound(
                            dst_sub, dst_len as nat, dst_num_vars as nat,
                            src_nodes@, src_num_vars as nat, var_subst@, node_map@, env_src,
                            dpr.len_node as nat,
                        );
                        assert(spec_eval_constraint(src_nodes@, edge_steps@[st_idx as int].out, env_src));
                        lemma_eval_const_node(src_nodes@, zero_n as nat, 0u64, env_src);
                        assert(false);
                    };
                }
            }
            j += 1;
            continue;
        }
        let si = map.src_idx as usize;
        if si >= src_pr_len {
            return false;
        }
        let spr = src_prs[si];
        if dpr.region_idx != spr.region_idx {
            return false;
        }
        let reg = regions[dpr.region_idx as usize];
        proof {
            assert(spec_pub_range_wf(dpr, regions@, dst_len as int));
            assert(spec_pub_range_wf(src_sub[si as int], regions@, src_nodes@.len() as int));
            assert(spec_region_wf(reg, dst_len as int));
        }
        if node_map[reg.base_node as usize] != reg.base_node
            || node_map[reg.len_node as usize] != reg.len_node
        {
            return false;
        }
        let m_off = node_map[dpr.off_node as usize];
        let m_len = node_map[dpr.len_node as usize];
        if !check_subrange_contained_exec(
            src_nodes, src_num_vars, edge_steps,
            m_off, m_len,
            spr.off_node, spr.len_node,
            map.lo_ule_step,
            map.dst_end_node, map.dst_end_no_ovf_step,
            map.src_end_node, map.src_end_no_ovf_step,
            map.hi_ule_step,
        ) {
            return false;
        }
        proof {
            assert forall|env_src: PubEnv, a: u64|
                spec_steps_hold_prefix(src_nodes@, edge_steps@, edge_steps@.len() as int, env_src)
                    && spec_addr_in_pub_range(
                        dst_sub, regions@, dpr,
                        spec_subst_env(src_nodes@, var_subst@, env_src), a,
                    )
                implies #[trigger] spec_addr_in_pub_ranges(src_nodes@, regions@, src_sub, env_src, a)
            by {
                lemma_node_embedding_sound(
                    dst_sub, dst_len as nat, dst_num_vars as nat,
                    src_nodes@, src_num_vars as nat, var_subst@, node_map@, env_src,
                    reg.base_node as nat,
                );
                lemma_node_embedding_sound(
                    dst_sub, dst_len as nat, dst_num_vars as nat,
                    src_nodes@, src_num_vars as nat, var_subst@, node_map@, env_src,
                    reg.len_node as nat,
                );
                lemma_node_embedding_sound(
                    dst_sub, dst_len as nat, dst_num_vars as nat,
                    src_nodes@, src_num_vars as nat, var_subst@, node_map@, env_src,
                    dpr.off_node as nat,
                );
                lemma_node_embedding_sound(
                    dst_sub, dst_len as nat, dst_num_vars as nat,
                    src_nodes@, src_num_vars as nat, var_subst@, node_map@, env_src,
                    dpr.len_node as nat,
                );
                let _ = spec_eval_node(src_nodes@, spr.len_node as nat, env_src);
                let _ = spec_region_base(src_nodes@, reg, env_src);
                let _ = spec_region_len(src_nodes@, reg, env_src);
                assert(spec_addr_in_pub_range(src_nodes@, regions@, spr, env_src, a));
                lemma_addr_in_pub_range_implies_in_ranges(src_nodes@, regions@, src_sub, env_src, a, si as int);
            };
        }
        j += 1;
    }
    proof {
        reveal(spec_addr_in_pub_ranges);
    }
    true
}


// ============================================================================
// 2. M3 Edge Wrapper (`lemma_m3_edge_rel_matches`, `check_m3_edge_cert`)
// ============================================================================

/// Lifts an M1 edge/exit `rel_subsumes(rel_dst_m1, rel_src)` through `spec_sync_rw_pub_mem`
/// and `PubMemRange` inclusion to `rel_subsumes(rel_w_dst, rel_w_src)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_m3_edge_rel_matches(
    src_nodes: Seq<SymNode>,
    dst_nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    src_core: SymCoreState,
    src_ovs: Seq<TrackedMemByte>,
    src_prs: Seq<PubMemRange>,
    dst_regs: Seq<AbsByte>,
    dst_flags: SymFlags,
    dst_rip: u64,
    dst_ovs: Seq<TrackedMemByte>,
    dst_prs: Seq<PubMemRange>,
    env_src: PubEnv,
    env_dst_m1: PubEnv,
    env_dst_m3: PubEnv,
)
    requires
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_wf(regions, src_nodes.len() as int),
        spec_regions_wf(regions, dst_nodes.len() as int),
        spec_overrides_wf(src_ovs, regions.len() as int, src_nodes.len() as int),
        spec_overrides_wf(dst_ovs, regions.len() as int, dst_nodes.len() as int),
        spec_abs_regs_wf(dst_regs, dst_nodes.len() as int),
        spec_sym_flags_wf(dst_flags, dst_nodes.len() as int),
        spec_regions_env_valid(src_nodes, regions, rdata_base, rdata, env_src),
        spec_regions_env_valid(dst_nodes, regions, rdata_base, rdata, env_dst_m1),
        spec_pub_ranges_wf(src_prs, regions, src_nodes.len() as int),
        spec_pub_ranges_wf(dst_prs, regions, dst_nodes.len() as int),
        env_dst_m1.vars == env_dst_m3.vars,
        env_dst_m1.pub_mem == env_dst_m3.pub_mem,
        ({
            let rel_src = spec_instantiate_rel(
                src_nodes, regions, src_core.regs@, src_core.flags, src_core.rip, src_ovs, env_src,
            );
            let env_src_m1 = spec_sync_rw_pub_mem(env_src, rel_src.mem);
            let env_src_m3 = spec_sync_rw_pub_mem(env_src, rel_src.mem);
            let rel_dst_m1 = spec_instantiate_rel(
                dst_nodes, regions, dst_regs, dst_flags, dst_rip, dst_ovs, env_dst_m1,
            );
            rel_subsumes(rel_dst_m1, rel_src)
                && (forall|a: u64| #[trigger] env_dst_m1.rw_pub_mem[a] == env_src_m1.rw_pub_mem[a])
                && (forall|a: u64| #[trigger] env_dst_m3.rw_pub_mem[a] == env_src_m3.rw_pub_mem[a])
        }),
        dst_prs.len() > 0 ==> (
            spec_no_param_ov_on_pub_ranges(src_ovs, src_prs)
            && (forall|a: u64|
                #[trigger] spec_addr_in_pub_ranges(dst_nodes, regions, dst_prs, env_dst_m3, a)
                ==> spec_addr_in_pub_ranges(src_nodes, regions, src_prs, env_src, a))
        ),
    ensures
        ({
            let rel_src = spec_instantiate_rel(
                src_nodes, regions, src_core.regs@, src_core.flags, src_core.rip, src_ovs, env_src,
            );
            let rel_w_src = spec_with_pub_ranges(src_nodes, regions, src_prs, env_src, rel_src);
            let rel_dst_m3 = spec_instantiate_rel(
                dst_nodes, regions, dst_regs, dst_flags, dst_rip, dst_ovs, env_dst_m3,
            );
            let rel_w_dst = spec_with_pub_ranges(dst_nodes, regions, dst_prs, env_dst_m3, rel_dst_m3);
            spec_regions_env_valid(dst_nodes, regions, rdata_base, rdata, env_dst_m3)
                && rel_subsumes(rel_w_dst, rel_w_src)
        }),
{
    let rel_src = spec_instantiate_rel(
        src_nodes, regions, src_core.regs@, src_core.flags, src_core.rip, src_ovs, env_src,
    );
    let env_src_m1 = spec_sync_rw_pub_mem(env_src, rel_src.mem);
    let env_src_m3 = spec_sync_rw_pub_mem(env_src, rel_src.mem);
    let rel_dst_m1 = spec_instantiate_rel(
        dst_nodes, regions, dst_regs, dst_flags, dst_rip, dst_ovs, env_dst_m1,
    );
    let rel_dst_m3 = spec_instantiate_rel(
        dst_nodes, regions, dst_regs, dst_flags, dst_rip, dst_ovs, env_dst_m3,
    );

    lemma_m3_post_core_same_sym(
        dst_nodes, regions, regions, dst_regs, dst_flags, dst_rip,
        dst_ovs, dst_ovs, Seq::<PubMemRange>::empty(), env_dst_m1, env_dst_m3,
    );
    assert(spec_with_pub_ranges(dst_nodes, regions, Seq::<PubMemRange>::empty(), env_dst_m3, rel_dst_m3) == rel_dst_m3);
    // Transfer `spec_regions_env_valid`: base/len nodes only use vars and pub_mem.
    assert forall|r: int| 0 <= r < regions.len() implies
        spec_region_wf(#[trigger] regions[r], dst_nodes.len() as int)
            && spec_region_base(dst_nodes, regions[r], env_dst_m3) == spec_region_base(dst_nodes, regions[r], env_dst_m1)
            && spec_region_len(dst_nodes, regions[r], env_dst_m3) == spec_region_len(dst_nodes, regions[r], env_dst_m1)
    by {
        assert(spec_region_wf(regions[r], dst_nodes.len() as int));
        lemma_eval_node_same_sym(dst_nodes, regions[r].base_node as nat, env_dst_m3, env_dst_m1);
        lemma_eval_node_same_sym(dst_nodes, regions[r].len_node as nat, env_dst_m3, env_dst_m1);
    };
    assert(spec_regions_env_valid(dst_nodes, regions, rdata_base, rdata, env_dst_m3));

    assert(rel_dst_m3.regs =~= rel_dst_m1.regs);
    assert(rel_dst_m3.mem_readable =~= rel_dst_m1.mem_readable);
    assert(rel_dst_m3.mem_writable =~= rel_dst_m1.mem_writable);
    assert(rel_dst_m3.mem_sink =~= rel_dst_m1.mem_sink);
    assert(rel_dst_m3.mem_dma =~= rel_dst_m1.mem_dma);
    assert forall|a: u64| #[trigger] rel_dst_m3.mem[a] == rel_dst_m1.mem[a] by {
        lemma_all_u64_contains(a);
        if let SecByte::Public(v) = rel_dst_m1.mem[a] {
            if rel_dst_m1.mem_readable[a] {
                assert(sec_byte_subsumes(rel_dst_m1.mem[a], rel_src.mem[a]));
                assert(rel_src.mem[a] == SecByte::Public(v));
                assert(env_src_m1.rw_pub_mem[a] == v);
                assert(env_src_m3.rw_pub_mem[a] == v);
                assert(env_dst_m1.rw_pub_mem[a] == env_dst_m3.rw_pub_mem[a]);
            } else {
                lemma_unreadable_scan_secret_local(dst_nodes, regions, dst_ovs, env_dst_m1, a, 0);
                assert(false);
            }
        }
        lemma_scan_region_byte_rw_pointwise(dst_nodes, regions, dst_ovs, env_dst_m1, env_dst_m3, a, 0);
    };
    assert(rel_dst_m3.mem =~= rel_dst_m1.mem);
    assert(rel_dst_m3 == rel_dst_m1);

    let rel_w_src = spec_with_pub_ranges(src_nodes, regions, src_prs, env_src, rel_src);
    let rel_w_dst = spec_with_pub_ranges(dst_nodes, regions, dst_prs, env_dst_m3, rel_dst_m3);

    if dst_prs.len() == 0 {
        assert(rel_w_dst == rel_dst_m3);
        lemma_with_pub_ranges_subsumes_base(src_nodes, regions, src_prs, env_src, rel_src);
        lemma_rel_subsumes_trans(rel_w_dst, rel_src, rel_w_src);
    } else {
        lemma_with_pub_ranges_subsumes_base(src_nodes, regions, src_prs, env_src, rel_src);
        assert forall|a: u64| #[trigger] rel_w_dst.mem_readable[a] implies
            sec_byte_subsumes(rel_w_dst.mem[a], rel_w_src.mem[a])
        by {
            lemma_all_u64_contains(a);
            reveal(spec_addr_in_pub_ranges);
            if rel_dst_m3.mem[a] == SecByte::Secret
                && spec_addr_in_pub_ranges(dst_nodes, regions, dst_prs, env_dst_m3, a)
            {
                assert(spec_addr_in_pub_ranges(src_nodes, regions, src_prs, env_src, a));
                let pj = choose|pj: int|
                    0 <= pj < src_prs.len()
                    && spec_addr_in_pub_range(src_nodes, regions, #[trigger] src_prs[pj], env_src, a);
                assert(spec_pub_range_wf(src_prs[pj], regions, src_nodes.len() as int));
                let sr = src_prs[pj].region_idx as int;
                lemma_scan_region_byte_exact(src_nodes, regions, rdata_base, rdata, src_ovs, env_src, sr, a, 0);
                let sbase = spec_region_base(src_nodes, regions[sr], env_src);
                let off = (a as int) - (sbase as int);
                if let Some(ab) = spec_lookup_override_opt(src_ovs, sr as u8, off) {
                    lemma_lookup_override_some_in_seq(src_ovs, sr as u8, off, ab);
                    let oi = choose|oi: int|
                        0 <= oi < src_ovs.len()
                        && (#[trigger] src_ovs[oi]).region_idx == (sr as u8)
                        && (src_ovs[oi].off as int) == off
                        && src_ovs[oi].val == ab;
                    assert(src_ovs[oi].region_idx == src_prs[pj].region_idx);
                    assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
                }
                match rel_src.mem[a] {
                    SecByte::Public(v) => {
                        assert(env_src_m3.rw_pub_mem[a] == v);
                        assert(env_dst_m3.rw_pub_mem[a] == v);
                        assert(rel_w_dst.mem[a] == SecByte::Public(v));
                        assert(rel_w_src.mem[a] == SecByte::Public(v));
                    }
                    SecByte::Secret => {
                        assert(env_src_m3.rw_pub_mem[a] == env_src.rw_pub_mem[a]);
                        assert(env_dst_m3.rw_pub_mem[a] == env_src.rw_pub_mem[a]);
                        assert(rel_w_src.mem[a] == SecByte::Public(env_src.rw_pub_mem[a]));
                        assert(rel_w_dst.mem[a] == SecByte::Public(env_src.rw_pub_mem[a]));
                    }
                    SecByte::Param(_) | SecByte::CallerXmm(_) => {
                        assert(false);
                    }
                }
            } else {
                assert(rel_w_dst.mem[a] == rel_dst_m3.mem[a]);
                assert(sec_byte_subsumes(rel_dst_m3.mem[a], rel_src.mem[a]));
                assert(sec_byte_subsumes(rel_src.mem[a], rel_w_src.mem[a]));
            }
        };
    }
}

/// Checks an M1 `EdgeCert` together with M3 `PubMemRange` subsumption (`M3EdgeRangeMap`).
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub(crate) fn check_m3_edge_cert(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    src_nodes: &[SymNode],
    src_num_vars: u16,
    src_steps: &[VerifiedStep],
    arm_hyp: Option<Constraint>,
    extra_hyps: &[Constraint],
    src_core: &SymCoreState,
    src_ovs: &[TrackedMemByte],
    src_ov_len: usize,
    src_prs: &[PubMemRange; MAX_PUB_RANGES],
    src_pr_len: usize,
    edge: &EdgeCert<'_>,
    maps: &[M3EdgeRangeMap],
    edge_pub_range_ops: &[PubRangeOp],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        src_num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= src_nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] src_nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(src_nodes@, src_num_vars as int),
        spec_abs_regs_wf(src_core.regs@, src_nodes@.len() as int),
        spec_sym_flags_wf(src_core.flags, src_nodes@.len() as int),
        src_ov_len <= src_ovs@.len(),
        spec_overrides_wf(src_ovs@.subrange(0, src_ov_len as int), func.regions@.len() as int, src_nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, src_ovs@.subrange(0, src_ov_len as int)),
        src_pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(src_prs@.subrange(0, src_pr_len as int), func.regions@, src_nodes@.len() as int),
    ensures
        ok ==> (
            (edge.target_block as int) < func.blocks@.len()
            && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), edge.target_block as int)
            && (forall|env_src: PubEnv|
                env_src.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_src)
                    && spec_regions_env_valid(src_nodes@, func.regions@, rdata_base, rdata@, env_src)
                    && spec_steps_hold_prefix(src_nodes@, src_steps@, src_steps@.len() as int, env_src)
                    && (match arm_hyp {
                        None => true,
                        Some(ah) => spec_eval_constraint(src_nodes@, ah, env_src),
                    })
                    && spec_all_constraints_hold(src_nodes@, extra_hyps@, env_src)
                ==> ({
                    let dst = func.blocks@[edge.target_block as int];
                                        let rel_src = #[trigger] spec_instantiate_rel(
                        src_nodes@,
                        func.regions@,
                        src_core.regs@,
                        src_core.flags,
                        src_core.rip,
                        src_ovs@.subrange(0, src_ov_len as int),
                        env_src,
                    );
                    let rel_w_src = spec_with_pub_ranges(
                        src_nodes@,
                        func.regions@,
                        src_prs@.subrange(0, src_pr_len as int),
                        env_src,
                        rel_src,
                    );
                    let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
                    let env_dst = spec_canonical_block_env(*func, dst, spec_subst_env(src_nodes@, edge.var_subst@, env_src_s));
                    env_dst.vars.len() == (dst.num_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_src)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                        && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                        && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata@, env_dst)
                        && rel_subsumes(
                            spec_eff_m3_block_entry_rel(*func, dst, spec_m3_func_opt_of_ref(m3_func), edge.target_block as int, env_dst),
                            rel_w_src,
                        )
                }))
        ),
{
    if !check_edge_cert(
        func, rdata_base, rdata, src_nodes, src_num_vars, src_steps,
        arm_hyp, extra_hyps, src_core, src_ovs, src_ov_len, edge,
    ) {
        return false;
    }
    let tb = edge.target_block as usize;
    let dst = &func.blocks[tb];
    let m3_dst = m3_block_or_empty(m3_func, tb);
    proof {
        assert(spec_block_header_wf(*func, *dst));
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, dst.entry_node_len as int);
        lemma_regions_wf_monotone(func.regions@, dst.entry_node_len as int, dst.nodes@.len() as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, src_nodes@.len() as int);
    }

    let mut work_prs = *src_prs;
    let mut work_pr_len = src_pr_len;
    if !edge_pub_range_ops.is_empty() {
        if !check_hyp_list_valid(
            src_nodes, src_num_vars, src_steps, arm_hyp, extra_hyps,
            edge.edge_hyps, edge.edge_hyp_sources, edge.edge_steps,
        ) {
            return false;
        }
        if !apply_pub_range_ops_exec(
            src_nodes, src_num_vars, func.regions, rdata_base, rdata,
            edge.edge_steps, src_ovs, src_ov_len, &mut work_prs, &mut work_pr_len, edge_pub_range_ops,
        ) {
            return false;
        }
    }

    if m3_dst.entry_pub_ranges.is_empty() {
        if !maps.is_empty() {
            return false;
        }
    } else {
        if !check_no_param_ov_on_pub_range_regions_exec(src_ovs, src_ov_len, &work_prs, work_pr_len) {
            return false;
        }
        let dst_len = dst.entry_node_len as usize;
        if edge.node_map.len() != dst_len || edge.var_subst.len() != (dst.num_entry_vars as usize) {
            return false;
        }
        if !check_node_prefix_embedding(
            dst.nodes, dst_len, dst.num_entry_vars, src_nodes, src_num_vars, edge.var_subst, edge.node_map,
        ) {
            return false;
        }
        proof {
            assert(edge.var_subst@.subrange(0, dst.num_entry_vars as int) =~= edge.var_subst@);
            assert(edge.node_map@.subrange(0, dst_len as int) =~= edge.node_map@);
        }
        if !check_hyp_list_valid(
            src_nodes, src_num_vars, src_steps, arm_hyp, extra_hyps,
            edge.edge_hyps, edge.edge_hyp_sources, edge.edge_steps,
        ) {
            return false;
        }
        if !check_m3_edge_ranges_exec(
            src_nodes, src_num_vars, func.regions, edge.edge_steps, &work_prs, work_pr_len,
            dst.nodes, dst_len, dst.num_entry_vars, edge.var_subst, edge.node_map,
            m3_dst.entry_pub_ranges, maps,
        ) {
            return false;
        }
    }

    proof {
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let ovs = src_ovs@.subrange(0, src_ov_len as int);
        let sprs = src_prs@.subrange(0, src_pr_len as int);
        let wprs = work_prs@.subrange(0, work_pr_len as int);
        let dst_len = dst.entry_node_len as usize;
        let dst_ent_nodes = dst.nodes@.subrange(0, dst_len as int);
        lemma_overrides_wf_monotone(dst.entry_overrides@, func.regions@.len() as int, dst_len as int, dst.nodes@.len() as int);
        lemma_pub_ranges_wf_monotone(m3_dst.entry_pub_ranges@, func.regions@, dst_len as int, dst.nodes@.len() as int);
        assert(spec_abs_regs_wf(dst.entry_core.regs@, dst_len as int));
        assert forall|i: int| 0 <= i < 128 implies #[trigger] spec_abs_byte_wf(dst.entry_core.regs@[i], dst.nodes@.len() as int) by {
            assert(spec_abs_byte_wf(dst.entry_core.regs@[i], dst_len as int));
        };
        assert(spec_sym_flags_wf(dst.entry_core.flags, dst_len as int));
        assert(spec_sym_flags_wf(dst.entry_core.flags, dst.nodes@.len() as int));
        assert forall|env_src: PubEnv|
            env_src.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_src)
                && spec_regions_env_valid(src_nodes@, func.regions@, rdata_base, rdata@, env_src)
                && spec_steps_hold_prefix(src_nodes@, src_steps@, src_steps@.len() as int, env_src)
                && (match arm_hyp {
                    None => true,
                    Some(ah) => spec_eval_constraint(src_nodes@, ah, env_src),
                })
                && spec_all_constraints_hold(src_nodes@, extra_hyps@, env_src)
            implies ({
                let rel_src = #[trigger] spec_instantiate_rel(
                    src_nodes@, func.regions@, src_core.regs@, src_core.flags, src_core.rip, ovs, env_src,
                );
                let rel_w_src = spec_with_pub_ranges(src_nodes@, func.regions@, sprs, env_src, rel_src);
                let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
                let env_dst = spec_canonical_block_env(*func, *dst, spec_subst_env(src_nodes@, edge.var_subst@, env_src_s));
                env_dst.vars.len() == (dst.num_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_src)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                    && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                    && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata@, env_dst)
                    && rel_subsumes(spec_m3_block_entry_rel(*func, *dst, m3_dst, env_dst), rel_w_src)
            })
        by {
            let rel_src = spec_instantiate_rel(
                src_nodes@, func.regions@, src_core.regs@, src_core.flags, src_core.rip, ovs, env_src,
            );
            let rel_w_src = spec_with_pub_ranges(src_nodes@, func.regions@, sprs, env_src, rel_src);
            let rel_w_work = spec_with_pub_ranges(src_nodes@, func.regions@, wprs, env_src, rel_src);
            let env_src_m1 = spec_sync_rw_pub_mem(env_src, rel_src.mem);
            let env_src_m3 = spec_sync_rw_pub_mem(env_src, rel_src.mem);
            let sub_m1 = spec_subst_env(src_nodes@, edge.var_subst@, env_src_m1);
            let sub_m3 = spec_subst_env(src_nodes@, edge.var_subst@, env_src_m3);
            let env_dst_m1 = spec_canonical_block_env(*func, *dst, sub_m1);
            let env_dst_m3 = spec_canonical_block_env(*func, *dst, sub_m3);
            lemma_subst_env_same_sym(src_nodes@, edge.var_subst@, env_src_m1, env_src_m3);
            lemma_canonical_block_env_same_sym(*func, *dst, sub_m1, sub_m3);
            assert(sub_m1.vars == sub_m3.vars);
            assert(sub_m1.pub_mem == sub_m3.pub_mem);
            assert(env_dst_m1.vars == env_dst_m3.vars);
            assert(env_dst_m1.pub_mem == env_dst_m3.pub_mem);
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst_m3, env_src));
            lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), env_dst_m3, env_dst_m1);
            lemma_constraints_and_steps_same_sym(dst.nodes@, dst.assumptions@, Seq::empty(), env_dst_m3, env_dst_m1);
            if !m3_dst.entry_pub_ranges.is_empty() {
                let sub_base = spec_subst_env(src_nodes@, edge.var_subst@, env_src);
                assert forall|v: int| 0 <= v < (dst.num_entry_vars as int) implies
                    #[trigger] env_dst_m3.vars[v] == sub_base.vars[v]
                by {
                    assert(sub_m3.vars[v] == spec_eval_node(src_nodes@, edge.var_subst@[v] as nat, env_src_m3));
                    assert(sub_base.vars[v] == spec_eval_node(src_nodes@, edge.var_subst@[v] as nat, env_src));
                    lemma_eval_node_same_sym(src_nodes@, edge.var_subst@[v] as nat, env_src_m3, env_src);
                };
                assert forall|a: u64|
                    #[trigger] spec_addr_in_pub_ranges(dst.nodes@, func.regions@, m3_dst.entry_pub_ranges@, env_dst_m3, a)
                    implies spec_addr_in_pub_ranges(src_nodes@, func.regions@, wprs, env_src, a)
                by {
                    assert(dst_ent_nodes.subrange(0, dst_ent_nodes.len() as int) =~= dst_ent_nodes);
                    lemma_pub_ranges_prefix_env_eq(
                        dst_ent_nodes,
                        dst.num_entry_vars as nat,
                        dst.nodes@,
                        dst_ent_nodes,
                        func.regions@,
                        m3_dst.entry_pub_ranges@,
                        env_dst_m3,
                        sub_base,
                        a,
                    );
                };
            }
            lemma_m3_edge_rel_matches(
                src_nodes@,
                dst.nodes@,
                func.regions@,
                rdata_base,
                rdata@,
                *src_core,
                ovs,
                wprs,
                dst.entry_core.regs@,
                dst.entry_core.flags,
                dst.entry_core.rip,
                dst.entry_overrides@,
                m3_dst.entry_pub_ranges@,
                env_src,
                env_dst_m1,
                env_dst_m3,
            );
            if edge_pub_range_ops@.len() == 0 {
                assert(wprs =~= sprs);
            } else {
                lemma_with_pub_ranges_subsumes_of_secret_subset(
                    src_nodes@,
                    func.regions@,
                    ovs,
                    sprs,
                    wprs,
                    env_src,
                    rel_src,
                );
                let rel_dst_m3 = spec_instantiate_rel(
                    dst.nodes@,
                    func.regions@,
                    dst.entry_core.regs@,
                    dst.entry_core.flags,
                    dst.entry_core.rip,
                    dst.entry_overrides@,
                    env_dst_m3,
                );
                let rel_w_dst = spec_with_pub_ranges(
                    dst.nodes@,
                    func.regions@,
                    m3_dst.entry_pub_ranges@,
                    env_dst_m3,
                    rel_dst_m3,
                );
                lemma_rel_subsumes_trans(rel_w_dst, rel_w_work, rel_w_src);
            }
        };
    }
    true
}

/// Checks same-node-space `PubMemRange` containment for the fast path of `check_m3_term_ret`.
#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
pub(crate) fn check_m3_prefix_ranges_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    src_prs: &[PubMemRange; MAX_PUB_RANGES],
    src_pr_len: usize,
    dst_prs: &[PubMemRange],
    maps: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        src_pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(src_prs@.subrange(0, src_pr_len as int), regions@, nodes@.len() as int),
        dst_prs@.len() <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(dst_prs@, regions@, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv, a: u64|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_addr_in_pub_ranges(nodes@, regions@, dst_prs@, env, a)
            ==> #[trigger] spec_addr_in_pub_ranges(
                nodes@, regions@, src_prs@.subrange(0, src_pr_len as int), env, a,
            ),
{
    if maps.len() != dst_prs.len() {
        return false;
    }
    let ghost src_sub = src_prs@.subrange(0, src_pr_len as int);
    let mut j: usize = 0;
    while j < dst_prs.len()
        invariant
            0 <= j <= dst_prs@.len(),
            maps@.len() == dst_prs@.len(),
            spec_nodes_wf(nodes@, num_vars as int),
            spec_regions_wf(regions@, nodes@.len() as int),
            src_pr_len <= MAX_PUB_RANGES,
            src_sub == src_prs@.subrange(0, src_pr_len as int),
            spec_pub_ranges_wf(src_sub, regions@, nodes@.len() as int),
            spec_pub_ranges_wf(dst_prs@, regions@, nodes@.len() as int),
            forall|m: int, env: PubEnv, a: u64|
                0 <= m < j
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_addr_in_pub_range(nodes@, regions@, #[trigger] dst_prs@[m], env, a)
                ==> #[trigger] spec_addr_in_pub_ranges(nodes@, regions@, src_sub, env, a),
        decreases dst_prs@.len() - j,
    {
        let dpr = dst_prs[j];
        let map = maps[j];
        if map.src_idx == u8::MAX {
            if sym_node_eq(nodes[dpr.len_node as usize], SymNode::Const(0)) {
                proof {
                    assert(spec_pub_range_wf(dpr, regions@, nodes@.len() as int));
                    assert forall|env: PubEnv, a: u64|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_addr_in_pub_range(nodes@, regions@, dpr, env, a)
                        implies #[trigger] spec_addr_in_pub_ranges(nodes@, regions@, src_sub, env, a)
                    by {
                        lemma_eval_const_node(nodes@, dpr.len_node as nat, 0u64, env);
                        assert(false);
                    };
                }
            } else {
                let Some(st_idx) = map.lo_ule_step else {
                    return false;
                };
                if (st_idx as usize) >= steps.len() {
                    return false;
                }
                let goal = steps[st_idx as usize].out;
                let zero_n = match goal {
                    Constraint::Eq { a, b } if a == dpr.len_node => b,
                    Constraint::Eq { a, b } if b == dpr.len_node => a,
                    Constraint::Ule { a, b } if a == dpr.len_node => b,
                    _ => return false,
                };
                if (zero_n as usize) >= nodes.len()
                    || !sym_node_eq(nodes[zero_n as usize], SymNode::Const(0))
                {
                    return false;
                }
                proof {
                    assert(spec_pub_range_wf(dpr, regions@, nodes@.len() as int));
                    assert forall|env: PubEnv, a: u64|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_addr_in_pub_range(nodes@, regions@, dpr, env, a)
                        implies #[trigger] spec_addr_in_pub_ranges(nodes@, regions@, src_sub, env, a)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[st_idx as int].out, env));
                        lemma_eval_const_node(nodes@, zero_n as nat, 0u64, env);
                        assert(false);
                    };
                }
            }
            j += 1;
            continue;
        }
        let si = map.src_idx as usize;
        if si >= src_pr_len {
            return false;
        }
        let spr = src_prs[si];
        if dpr.region_idx != spr.region_idx {
            return false;
        }
        proof {
            assert(src_sub[si as int] == spr);
            assert(spec_pub_range_wf(src_sub[si as int], regions@, nodes@.len() as int));
            assert(spec_pub_range_wf(dst_prs@[j as int], regions@, nodes@.len() as int));
        }
        if !check_subrange_contained_exec(
            nodes, num_vars, steps,
            dpr.off_node, dpr.len_node, spr.off_node, spr.len_node,
            map.lo_ule_step, map.dst_end_node, map.dst_end_no_ovf_step,
            map.src_end_node, map.src_end_no_ovf_step, map.hi_ule_step,
        ) {
            return false;
        }
        proof {
            let reg = regions@[dpr.region_idx as int];
            assert(spec_pub_range_wf(dst_prs@[j as int], regions@, nodes@.len() as int));
            assert(spec_pub_range_wf(src_sub[si as int], regions@, nodes@.len() as int));
            assert forall|env: PubEnv, a: u64|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_addr_in_pub_range(nodes@, regions@, #[trigger] dst_prs@[j as int], env, a)
                implies #[trigger] spec_addr_in_pub_ranges(nodes@, regions@, src_sub, env, a)
            by {
                reveal(spec_addr_in_pub_ranges);
                let rb = spec_region_base(nodes@, reg, env);
                let _ = spec_eval_node(nodes@, dpr.off_node as nat, env);
                let _ = spec_eval_node(nodes@, dpr.len_node as nat, env);
                let _ = spec_eval_node(nodes@, spr.off_node as nat, env);
                let _ = spec_eval_node(nodes@, spr.len_node as nat, env);
                let rel_off = (a as int) - (rb as int);
                assert(0 <= rel_off);
                assert(spec_addr_in_pub_range(nodes@, regions@, src_sub[si as int], env, a));
                lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, src_sub, env, a, si as int);
            };
        }
        j += 1;
    }
    proof {
        reveal(spec_addr_in_pub_ranges);
    }
    true
}


} // verus!
