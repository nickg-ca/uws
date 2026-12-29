//! Leaf-scoped zero-residue symbolic SIMD state (`SymYmmState`), alignment
//! verification for `VMOVDQA`, and symbolic vector step / exit-residue checkers.
//!
//! Scalar functions (`FuncCert::uses_simd == false`) never allocate or step
//! `SymYmmState`, keeping `SymCoreState` and `BlockCert` at zero extra bytes.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::isa::simd::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::step::mem::*;
use crate::symbolic::step::operands::*;
use crate::symbolic::step::state::*;
use crate::symbolic::step::*;
use vstd::prelude::*;

verus! {

/// Symbolic 16 × 32-byte `YMM0..YMM15` vector bank (`512` `AbsByte`s).
/// Allocated strictly for `uses_simd == true` leaf functions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SymYmmState {
    pub bytes: [AbsByte; 512],
}

pub open spec fn spec_abs_ymm_wf(ymm: Seq<AbsByte>, bound: int) -> bool {
    ymm.len() == 512
        && (forall|i: int| 0 <= i < 512 ==> #[trigger] spec_abs_byte_wf(ymm[i], bound))
}

pub fn check_abs_ymm_wf(ymm: &SymYmmState, bound: usize) -> (ok: bool)
    ensures
        ok == spec_abs_ymm_wf(ymm.bytes@, bound as int),
{
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            forall|k: int| 0 <= k < i ==> #[trigger] spec_abs_byte_wf(ymm.bytes@[k], bound as int),
        decreases 512 - i,
    {
        if !check_abs_byte_wf(ymm.bytes[i], bound) {
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_instantiate_ymm(nodes: Seq<SymNode>, ymm: Seq<AbsByte>, env: PubEnv) -> Seq<SecByte> {
    Seq::new(512, |i: int| spec_instantiate_byte(nodes, ymm[i], env))
}

/// Entry MS x64 ABI symbolic vector state:
/// - `XMM6..XMM15[127:0]` bound to `AbsByte::CallerXmm((reg - 6) * 16 + b)`
/// - `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` bound to `AbsByte::Secret`
pub open spec fn spec_simd_entry_ymm_abs(i: int) -> AbsByte {
    let reg = i / 32;
    let b = i % 32;
    if reg >= 6 && b < 16 {
        AbsByte::CallerXmm(((reg - 6) * 16 + b) as u8)
    } else {
        AbsByte::Secret
    }
}

/// Zero-residue exit MS x64 ABI symbolic vector state:
/// - `XMM6..XMM15[127:0]` preserved as `AbsByte::CallerXmm((reg - 6) * 16 + b)`
/// - `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` zeroed to `AbsByte::Const(0u8)`
pub open spec fn spec_simd_exit_ymm_abs(i: int) -> AbsByte {
    let reg = i / 32;
    let b = i % 32;
    if reg >= 6 && b < 16 {
        AbsByte::CallerXmm(((reg - 6) * 16 + b) as u8)
    } else {
        AbsByte::Const(0u8)
    }
}

pub open spec fn spec_simd_entry_ymm_ok(ymm: Seq<AbsByte>) -> bool {
    ymm.len() == 512
        && (forall|i: int| 0 <= i < 512 ==> #[trigger] ymm[i] == spec_simd_entry_ymm_abs(i))
}

pub open spec fn spec_simd_exit_ymm_ok(ymm: Seq<AbsByte>) -> bool {
    ymm.len() == 512
        && (forall|i: int| 0 <= i < 512 ==> #[trigger] ymm[i] == spec_simd_exit_ymm_abs(i))
}

pub fn make_simd_entry_ymm() -> (out: SymYmmState)
    ensures
        spec_simd_entry_ymm_ok(out.bytes@),
{
    let mut bytes = [AbsByte::Secret; 512];
    let mut r: usize = 6;
    while r < 16
        invariant
            6 <= r <= 16,
            forall|i: int| 0 <= i < 512 ==> #[trigger] bytes@[i] == (
                if (i / 32) >= 6 && (i / 32) < (r as int) && (i % 32) < 16 {
                    AbsByte::CallerXmm((((i / 32) - 6) * 16 + (i % 32)) as u8)
                } else {
                    AbsByte::Secret
                }
            ),
        decreases 16 - r,
    {
        let mut b: usize = 0;
        while b < 16
            invariant
                6 <= r < 16,
                0 <= b <= 16,
                forall|i: int| 0 <= i < 512 ==> #[trigger] bytes@[i] == (
                    if ((i / 32) >= 6 && (i / 32) < (r as int) && (i % 32) < 16)
                        || ((i / 32) == (r as int) && (i % 32) < (b as int))
                    {
                        AbsByte::CallerXmm((((i / 32) - 6) * 16 + (i % 32)) as u8)
                    } else {
                        AbsByte::Secret
                    }
                ),
            decreases 16 - b,
        {
            bytes[r * 32 + b] = AbsByte::CallerXmm(((r - 6) * 16 + b) as u8);
            b += 1;
        }
        r += 1;
    }
    SymYmmState { bytes }
}

pub fn make_simd_exit_ymm() -> (out: SymYmmState)
    ensures
        spec_simd_exit_ymm_ok(out.bytes@),
{
    let mut bytes = [AbsByte::Const(0u8); 512];
    let mut r: usize = 6;
    while r < 16
        invariant
            6 <= r <= 16,
            forall|i: int| 0 <= i < 512 ==> #[trigger] bytes@[i] == (
                if (i / 32) >= 6 && (i / 32) < (r as int) && (i % 32) < 16 {
                    AbsByte::CallerXmm((((i / 32) - 6) * 16 + (i % 32)) as u8)
                } else {
                    AbsByte::Const(0u8)
                }
            ),
        decreases 16 - r,
    {
        let mut b: usize = 0;
        while b < 16
            invariant
                6 <= r < 16,
                0 <= b <= 16,
                forall|i: int| 0 <= i < 512 ==> #[trigger] bytes@[i] == (
                    if ((i / 32) >= 6 && (i / 32) < (r as int) && (i % 32) < 16)
                        || ((i / 32) == (r as int) && (i % 32) < (b as int))
                    {
                        AbsByte::CallerXmm((((i / 32) - 6) * 16 + (i % 32)) as u8)
                    } else {
                        AbsByte::Const(0u8)
                    }
                ),
            decreases 16 - b,
        {
            bytes[r * 32 + b] = AbsByte::CallerXmm(((r - 6) * 16 + b) as u8);
            b += 1;
        }
        r += 1;
    }
    SymYmmState { bytes }
}

pub fn check_simd_entry_ymm(ymm: &SymYmmState) -> (ok: bool)
    ensures
        ok == spec_simd_entry_ymm_ok(ymm.bytes@),
{
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            forall|k: int| 0 <= k < i ==> #[trigger] ymm.bytes@[k] == spec_simd_entry_ymm_abs(k),
        decreases 512 - i,
    {
        let reg = i / 32;
        let b = i % 32;
        let exp = if reg >= 6 && b < 16 {
            AbsByte::CallerXmm(((reg - 6) * 16 + b) as u8)
        } else {
            AbsByte::Secret
        };
        if !abs_byte_eq_exec(ymm.bytes[i], exp) {
            return false;
        }
        i += 1;
    }
    true
}

/// Machine-checked zero-residue postcondition required on every `Ret` of a `uses_simd == true` leaf:
/// 1. `XMM6..XMM15[127:0] == AbsByte::CallerXmm((reg - 6) * 16 + b)` (MS x64 ABI preservation)
/// 2. `YMM0..YMM5[255:0] == AbsByte::Const(0)` (volatile zeroization)
/// 3. `YMM6..YMM15[255:128] == AbsByte::Const(0)` (`VZEROUPPER` clean upper state)
pub fn check_simd_ret_zero_residue(ymm: &SymYmmState) -> (ok: bool)
    ensures
        ok == spec_simd_exit_ymm_ok(ymm.bytes@),
{
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            forall|k: int| 0 <= k < i ==> #[trigger] ymm.bytes@[k] == spec_simd_exit_ymm_abs(k),
        decreases 512 - i,
    {
        let reg = i / 32;
        let b = i % 32;
        let exp = if reg >= 6 && b < 16 {
            AbsByte::CallerXmm(((reg - 6) * 16 + b) as u8)
        } else {
            AbsByte::Const(0u8)
        };
        if !abs_byte_eq_exec(ymm.bytes[i], exp) {
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_abs_byte_subsumes(a: AbsByte, b: AbsByte) -> bool {
    match (a, b) {
        (AbsByte::Secret, _) => true,
        (AbsByte::Const(x), AbsByte::Const(y)) => x == y,
        (AbsByte::Param(x), AbsByte::Param(y)) => x == y,
        (AbsByte::CallerXmm(x), AbsByte::CallerXmm(y)) => x == y,
        (
            AbsByte::PubExpr { node: n1, byte_idx: b1 },
            AbsByte::PubExpr { node: n2, byte_idx: b2 },
        ) => n1 == n2 && b1 == b2,
        _ => false,
    }
}

pub fn check_ymm_subsumes_exec(target: &SymYmmState, actual: &SymYmmState) -> (ok: bool)
    ensures
        ok ==> (forall|i: int| 0 <= i < 512 ==> #[trigger] spec_abs_byte_subsumes(target.bytes@[i], actual.bytes@[i])),
{
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            forall|k: int| 0 <= k < i ==> #[trigger] spec_abs_byte_subsumes(target.bytes@[k], actual.bytes@[k]),
        decreases 512 - i,
    {
        let ok = match (target.bytes[i], actual.bytes[i]) {
            (AbsByte::Secret, _) => true,
            (AbsByte::Const(x), AbsByte::Const(y)) => x == y,
            (AbsByte::Param(x), AbsByte::Param(y)) => x == y,
            (AbsByte::CallerXmm(x), AbsByte::CallerXmm(y)) => x == y,
            (
                AbsByte::PubExpr { node: n1, byte_idx: b1 },
                AbsByte::PubExpr { node: n2, byte_idx: b2 },
            ) => n1 == n2 && b1 == b2,
            _ => false,
        };
        if !ok {
            return false;
        }
        i += 1;
    }
    true
}

/// Prove that `spec_eval_node(nodes, node, env) & (align - 1) == 0` for `align == 16` or `32`.
/// Handles:
/// - `Const(c)` with `(c & mask) == 0`
/// - `And(a, Const(m))` with `(m & mask) == 0` (e.g., `and rsp, -32` / `and rsp, -16`)
/// - `Add(a, b)` / `Sub(a, b)` where both operands are aligned
/// - `AddrVal { base, index, scale, disp, mask: u64::MAX }` where base/disp/(index or scale) are aligned
/// - Direct `VerifiedStep` equality `Eq(And(node, Const(mask)), Const(0))`
pub open spec fn spec_node_aligned(nodes: Seq<SymNode>, node: nat, align: u64) -> bool {
    forall|env: PubEnv| (spec_eval_node(nodes, node, env) & ((align - 1) as u64)) == 0u64
}

#[allow(clippy::only_used_in_recursion)]
pub fn check_node_aligned_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    node: u16,
    align: u64,
    depth: u8,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        align == 16u64 || align == 32u64,
    ensures
        ok ==> (node as nat) < nodes@.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                    (#[trigger] spec_eval_node(nodes@, node as nat, env) & ((align - 1) as u64)) == 0u64),
    decreases depth,
{
    if (node as usize) >= nodes.len() {
        return false;
    }
    let mask = align - 1u64;
    // Direct step witness: `Eq(And(node, Const(mask)), Const(0))` or `Eq(node, other)`.
    let mut si: usize = 0;
    while si < steps.len()
        invariant
            si <= steps@.len(),
            (node as usize) < nodes@.len(),
            spec_nodes_wf(nodes@, num_vars as int),
            align == 16u64 || align == 32u64,
            mask == align - 1u64,
        decreases steps@.len() - si,
    {
        if let Constraint::Eq { a, b } = steps[si].out {
            if (a as usize) < nodes.len() && (b as usize) < nodes.len() {
                if let (
                    SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x, b: m, cf_in: AbsFlagPub::Const(false) },
                    SymNode::Const(0),
                ) = (nodes[a as usize], nodes[b as usize]) {
                    if x == node && (m as usize) < nodes.len() && sym_node_eq(nodes[m as usize], SymNode::Const(mask)) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                implies (#[trigger] spec_eval_node(nodes@, node as nat, env) & mask) == 0u64
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                                lemma_eval_const_node(nodes@, b as nat, 0u64, env);
                                lemma_eval_const_node(nodes@, m as nat, mask, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::And, Width::W64, x, m, false, env);
                                assert(spec_eval_alu_val(AluOp::And, Width::W64, spec_eval_node(nodes@, x as nat, env), mask, false) == (spec_eval_node(nodes@, x as nat, env) & mask)) by {
                                    reveal(spec_eval_alu_val);
                                    reveal(spec_compute_alu);
                                    let vx = spec_eval_node(nodes@, x as nat, env);
                                    assert(((vx & u64::MAX) & (mask & u64::MAX)) == (vx & mask)) by (bit_vector);
                                };
                            };
                        }
                        return true;
                    }
                }
            }
        }
        si += 1;
    }

    match nodes[node as usize] {
        SymNode::Const(c) => {
            if (c & mask) == 0u64 {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies (#[trigger] spec_eval_node(nodes@, node as nat, env) & mask) == 0u64
                    by {
                        lemma_eval_const_node(nodes@, node as nat, c, env);
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: _, b, cf_in: AbsFlagPub::Const(false) } => {
            if (b as usize) < nodes.len() {
                if let SymNode::Const(m) = nodes[b as usize] {
                    if (m & mask) == 0u64 {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                implies (#[trigger] spec_eval_node(nodes@, node as nat, env) & mask) == 0u64
                            by {
                                lemma_eval_const_node(nodes@, b as nat, m, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, node as nat, AluOp::And, Width::W64, match nodes@[node as int] { SymNode::AluVal { a, .. } => a, _ => 0u16 }, b, false, env);
                                let an = match nodes@[node as int] { SymNode::AluVal { a, .. } => a, _ => 0u16 };
                                let vx = spec_eval_node(nodes@, an as nat, env);
                                assert(spec_eval_alu_val(AluOp::And, Width::W64, vx, m, false) == (vx & m)) by {
                                    reveal(spec_eval_alu_val);
                                    reveal(spec_compute_alu);
                                    assert(((vx & u64::MAX) & (m & u64::MAX)) == (vx & m)) by (bit_vector);
                                };
                                if align == 16u64 {
                                    assert(((vx & m) & 15u64) == 0u64) by (bit_vector) requires (m & 15u64) == 0u64;
                                } else {
                                    assert(((vx & m) & 31u64) == 0u64) by (bit_vector) requires (m & 31u64) == 0u64;
                                }
                            };
                        }
                        return true;
                    }
                }
            }
            false
        }
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
            if depth == 0 {
                return false;
            }
            if check_node_aligned_exec(nodes, num_vars, steps, a, align, depth - 1)
                && check_node_aligned_exec(nodes, num_vars, steps, b, align, depth - 1)
            {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies (#[trigger] spec_eval_node(nodes@, node as nat, env) & mask) == 0u64
                    by {
                        let va = spec_eval_node(nodes@, a as nat, env);
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        lemma_eval_alu_val_node(nodes@, num_vars as int, node as nat, AluOp::Add, Width::W64, a, b, false, env);
                        assert(spec_eval_alu_val(AluOp::Add, Width::W64, va, vb, false) == va.wrapping_add(vb)) by {
                            reveal(spec_eval_alu_val);
                            reveal(spec_compute_alu);
                            assert(((va & u64::MAX).wrapping_add(vb & u64::MAX) & u64::MAX) == va.wrapping_add(vb)) by (bit_vector);
                        };
                        if align == 16u64 {
                            assert((va.wrapping_add(vb) & 15u64) == 0u64) by (bit_vector) requires (va & 15u64) == 0u64, (vb & 15u64) == 0u64;
                        } else {
                            assert((va.wrapping_add(vb) & 31u64) == 0u64) by (bit_vector) requires (va & 31u64) == 0u64, (vb & 31u64) == 0u64;
                        }
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
            if depth == 0 {
                return false;
            }
            if check_node_aligned_exec(nodes, num_vars, steps, a, align, depth - 1)
                && check_node_aligned_exec(nodes, num_vars, steps, b, align, depth - 1)
            {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies (#[trigger] spec_eval_node(nodes@, node as nat, env) & mask) == 0u64
                    by {
                        let va = spec_eval_node(nodes@, a as nat, env);
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        lemma_eval_alu_val_node(nodes@, num_vars as int, node as nat, AluOp::Sub, Width::W64, a, b, false, env);
                        assert(spec_eval_alu_val(AluOp::Sub, Width::W64, va, vb, false) == va.wrapping_sub(vb)) by {
                            reveal(spec_eval_alu_val);
                            reveal(spec_compute_alu);
                            assert(((va & u64::MAX).wrapping_sub(vb & u64::MAX) & u64::MAX) == va.wrapping_sub(vb)) by (bit_vector);
                        };
                        if align == 16u64 {
                            assert((va.wrapping_sub(vb) & 15u64) == 0u64) by (bit_vector) requires (va & 15u64) == 0u64, (vb & 15u64) == 0u64;
                        } else {
                            assert((va.wrapping_sub(vb) & 31u64) == 0u64) by (bit_vector) requires (va & 31u64) == 0u64, (vb & 31u64) == 0u64;
                        }
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AddrVal { base, index, scale, disp, mask: u64::MAX } => {
            if depth == 0 || (disp & mask) != 0u64 {
                return false;
            }
            if let Some(bn) = base {
                if !check_node_aligned_exec(nodes, num_vars, steps, bn, align, depth - 1) {
                    return false;
                }
            }
            if let Some(ixn) = index {
                if ((scale as u64) & mask) != 0u64
                    && !check_node_aligned_exec(nodes, num_vars, steps, ixn, align, depth - 1)
                {
                    return false;
                }
            }
            if true {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies (#[trigger] spec_eval_node(nodes@, node as nat, env) & mask) == 0u64
                    by {
                        lemma_eval_addr_val_node(nodes@, num_vars as int, node as nat, base, index, scale, disp, u64::MAX, env);
                        let bv: u64 = match base {
                            None => 0u64,
                            Some(bn) => spec_eval_node(nodes@, bn as nat, env),
                        };
                        let iv: u64 = match index {
                            None => 0u64,
                            Some(ixn) => spec_eval_node(nodes@, ixn as nat, env).wrapping_mul(scale as u64),
                        };
                        let bv_ok: bool = (bv & mask) == 0u64;
                        let iv_ok: bool = (iv & mask) == 0u64;
                        if base.is_some() {
                            let bn = base.unwrap();
                            assert((spec_eval_node(nodes@, bn as nat, env) & mask) == 0u64);
                            assert(bv == spec_eval_node(nodes@, bn as nat, env));
                        } else {
                            assert(bv == 0u64);
                            assert((0u64 & mask) == 0u64) by (bit_vector);
                        }
                        if index.is_some() {
                            let ixn = index.unwrap();
                            let vx = spec_eval_node(nodes@, ixn as nat, env);
                            let sc = scale as u64;
                            if (sc & mask) != 0u64 {
                                assert((vx & mask) == 0u64);
                            }
                            if align == 16u64 {
                                assert((vx.wrapping_mul(sc) & 15u64) == 0u64) by (bit_vector)
                                    requires (sc & 15u64) == 0u64 || (vx & 15u64) == 0u64;
                            } else {
                                assert((vx.wrapping_mul(sc) & 31u64) == 0u64) by (bit_vector)
                                    requires (sc & 31u64) == 0u64 || (vx & 31u64) == 0u64;
                            }
                            assert(iv == vx.wrapping_mul(sc));
                        } else {
                            assert(iv == 0u64);
                            assert((0u64 & mask) == 0u64) by (bit_vector);
                        }
                        if align == 16u64 {
                            assert(mask == 15u64);
                            assert(bv_ok && iv_ok);
                            assert((bv & 15u64) == 0u64);
                            assert((iv & 15u64) == 0u64);
                            assert((disp & 15u64) == 0u64);
                            assert((bv.wrapping_add(iv).wrapping_add(disp) & 15u64) == 0u64) by (bit_vector)
                                requires (bv & 15u64) == 0u64, (iv & 15u64) == 0u64, (disp & 15u64) == 0u64;
                            assert(((bv.wrapping_add(iv).wrapping_add(disp) & u64::MAX) & 15u64) == 0u64) by (bit_vector)
                                requires (bv.wrapping_add(iv).wrapping_add(disp) & 15u64) == 0u64;
                        } else {
                            assert(mask == 31u64);
                            assert(bv_ok && iv_ok);
                            assert((bv & 31u64) == 0u64);
                            assert((iv & 31u64) == 0u64);
                            assert((disp & 31u64) == 0u64);
                            assert((bv.wrapping_add(iv).wrapping_add(disp) & 31u64) == 0u64) by (bit_vector)
                                requires (bv & 31u64) == 0u64, (iv & 31u64) == 0u64, (disp & 31u64) == 0u64;
                            assert(((bv.wrapping_add(iv).wrapping_add(disp) & u64::MAX) & 31u64) == 0u64) by (bit_vector)
                                requires (bv.wrapping_add(iv).wrapping_add(disp) & 31u64) == 0u64;
                        }
                        assert(spec_eval_node(nodes@, node as nat, env) == (bv.wrapping_add(iv).wrapping_add(disp) & u64::MAX));
                    };
                }
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Read `ymm[reg]` (32 `AbsByte`s) into a stack array.
pub fn read_sym_ymm_reg(ymm: &SymYmmState, reg: u8) -> (out: [AbsByte; 32])
    requires reg < 16u8,
    ensures
        forall|i: int| 0 <= i < 32 ==> out@[i] == ymm.bytes@[(reg as int) * 32 + i],
{
    let base = (reg as usize) * 32;
    let mut out = [AbsByte::Const(0u8); 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32, base == (reg as usize) * 32, reg < 16u8,
            forall|k: int| 0 <= k < i ==> out@[k] == ymm.bytes@[(base as int) + k],
        decreases 32 - i,
    {
        out[i] = ymm.bytes[base + i];
        i += 1;
    }
    out
}

/// Write 32 `AbsByte`s into `ymm[reg]`.
pub fn write_sym_ymm_reg(ymm: &mut SymYmmState, reg: u8, val: &[AbsByte; 32])
    requires reg < 16u8,
    ensures
        forall|i: int| 0 <= i < 512 ==> #[trigger] final(ymm).bytes@[i] == (
            if (reg as int) * 32 <= i && i < (reg as int) * 32 + 32 {
                val@[i - (reg as int) * 32]
            } else {
                old(ymm).bytes@[i]
            }
        ),
{
    let base = (reg as usize) * 32;
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32, base == (reg as usize) * 32, reg < 16u8,
            forall|k: int| 0 <= k < 512 ==> #[trigger] ymm.bytes@[k] == (
                if (base as int) <= k && k < (base as int) + (i as int) {
                    val@[k - (base as int)]
                } else {
                    old(ymm).bytes@[k]
                }
            ),
        decreases 32 - i,
    {
        ymm.bytes[base + i] = val[i];
        i += 1;
    }
}

/// Relational state constructor for `uses_simd == true` leaf functions.
pub open spec fn spec_instantiate_rel_with_ymm(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    ymm: Seq<AbsByte>,
    flags: SymFlags,
    rip: u64,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
) -> SpecRelState {
    SpecRelState {
        ymm: Some(spec_instantiate_ymm(nodes, ymm, env)),
        ..spec_instantiate_rel(nodes, regions, regs, flags, rip, overrides, env)
    }
}

/// Returns `true` iff every byte in `bs[0..n]` is provably public (`Const` or `PubExpr`).
pub fn all_abs_bytes_pub(bs: &[AbsByte; 32], n: usize) -> (ok: bool)
    requires n <= 32,
    ensures
        ok == (forall|k: int| 0 <= k < n ==> #[trigger] spec_abs_byte_is_pub(bs@[k])),
{
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n, n <= 32,
            forall|k: int| 0 <= k < i ==> #[trigger] spec_abs_byte_is_pub(bs@[k]),
        decreases n - i,
    {
        if !check_abs_byte_is_pub(bs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Returns `true` iff `dc` can mark any byte outside `[0, u32::MAX + 1)` as public.
fn region_default_has_any_pub(dc: RegionDefault) -> (b: bool)
    ensures
        !b ==> (forall|off: int| !spec_region_default_is_pub(dc, off)),
{
    !matches!(dc, RegionDefault::Secret)
}

/// Finds the first node index matching `SymNode::Var(v)`.
fn find_var_node_exec(nodes: &[SymNode], v: u16) -> (opt: Option<u16>)
    ensures
        match opt {
            Some(ni) => (ni as nat) < nodes@.len() && nodes@[ni as int] == SymNode::Var(v),
            None => true,
        },
{
    let mut i: usize = 0;
    while i < nodes.len() && i <= (u16::MAX as usize)
        invariant 0 <= i <= nodes@.len(),
        decreases nodes@.len() - i,
    {
        if let SymNode::Var(idx) = nodes[i] {
            if idx == v {
                return Some(i as u16);
            }
        }
        i += 1;
    }
    None
}

/// Allocates `k = (n + 7) / 8` (`1..=4`) fresh `Unconstrained` public `u64` variables from
/// `bctx.fresh_vars` starting at `*cur_var` and packs their `byte_idx` expressions into `[AbsByte; 32]`
/// (zero-padding bytes `>= n`). Returns `None` without mutating `*cur_var` if insufficient vars or
/// `SymNode::Var` nodes exist.
fn alloc_fresh_pub_vec(
    nodes: &[SymNode],
    num_vars: u16,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    n: usize,
) -> (out: Option<[AbsByte; 32]>)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        1 <= n <= 32,
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + ((n + 7) / 8) as int,
        match out {
            None => *final(cur_var) == *old(cur_var),
            Some(arr) =>
                (*final(cur_var) as int) == (*old(cur_var) as int) + ((n + 7) / 8) as int
                && (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && (forall|t: int| 0 <= t < ((n + 7) / 8) as int ==>
                    #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                        == FreshVarDecl::Unconstrained)
                && spec_fresh_pub_vec_bound(nodes@, arr@, *old(cur_var) as int, n as int)
                && (forall|k: int| 0 <= k < 32 ==> #[trigger] crate::symbolic::edge::spec_abs_byte_var_bound_ok(nodes@, arr@[k], *final(cur_var)))
                && (forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(arr@[k], nodes@.len() as int))
                && (forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_is_pub(arr@[k]))
                && (forall|k: int| n <= k < 32 ==> arr@[k] == AbsByte::Const(0u8)),
        },
{
    #[allow(clippy::manual_div_ceil)]
    let k: usize = (n + 7) / 8;
    let start = *cur_var;
    if start < bctx.num_entry_vars {
        return None;
    }
    let rel_start = (start - bctx.num_entry_vars) as usize;
    if rel_start > bctx.fresh_vars.len() || k > bctx.fresh_vars.len() - rel_start {
        return None;
    }
    if (start as usize) + k > (u16::MAX as usize) {
        return None;
    }
    let mut vns = [0u16; 4];
    let mut q: usize = 0;
    while q < k
        invariant
            0 <= q <= k, 1 <= k <= 4,
            bctx.num_entry_vars <= start,
            rel_start == (start - bctx.num_entry_vars) as usize,
            rel_start + k <= bctx.fresh_vars@.len(),
            (start as usize) + k <= (u16::MAX as usize),
            forall|t: int| 0 <= t < q ==>
                #[trigger] bctx.fresh_vars@[(start as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained,
            forall|t: int| 0 <= t < q ==>
                (vns@[t] as nat) < nodes@.len()
                && nodes@[vns@[t] as int] == SymNode::Var((start as int + t) as u16),
        decreases k - q,
    {
        if !matches!(bctx.fresh_vars[rel_start + q], FreshVarDecl::Unconstrained) {
            return None;
        }
        let Some(vn) = find_var_node_exec(nodes, start + (q as u16)) else {
            return None;
        };
        vns[q] = vn;
        q += 1;
    }
    let mut out = [AbsByte::Const(0u8); 32];
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n, 1 <= n <= 32, k == (n + 7) / 8, 1 <= k <= 4,
            (start as usize) + k <= (u16::MAX as usize),
            forall|t: int| 0 <= t < k ==> (vns@[t] as nat) < nodes@.len()
                && nodes@[vns@[t] as int] == SymNode::Var((start as int + t) as u16),
            forall|j: int| 0 <= j < i ==>
                exists|vn: u16| (vn as nat) < nodes@.len()
                    && nodes@[vn as int] == SymNode::Var((start as int + j / 8) as u16)
                    && #[trigger] out@[j] == (AbsByte::PubExpr { node: vn, byte_idx: (j % 8) as u8 }),
            forall|j: int| 0 <= j < 32 ==> #[trigger] crate::symbolic::edge::spec_abs_byte_var_bound_ok(nodes@, out@[j], (start + (k as u16)) as u16),
            forall|j: int| 0 <= j < 32 ==> #[trigger] spec_abs_byte_wf(out@[j], nodes@.len() as int),
            forall|j: int| 0 <= j < 32 ==> #[trigger] spec_abs_byte_is_pub(out@[j]),
            forall|j: int| i <= j < 32 ==> out@[j] == AbsByte::Const(0u8),
        decreases n - i,
    {
        out[i] = AbsByte::PubExpr { node: vns[i / 8], byte_idx: (i % 8) as u8 };
        proof {
            let vn = vns[(i / 8) as int];
            let v_idx = (start as int + (i as int) / 8) as u16;
            assert((vn as nat) < nodes@.len() && nodes@[vn as int] == SymNode::Var(v_idx)
                && out@[i as int] == (AbsByte::PubExpr { node: vn, byte_idx: ((i as int) % 8) as u8 }));
            reveal_with_fuel(spec_node_var_bound, 2);
            assert(spec_node_var_bound(nodes@, vn as nat) == v_idx + 1);
            assert(v_idx + 1 <= (start as int) + (k as int));
        }
        i += 1;
    }
    *cur_var = start + (k as u16);
    Some(out)
}

proof fn lemma_lookup_override_abs_eq_opt(
    ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
)
    ensures
        spec_lookup_override_abs(ovs, r_idx, off) == match spec_lookup_override_opt(ovs, r_idx, off) {
            None => AbsByte::Secret,
            Some(v) => v,
        },
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        let last_i = ovs.len() - 1;
        if !(ovs[last_i].region_idx == r_idx && (ovs[last_i].off as int) == off) {
            lemma_lookup_override_abs_eq_opt(ovs.drop_last(), r_idx, off);
        }
    }
}

proof fn lemma_lookup_override_opt_in_seq(
    ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
)
    ensures
        match spec_lookup_override_opt(ovs, r_idx, off) {
            None => true,
            Some(v) => exists|k: int| 0 <= k < ovs.len()
                && (#[trigger] ovs[k]).region_idx == r_idx
                && (ovs[k].off as int) == off
                && ovs[k].val == v,
        },
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        let last_i = ovs.len() - 1;
        if ovs[last_i].region_idx == r_idx && (ovs[last_i].off as int) == off {
            assert(ovs[last_i].region_idx == r_idx && (ovs[last_i].off as int) == off);
        } else {
            lemma_lookup_override_opt_in_seq(ovs.drop_last(), r_idx, off);
            if let Some(v) = spec_lookup_override_opt(ovs.drop_last(), r_idx, off) {
                let k = choose|k: int| 0 <= k < ovs.drop_last().len()
                    && (#[trigger] ovs.drop_last()[k]).region_idx == r_idx
                    && (ovs.drop_last()[k].off as int) == off
                    && ovs.drop_last()[k].val == v;
                assert(ovs[k] == ovs.drop_last()[k]);
            }
        }
    }
}

/// Returns `true` iff every active override on `r_idx` (overlapping `[lo, hi)` if `sub` is `Some`)
/// is provably public (`Const` or `PubExpr`).
fn check_region_overrides_all_pub(
    overrides: &[TrackedMemByte],
    ov_len: usize,
    r_idx: u8,
    sub: Option<(u64, u64)>,
) -> (ok: bool)
    requires ov_len <= overrides@.len(),
    ensures
        ok ==> (forall|off: int|
            match sub {
                None => true,
                Some((lo, hi)) => (lo as int) <= off && off < (hi as int),
            } ==> match #[trigger] spec_lookup_override_opt(overrides@.subrange(0, ov_len as int), r_idx, off) {
                None => true,
                Some(v) => spec_abs_byte_is_pub(v),
            }),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let mut i: usize = 0;
    while i < ov_len
        invariant
            0 <= i <= ov_len,
            ov_len <= overrides@.len(),
            ovs == overrides@.subrange(0, ov_len as int),
            forall|k: int| 0 <= k < i
                && (#[trigger] ovs[k]).region_idx == r_idx
                && match sub {
                    None => true,
                    Some((lo, hi)) => (lo as int) <= (ovs[k].off as int) && (ovs[k].off as int) < (hi as int),
                }
                ==> spec_abs_byte_is_pub(ovs[k].val),
        decreases ov_len - i,
    {
        let ov = overrides[i];
        if ov.region_idx == r_idx {
            let in_range = match sub {
                None => true,
                Some((lo, hi)) => (ov.off as u64) >= lo && (ov.off as u64) < hi,
            };
            if in_range && !check_abs_byte_is_pub(ov.val) {
                return false;
            }
        }
        i += 1;
    }
    proof {
        assert forall|off: int|
            match sub {
                None => true,
                Some((lo, hi)) => (lo as int) <= off && off < (hi as int),
            } implies match #[trigger] spec_lookup_override_opt(ovs, r_idx, off) {
                None => true,
                Some(v) => spec_abs_byte_is_pub(v),
            }
        by {
            lemma_lookup_override_opt_in_seq(ovs, r_idx, off);
        };
    }
    true
}

/// Packs 8 concrete bytes starting at `off` in `bs` (zero-padded past `n`) into a little-endian `u64`.
pub open spec fn spec_pack_u64_bytes(bs: Seq<u8>, n: int, off: int) -> u64 {
    let b0: u64 = if off + 0 < n { bs[off + 0] as u64 } else { 0u64 };
    let b1: u64 = if off + 1 < n { bs[off + 1] as u64 } else { 0u64 };
    let b2: u64 = if off + 2 < n { bs[off + 2] as u64 } else { 0u64 };
    let b3: u64 = if off + 3 < n { bs[off + 3] as u64 } else { 0u64 };
    let b4: u64 = if off + 4 < n { bs[off + 4] as u64 } else { 0u64 };
    let b5: u64 = if off + 5 < n { bs[off + 5] as u64 } else { 0u64 };
    let b6: u64 = if off + 6 < n { bs[off + 6] as u64 } else { 0u64 };
    let b7: u64 = if off + 7 < n { bs[off + 7] as u64 } else { 0u64 };
    b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
        | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64)
}

pub proof fn lemma_extract_pack_u64_bytes(bs: Seq<u8>, n: int, off: int, k: int)
    requires
        0 <= off,
        0 <= k < 8,
        off + k < n,
        n <= bs.len(),
    ensures
        spec_extract_byte(spec_pack_u64_bytes(bs, n, off), k) == bs[off + k],
{
    let b0: u64 = if off + 0 < n { bs[off + 0] as u64 } else { 0u64 };
    let b1: u64 = if off + 1 < n { bs[off + 1] as u64 } else { 0u64 };
    let b2: u64 = if off + 2 < n { bs[off + 2] as u64 } else { 0u64 };
    let b3: u64 = if off + 3 < n { bs[off + 3] as u64 } else { 0u64 };
    let b4: u64 = if off + 4 < n { bs[off + 4] as u64 } else { 0u64 };
    let b5: u64 = if off + 5 < n { bs[off + 5] as u64 } else { 0u64 };
    let b6: u64 = if off + 6 < n { bs[off + 6] as u64 } else { 0u64 };
    let b7: u64 = if off + 7 < n { bs[off + 7] as u64 } else { 0u64 };
    let packed = b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
        | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64);
    assert(packed == spec_pack_u64_bytes(bs, n, off));
    assert(b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 && b5 < 256 && b6 < 256 && b7 < 256);
    let ku: u64 = k as u64;
    assert(
        ((packed >> (ku * 8u64)) & 0xffu64) as u8 == (
            if ku == 0u64 { b0 as u8 }
            else if ku == 1u64 { b1 as u8 }
            else if ku == 2u64 { b2 as u8 }
            else if ku == 3u64 { b3 as u8 }
            else if ku == 4u64 { b4 as u8 }
            else if ku == 5u64 { b5 as u8 }
            else if ku == 6u64 { b6 as u8 }
            else { b7 as u8 }
        )
    ) by (bit_vector)
        requires
            ku < 8u64,
            packed == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
                | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64),
            b0 < 256u64 && b1 < 256u64 && b2 < 256u64 && b3 < 256u64
            && b4 < 256u64 && b5 < 256u64 && b6 < 256u64 && b7 < 256u64;
    if k == 0 {
        assert((packed & 0xffu64) == ((packed >> 0u64) & 0xffu64)) by (bit_vector);
    }
}

/// Extends `env.vars` with `k = (n + 7) / 8` concrete `u64` words packed from `out_c[0..n]`
/// starting at variable index `start`, preserving all vars `< start`, `pub_mem`, and `rw_pub_mem`.
pub open spec fn spec_extend_vars_with_vec(
    env: PubEnv,
    start: int,
    n: int,
    out_c: Seq<u8>,
) -> PubEnv {
    let k = (n + 7) / 8;
    let new_len = if env.vars.len() >= (start + k) as nat { env.vars.len() } else { (start + k) as nat };
    PubEnv {
        vars: Seq::new(new_len, |v: int|
            if start <= v && v < start + k {
                spec_pack_u64_bytes(out_c, n, (v - start) * 8)
            } else if v < env.vars.len() {
                env.vars[v]
            } else {
                0u64
            }
        ),
        pub_mem: env.pub_mem,
        rw_pub_mem: env.rw_pub_mem,
    }
}

/// Witness predicate tying an `alloc_fresh_pub_vec` array `arr` to concrete bytes `out_c[0..n]`.
pub open spec fn spec_fresh_pub_vec_bound(
    nodes: Seq<SymNode>,
    arr: Seq<AbsByte>,
    start: int,
    n: int,
) -> bool {
    let k = (n + 7) / 8;
    arr.len() == 32
        && (forall|i: int| 0 <= i < n ==>
            exists|vn: u16| (vn as nat) < nodes.len()
                && nodes[vn as int] == SymNode::Var((start + i / 8) as u16)
                && #[trigger] arr[i] == (AbsByte::PubExpr { node: vn, byte_idx: (i % 8) as u8 }))
        && (forall|i: int| n <= i < 32 ==> #[trigger] arr[i] == AbsByte::Const(0u8))
}

pub proof fn lemma_extend_vars_with_vec_matches(
    nodes: Seq<SymNode>,
    arr: Seq<AbsByte>,
    env: PubEnv,
    start: int,
    n: int,
    out_c: Seq<u8>,
)
    requires
        0 <= start,
        1 <= n <= 32,
        start + (n + 7) / 8 <= u16::MAX as int,
        out_c.len() >= n,
        spec_fresh_pub_vec_bound(nodes, arr, start, n),
    ensures
        ({
            let post_env = spec_extend_vars_with_vec(env, start, n, out_c);
            let k = (n + 7) / 8;
            post_env.vars.len() >= (start + k) as nat
                && post_env.pub_mem == env.pub_mem
                && post_env.rw_pub_mem == env.rw_pub_mem
                && (forall|v: int| 0 <= v < start && v < env.vars.len() ==> post_env.vars[v] == env.vars[v])
                && (forall|i: int| 0 <= i < n ==>
                    #[trigger] spec_instantiate_byte(nodes, arr[i], post_env) == SecByte::Public(out_c[i]))
                && (forall|i: int| n <= i < 32 ==>
                    #[trigger] spec_instantiate_byte(nodes, arr[i], post_env) == SecByte::Public(0u8))
        }),
{
    let post_env = spec_extend_vars_with_vec(env, start, n, out_c);
    let k = (n + 7) / 8;
    assert forall|i: int| 0 <= i < n implies
        #[trigger] spec_instantiate_byte(nodes, arr[i], post_env) == SecByte::Public(out_c[i])
    by {
        let vn = choose|vn: u16| (vn as nat) < nodes.len()
            && nodes[vn as int] == SymNode::Var((start + i / 8) as u16)
            && arr[i] == AbsByte::PubExpr { node: vn, byte_idx: (i % 8) as u8 };
        let v_idx = start + i / 8;
        assert(start <= v_idx && v_idx < start + k);
        assert(post_env.vars[v_idx] == spec_pack_u64_bytes(out_c, n, (i / 8) * 8));
        lemma_eval_var_node(nodes, vn as nat, v_idx as u16, post_env);
        lemma_extract_pack_u64_bytes(out_c, n, (i / 8) * 8, i % 8);
    };
}

proof fn lemma_regions_env_valid_sync_rw(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    env_post: PubEnv,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        env_post.vars == env.vars,
        env_post.pub_mem == env.pub_mem,
    ensures
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_post),
{
    assert forall|r: int| 0 <= r < regions.len() implies ({
        let reg = #[trigger] regions[r];
        let b = spec_region_base(nodes, reg, env_post);
        let l = spec_region_len(nodes, reg, env_post);
        (b as int) + (l as int) <= (u64::MAX as int) + 1
            && (match reg.kind {
                RegionKind::StackRetAddr { .. } => l == 8u64,
                RegionKind::ImageRdata =>
                    (rdata_base as int) <= (b as int)
                    && ((b as int) - (rdata_base as int)) + (l as int) <= (rdata.len() as int)
                    && (forall|k: int| 0 <= k < rdata.len() ==>
                        env_post.pub_mem[(rdata_base + k) as u64] == #[trigger] rdata[k]),
                _ => true,
            })
    }) by {
        let reg = regions[r];
        assert(spec_region_wf(reg, nodes.len() as int));
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env_post, env);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env_post, env);
    };
    assert forall|i: int, j: int|
        0 <= i < regions.len() && 0 <= j < regions.len() && i != j
        && !spec_regions_may_overlap((#[trigger] regions[i]).kind, (#[trigger] regions[j]).kind)
        implies spec_ranges_disjoint(
            spec_region_base(nodes, regions[i], env_post),
            spec_region_len(nodes, regions[i], env_post) as nat,
            spec_region_base(nodes, regions[j], env_post),
            spec_region_len(nodes, regions[j], env_post) as nat,
        )
    by {
        assert(spec_region_wf(regions[i], nodes.len() as int));
        assert(spec_region_wf(regions[j], nodes.len() as int));
        lemma_eval_node_same_sym(nodes, regions[i].base_node as nat, env_post, env);
        lemma_eval_node_same_sym(nodes, regions[i].len_node as nat, env_post, env);
        lemma_eval_node_same_sym(nodes, regions[j].base_node as nat, env_post, env);
        lemma_eval_node_same_sym(nodes, regions[j].len_node as nat, env_post, env);
    };
}

proof fn lemma_region_one_byte_same_sym_rw(
    nodes: Seq<SymNode>,
    reg: MemRegionSpec,
    r_idx: u8,
    overrides: Seq<TrackedMemByte>,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
        env1.rw_pub_mem[a] == env2.rw_pub_mem[a],
    ensures
        spec_region_one_byte(nodes, reg, r_idx, overrides, env1, a)
            == spec_region_one_byte(nodes, reg, r_idx, overrides, env2, a),
{
    lemma_eval_node_same_sym(nodes, reg.base_node as nat, env1, env2);
    lemma_eval_node_same_sym(nodes, reg.len_node as nat, env1, env2);
    match reg.kind {
        RegionKind::StackRetAddr { ret_node } => {
            lemma_eval_node_same_sym(nodes, ret_node as nat, env1, env2);
        }
        _ => {
            let base = spec_region_base(nodes, reg, env1);
            let off = (a as int) - (base as int);
            if let Some(ov_v) = spec_lookup_override_opt(overrides, r_idx, off) {
                if let AbsByte::PubExpr { node, .. } = ov_v {
                    lemma_eval_node_same_sym(nodes, node as nat, env1, env2);
                }
            }
        }
    }
}

/// Converts `spec_mem_access_valid_n` into the ISA-level byte readability/writability/non-sink predicates.
pub proof fn lemma_mem_access_valid_n_to_bytes(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    n: nat,
    mc: MemAccessCert,
    env: PubEnv,
    rel: SpecRelState,
)
    requires
        (mc.region_idx as int) < regions.len(),
        spec_mem_access_valid_n(nodes, regions, n as int, mc, env),
        rel.mem_readable == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes, regions, env, a)),
        rel.mem_writable == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_writable(nodes, regions, env, a)),
        rel.mem_sink == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes, regions, env, a)),
    ensures
        ({
            let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
            let reg = regions[mc.region_idx as int];
            spec_mem_bytes_readable(rel.mem_readable, ea, n)
                && (spec_region_is_writable(reg.kind) ==> spec_mem_bytes_writable(rel.mem_writable, ea, n))
                && (!reg.is_sink && (forall|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env), spec_region_len(nodes, regions[r], env), ea) ==> !regions[r].is_sink) ==> true)
        }),
{
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
    let ri = mc.region_idx as int;
    let reg = regions[ri];
    let rbase = spec_region_base(nodes, reg, env);
    let rlen = spec_region_len(nodes, reg, env);
    assert forall|k: int| 0 <= k < n implies #[trigger] rel.mem_readable[(ea as int + k) as u64] by {
        let a = (ea as int + k) as u64;
        lemma_all_u64_set_contains(a);
        assert(spec_region_contains(rbase, rlen, a));
        assert(spec_region_addr_readable(nodes, regions, env, a));
    };
    if spec_region_is_writable(reg.kind) {
        assert forall|k: int| 0 <= k < n implies #[trigger] rel.mem_writable[(ea as int + k) as u64] by {
            let a = (ea as int + k) as u64;
            lemma_all_u64_set_contains(a);
            assert(spec_region_contains(rbase, rlen, a));
            assert(spec_region_addr_writable(nodes, regions, env, a));
        };
    }
}

/// Under `spec_regions_env_valid`, a non-sink writable region cannot contain any sink byte.
pub proof fn lemma_mem_access_valid_n_no_sink(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    n: nat,
    mc: MemAccessCert,
    env: PubEnv,
    rel: SpecRelState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        (mc.region_idx as int) < regions.len(),
        !regions[mc.region_idx as int].is_sink,
        spec_mem_access_valid_n(nodes, regions, n as int, mc, env),
        rel.mem_sink == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes, regions, env, a)),
    ensures
        spec_mem_bytes_no_sink(rel.mem_sink, spec_eval_node(nodes, mc.addr_node as nat, env), n),
{
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
    let ri = mc.region_idx as int;
    let reg = regions[ri];
    let rbase = spec_region_base(nodes, reg, env);
    let rlen = spec_region_len(nodes, reg, env);
    assert forall|k: int| 0 <= k < n implies !(#[trigger] rel.mem_sink[(ea as int + k) as u64]) by {
        let a = (ea as int + k) as u64;
        lemma_all_u64_set_contains(a);
        assert(spec_region_contains(rbase, rlen, a));
        if spec_region_addr_sink(nodes, regions, env, a) {
            let sr = choose|sr: int| 0 <= sr < regions.len()
                && (#[trigger] regions[sr]).is_sink
                && spec_region_contains(spec_region_base(nodes, regions[sr], env), spec_region_len(nodes, regions[sr], env), a);
            if sr == ri {
                assert(false);
            } else {
                assert(spec_region_wf(regions[sr], nodes.len() as int));
                assert(regions[sr].kind == RegionKind::BufferRw);
                assert(!spec_regions_may_overlap(reg.kind, regions[sr].kind));
                assert(false);
            }
        }
    };
}

/// Every `AbsByte` in `ymm[0..512]` only references variable indices `< bound`.
pub open spec fn spec_abs_ymm_var_bounds_ok(nodes: Seq<SymNode>, ymm: Seq<AbsByte>, bound: u16) -> bool {
    ymm.len() == 512
        && (forall|i: int| 0 <= i < 512 ==> #[trigger] crate::symbolic::edge::spec_abs_byte_var_bound_ok(nodes, ymm[i], bound))
}

pub fn check_abs_ymm_var_bounds_exec(
    nodes: &[SymNode],
    ymm: &SymYmmState,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound: u16,
) -> (ok: bool)
    requires
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_abs_ymm_wf(ymm.bytes@, nodes@.len() as int),
    ensures
        ok == spec_abs_ymm_var_bounds_ok(nodes@, ymm.bytes@, bound),
{
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            nodes@.len() <= MAX_BLOCK_NODES,
            forall|k: int| 0 <= k < nodes@.len() ==> #[trigger] var_bounds@[k] == spec_node_var_bound(nodes@, k as nat),
            spec_abs_ymm_wf(ymm.bytes@, nodes@.len() as int),
            forall|k: int| 0 <= k < i ==> #[trigger] crate::symbolic::edge::spec_abs_byte_var_bound_ok(nodes@, ymm.bytes@[k], bound),
        decreases 512 - i,
    {
        let ok = match ymm.bytes[i] {
            AbsByte::PubExpr { node, .. } => {
                proof { assert(spec_abs_byte_wf(ymm.bytes@[i as int], nodes@.len() as int)); }
                var_bounds[node as usize] <= bound
            }
            _ => true,
        };
        if !ok {
            proof { assert(!crate::symbolic::edge::spec_abs_byte_var_bound_ok(nodes@, ymm.bytes@[i as int], bound)); }
            return false;
        }
        i += 1;
    }
    true
}

pub proof fn lemma_instantiate_byte_var_bound(
    nodes: Seq<SymNode>,
    num_vars: int,
    ab: AbsByte,
    bound: u16,
    e1: PubEnv,
    e2: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_abs_byte_wf(ab, nodes.len() as int),
        crate::symbolic::edge::spec_abs_byte_var_bound_ok(nodes, ab, bound),
        e1.vars.len() >= (bound as nat),
        e2.vars.len() >= (bound as nat),
        forall|v: int| 0 <= v < (bound as int) ==> #[trigger] e1.vars[v] == e2.vars[v],
        e1.pub_mem == e2.pub_mem,
    ensures
        spec_instantiate_byte(nodes, ab, e1) == spec_instantiate_byte(nodes, ab, e2),
{
    if let AbsByte::PubExpr { node, .. } = ab {
        lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound as nat, e1, e2);
    }
}

pub proof fn lemma_instantiate_ymm_var_bound(
    nodes: Seq<SymNode>,
    num_vars: int,
    ymm: Seq<AbsByte>,
    bound: u16,
    e1: PubEnv,
    e2: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_abs_ymm_wf(ymm, nodes.len() as int),
        spec_abs_ymm_var_bounds_ok(nodes, ymm, bound),
        e1.vars.len() >= (bound as nat),
        e2.vars.len() >= (bound as nat),
        forall|v: int| 0 <= v < (bound as int) ==> #[trigger] e1.vars[v] == e2.vars[v],
        e1.pub_mem == e2.pub_mem,
    ensures
        spec_instantiate_ymm(nodes, ymm, e1) == spec_instantiate_ymm(nodes, ymm, e2),
{
    assert forall|i: int| 0 <= i < 512 implies
        spec_instantiate_byte(nodes, ymm[i], e1) == spec_instantiate_byte(nodes, ymm[i], e2)
    by {
        lemma_instantiate_byte_var_bound(nodes, num_vars, ymm[i], bound, e1, e2);
    };
    assert(spec_instantiate_ymm(nodes, ymm, e1) =~= spec_instantiate_ymm(nodes, ymm, e2));
}

proof fn lemma_scan_region_byte_eq_of_one_byte_eq(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    e1: PubEnv,
    e2: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        idx <= regions.len(),
        forall|r: int| (idx as int) <= r < regions.len() ==>
            spec_region_base(nodes, #[trigger] regions[r], e1) == spec_region_base(nodes, regions[r], e2)
            && spec_region_len(nodes, regions[r], e1) == spec_region_len(nodes, regions[r], e2)
            && spec_region_one_byte(nodes, regions[r], r as u8, ovs, e1, a)
                == spec_region_one_byte(nodes, regions[r], r as u8, ovs, e2, a),
    ensures
        spec_scan_region_byte(nodes, regions, ovs, e1, a, idx)
            == spec_scan_region_byte(nodes, regions, ovs, e2, a, idx),
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        let r = idx as int;
        assert(spec_region_base(nodes, regions[r], e1) == spec_region_base(nodes, regions[r], e2));
        assert(spec_region_len(nodes, regions[r], e1) == spec_region_len(nodes, regions[r], e2));
        if !spec_region_contains(spec_region_base(nodes, regions[r], e1), spec_region_len(nodes, regions[r], e1), a) {
            lemma_scan_region_byte_eq_of_one_byte_eq(nodes, regions, ovs, e1, e2, a, idx + 1);
        }
    }
}

pub proof fn lemma_instantiate_rel_with_ymm_var_bound(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    core: SymCoreState,
    ymm: Seq<AbsByte>,
    ovs: Seq<TrackedMemByte>,
    bound: u16,
    e1: PubEnv,
    e2: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_abs_regs_wf(core.regs@, nodes.len() as int),
        spec_sym_flags_wf(core.flags, nodes.len() as int),
        spec_abs_ymm_wf(ymm, nodes.len() as int),
        spec_overrides_wf(ovs, regions.len() as int, nodes.len() as int),
        crate::symbolic::edge::spec_state_var_bounds_ok(nodes, regions, core, ovs, bound),
        spec_abs_ymm_var_bounds_ok(nodes, ymm, bound),
        e1.vars.len() >= (bound as nat),
        e2.vars.len() >= (bound as nat),
        forall|v: int| 0 <= v < (bound as int) ==> #[trigger] e1.vars[v] == e2.vars[v],
        e1.pub_mem == e2.pub_mem,
        e1.rw_pub_mem == e2.rw_pub_mem,
    ensures
        spec_instantiate_rel_with_ymm(nodes, regions, core.regs@, ymm, core.flags, core.rip, ovs, e1)
            == spec_instantiate_rel_with_ymm(nodes, regions, core.regs@, ymm, core.flags, core.rip, ovs, e2),
{
    let r1 = spec_instantiate_rel_with_ymm(nodes, regions, core.regs@, ymm, core.flags, core.rip, ovs, e1);
    let r2 = spec_instantiate_rel_with_ymm(nodes, regions, core.regs@, ymm, core.flags, core.rip, ovs, e2);
    lemma_instantiate_ymm_var_bound(nodes, num_vars, ymm, bound, e1, e2);
    assert(r1.regs =~= r2.regs) by {
        assert forall|i: int| 0 <= i < 128 implies
            spec_instantiate_byte(nodes, core.regs@[i], e1) == spec_instantiate_byte(nodes, core.regs@[i], e2)
        by {
            lemma_instantiate_byte_var_bound(nodes, num_vars, core.regs@[i], bound, e1, e2);
        };
    };
    assert(r1.flags == r2.flags && r1.if_flag == r2.if_flag) by {
        if let AbsFlag::Sym(n) = core.flags.cf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
        if let AbsFlag::Sym(n) = core.flags.pf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
        if let AbsFlag::Sym(n) = core.flags.af { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
        if let AbsFlag::Sym(n) = core.flags.zf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
        if let AbsFlag::Sym(n) = core.flags.sf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
        if let AbsFlag::Sym(n) = core.flags.of { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
        if let AbsFlag::Sym(n) = core.flags.df { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
        if let AbsFlag::Sym(n) = core.flags.if_flag { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, e1, e2); }
    };
    assert forall|a: u64| spec_all_u64_set().contains(a) implies
        r1.mem_readable[a] == r2.mem_readable[a]
        && r1.mem_writable[a] == r2.mem_writable[a]
        && r1.mem_sink[a] == r2.mem_sink[a]
        && r1.mem_dma[a] == r2.mem_dma[a]
        && r1.mem[a] == r2.mem[a]
    by {
        lemma_all_u64_set_contains(a);
        assert forall|r: int| 0 <= r < regions.len() implies
            spec_region_base(nodes, #[trigger] regions[r], e1) == spec_region_base(nodes, regions[r], e2)
            && spec_region_len(nodes, regions[r], e1) == spec_region_len(nodes, regions[r], e2)
        by {
            assert(spec_region_wf(regions[r], nodes.len() as int));
            lemma_eval_node_var_bound(nodes, num_vars, regions[r].base_node as nat, bound as nat, e1, e2);
            lemma_eval_node_var_bound(nodes, num_vars, regions[r].len_node as nat, bound as nat, e1, e2);
        };
        assert forall|r: int| 0 <= r < regions.len() implies
            spec_region_one_byte(nodes, #[trigger] regions[r], r as u8, ovs, e1, a)
                == spec_region_one_byte(nodes, regions[r], r as u8, ovs, e2, a)
        by {
            assert(spec_region_wf(regions[r], nodes.len() as int));
            lemma_eval_node_var_bound(nodes, num_vars, regions[r].base_node as nat, bound as nat, e1, e2);
            lemma_eval_node_var_bound(nodes, num_vars, regions[r].len_node as nat, bound as nat, e1, e2);
            match regions[r].kind {
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_var_bound(nodes, num_vars, ret_node as nat, bound as nat, e1, e2);
                }
                _ => {
                    let base = spec_region_base(nodes, regions[r], e1);
                    let off = (a as int) - (base as int);
                    lemma_lookup_override_opt_in_seq(ovs, r as u8, off);
                    if let Some(ov_v) = spec_lookup_override_opt(ovs, r as u8, off) {
                        let k = choose|k: int| 0 <= k < ovs.len()
                            && (#[trigger] ovs[k]).region_idx == (r as u8)
                            && (ovs[k].off as int) == off
                            && ovs[k].val == ov_v;
                        assert(spec_override_wf(ovs[k], regions.len() as int, nodes.len() as int));
                        lemma_instantiate_byte_var_bound(nodes, num_vars, ov_v, bound, e1, e2);
                    }
                }
            }
        };
        lemma_scan_region_byte_eq_of_one_byte_eq(nodes, regions, ovs, e1, e2, a, 0);
    };
    assert(r1.mem_readable =~= r2.mem_readable) by {
        assert forall|a: u64| r1.mem_readable.dom().contains(a) implies r1.mem_readable[a] == r2.mem_readable[a] by {
            lemma_all_u64_set_contains(a);
        };
    };
    assert(r1.mem_writable =~= r2.mem_writable) by {
        assert forall|a: u64| r1.mem_writable.dom().contains(a) implies r1.mem_writable[a] == r2.mem_writable[a] by {
            lemma_all_u64_set_contains(a);
        };
    };
    assert(r1.mem_sink =~= r2.mem_sink) by {
        assert forall|a: u64| r1.mem_sink.dom().contains(a) implies r1.mem_sink[a] == r2.mem_sink[a] by {
            lemma_all_u64_set_contains(a);
        };
    };
    assert(r1.mem_dma =~= r2.mem_dma) by {
        assert forall|a: u64| r1.mem_dma.dom().contains(a) implies r1.mem_dma[a] == r2.mem_dma[a] by {
            lemma_all_u64_set_contains(a);
        };
    };
    assert(r1.mem =~= r2.mem) by {
        assert forall|a: u64| r1.mem.dom().contains(a) implies r1.mem[a] == r2.mem[a] by {
            lemma_all_u64_set_contains(a);
        };
    };
}

/// Relational soundness postcondition for a single symbolic SIMD step inside a `uses_simd == true` leaf.
pub open spec fn spec_step_sym_simd_sound_at(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_core: SymCoreState,
    old_ymm: SymYmmState,
    old_ovs: Seq<TrackedMemByte>,
    old_cur_var: u16,
    new_core: SymCoreState,
    new_ymm: SymYmmState,
    new_ovs: Seq<TrackedMemByte>,
    new_cur_var: u16,
    si: SimdInst,
    inst_len: u64,
    env: PubEnv,
) -> bool {
    let rel_pre = spec_instantiate_rel_with_ymm(
        nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, old_ovs, env,
    );
    exists|post_env: PubEnv|
        post_env.vars.len() >= (new_cur_var as nat)
        && post_env.pub_mem == env.pub_mem
        && (forall|v: int| 0 <= v < (old_cur_var as int) && v < env.vars.len() ==> post_env.vars[v] == env.vars[v])
        && spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).is_some()
        && rel_subsumes(
            spec_instantiate_rel_with_ymm(
                nodes, regions, new_core.regs@, new_ymm.bytes@, new_core.flags, new_core.rip, new_ovs, post_env,
            ),
            spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap(),
        )
}

/// Helper: if `arr` is `spec_fresh_pub_vec_bound` at `start` and `target` is all-public on `0..n`
/// and `Public(0u8)` on `n..32`, extends `env` so `arr` subsumes `target` byte-for-byte.
pub proof fn lemma_fresh_pub_vec_subsumes_target(
    nodes: Seq<SymNode>,
    arr: Seq<AbsByte>,
    target: Seq<SecByte>,
    env: PubEnv,
    start: int,
    n: int,
) -> (post_env: PubEnv)
    requires
        0 <= start,
        1 <= n <= 32,
        start + (n + 7) / 8 <= u16::MAX as int,
        target.len() == 32,
        spec_fresh_pub_vec_bound(nodes, arr, start, n),
        forall|i: int| 0 <= i < n ==> #[trigger] target[i] is Public,
        forall|i: int| n <= i < 32 ==> #[trigger] target[i] == SecByte::Public(0u8),
    ensures
        post_env.vars.len() >= (start + (n + 7) / 8) as nat,
        post_env.pub_mem == env.pub_mem,
        post_env.rw_pub_mem == env.rw_pub_mem,
        forall|v: int| 0 <= v < start && v < env.vars.len() ==> post_env.vars[v] == env.vars[v],
        forall|i: int| 0 <= i < 32 ==> sec_byte_subsumes(
            #[trigger] spec_instantiate_byte(nodes, arr[i], post_env),
            target[i],
        ),
{
    let bs = Seq::new(n as nat, |i: int| match target[i] { SecByte::Public(v) => v, _ => 0u8 });
    let post_env = spec_extend_vars_with_vec(env, start, n, bs);
    lemma_extend_vars_with_vec_matches(nodes, arr, env, start, n, bs);
    post_env
}

proof fn lemma_all_pub_32_of_abs(
    nodes: Seq<SymNode>,
    arr: Seq<AbsByte>,
    env: PubEnv,
    n: int,
)
    requires
        arr.len() == 32,
        n == 16 || n == 32,
        forall|i: int| 0 <= i < n ==> #[trigger] spec_abs_byte_is_pub(arr[i]),
    ensures
        spec_all_pub_32(Seq::new(32, |i: int| spec_instantiate_byte(nodes, arr[i], env)), n).is_some(),
{
    let s = Seq::new(32, |i: int| spec_instantiate_byte(nodes, arr[i], env));
    assert forall|i: int| 0 <= i < n implies (#[trigger] s[i]) is Public by {
        assert(spec_abs_byte_is_pub(arr[i]));
    };
}

proof fn lemma_write_ymm_subsumes(
    nodes: Seq<SymNode>,
    old_ymm: Seq<AbsByte>,
    new_ymm: Seq<AbsByte>,
    val: Seq<AbsByte>,
    old_ry: Seq<SecByte>,
    val_ry: Seq<SecByte>,
    dst: u8,
    e_old: PubEnv,
    e_new: PubEnv,
)
    requires
        dst < 16u8,
        old_ymm.len() == 512,
        new_ymm.len() == 512,
        val.len() == 32,
        old_ry.len() == 512,
        val_ry.len() == 32,
        forall|i: int| 0 <= i < 512 ==> #[trigger] new_ymm[i] == (
            if (dst as int) * 32 <= i && i < (dst as int) * 32 + 32 {
                val[i - (dst as int) * 32]
            } else {
                old_ymm[i]
            }
        ),
        forall|i: int| 0 <= i < 512 ==> spec_instantiate_byte(nodes, #[trigger] old_ymm[i], e_new)
            == spec_instantiate_byte(nodes, old_ymm[i], e_old),
        forall|i: int| 0 <= i < 512 ==> sec_byte_subsumes(
            spec_instantiate_byte(nodes, #[trigger] old_ymm[i], e_old),
            old_ry[i],
        ),
        forall|k: int| 0 <= k < 32 ==> sec_byte_subsumes(
            spec_instantiate_byte(nodes, #[trigger] val[k], e_new),
            val_ry[k],
        ),
    ensures
        ({
            let gy = spec_instantiate_ymm(nodes, new_ymm, e_new);
            let sy = spec_write_ymm_rel(old_ry, dst, val_ry);
            gy.len() == 512 && sy.len() == 512
                && (forall|i: int| 0 <= i < 512 ==> sec_byte_subsumes(#[trigger] gy[i], sy[i]))
        }),
{
    let gy = spec_instantiate_ymm(nodes, new_ymm, e_new);
    let sy = spec_write_ymm_rel(old_ry, dst, val_ry);
    assert forall|i: int| 0 <= i < 512 implies sec_byte_subsumes(#[trigger] gy[i], sy[i]) by {
        if (dst as int) * 32 <= i && i < (dst as int) * 32 + 32 {
            let k = i - (dst as int) * 32;
            assert(new_ymm[i] == val[k]);
            assert(sy[i] == val_ry[k]);
        } else {
            assert(new_ymm[i] == old_ymm[i]);
            assert(sy[i] == old_ry[i]);
        }
    };
}

proof fn lemma_rel_subsumes_ymm_only(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_core: SymCoreState,
    old_ymm: SymYmmState,
    new_core: SymCoreState,
    new_ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    si: SimdInst,
    inst_len: u64,
    e_old: PubEnv,
    e_new: PubEnv,
)
    requires
        new_core.regs == old_core.regs,
        new_core.flags == old_core.flags,
        new_core.rip == old_core.rip.wrapping_add(inst_len),
        spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, e_new)
            == spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, e_old),
        ({
            let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, e_old);
            match spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre) {
                None => false,
                Some(rel_post) =>
                    rel_post.regs == rel_pre.regs
                    && rel_post.flags == rel_pre.flags
                    && rel_post.if_flag == rel_pre.if_flag
                    && rel_post.rip == old_core.rip.wrapping_add(inst_len)
                    && rel_post.irq_handler_rip == rel_pre.irq_handler_rip
                    && rel_post.mem_readable == rel_pre.mem_readable
                    && rel_post.mem_writable == rel_pre.mem_writable
                    && rel_post.mem_sink == rel_pre.mem_sink
                    && rel_post.mem_dma == rel_pre.mem_dma
                    && rel_post.mem == rel_pre.mem
                    && rel_post.ymm.is_some()
                    && rel_post.ymm.unwrap().len() == 512
                    && (forall|i: int| 0 <= i < 512 ==> sec_byte_subsumes(
                        #[trigger] spec_instantiate_byte(nodes, new_ymm.bytes@[i], e_new),
                        rel_post.ymm.unwrap()[i],
                    )),
            }
        }),
    ensures
        ({
            let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, e_old);
            spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).is_some()
                && rel_subsumes(
                    spec_instantiate_rel_with_ymm(nodes, regions, new_core.regs@, new_ymm.bytes@, new_core.flags, new_core.rip, ovs, e_new),
                    spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap(),
                )
        }),
{
    let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, e_old);
    let gen_rel = spec_instantiate_rel_with_ymm(nodes, regions, new_core.regs@, new_ymm.bytes@, new_core.flags, new_core.rip, ovs, e_new);
    let rel_post = spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap();
    assert forall|i: int| 0 <= i < 128 implies sec_byte_subsumes(#[trigger] gen_rel.regs[i], rel_post.regs[i]) by {};
    assert forall|a: u64| #[trigger] rel_post.mem_readable[a] implies sec_byte_subsumes(gen_rel.mem[a], rel_post.mem[a]) by {
        lemma_all_u64_set_contains(a);
    };
    let gy = gen_rel.ymm.unwrap();
    let sy = rel_post.ymm.unwrap();
    assert forall|i: int| 0 <= i < 512 implies sec_byte_subsumes(#[trigger] gy[i], sy[i]) by {};
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_reg_move_sound_vzeroupper(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    old_core: SymCoreState,
    old_ymm: SymYmmState,
    new_core: SymCoreState,
    new_ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    start_var: u16,
    inst_len: u64,
)
    requires
        new_core.regs == old_core.regs,
        new_core.flags == old_core.flags,
        new_core.rip == old_core.rip.wrapping_add(inst_len),
        forall|k: int| 0 <= k < 512 ==> #[trigger] new_ymm.bytes@[k] == (
            if (k % 32) >= 16 { AbsByte::Const(0u8) } else { old_ymm.bytes@[k] }
        ),
    ensures
        forall|env: PubEnv|
            env.vars.len() >= (start_var as nat) ==>
            #[trigger] spec_step_sym_simd_sound_at(
                nodes, regions, old_core, old_ymm, ovs, start_var,
                new_core, new_ymm, ovs, start_var, SimdInst::Vzeroupper, inst_len, env,
            ),
{
    assert forall|env: PubEnv|
        env.vars.len() >= (start_var as nat) implies
        #[trigger] spec_step_sym_simd_sound_at(
            nodes, regions, old_core, old_ymm, ovs, start_var,
            new_core, new_ymm, ovs, start_var, SimdInst::Vzeroupper, inst_len, env,
        )
    by {
        reveal(spec_step_inst_ct);
        reveal(spec_step_simd_ct);
        let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
        let rel_post = spec_step_inst_ct(X86Inst::Simd(SimdInst::Vzeroupper), inst_len, rel_pre).unwrap();
        let sy = rel_post.ymm.unwrap();
        assert forall|k: int| 0 <= k < 512 implies sec_byte_subsumes(
            #[trigger] spec_instantiate_byte(nodes, new_ymm.bytes@[k], env), sy[k]
        ) by {};
        lemma_rel_subsumes_ymm_only(nodes, regions, old_core, old_ymm, new_core, new_ymm, ovs, SimdInst::Vzeroupper, inst_len, env, env);
        assert(env.vars.len() >= (start_var as nat));
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_reg_move_sound_vzeroall(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_core: SymCoreState,
    old_ymm: SymYmmState,
    new_core: SymCoreState,
    new_ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    start_var: u16,
    inst_len: u64,
)
    requires
        new_core.regs == old_core.regs,
        new_core.flags == old_core.flags,
        new_core.rip == old_core.rip.wrapping_add(inst_len),
        forall|k: int| 0 <= k < 512 ==> #[trigger] new_ymm.bytes@[k] == AbsByte::Const(0u8),
    ensures
        forall|env: PubEnv|
            env.vars.len() >= (start_var as nat) ==>
            #[trigger] spec_step_sym_simd_sound_at(
                nodes, regions, old_core, old_ymm, ovs, start_var,
                new_core, new_ymm, ovs, start_var, SimdInst::Vzeroall, inst_len, env,
            ),
{
    assert forall|env: PubEnv|
        env.vars.len() >= (start_var as nat) implies
        #[trigger] spec_step_sym_simd_sound_at(
            nodes, regions, old_core, old_ymm, ovs, start_var,
            new_core, new_ymm, ovs, start_var, SimdInst::Vzeroall, inst_len, env,
        )
    by {
        reveal(spec_step_inst_ct);
        reveal(spec_step_simd_ct);
        let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
        let rel_post = spec_step_inst_ct(X86Inst::Simd(SimdInst::Vzeroall), inst_len, rel_pre).unwrap();
        let sy = rel_post.ymm.unwrap();
        assert forall|k: int| 0 <= k < 512 implies sec_byte_subsumes(
            #[trigger] spec_instantiate_byte(nodes, new_ymm.bytes@[k], env), sy[k]
        ) by {};
        lemma_rel_subsumes_ymm_only(nodes, regions, old_core, old_ymm, new_core, new_ymm, ovs, SimdInst::Vzeroall, inst_len, env, env);
        assert(env.vars.len() >= (start_var as nat));
    };
}

/// Proves `spec_step_sym_simd_sound_at` for any pure-memory-write SIMD instruction
/// (`VmovdquStore`, `VmovdqaStore`, `VmovdFromXmm(Mem)`, `VmovqFromXmm(Mem)`, `Vextracti128(Mem)`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_rel_subsumes_mem_write_only(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    old_core: SymCoreState,
    old_ymm: SymYmmState,
    old_ovs: Seq<TrackedMemByte>,
    new_core: SymCoreState,
    new_ovs: Seq<TrackedMemByte>,
    start_var: u16,
    val: Seq<AbsByte>,
    n: nat,
    mc: MemAccessCert,
    si: SimdInst,
    inst_len: u64,
    env: PubEnv,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        (mc.region_idx as int) < regions.len(),
        spec_mem_access_valid_n(nodes, regions, n as int, mc, env),
        env.vars.len() >= (start_var as nat),
        new_core.regs == old_core.regs,
        new_core.flags == old_core.flags,
        new_core.rip == old_core.rip.wrapping_add(inst_len),
        val.len() == 32,
        ({
            let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
            let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes, regions, old_ovs, env, a, 0));
            let m_post = Map::new(spec_all_u64_set(), |a: u64|
                if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                    spec_instantiate_byte(nodes, val[(a as int) - (ea as int)], env)
                } else {
                    m_pre[a]
                });
            let env_post = spec_sync_rw_pub_mem(env, m_post);
            let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, old_ovs, env);
            (forall|a: u64| #[trigger] spec_region_addr_readable(nodes, regions, env, a) ==>
                sec_byte_subsumes(spec_scan_region_byte(nodes, regions, new_ovs, env_post, a, 0), m_post[a]))
            && (match spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre) {
                None => false,
                Some(rel_post) =>
                    rel_post.regs == rel_pre.regs
                    && rel_post.ymm == rel_pre.ymm
                    && rel_post.flags == rel_pre.flags
                    && rel_post.if_flag == rel_pre.if_flag
                    && rel_post.rip == old_core.rip.wrapping_add(inst_len)
                    && rel_post.irq_handler_rip == rel_pre.irq_handler_rip
                    && rel_post.mem_readable == rel_pre.mem_readable
                    && rel_post.mem_writable == rel_pre.mem_writable
                    && rel_post.mem_sink == rel_pre.mem_sink
                    && rel_post.mem_dma == rel_pre.mem_dma
                    && rel_post.mem =~= m_post,
            })
        }),
    ensures
        spec_step_sym_simd_sound_at(
            nodes, regions, old_core, old_ymm, old_ovs, start_var,
            new_core, old_ymm, new_ovs, start_var, si, inst_len, env,
        ),
{
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
    let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes, regions, old_ovs, env, a, 0));
    let m_post = Map::new(spec_all_u64_set(), |a: u64|
        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
            spec_instantiate_byte(nodes, val[(a as int) - (ea as int)], env)
        } else {
            m_pre[a]
        });
    let env_post = spec_sync_rw_pub_mem(env, m_post);
    let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, old_ovs, env);
    let rel_post = spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap();
    let gen_rel = spec_instantiate_rel_with_ymm(nodes, regions, new_core.regs@, old_ymm.bytes@, new_core.flags, new_core.rip, new_ovs, env_post);
    assert(env_post.vars == env.vars && env_post.pub_mem == env.pub_mem);
    assert forall|r: int| 0 <= r < regions.len() implies
        spec_region_base(nodes, #[trigger] regions[r], env_post) == spec_region_base(nodes, regions[r], env)
        && spec_region_len(nodes, regions[r], env_post) == spec_region_len(nodes, regions[r], env)
    by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_post, env);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_post, env);
    };
    assert(gen_rel.regs =~= rel_pre.regs) by {
        assert forall|i: int| 0 <= i < 128 implies spec_instantiate_byte(nodes, old_core.regs@[i], env_post) == rel_pre.regs[i] by {
            if let AbsByte::PubExpr { node, .. } = old_core.regs@[i] { lemma_eval_node_same_sym(nodes, node as nat, env_post, env); }
        };
    };
    assert(gen_rel.ymm.unwrap() =~= rel_pre.ymm.unwrap()) by {
        assert forall|i: int| 0 <= i < 512 implies spec_instantiate_byte(nodes, old_ymm.bytes@[i], env_post) == rel_pre.ymm.unwrap()[i] by {
            if let AbsByte::PubExpr { node, .. } = old_ymm.bytes@[i] { lemma_eval_node_same_sym(nodes, node as nat, env_post, env); }
        };
    };
    assert(gen_rel.flags == rel_pre.flags && gen_rel.if_flag == rel_pre.if_flag) by {
        if let AbsFlag::Sym(nd) = old_core.flags.cf { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
        if let AbsFlag::Sym(nd) = old_core.flags.pf { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
        if let AbsFlag::Sym(nd) = old_core.flags.af { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
        if let AbsFlag::Sym(nd) = old_core.flags.zf { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
        if let AbsFlag::Sym(nd) = old_core.flags.sf { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
        if let AbsFlag::Sym(nd) = old_core.flags.of { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
        if let AbsFlag::Sym(nd) = old_core.flags.df { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
        if let AbsFlag::Sym(nd) = old_core.flags.if_flag { lemma_eval_node_same_sym(nodes, nd as nat, env_post, env); }
    };
    assert(gen_rel.mem_readable =~= rel_post.mem_readable) by { assert forall|a: u64| gen_rel.mem_readable.dom().contains(a) implies gen_rel.mem_readable[a] == rel_post.mem_readable[a] by { lemma_all_u64_set_contains(a); }; };
    assert(gen_rel.mem_writable =~= rel_post.mem_writable) by { assert forall|a: u64| gen_rel.mem_writable.dom().contains(a) implies gen_rel.mem_writable[a] == rel_post.mem_writable[a] by { lemma_all_u64_set_contains(a); }; };
    assert(gen_rel.mem_sink =~= rel_post.mem_sink) by { assert forall|a: u64| gen_rel.mem_sink.dom().contains(a) implies gen_rel.mem_sink[a] == rel_post.mem_sink[a] by { lemma_all_u64_set_contains(a); }; };
    assert(gen_rel.mem_dma =~= rel_post.mem_dma) by { assert forall|a: u64| gen_rel.mem_dma.dom().contains(a) implies gen_rel.mem_dma[a] == rel_post.mem_dma[a] by { lemma_all_u64_set_contains(a); }; };
    assert forall|a: u64| #[trigger] rel_post.mem_readable[a] implies sec_byte_subsumes(gen_rel.mem[a], rel_post.mem[a]) by {
        lemma_all_u64_set_contains(a);
        assert(spec_region_addr_readable(nodes, regions, env, a));
        assert(sec_byte_subsumes(spec_scan_region_byte(nodes, regions, new_ovs, env_post, a, 0), m_post[a]));
    };
    assert(rel_subsumes(gen_rel, rel_post));
}

/// Verified symbolic step for all 5 memory-writing SIMD ops (`VmovdquStore`, `VmovdqaStore`,
/// `VmovdFromXmm(Mem)`, `VmovqFromXmm(Mem)`, `Vextracti128(Mem)`), proving `spec_step_sym_simd_sound_at`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
fn step_sym_simd_mem_store_ops(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &SymYmmState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        matches!(
            si,
            SimdInst::VmovdquStore { .. }
                | SimdInst::VmovdqaStore { .. }
                | SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. }
                | SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. }
                | SimdInst::Vextracti128 { dst_is_mem: true, .. }
        ),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(ymm.bytes@, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).regs == old(core).regs
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && spec_simd_store_mem_ok(nodes@, regions@, bctx.region_invs@, steps@, rdata_base, rdata@, *old(core), si, inst_len, *hint)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (cur_var as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), cur_var,
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, ymm.bytes@, cur_var)
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *ymm, old(overrides)@.subrange(0, *old(ov_len) as int),
                    cur_var, *final(core), *ymm, final(overrides)@.subrange(0, *final(ov_len) as int),
                    cur_var, si, inst_len, env,
                ))
        ),
{
    let ghost old_core = *core;
    let ghost old_ovs = overrides@.subrange(0, *ov_len as int);
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(mc) = hint.mem_dst else { return false; };
    let (addr, src, n, check_align, off_byte): (MemAddr, u8, u64, bool, usize) = match si {
        SimdInst::VmovdquStore { is_256, dst, src } => (dst, src, if is_256 { 32 } else { 16 }, false, 0),
        SimdInst::VmovdqaStore { is_256, dst, src } => (dst, src, if is_256 { 32 } else { 16 }, true, 0),
        SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(a), src } => (a, src, 4, false, 0),
        SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(a), src } => (a, src, 8, false, 0),
        SimdInst::Vextracti128 { dst_is_mem: true, dst_mem, src, imm, .. } => (dst_mem, src, 16, false, if (imm & 1u8) != 0u8 { 16 } else { 0 }),
        _ => return false,
    };
    if src >= 16 { return false; }
    if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, addr, fallthrough, &mc) {
        return false;
    }
    if check_align && !check_node_aligned_exec(nodes, num_vars, steps, mc.addr_node, n, 8) {
        return false;
    }
    if !check_vec_mem_writable_no_sink(nodes, num_vars, regions, rdata_base, rdata, steps, n, &mc) {
        return false;
    }
    let y = read_sym_ymm_reg(ymm, src);
    let mut val = [AbsByte::Const(0u8); 32];
    let mut i: usize = 0;
    while i < (n as usize)
        invariant
            i <= (n as usize),
            (n as usize) <= 32,
            off_byte == 0 || (off_byte == 16 && n == 16),
            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(y@[k], nodes@.len() as int),
            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(val@[k], nodes@.len() as int),
            forall|k: int| 0 <= k < (i as int) ==> val@[k] == y@[off_byte + k],
            forall|k: int| (i as int) <= k < 32 ==> val@[k] == AbsByte::Const(0u8),
        decreases (n as usize) - i,
    {
        val[i] = y[off_byte + i];
        i += 1;
    }
    if !write_vec_mem_abs(nodes, regions, bctx.region_invs, overrides, ov_len, n, &val, &mc, Ghost(rdata_base), Ghost(rdata@)) {
        return false;
    }
    core.rip = fallthrough;
    proof {
        let new_ovs = overrides@.subrange(0, *ov_len as int);
        assert forall|env: PubEnv|
            num_vars < 65535
            && env.vars.len() >= (cur_var as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
            && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, old_ovs, cur_var)
            && spec_abs_ymm_var_bounds_ok(nodes@, ymm.bytes@, cur_var)
            implies #[trigger] spec_step_sym_simd_sound_at(
                nodes@, regions@, old_core, *ymm, old_ovs, cur_var,
                *core, *ymm, new_ovs, cur_var, si, inst_len, env,
            )
        by {
            reveal(spec_step_inst_ct);
            reveal(spec_step_simd_ct);
            reveal(spec_write_mem_rel);
            let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, ymm.bytes@, old_core.flags, old_core.rip, old_ovs, env);
            let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
            assert(spec_eval_addr_ct(rel_pre, addr, fallthrough) == Some(ea));
            lemma_mem_access_valid_n_to_bytes(nodes@, regions@, n as nat, mc, env, rel_pre);
            lemma_mem_access_valid_n_no_sink(nodes@, regions@, rdata_base, rdata@, n as nat, mc, env, rel_pre);
            if check_align {
                assert((ea & ((n - 1u64) as u64)) == 0u64);
            }
            let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes@, regions@, old_ovs, env, a, 0));
            let m_post = Map::new(spec_all_u64_set(), |a: u64|
                if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                    spec_instantiate_byte(nodes@, val@[(a as int) - (ea as int)], env)
                } else {
                    m_pre[a]
                });
            let rel_post = spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap();
            assert(rel_post.mem =~= m_post) by {
                match si {
                    SimdInst::VmovdFromXmm { .. } => {
                        assert(n == 4u64 && spec_width_u8(Width::W32) == 4u8);
                        assert(spec_mem_range_ok(rel_pre.mem_writable, ea, Width::W32));
                        assert(spec_sink_bytes_public(rel_pre.mem_sink, ea, Width::W32, SecWord {
                            bytes: [
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 0],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 1],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 2],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 3],
                                SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8),
                            ],
                        }));
                    }
                    SimdInst::VmovqFromXmm { .. } => {
                        assert(n == 8u64 && spec_width_u8(Width::W64) == 8u8);
                        assert(spec_mem_range_ok(rel_pre.mem_writable, ea, Width::W64));
                        assert(spec_sink_bytes_public(rel_pre.mem_sink, ea, Width::W64, SecWord {
                            bytes: [
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 0],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 1],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 2],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 3],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 4],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 5],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 6],
                                rel_pre.ymm.unwrap()[(src as int) * 32 + 7],
                            ],
                        }));
                    }
                    _ => {}
                }
                assert forall|a: u64| spec_all_u64_set().contains(a) implies
                    rel_post.mem.dom().contains(a) && m_post.dom().contains(a) && rel_post.mem[a] == m_post[a]
                by {
                    lemma_all_u64_set_contains(a);
                    if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                        let k = (a as int) - (ea as int);
                        assert(val@[k] == ymm.bytes@[(src as int) * 32 + off_byte + k]);
                        assert(spec_instantiate_byte(nodes@, val@[k], env) == rel_pre.ymm.unwrap()[(src as int) * 32 + off_byte + k]);
                    }
                };
                assert(rel_post.mem.dom() =~= spec_all_u64_set()) by {
                    assert forall|a: u64| rel_post.mem.dom().contains(a) implies spec_all_u64_set().contains(a) by {
                        lemma_all_u64_set_contains(a);
                    };
                };
                assert(m_post.dom() =~= spec_all_u64_set());
            };
            lemma_rel_subsumes_mem_write_only(
                nodes@, regions@, rdata_base, rdata@,
                old_core, *ymm, old_ovs, *core, new_ovs, cur_var, val@, n as nat, mc, si, inst_len, env,
            );
        };
    }
    true
}

/// Proves `spec_step_sym_simd_sound_at` for `VmovdFromXmm(Reg)` / `VmovqFromXmm(Reg)`
/// (writes a GPR from `ymm[src]`, leaving `ymm` and memory untouched).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_rel_subsumes_gpr_write_only(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_core: SymCoreState,
    old_ymm: SymYmmState,
    new_core: SymCoreState,
    ovs: Seq<TrackedMemByte>,
    start_var: u16,
    dst: u8,
    w: Width,
    aw: AbsWord,
    si: SimdInst,
    inst_len: u64,
    env: PubEnv,
)
    requires
        dst < 16u8,
        env.vars.len() >= (start_var as nat),
        spec_instantiate_regs(nodes, new_core.regs@, env)
            == spec_write_reg_rel(spec_instantiate_regs(nodes, old_core.regs@, env), dst, w, true, spec_instantiate_word(nodes, aw, env)),
        new_core.flags == old_core.flags,
        new_core.rip == old_core.rip.wrapping_add(inst_len),
        ({
            let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
            match spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre) {
                None => false,
                Some(rel_post) =>
                    rel_post.regs == spec_write_reg_rel(rel_pre.regs, dst, w, true, spec_instantiate_word(nodes, aw, env))
                    && rel_post.ymm == rel_pre.ymm
                    && rel_post.flags == rel_pre.flags
                    && rel_post.if_flag == rel_pre.if_flag
                    && rel_post.rip == old_core.rip.wrapping_add(inst_len)
                    && rel_post.irq_handler_rip == rel_pre.irq_handler_rip
                    && rel_post.mem_readable == rel_pre.mem_readable
                    && rel_post.mem_writable == rel_pre.mem_writable
                    && rel_post.mem_sink == rel_pre.mem_sink
                    && rel_post.mem_dma == rel_pre.mem_dma
                    && rel_post.mem == rel_pre.mem,
            }
        }),
    ensures
        spec_step_sym_simd_sound_at(
            nodes, regions, old_core, old_ymm, ovs, start_var,
            new_core, old_ymm, ovs, start_var, si, inst_len, env,
        ),
{
    let rel_pre = spec_instantiate_rel_with_ymm(nodes, regions, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
    let gen_rel = spec_instantiate_rel_with_ymm(nodes, regions, new_core.regs@, old_ymm.bytes@, new_core.flags, new_core.rip, ovs, env);
    let rel_post = spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap();
    reveal(spec_write_reg_rel);
    assert forall|i: int| 0 <= i < 128 implies sec_byte_subsumes(#[trigger] gen_rel.regs[i], rel_post.regs[i]) by {};
    assert forall|a: u64| #[trigger] rel_post.mem_readable[a] implies sec_byte_subsumes(gen_rel.mem[a], rel_post.mem[a]) by {
        lemma_all_u64_set_contains(a);
    };
    let gy = gen_rel.ymm.unwrap();
    let sy = rel_post.ymm.unwrap();
    assert forall|i: int| 0 <= i < 512 implies sec_byte_subsumes(#[trigger] gy[i], sy[i]) by {};
}

pub open spec fn spec_read_vec_mem_post_env_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    out: Seq<AbsByte>,
    mc: MemAccessCert,
    n: int,
    start_var: u16,
    end_var: u16,
    env: PubEnv,
    pe: PubEnv,
) -> bool {
    pe.vars.len() >= (end_var as nat)
        && pe.pub_mem == env.pub_mem
        && pe.rw_pub_mem == env.rw_pub_mem
        && (forall|v: int| 0 <= v < (start_var as int) && v < env.vars.len() ==> pe.vars[v] == env.vars[v])
        && (forall|i: int| 0 <= i < 32 ==> sec_byte_subsumes(
            #[trigger] spec_instantiate_byte(nodes, out[i], pe),
            if i < n {
                spec_scan_region_byte(
                    nodes, regions, ovs, env,
                    ((spec_eval_node(nodes, mc.addr_node as nat, env) as int) + i) as u64, 0,
                )
            } else {
                SecByte::Public(0u8)
            },
        ))
}

#[verifier::rlimit(20)]
proof fn lemma_read_vec_mem_choose(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    out: Seq<AbsByte>,
    mc: MemAccessCert,
    n: int,
    start_var: u16,
    end_var: u16,
    env: PubEnv,
) -> (post_env: PubEnv)
    requires
        start_var <= end_var,
        env.vars.len() >= (start_var as nat),
        exists|pe: PubEnv| #[trigger] spec_read_vec_mem_post_env_ok(nodes, regions, ovs, out, mc, n, start_var, end_var, env, pe),
    ensures
        post_env.vars.len() >= (end_var as nat),
        post_env.vars.len() >= (start_var as nat),
        post_env.pub_mem == env.pub_mem,
        post_env.rw_pub_mem == env.rw_pub_mem,
        forall|v: int| 0 <= v < (start_var as int) && v < env.vars.len() ==> post_env.vars[v] == env.vars[v],
        forall|i: int| 0 <= i < 32 ==> sec_byte_subsumes(
            #[trigger] spec_instantiate_byte(nodes, out[i], post_env),
            if i < n {
                spec_scan_region_byte(
                    nodes, regions, ovs, env,
                    ((spec_eval_node(nodes, mc.addr_node as nat, env) as int) + i) as u64, 0,
                )
            } else {
                SecByte::Public(0u8)
            },
        ),
{
    choose|pe: PubEnv| #[trigger] spec_read_vec_mem_post_env_ok(nodes, regions, ovs, out, mc, n, start_var, end_var, env, pe)
}

/// Verified symbolic step for SIMD load/move/broadcast/extract ops (`VmovdquLoad`, `VmovdqaLoad`,
/// `VmovdToXmm`, `VmovqToXmm`, `VmovdFromXmm(Reg)`, `VmovqFromXmm(Reg)`, `Vpbroadcast`,
/// `Vbroadcasti128`, `Vextracti128(Reg)`), proving `spec_step_sym_simd_sound_at`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn step_sym_simd_mem_load_ops(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        matches!(
            si,
            SimdInst::VmovdquLoad { .. }
                | SimdInst::VmovdqaLoad { .. }
                | SimdInst::VmovdFromXmm { dst: RegOrMem::Reg(_), .. }
                | SimdInst::VmovqFromXmm { dst: RegOrMem::Reg(_), .. }
                | SimdInst::Vextracti128 { dst_is_mem: false, .. }
        ),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 4,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), overrides@.subrange(0, ov_len as int),
                    *old(cur_var), *final(core), *final(ymm), overrides@.subrange(0, ov_len as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_core = *core;
    let ghost old_ymm = *ymm;
    let ghost start_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdFromXmm { dst: RegOrMem::Reg(r), src } => {
            if src >= 16 || r >= 16 { return false; }
            let y = read_sym_ymm_reg(ymm, src);
            let aw = AbsWord { bytes: [y[0], y[1], y[2], y[3], AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0)] };
            write_reg_abs_exec(&mut core.regs, r, Width::W32, true, aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    lemma_rel_subsumes_gpr_write_only(nodes@, regions@, old_core, old_ymm, *core, ovs, start_var, r, Width::W32, aw, si, inst_len, env);
                };
            }
            true
        }
        SimdInst::VmovqFromXmm { dst: RegOrMem::Reg(r), src } => {
            if src >= 16 || r >= 16 { return false; }
            let y = read_sym_ymm_reg(ymm, src);
            let aw = AbsWord { bytes: [y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7]] };
            write_reg_abs_exec(&mut core.regs, r, Width::W64, true, aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    lemma_rel_subsumes_gpr_write_only(nodes@, regions@, old_core, old_ymm, *core, ovs, start_var, r, Width::W64, aw, si, inst_len, env);
                };
            }
            true
        }
        SimdInst::Vextracti128 { dst_is_mem: false, dst_reg, src, imm, .. } => {
            if src >= 16 || dst_reg >= 16 { return false; }
            let y = read_sym_ymm_reg(ymm, src);
            let off: usize = if (imm & 1u8) != 0u8 { 16 } else { 0 };
            let mut out = [AbsByte::Const(0u8); 32];
            let mut i: usize = 0;
            while i < 16
                invariant i <= 16, off == 0 || off == 16,
                    forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(y@[k], nodes@.len() as int),
                    forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                    forall|k: int| 0 <= k < (i as int) ==> out@[k] == y@[off + k],
                    forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                decreases 16 - i,
            {
                out[i] = y[off + i];
                i += 1;
            }
            write_sym_ymm_reg(ymm, dst_reg, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let y_rel = spec_read_ymm_rel(rel_pre.ymm.unwrap(), src);
                    let val_ry = Seq::new(32, |k: int| if k < 16 { y_rel[(off as int) + k] } else { SecByte::Public(0u8) });
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst_reg, env, env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, env);
                };
            }
            true
        }
        SimdInst::VmovdquLoad { is_256, dst, src } | SimdInst::VmovdqaLoad { is_256, dst, src } => {
            if dst >= 16 { return false; }
            let Some(mc) = hint.mem_src else { return false; };
            if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, src, fallthrough, &mc) {
                return false;
            }
            let n: u64 = if is_256 { 32 } else { 16 };
            let check_align = matches!(si, SimdInst::VmovdqaLoad { .. });
            if check_align && !check_node_aligned_exec(nodes, num_vars, steps, mc.addr_node, n, 8) {
                return false;
            }
            if !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, n, &mc) {
                return false;
            }
            let out = read_vec_mem_abs(nodes, num_vars, regions, rdata_base, rdata, overrides, ov_len, bctx, cur_var, n, &mc);
            write_sym_ymm_reg(ymm, dst, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    assert(spec_eval_addr_ct(rel_pre, src, fallthrough) == Some(ea));
                    lemma_mem_access_valid_n_to_bytes(nodes@, regions@, n as nat, mc, env, rel_pre);
                    if check_align { assert((ea & ((n - 1u64) as u64)) == 0u64); }
                    assert(spec_mem_access_valid_n(nodes@, regions@, n as int, mc, env));
                    assert(ovs == overrides@.subrange(0, ov_len as int));
                    let post_env = lemma_read_vec_mem_choose(
                        nodes@, regions@, ovs, out@, mc, n as int, start_var, *cur_var, env,
                    );
                    lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                    let val_ry = spec_read_vec_mem_rel(rel_pre, ea, n as nat).unwrap();
                    assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], post_env), val_ry[k]) by {
                        if k < (n as int) { lemma_all_u64_set_contains(((ea as int) + k) as u64); }
                    };
                    assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                    };
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                };
            }
            true
        }
        _ => false,
    }
}

/// Verified symbolic step for `VmovdToXmm` and `VmovqToXmm`, proving `spec_step_sym_simd_sound_at`.
#[verifier::rlimit(20)]
proof fn lemma_read_mem_rel_bytes(
    rel: SpecRelState,
    ea: u64,
    w: Width,
)
    requires
        spec_mem_range_ok(rel.mem_readable, ea, w),
    ensures
        spec_read_mem_rel(rel, ea, w).is_some(),
        forall|k: int| 0 <= k < (match w { Width::W8 => 1int, Width::W16 => 2int, Width::W32 => 4int, Width::W64 => 8int }) ==>
            #[trigger] spec_read_mem_rel(rel, ea, w).unwrap().bytes[k]
                == rel.mem[((ea as int) + k) as u64],
{
    reveal(spec_read_mem_rel);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn step_sym_simd_vmov_to_xmm_ops(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        matches!(si, SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 4,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && final(core).regs == old(core).regs
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), overrides@.subrange(0, ov_len as int),
                    *old(cur_var), *final(core), *final(ymm), overrides@.subrange(0, ov_len as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_core = *core;
    let ghost old_ymm = *ymm;
    let ghost start_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdToXmm { dst, src } | SimdInst::VmovqToXmm { dst, src } => {
            if dst >= 16 { return false; }
            let is_q = matches!(si, SimdInst::VmovqToXmm { .. });
            let nb: usize = if is_q { 8 } else { 4 };
            let w: Width = if is_q { Width::W64 } else { Width::W32 };
            let mut out = [AbsByte::Const(0u8); 32];
            match src {
                RegOrMem::Reg(r) => {
                    if r >= 16 { return false; }
                    let aw = read_reg_abs_exec(&core.regs, r, w, true, Ghost(nodes@.len() as int));
                    let mut i: usize = 0;
                    while i < nb
                        invariant i <= nb, nb == 4 || nb == 8,
                            spec_abs_word_wf(aw, nodes@.len() as int),
                            forall|k: int| 0 <= k < 8 ==> #[trigger] spec_abs_byte_wf(aw.bytes@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < (i as int) ==> out@[k] == aw.bytes[k],
                            forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        decreases nb - i,
                    {
                        out[i] = aw.bytes[i];
                        i += 1;
                    }
                    write_sym_ymm_reg(ymm, dst, &out);
                    core.rip = fallthrough;
                    proof {
                        assert forall|env: PubEnv|
                            num_vars < 65535 && env.vars.len() >= (start_var as nat)
                            && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                            && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                            && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                            && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                            implies #[trigger] spec_step_sym_simd_sound_at(
                                nodes@, regions@, old_core, old_ymm, ovs, start_var,
                                *core, *ymm, ovs, *cur_var, si, inst_len, env,
                            )
                        by {
                            reveal(spec_step_inst_ct);
                            reveal(spec_step_simd_ct);
                            let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                            let sw = spec_read_reg_rel(rel_pre.regs, r, w, true);
                            let val_ry = Seq::new(32, |k: int| if k < (nb as int) { sw.bytes[k] } else { SecByte::Public(0u8) });
                            assert(spec_instantiate_word(nodes@, aw, env) == sw);
                            assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], env), val_ry[k]) by {
                                if k < (nb as int) {
                                    assert(out@[k] == aw.bytes[k]);
                                    assert(spec_instantiate_word(nodes@, aw, env).bytes[k] == sw.bytes[k]);
                                }
                            };
                            lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, env);
                            lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, env);
                        };
                    }
                    true
                }
                RegOrMem::Mem(addr) => {
                    let Some(mc) = hint.mem_src else { return false; };
                    if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, addr, fallthrough, &mc)
                        || !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, nb as u64, &mc)
                    {
                        return false;
                    }
                    let ld = read_vec_mem_abs(nodes, num_vars, regions, rdata_base, rdata, overrides, ov_len, bctx, cur_var, nb as u64, &mc);
                    let mut i: usize = 0;
                    while i < nb
                        invariant i <= nb, nb == 4 || nb == 8,
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(ld@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < (i as int) ==> out@[k] == ld@[k],
                            forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        decreases nb - i,
                    {
                        out[i] = ld[i];
                        i += 1;
                    }
                    write_sym_ymm_reg(ymm, dst, &out);
                    core.rip = fallthrough;
                    proof {
                        assert forall|env: PubEnv|
                            num_vars < 65535 && env.vars.len() >= (start_var as nat)
                            && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                            && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                            && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                            && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                            implies #[trigger] spec_step_sym_simd_sound_at(
                                nodes@, regions@, old_core, old_ymm, ovs, start_var,
                                *core, *ymm, ovs, *cur_var, si, inst_len, env,
                            )
                        by {
                            reveal(spec_step_inst_ct);
                            reveal(spec_step_simd_ct);
                            let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                            let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                            assert(spec_eval_addr_ct(rel_pre, addr, fallthrough) == Some(ea));
                            lemma_mem_access_valid_n_to_bytes(nodes@, regions@, nb as nat, mc, env, rel_pre);
                            assert(spec_mem_range_ok(rel_pre.mem_readable, ea, w));
                            lemma_read_mem_rel_bytes(rel_pre, ea, w);
                            assert(spec_mem_access_valid_n(nodes@, regions@, nb as int, mc, env));
                            let post_env = lemma_read_vec_mem_choose(
                                nodes@, regions@, ovs, ld@, mc, nb as int, start_var, *cur_var, env,
                            );
                            lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                            let sw = spec_read_mem_rel(rel_pre, ea, w).unwrap();
                            let val_ry = Seq::new(32, |k: int| if k < (nb as int) { sw.bytes[k] } else { SecByte::Public(0u8) });
                            assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], post_env), val_ry[k]) by {
                                if k < (nb as int) { lemma_all_u64_set_contains(((ea as int) + k) as u64); }
                            };
                            assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                                lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                            };
                            lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                            lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                        };
                    }
                    true
                }
            }
        }
        _ => false,
    }
}

/// Verified symbolic step for `Vpbroadcast` and `Vbroadcasti128`, proving `spec_step_sym_simd_sound_at`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn step_sym_simd_broadcast_ops(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        matches!(si, SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. }),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 4,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && final(core).regs == old(core).regs
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), overrides@.subrange(0, ov_len as int),
                    *old(cur_var), *final(core), *final(ymm), overrides@.subrange(0, ov_len as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_core = *core;
    let ghost old_ymm = *ymm;
    let ghost start_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);
    match si {
        SimdInst::Vpbroadcast { is_256, elem, dst, src_is_mem, src_reg, src_mem } => {
            if dst >= 16 { return false; }
            let eb: usize = match elem { SimdElemWidth::B8 => 1, SimdElemWidth::W16 => 2, SimdElemWidth::D32 => 4, SimdElemWidth::Q64 => 8 };
            let w: Width = match elem { SimdElemWidth::B8 => Width::W8, SimdElemWidth::W16 => Width::W16, SimdElemWidth::D32 => Width::W32, SimdElemWidth::Q64 => Width::W64 };
            let src_bs = if !src_is_mem {
                if src_reg >= 16 { return false; }
                read_sym_ymm_reg(ymm, src_reg)
            } else {
                let Some(mc) = hint.mem_src else { return false; };
                if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, src_mem, fallthrough, &mc)
                    || !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, eb as u64, &mc)
                {
                    return false;
                }
                read_vec_mem_abs(nodes, num_vars, regions, rdata_base, rdata, overrides, ov_len, bctx, cur_var, eb as u64, &mc)
            };
            let n: usize = if is_256 { 32 } else { 16 };
            let mut out = [AbsByte::Const(0u8); 32];
            let mut i: usize = 0;
            while i < n
                invariant i <= n, n == 16 || n == 32, eb == 1 || eb == 2 || eb == 4 || eb == 8,
                    forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(src_bs@[k], nodes@.len() as int),
                    forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                    forall|k: int| 0 <= k < (i as int) ==> out@[k] == src_bs@[k % (eb as int)],
                    forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                decreases n - i,
            {
                out[i] = src_bs[i % eb];
                i += 1;
            }
            write_sym_ymm_reg(ymm, dst, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    reveal(spec_read_mem_rel);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    if !src_is_mem {
                        let val_ry = spec_eval_broadcast_rel(elem, is_256, spec_read_ymm_rel(rel_pre.ymm.unwrap(), src_reg));
                        lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, env);
                        lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, env);
                    } else {
                        let mc = hint.mem_src.unwrap();
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        assert(spec_eval_addr_ct(rel_pre, src_mem, fallthrough) == Some(ea));
                        lemma_mem_access_valid_n_to_bytes(nodes@, regions@, eb as nat, mc, env, rel_pre);
                        assert(spec_mem_range_ok(rel_pre.mem_readable, ea, w));
                        assert(spec_mem_access_valid_n(nodes@, regions@, eb as int, mc, env));
                        let post_env = lemma_read_vec_mem_choose(
                            nodes@, regions@, ovs, src_bs@, mc, eb as int, start_var, *cur_var, env,
                        );
                        lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                        let sw = spec_read_mem_rel(rel_pre, ea, w).unwrap();
                        let bs = Seq::new(32, |k: int| if k < 8 { sw.bytes[k] } else { SecByte::Public(0u8) });
                        let val_ry = spec_eval_broadcast_rel(elem, is_256, bs);
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], post_env), val_ry[k]) by {
                            if k < (n as int) {
                                let m = k % (eb as int);
                                lemma_all_u64_set_contains(((ea as int) + m) as u64);
                            }
                        };
                        assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                            lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                        };
                        lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                        lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                    }
                };
            }
            true
        }
        SimdInst::Vbroadcasti128 { dst, src } => {
            if dst >= 16 { return false; }
            let Some(mc) = hint.mem_src else { return false; };
            if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, src, fallthrough, &mc)
                || !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, 16, &mc)
            {
                return false;
            }
            let v16 = read_vec_mem_abs(nodes, num_vars, regions, rdata_base, rdata, overrides, ov_len, bctx, cur_var, 16, &mc);
            let mut out = [AbsByte::Const(0u8); 32];
            let mut i: usize = 0;
            while i < 32
                invariant i <= 32,
                    forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(v16@[k], nodes@.len() as int),
                    forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                    forall|k: int| 0 <= k < (i as int) ==> out@[k] == v16@[k % 16],
                decreases 32 - i,
            {
                out[i] = v16[i % 16];
                i += 1;
            }
            write_sym_ymm_reg(ymm, dst, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    assert(spec_eval_addr_ct(rel_pre, src, fallthrough) == Some(ea));
                    lemma_mem_access_valid_n_to_bytes(nodes@, regions@, 16, mc, env, rel_pre);
                    assert(spec_mem_access_valid_n(nodes@, regions@, 16, mc, env));
                    let post_env = lemma_read_vec_mem_choose(
                        nodes@, regions@, ovs, v16@, mc, 16, start_var, *cur_var, env,
                    );
                    lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                    let v_rel = spec_read_vec_mem_rel(rel_pre, ea, 16).unwrap();
                    let val_ry = Seq::new(32, |k: int| v_rel[k % 16]);
                    assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], post_env), val_ry[k]) by {
                        lemma_all_u64_set_contains(((ea as int) + (k % 16)) as u64);
                    };
                    assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                    };
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                };
            }
            true
        }
        _ => false,
    }
}

/// Verified symbolic step for register-only SIMD ops (`VZEROUPPER`, `VZEROALL`, `PXOR xmm, xmm`,
/// `VMOVDQU r, r`, `VMOVDQA r, r`) with full relational soundness (`spec_step_sym_simd_sound_at`).
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
fn step_sym_simd_reg_move_ops(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
) -> (ok: bool)
    requires
        matches!(
            si,
            SimdInst::Vzeroupper
                | SimdInst::Vzeroall
                | SimdInst::PxorSse { .. }
                | SimdInst::VmovdquReg { .. }
                | SimdInst::VmovdqaReg { .. }
        ),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 4,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && final(core).regs == old(core).regs
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), overrides@.subrange(0, ov_len as int),
                    *old(cur_var), *final(core), *final(ymm), overrides@.subrange(0, ov_len as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_ymm = *ymm;
    let ghost old_core = *core;
    let ghost start_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);
    match si {
        SimdInst::Vzeroupper => {
            let mut i: usize = 0;
            while i < 512
                invariant
                    i <= 512,
                    spec_abs_ymm_wf(ymm.bytes@, nodes@.len() as int),
                    forall|k: int| 0 <= k < 512 ==> #[trigger] ymm.bytes@[k] == (
                        if k < (i as int) && (k % 32) >= 16 { AbsByte::Const(0u8) } else { old_ymm.bytes@[k] }
                    ),
                decreases 512 - i,
            {
                if i % 32 >= 16 {
                    ymm.bytes[i] = AbsByte::Const(0u8);
                }
                i += 1;
            }
            core.rip = fallthrough;
            proof {
                lemma_reg_move_sound_vzeroupper(nodes@, regions@, rdata_base, rdata@, old_core, old_ymm, *core, *ymm, ovs, start_var, inst_len);
            }
            true
        }
        SimdInst::Vzeroall => {
            let mut i: usize = 0;
            while i < 512
                invariant
                    i <= 512,
                    forall|k: int| 0 <= k < i ==> #[trigger] ymm.bytes@[k] == AbsByte::Const(0u8),
                    forall|k: int| i <= k < 512 ==> #[trigger] spec_abs_byte_wf(ymm.bytes@[k], nodes@.len() as int),
                decreases 512 - i,
            {
                ymm.bytes[i] = AbsByte::Const(0u8);
                i += 1;
            }
            core.rip = fallthrough;
            proof {
                lemma_reg_move_sound_vzeroall(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, start_var, inst_len);
            }
            true
        }
        SimdInst::PxorSse { dst, src } => {
            if dst >= 16 || src >= 16 { return false; }
            let base = (dst as usize) * 32;
            let mut is_fresh = false;
            let mut res16 = [AbsByte::Secret; 32];
            if dst == src {
                let mut i: usize = 0;
                while i < 16
                    invariant i <= 16,
                        forall|k: int| 0 <= k < i ==> #[trigger] res16@[k] == AbsByte::Const(0u8),
                        forall|k: int| i <= k < 32 ==> res16@[k] == AbsByte::Secret,
                    decreases 16 - i,
                {
                    res16[i] = AbsByte::Const(0u8);
                    i += 1;
                }
            } else {
                let a = read_sym_ymm_reg(ymm, dst);
                let b = read_sym_ymm_reg(ymm, src);
                if all_abs_bytes_pub(&a, 16) && all_abs_bytes_pub(&b, 16) {
                    if let Some(pvec) = alloc_fresh_pub_vec(nodes, num_vars, bctx, cur_var, 16) {
                        res16 = pvec;
                        is_fresh = true;
                        proof {
                            assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_abs_byte_is_pub(old_ymm.bytes@[(dst as int) * 32 + k]) by {
                                assert(a@[k] == old_ymm.bytes@[(dst as int) * 32 + k]);
                                assert(spec_abs_byte_is_pub(a@[k]));
                            };
                            assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_abs_byte_is_pub(old_ymm.bytes@[(src as int) * 32 + k]) by {
                                assert(b@[k] == old_ymm.bytes@[(src as int) * 32 + k]);
                                assert(spec_abs_byte_is_pub(b@[k]));
                            };
                        }
                    }
                }
            }
            let ghost ab_pub_ok = is_fresh && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_abs_byte_is_pub(old_ymm.bytes@[(dst as int) * 32 + k]))
                && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_abs_byte_is_pub(old_ymm.bytes@[(src as int) * 32 + k]));
            let mut i: usize = 0;
            while i < 16
                invariant i <= 16, base == (dst as usize) * 32, dst < 16,
                    forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(res16@[k], nodes@.len() as int),
                    spec_abs_ymm_wf(ymm.bytes@, nodes@.len() as int),
                    forall|k: int| 0 <= k < 512 ==> #[trigger] ymm.bytes@[k] == (
                        if base <= k && k < base + (i as int) { res16@[k - base] } else { old_ymm.bytes@[k] }
                    ),
                decreases 16 - i,
            {
                ymm.bytes[base + i] = res16[i];
                i += 1;
            }
            core.rip = fallthrough;
            proof {
                reveal(spec_step_inst_ct);
                reveal(spec_step_simd_ct);
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let rel_post = spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap();
                    let sy = rel_post.ymm.unwrap();
                    if is_fresh {
                        assert(ab_pub_ok);
                        let a_rel = spec_read_ymm_rel(rel_pre.ymm.unwrap(), dst);
                        let b_rel = spec_read_ymm_rel(rel_pre.ymm.unwrap(), src);
                        let a_abs = Seq::new(32, |k: int| old_ymm.bytes@[(dst as int) * 32 + k]);
                        let b_abs = Seq::new(32, |k: int| old_ymm.bytes@[(src as int) * 32 + k]);
                        assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_abs_byte_is_pub(a_abs[k]) by {
                            assert(a_abs[k] == old_ymm.bytes@[(dst as int) * 32 + k]);
                        };
                        assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_abs_byte_is_pub(b_abs[k]) by {
                            assert(b_abs[k] == old_ymm.bytes@[(src as int) * 32 + k]);
                        };
                        assert(a_rel =~= Seq::new(32, |k: int| spec_instantiate_byte(nodes@, a_abs[k], env)));
                        assert(b_rel =~= Seq::new(32, |k: int| spec_instantiate_byte(nodes@, b_abs[k], env)));
                        lemma_all_pub_32_of_abs(nodes@, a_abs, env, 16);
                        lemma_all_pub_32_of_abs(nodes@, b_abs, env, 16);
                        assert(spec_all_pub_32(a_rel, 16).is_some() && spec_all_pub_32(b_rel, 16).is_some());
                        let out16 = match (spec_all_pub_32(a_rel, 16), spec_all_pub_32(b_rel, 16)) {
                            (Some(pa), Some(pb)) => Seq::new(32, |k: int| if k < 16 { SecByte::Public(pa[k] ^ pb[k]) } else { SecByte::Public(0u8) }),
                            _ => Seq::new(32, |_k: int| SecByte::Public(0u8)),
                        };
                        let post_env = lemma_fresh_pub_vec_subsumes_target(nodes@, res16@, out16, env, start_var as int, 16);
                        lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                        assert forall|k: int| 0 <= k < 512 implies sec_byte_subsumes(
                            #[trigger] spec_instantiate_byte(nodes@, ymm.bytes@[k], post_env), sy[k]
                        ) by {
                            if base <= k && k < base + 16 {
                                let j = k - base;
                                assert(ymm.bytes@[k] == res16@[j]);
                                assert(sy[k] == out16[j]);
                            } else {
                                assert(ymm.bytes@[k] == old_ymm.bytes@[k]);
                                lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                            }
                        };
                        lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                    } else {
                        let gy = spec_instantiate_ymm(nodes@, ymm.bytes@, env);
                        assert forall|k: int| 0 <= k < 512 implies sec_byte_subsumes(#[trigger] gy[k], sy[k]) by {};
                        lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, env);
                    }
                };
            }
            true
        }
        SimdInst::VmovdquReg { is_256, dst, src } | SimdInst::VmovdqaReg { is_256, dst, src } => {
            if dst >= 16 || src >= 16 { return false; }
            let mut v = read_sym_ymm_reg(ymm, src);
            if !is_256 {
                let mut i: usize = 16;
                while i < 32
                    invariant 16 <= i <= 32,
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(v@[k], nodes@.len() as int),
                        forall|k: int| 0 <= k < 16 ==> v@[k] == old_ymm.bytes@[(src as int) * 32 + k],
                        forall|k: int| 16 <= k < (i as int) ==> v@[k] == AbsByte::Const(0u8),
                    decreases 32 - i,
                {
                    v[i] = AbsByte::Const(0u8);
                    i += 1;
                }
            }
            write_sym_ymm_reg(ymm, dst, &v);
            core.rip = fallthrough;
            proof {
                reveal(spec_step_inst_ct);
                reveal(spec_step_simd_ct);
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let rel_post = spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre).unwrap();
                    let val_ry = spec_zero_upper_32_rel(spec_read_ymm_rel(rel_pre.ymm.unwrap(), src), is_256);
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, v@, rel_pre.ymm.unwrap(), val_ry, dst, env, env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, env);
                };
            }
            true
        }
        _ => false,
    }
}

proof fn lemma_pub_byte_subsumes_is_pub(
    nodes: Seq<SymNode>,
    ab: AbsByte,
    sb: SecByte,
    env: PubEnv,
)
    requires
        spec_abs_byte_is_pub(ab),
        sec_byte_subsumes(spec_instantiate_byte(nodes, ab, env), sb),
    ensures
        sb is Public,
        sb == spec_instantiate_byte(nodes, ab, env),
{
    match spec_instantiate_byte(nodes, ab, env) {
        SecByte::Public(_) => {}
        _ => {}
    }
}

proof fn lemma_chain_fresh_vars(
    bctx: StepBlockCtx<'_>,
    v0: u16,
    v1: u16,
    v2: u16,
)
    requires
        v0 <= v1,
        v1 <= v2,
        v1 > v0 ==> (
            (bctx.num_entry_vars as int) <= (v0 as int)
            && (v1 as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((v1 as int) - (v0 as int)) ==>
                #[trigger] bctx.fresh_vars@[(v0 as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        ),
        v2 > v1 ==> (
            (bctx.num_entry_vars as int) <= (v1 as int)
            && (v2 as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((v2 as int) - (v1 as int)) ==>
                #[trigger] bctx.fresh_vars@[(v1 as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        ),
    ensures
        v2 > v0 ==> (
            (bctx.num_entry_vars as int) <= (v0 as int)
            && (v2 as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((v2 as int) - (v0 as int)) ==>
                #[trigger] bctx.fresh_vars@[(v0 as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        ),
{
    if v2 > v0 {
        if v1 == v0 {
            assert(v2 > v1);
        } else if v2 == v1 {
            assert(v1 > v0);
        } else {
            assert(v1 > v0 && v2 > v1);
            assert forall|t: int| 0 <= t < ((v2 as int) - (v0 as int)) implies
                #[trigger] bctx.fresh_vars@[(v0 as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained
            by {
                if t < ((v1 as int) - (v0 as int)) {
                } else {
                    let t2 = t - ((v1 as int) - (v0 as int));
                    assert((v0 as int) - (bctx.num_entry_vars as int) + t == (v1 as int) - (bctx.num_entry_vars as int) + t2);
                }
            };
        }
    }
}

proof fn lemma_u8_id_identities(x: u8)
    ensures
        (0u8 ^ x) == x,
        (x ^ 0u8) == x,
        (0u8 | x) == x,
        (x | 0u8) == x,
        (x | x) == x,
        (0u8 & x) == 0u8,
        (x & 0u8) == 0u8,
        (0xffu8 & x) == x,
        (x & 0xffu8) == x,
        (x & x) == x,
{
    assert((0u8 ^ x) == x && (x ^ 0u8) == x && (0u8 | x) == x && (x | 0u8) == x && (x | x) == x && (0u8 & x) == 0u8 && (x & 0u8) == 0u8 && (0xffu8 & x) == x && (x & 0xffu8) == x && (x & x) == x) by (bit_vector);
}

#[verifier::rlimit(20)]
proof fn lemma_simd_bin_byte_subsumes_byte(
    op: SimdAluOp,
    is_256: bool,
    src1: u8,
    src2_is_mem: bool,
    src2_reg: u8,
    a_abs: Seq<AbsByte>,
    b_abs: Seq<AbsByte>,
    a_rel: Seq<SecByte>,
    b_rel: Seq<SecByte>,
    out_b: AbsByte,
    i: int,
    nodes: Seq<SymNode>,
    env: PubEnv,
)
    requires
        a_abs.len() == 32, b_abs.len() == 32,
        a_rel.len() == 32, b_rel.len() == 32,
        0 <= i < (if is_256 { 32int } else { 16int }),
        forall|k: int| 0 <= k < 32 ==> sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes, a_abs[k], env), a_rel[k]),
        forall|k: int| 0 <= k < 32 ==> sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes, b_abs[k], env), b_rel[k]),
        !src2_is_mem && src1 == src2_reg ==> a_rel == b_rel,
        out_b == ({
            let lane = (i / 16) * 16;
            let lo = i % 16;
            match op {
                SimdAluOp::Vpunpcklbw => if lo % 2 == 0 { a_abs[lane + lo / 2] } else { b_abs[lane + lo / 2] },
                SimdAluOp::Vpunpcklwd => if (lo / 2) % 2 == 0 { a_abs[lane + (lo / 4) * 2 + (lo % 2)] } else { b_abs[lane + (lo / 4) * 2 + (lo % 2)] },
                SimdAluOp::Vpunpckldq => if (lo / 4) % 2 == 0 { a_abs[lane + (lo / 8) * 4 + (lo % 4)] } else { b_abs[lane + (lo / 8) * 4 + (lo % 4)] },
                SimdAluOp::Vpunpcklqdq => if lo < 8 { a_abs[lane + (lo % 8)] } else { b_abs[lane + (lo % 8)] },
                SimdAluOp::Vpunpckhbw => if lo % 2 == 0 { a_abs[lane + 8 + lo / 2] } else { b_abs[lane + 8 + lo / 2] },
                SimdAluOp::Vpunpckhwd => if (lo / 2) % 2 == 0 { a_abs[lane + 8 + (lo / 4) * 2 + (lo % 2)] } else { b_abs[lane + 8 + (lo / 4) * 2 + (lo % 2)] },
                SimdAluOp::Vpunpckhdq => if (lo / 4) % 2 == 0 { a_abs[lane + 8 + (lo / 8) * 4 + (lo % 4)] } else { b_abs[lane + 8 + (lo / 8) * 4 + (lo % 4)] },
                SimdAluOp::Vpunpckhqdq => if lo < 8 { a_abs[lane + 8 + (lo % 8)] } else { b_abs[lane + 8 + (lo % 8)] },
                SimdAluOp::Vpor if !src2_is_mem && src1 == src2_reg => a_abs[i],
                SimdAluOp::Vpand if !src2_is_mem && src1 == src2_reg => a_abs[i],
                SimdAluOp::Vpxor | SimdAluOp::Vpor => {
                    if a_abs[i] == AbsByte::Const(0u8) { b_abs[i] }
                    else if b_abs[i] == AbsByte::Const(0u8) { a_abs[i] }
                    else { AbsByte::Secret }
                }
                SimdAluOp::Vpand => {
                    if a_abs[i] == AbsByte::Const(0u8) || b_abs[i] == AbsByte::Const(0u8) { AbsByte::Const(0u8) }
                    else if a_abs[i] == AbsByte::Const(0xffu8) { b_abs[i] }
                    else if b_abs[i] == AbsByte::Const(0xffu8) { a_abs[i] }
                    else { AbsByte::Secret }
                }
                _ => AbsByte::Secret,
            }
        }),
    ensures
        sec_byte_subsumes(
            spec_instantiate_byte(nodes, out_b, env),
            spec_eval_simd_bin_rel(op, is_256, src1, src2_is_mem, src2_reg, a_rel, b_rel)[i],
        ),
{
    let n: int = if is_256 { 32 } else { 16 };
    if spec_is_simd_zero_idiom(op, src1, src2_is_mem, src2_reg) {
    } else {
        match (spec_all_pub_32(a_rel, n), spec_all_pub_32(b_rel, n)) {
            (Some(pa), Some(pb)) => {
                lemma_u8_id_identities(pa[i]);
                lemma_u8_id_identities(pb[i]);
                match op {
                    SimdAluOp::Vpxor | SimdAluOp::Vpor => {
                        if a_abs[i] == AbsByte::Const(0u8) {
                            assert(sec_byte_subsumes(spec_instantiate_byte(nodes, a_abs[i], env), a_rel[i]));
                            assert(a_rel[i] == SecByte::Public(0u8));
                            assert(pa[i] == 0u8);
                        } else if b_abs[i] == AbsByte::Const(0u8) {
                            assert(sec_byte_subsumes(spec_instantiate_byte(nodes, b_abs[i], env), b_rel[i]));
                            assert(b_rel[i] == SecByte::Public(0u8));
                            assert(pb[i] == 0u8);
                        }
                    }
                    SimdAluOp::Vpand => {
                        if a_abs[i] == AbsByte::Const(0u8) {
                            assert(sec_byte_subsumes(spec_instantiate_byte(nodes, a_abs[i], env), a_rel[i]));
                            assert(pa[i] == 0u8);
                        } else if b_abs[i] == AbsByte::Const(0u8) {
                            assert(sec_byte_subsumes(spec_instantiate_byte(nodes, b_abs[i], env), b_rel[i]));
                            assert(pb[i] == 0u8);
                        } else if a_abs[i] == AbsByte::Const(0xffu8) {
                            assert(sec_byte_subsumes(spec_instantiate_byte(nodes, a_abs[i], env), a_rel[i]));
                            assert(pa[i] == 0xffu8);
                        } else if b_abs[i] == AbsByte::Const(0xffu8) {
                            assert(sec_byte_subsumes(spec_instantiate_byte(nodes, b_abs[i], env), b_rel[i]));
                            assert(pb[i] == 0xffu8);
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

/// Verified symbolic step for `SimdBin` and `SimdShiftImm`, proving `spec_step_sym_simd_sound_at`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
fn step_sym_simd_bin_shift_ops(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        matches!(si, SimdInst::SimdBin { .. } | SimdInst::SimdShiftImm { .. }),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 8,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && final(core).regs == old(core).regs
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), overrides@.subrange(0, ov_len as int),
                    *old(cur_var), *final(core), *final(ymm), overrides@.subrange(0, ov_len as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_core = *core;
    let ghost old_ymm = *ymm;
    let ghost start_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);
    match si {
        SimdInst::SimdBin { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem } => {
            if dst >= 16 || src1 >= 16 || (matches!(op, SimdAluOp::Vpermd) && !is_256) { return false; }
            let n: usize = if is_256 { 32 } else { 16 };
            let a = read_sym_ymm_reg(ymm, src1);
            let b = if !src2_is_mem {
                if src2_reg >= 16 { return false; }
                read_sym_ymm_reg(ymm, src2_reg)
            } else {
                let Some(mc) = hint.mem_src else { return false; };
                if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, src2_mem, fallthrough, &mc)
                    || !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, n as u64, &mc)
                {
                    return false;
                }
                read_vec_mem_abs(nodes, num_vars, regions, rdata_base, rdata, overrides, ov_len, bctx, cur_var, n as u64, &mc)
            };
            let ghost mid_var = *cur_var;
            let is_zero = !src2_is_mem && src1 == src2_reg && matches!(
                op, SimdAluOp::Vpxor | SimdAluOp::Vpandn | SimdAluOp::Vpsubb | SimdAluOp::Vpsubw | SimdAluOp::Vpsubd | SimdAluOp::Vpsubq
            );
            let is_byte_shuffle = matches!(
                op,
                SimdAluOp::Vpunpcklbw | SimdAluOp::Vpunpcklwd | SimdAluOp::Vpunpckldq | SimdAluOp::Vpunpcklqdq
                | SimdAluOp::Vpunpckhbw | SimdAluOp::Vpunpckhwd | SimdAluOp::Vpunpckhdq | SimdAluOp::Vpunpckhqdq
            ) || (!src2_is_mem && src1 == src2_reg && matches!(op, SimdAluOp::Vpor | SimdAluOp::Vpand));
            let mut out = [AbsByte::Const(0u8); 32];
            let mut used_fresh = false;
            let mut used_sec_fallback = false;
            if !is_zero {
                if !is_byte_shuffle && all_abs_bytes_pub(&a, n) && all_abs_bytes_pub(&b, n) {
                    if let Some(pvec) = alloc_fresh_pub_vec(nodes, num_vars, bctx, cur_var, n) {
                        out = pvec;
                        used_fresh = true;
                        proof { lemma_chain_fresh_vars(bctx, start_var, mid_var, *cur_var); }
                    } else {
                        used_sec_fallback = true;
                        let mut i: usize = 0;
                        while i < n
                            invariant i <= n, n == 16 || n == 32,
                                forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                                forall|k: int| 0 <= k < (i as int) ==> out@[k] == AbsByte::Secret,
                                forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                            decreases n - i,
                        {
                            out[i] = AbsByte::Secret;
                            i += 1;
                        }
                    }
                } else {
                    let mut i: usize = 0;
                    while i < n
                        invariant i <= n, n == 16 || n == 32,
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(a@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(b@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                            forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                            forall|k: int| 0 <= k < (i as int) ==> out@[k] == ({
                                let lane = (k / 16) * 16;
                                let lo = k % 16;
                                match op {
                                    SimdAluOp::Vpunpcklbw => if lo % 2 == 0 { a@[lane + lo / 2] } else { b@[lane + lo / 2] },
                                    SimdAluOp::Vpunpcklwd => if (lo / 2) % 2 == 0 { a@[lane + (lo / 4) * 2 + (lo % 2)] } else { b@[lane + (lo / 4) * 2 + (lo % 2)] },
                                    SimdAluOp::Vpunpckldq => if (lo / 4) % 2 == 0 { a@[lane + (lo / 8) * 4 + (lo % 4)] } else { b@[lane + (lo / 8) * 4 + (lo % 4)] },
                                    SimdAluOp::Vpunpcklqdq => if lo < 8 { a@[lane + (lo % 8)] } else { b@[lane + (lo % 8)] },
                                    SimdAluOp::Vpunpckhbw => if lo % 2 == 0 { a@[lane + 8 + lo / 2] } else { b@[lane + 8 + lo / 2] },
                                    SimdAluOp::Vpunpckhwd => if (lo / 2) % 2 == 0 { a@[lane + 8 + (lo / 4) * 2 + (lo % 2)] } else { b@[lane + 8 + (lo / 4) * 2 + (lo % 2)] },
                                    SimdAluOp::Vpunpckhdq => if (lo / 4) % 2 == 0 { a@[lane + 8 + (lo / 8) * 4 + (lo % 4)] } else { b@[lane + 8 + (lo / 8) * 4 + (lo % 4)] },
                                    SimdAluOp::Vpunpckhqdq => if lo < 8 { a@[lane + 8 + (lo % 8)] } else { b@[lane + 8 + (lo % 8)] },
                                    SimdAluOp::Vpor if !src2_is_mem && src1 == src2_reg => a@[k],
                                    SimdAluOp::Vpand if !src2_is_mem && src1 == src2_reg => a@[k],
                                    SimdAluOp::Vpxor | SimdAluOp::Vpor => {
                                        if a@[k] == AbsByte::Const(0u8) { b@[k] }
                                        else if b@[k] == AbsByte::Const(0u8) { a@[k] }
                                        else { AbsByte::Secret }
                                    }
                                    SimdAluOp::Vpand => {
                                        if a@[k] == AbsByte::Const(0u8) || b@[k] == AbsByte::Const(0u8) { AbsByte::Const(0u8) }
                                        else if a@[k] == AbsByte::Const(0xffu8) { b@[k] }
                                        else if b@[k] == AbsByte::Const(0xffu8) { a@[k] }
                                        else { AbsByte::Secret }
                                    }
                                    _ => AbsByte::Secret,
                                }
                            }),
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
                                if abs_byte_eq_exec(a[i], AbsByte::Const(0u8)) { b[i] }
                                else if abs_byte_eq_exec(b[i], AbsByte::Const(0u8)) { a[i] }
                                else { AbsByte::Secret }
                            }
                            SimdAluOp::Vpand => {
                                if abs_byte_eq_exec(a[i], AbsByte::Const(0u8)) || abs_byte_eq_exec(b[i], AbsByte::Const(0u8)) { AbsByte::Const(0u8) }
                                else if abs_byte_eq_exec(a[i], AbsByte::Const(0xffu8)) { b[i] }
                                else if abs_byte_eq_exec(b[i], AbsByte::Const(0xffu8)) { a[i] }
                                else { AbsByte::Secret }
                            }
                            _ => AbsByte::Secret,
                        };
                        i += 1;
                    }
                }
            }
            write_sym_ymm_reg(ymm, dst, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let a_rel = spec_read_ymm_rel(rel_pre.ymm.unwrap(), src1);
                    let (e1, b_rel) = if !src2_is_mem {
                        (env, spec_read_ymm_rel(rel_pre.ymm.unwrap(), src2_reg))
                    } else {
                        let mc = hint.mem_src.unwrap();
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        assert(spec_eval_addr_ct(rel_pre, src2_mem, fallthrough) == Some(ea));
                        lemma_mem_access_valid_n_to_bytes(nodes@, regions@, n as nat, mc, env, rel_pre);
                        assert(spec_mem_access_valid_n(nodes@, regions@, n as int, mc, env));
                        let e1 = lemma_read_vec_mem_choose(nodes@, regions@, ovs, b@, mc, n as int, start_var, mid_var, env);
                        let bv = spec_read_vec_mem_rel(rel_pre, ea, n as nat).unwrap();
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, b@[k], e1), bv[k]) by {
                            if k < (n as int) { lemma_all_u64_set_contains(((ea as int) + k) as u64); }
                        };
                        (e1, bv)
                    };
                    assert(e1.pub_mem == env.pub_mem && e1.vars.len() >= (mid_var as nat));
                    assert(forall|v: int| 0 <= v < (start_var as int) && v < env.vars.len() ==> e1.vars[v] == env.vars[v]);
                    assert forall|k: int| 0 <= k < 32 implies spec_instantiate_byte(nodes@, #[trigger] a@[k], e1) == a_rel[k] by {
                        assert(a@[k] == old_ymm.bytes@[(src1 as int) * 32 + k]);
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, a@[k], start_var, e1, env);
                    };
                    let val_ry = spec_eval_simd_bin_rel(op, is_256, src1, src2_is_mem, src2_reg, a_rel, b_rel);
                    let post_env = if used_fresh {
                        assert forall|k: int| 0 <= k < (n as int) implies (#[trigger] a_rel[k]) is Public by {
                            lemma_pub_byte_subsumes_is_pub(nodes@, a@[k], a_rel[k], e1);
                        };
                        assert forall|k: int| 0 <= k < (n as int) implies (#[trigger] b_rel[k]) is Public by {
                            lemma_pub_byte_subsumes_is_pub(nodes@, b@[k], b_rel[k], e1);
                        };
                        assert(spec_all_pub_32(a_rel, n as int).is_some() && spec_all_pub_32(b_rel, n as int).is_some());
                        lemma_fresh_pub_vec_subsumes_target(nodes@, out@, val_ry, e1, mid_var as int, n as int)
                    } else {
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], e1), val_ry[k]) by {
                            if is_zero {
                            } else if used_sec_fallback {
                            } else if k < (n as int) {
                                lemma_simd_bin_byte_subsumes_byte(op, is_256, src1, src2_is_mem, src2_reg, a@, b@, a_rel, b_rel, out@[k], k, nodes@, e1);
                            }
                        };
                        e1
                    };
                    assert(post_env.pub_mem == env.pub_mem && post_env.vars.len() >= (*cur_var as nat));
                    assert(forall|v: int| 0 <= v < (start_var as int) && v < env.vars.len() ==> post_env.vars[v] == env.vars[v]);
                    lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                    assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                    };
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                };
            }
            true
        }
        SimdInst::SimdShiftImm { op, is_256, dst, src, imm } => {
            if dst >= 16 || src >= 16 { return false; }
            let n: usize = if is_256 { 32 } else { 16 };
            let s = read_sym_ymm_reg(ymm, src);
            let mut out = [AbsByte::Const(0u8); 32];
            let mut used_fresh = false;
            let mut used_sec_fallback = false;
            if !matches!(op, SimdShiftImmOp::Vpslldq | SimdShiftImmOp::Vpsrldq) && all_abs_bytes_pub(&s, n) {
                if let Some(pvec) = alloc_fresh_pub_vec(nodes, num_vars, bctx, cur_var, n) {
                    out = pvec;
                    used_fresh = true;
                } else {
                    used_sec_fallback = true;
                    let mut i: usize = 0;
                    while i < n
                        invariant i <= n, n == 16 || n == 32,
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < (i as int) ==> out@[k] == AbsByte::Secret,
                            forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        decreases n - i,
                    {
                        out[i] = AbsByte::Secret;
                        i += 1;
                    }
                }
            } else {
                let mut i: usize = 0;
                while i < n
                    invariant i <= n, n == 16 || n == 32,
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(s@[k], nodes@.len() as int),
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                        forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        forall|k: int| 0 <= k < (i as int) ==> out@[k] == ({
                            let lane = (k / 16) * 16;
                            let lo = k % 16;
                            match op {
                                SimdShiftImmOp::Vpslldq => if (imm as int) >= 16 || lo < (imm as int) { AbsByte::Const(0u8) } else { s@[lane + lo - (imm as int)] },
                                SimdShiftImmOp::Vpsrldq => if (imm as int) >= 16 || lo + (imm as int) >= 16 { AbsByte::Const(0u8) } else { s@[lane + lo + (imm as int)] },
                                _ => AbsByte::Secret,
                            }
                        }),
                    decreases n - i,
                {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    out[i] = match op {
                        SimdShiftImmOp::Vpslldq => if (imm as usize) >= 16 || lo < (imm as usize) { AbsByte::Const(0u8) } else { s[lane + lo - (imm as usize)] },
                        SimdShiftImmOp::Vpsrldq => if (imm as usize) >= 16 || lo + (imm as usize) >= 16 { AbsByte::Const(0u8) } else { s[lane + lo + (imm as usize)] },
                        _ => AbsByte::Secret,
                    };
                    i += 1;
                }
            }
            write_sym_ymm_reg(ymm, dst, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let s_rel = spec_read_ymm_rel(rel_pre.ymm.unwrap(), src);
                    let val_ry = spec_eval_simd_shift_imm_rel(op, is_256, s_rel, imm);
                    let post_env = if used_fresh {
                        assert forall|k: int| 0 <= k < (n as int) implies (#[trigger] s_rel[k]) is Public by {
                            assert(s@[k] == old_ymm.bytes@[(src as int) * 32 + k]);
                            lemma_pub_byte_subsumes_is_pub(nodes@, s@[k], s_rel[k], env);
                        };
                        assert(spec_all_pub_32(s_rel, n as int).is_some());
                        lemma_fresh_pub_vec_subsumes_target(nodes@, out@, val_ry, env, start_var as int, n as int)
                    } else {
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], env), val_ry[k]) by {
                            if !used_sec_fallback && k < (n as int) {
                                assert(s@[k] == old_ymm.bytes@[(src as int) * 32 + k]);
                            }
                        };
                        env
                    };
                    lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                    assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                    };
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                };
            }
            true
        }
        _ => false,
    }
}

/// Verified symbolic step for `SimdShuffleImm` and `SimdBinImm`, proving `spec_step_sym_simd_sound_at`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn step_sym_simd_shuffle_binimm_ops(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        matches!(si, SimdInst::SimdShuffleImm { .. }),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 8,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && final(core).regs == old(core).regs
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), overrides@.subrange(0, ov_len as int),
                    *old(cur_var), *final(core), *final(ymm), overrides@.subrange(0, ov_len as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_core = *core;
    let ghost old_ymm = *ymm;
    let ghost start_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);
    match si {
        SimdInst::SimdShuffleImm { op, is_256, dst, src_is_mem, src_reg, src_mem, imm } => {
            if dst >= 16 || (matches!(op, SimdShuffleImmOp::Vpermq) && !is_256) { return false; }
            let n: usize = if is_256 { 32 } else { 16 };
            let s = if !src_is_mem {
                if src_reg >= 16 { return false; }
                read_sym_ymm_reg(ymm, src_reg)
            } else {
                let Some(mc) = hint.mem_src else { return false; };
                if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, src_mem, fallthrough, &mc)
                    || !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, n as u64, &mc)
                {
                    return false;
                }
                read_vec_mem_abs(nodes, num_vars, regions, rdata_base, rdata, overrides, ov_len, bctx, cur_var, n as u64, &mc)
            };
            let ghost mid_var = *cur_var;
            let mut out = [AbsByte::Const(0u8); 32];
            let mut used_fresh = false;
            if matches!(op, SimdShuffleImmOp::Vaeskeygenassist) {
                if all_abs_bytes_pub(&s, 16) {
                    if let Some(pvec) = alloc_fresh_pub_vec(nodes, num_vars, bctx, cur_var, 16) {
                        out = pvec;
                        used_fresh = true;
                        proof { lemma_chain_fresh_vars(bctx, start_var, mid_var, *cur_var); }
                    } else {
                        let mut i: usize = 0;
                        while i < 16
                            invariant i <= 16,
                                forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                                forall|k: int| 0 <= k < (i as int) ==> out@[k] == AbsByte::Secret,
                                forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                            decreases 16 - i,
                        {
                            out[i] = AbsByte::Secret;
                            i += 1;
                        }
                    }
                } else {
                    let mut i: usize = 0;
                    while i < 16
                        invariant i <= 16,
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < (i as int) ==> out@[k] == AbsByte::Secret,
                            forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        decreases 16 - i,
                    {
                        out[i] = AbsByte::Secret;
                        i += 1;
                    }
                }
            } else {
                let mut i: usize = 0;
                while i < n
                    invariant i <= n, n == 16 || n == 32,
                        !(matches!(op, SimdShuffleImmOp::Vaeskeygenassist)),
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(s@[k], nodes@.len() as int),
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                        forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        forall|k: int| 0 <= k < (i as int) ==> out@[k] == ({
                            let lane = (k / 16) * 16;
                            let lo = k % 16;
                            match op {
                                SimdShuffleImmOp::Vpshufd => s@[lane + (((imm >> (((lo / 4) * 2) as u8)) & 3u8) as int) * 4 + (lo % 4)],
                                SimdShuffleImmOp::Vpshuflw => if lo < 8 { s@[lane + (((imm >> (((lo / 2) * 2) as u8)) & 3u8) as int) * 2 + (lo % 2)] } else { s@[lane + lo] },
                                SimdShuffleImmOp::Vpshufhw => if lo >= 8 { s@[lane + 8 + (((imm >> ((((lo - 8) / 2) * 2) as u8)) & 3u8) as int) * 2 + (lo % 2)] } else { s@[lane + lo] },
                                _ => s@[(((imm >> (((k / 8) * 2) as u8)) & 3u8) as int) * 8 + (k % 8)],
                            }
                        }),
                    decreases n - i,
                {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    out[i] = match op {
                        SimdShuffleImmOp::Vpshufd => {
                            let sh = ((lo / 4) * 2) as u8;
                            let raw_sel = (imm >> sh) & 3u8;
                            proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                            s[lane + (raw_sel as usize) * 4 + (lo % 4)]
                        }
                        SimdShuffleImmOp::Vpshuflw => {
                            if lo < 8 {
                                let sh = ((lo / 2) * 2) as u8;
                                let raw_sel = (imm >> sh) & 3u8;
                                proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                                s[lane + (raw_sel as usize) * 2 + (lo % 2)]
                            } else { s[lane + lo] }
                        }
                        SimdShuffleImmOp::Vpshufhw => {
                            if lo >= 8 {
                                let sh = (((lo - 8) / 2) * 2) as u8;
                                let raw_sel = (imm >> sh) & 3u8;
                                proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                                s[lane + 8 + (raw_sel as usize) * 2 + (lo % 2)]
                            } else { s[lane + lo] }
                        }
                        _ => {
                            let sh = ((i / 8) * 2) as u8;
                            let raw_sel = (imm >> sh) & 3u8;
                            proof { assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector); }
                            s[(raw_sel as usize) * 8 + (i % 8)]
                        }
                    };
                    i += 1;
                }
            }
            write_sym_ymm_reg(ymm, dst, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let (e1, s_rel) = if !src_is_mem {
                        (env, spec_read_ymm_rel(rel_pre.ymm.unwrap(), src_reg))
                    } else {
                        let mc = hint.mem_src.unwrap();
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        assert(spec_eval_addr_ct(rel_pre, src_mem, fallthrough) == Some(ea));
                        lemma_mem_access_valid_n_to_bytes(nodes@, regions@, n as nat, mc, env, rel_pre);
                        assert(spec_mem_access_valid_n(nodes@, regions@, n as int, mc, env));
                        let e1 = lemma_read_vec_mem_choose(nodes@, regions@, ovs, s@, mc, n as int, start_var, mid_var, env);
                        let sv = spec_read_vec_mem_rel(rel_pre, ea, n as nat).unwrap();
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, s@[k], e1), sv[k]) by {
                            if k < (n as int) { lemma_all_u64_set_contains(((ea as int) + k) as u64); }
                        };
                        (e1, sv)
                    };
                    if !src_is_mem {
                        assert forall|k: int| 0 <= k < 32 implies spec_instantiate_byte(nodes@, #[trigger] s@[k], e1) == s_rel[k] by {
                            assert(s@[k] == old_ymm.bytes@[(src_reg as int) * 32 + k]);
                        };
                    }
                    let val_ry = spec_eval_simd_shuffle_imm_rel(op, is_256, s_rel, imm);
                    let post_env = if used_fresh {
                        assert forall|k: int| 0 <= k < 16 implies (#[trigger] s_rel[k]) is Public by {
                            lemma_pub_byte_subsumes_is_pub(nodes@, s@[k], s_rel[k], e1);
                        };
                        assert(spec_all_pub_32(s_rel, 16).is_some());
                        lemma_fresh_pub_vec_subsumes_target(nodes@, out@, val_ry, e1, mid_var as int, 16)
                    } else {
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], e1), val_ry[k]) by {
                            if !matches!(op, SimdShuffleImmOp::Vaeskeygenassist) && k < (n as int) {
                                let lane = (k / 16) * 16;
                                let lo = k % 16;
                                match op {
                                    SimdShuffleImmOp::Vpshufd => {
                                        let sh = ((lo / 4) * 2) as u8;
                                        assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
                                        let si_idx = lane + (((imm >> sh) & 3u8) as int) * 4 + (lo % 4);
                                        assert(out@[k] == s@[si_idx]);
                                        assert(val_ry[k] == s_rel[si_idx]);
                                    }
                                    SimdShuffleImmOp::Vpshuflw => {
                                        if lo < 8 {
                                            let sh = ((lo / 2) * 2) as u8;
                                            assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
                                            let si_idx = lane + (((imm >> sh) & 3u8) as int) * 2 + (lo % 2);
                                            assert(out@[k] == s@[si_idx]);
                                            assert(val_ry[k] == s_rel[si_idx]);
                                        }
                                    }
                                    SimdShuffleImmOp::Vpshufhw => {
                                        if lo >= 8 {
                                            let sh = (((lo - 8) / 2) * 2) as u8;
                                            assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
                                            let si_idx = lane + 8 + (((imm >> sh) & 3u8) as int) * 2 + (lo % 2);
                                            assert(out@[k] == s@[si_idx]);
                                            assert(val_ry[k] == s_rel[si_idx]);
                                        }
                                    }
                                    _ => {
                                        let sh = ((k / 8) * 2) as u8;
                                        assert(((imm >> sh) & 3u8) < 4u8) by (bit_vector);
                                        let si_idx = (((imm >> sh) & 3u8) as int) * 8 + (k % 8);
                                        assert(out@[k] == s@[si_idx]);
                                        assert(val_ry[k] == s_rel[si_idx]);
                                    }
                                }
                            }
                        };
                        e1
                    };
                    assert(post_env.pub_mem == env.pub_mem && post_env.vars.len() >= (*cur_var as nat));
                    assert(forall|v: int| 0 <= v < (start_var as int) && v < env.vars.len() ==> post_env.vars[v] == env.vars[v]);
                    lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                    assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                    };
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                };
            }
            true
        }
        _ => false,
    }
}

/// Verified symbolic step for `SimdBinImm`, proving `spec_step_sym_simd_sound_at`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn step_sym_simd_binimm_op(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        matches!(si, SimdInst::SimdBinImm { .. }),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 8,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && final(core).regs == old(core).regs
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), overrides@.subrange(0, ov_len as int),
                    *old(cur_var), *final(core), *final(ymm), overrides@.subrange(0, ov_len as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_core = *core;
    let ghost old_ymm = *ymm;
    let ghost start_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);
    match si {
        SimdInst::SimdBinImm { op, is_256, dst, src1, src2_is_mem, src2_reg, src2_mem, imm } => {
            if dst >= 16 || src1 >= 16 || (matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128) && !is_256) { return false; }
            let n_load: usize = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
            let n_out: usize = if is_256 { 32 } else { 16 };
            let a = read_sym_ymm_reg(ymm, src1);
            let b = if !src2_is_mem {
                if src2_reg >= 16 { return false; }
                read_sym_ymm_reg(ymm, src2_reg)
            } else {
                let Some(mc) = hint.mem_src else { return false; };
                if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, src2_mem, fallthrough, &mc)
                    || !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, n_load as u64, &mc)
                {
                    return false;
                }
                read_vec_mem_abs(nodes, num_vars, regions, rdata_base, rdata, overrides, ov_len, bctx, cur_var, n_load as u64, &mc)
            };
            let ghost mid_var = *cur_var;
            let mut out = [AbsByte::Const(0u8); 32];
            let mut used_fresh = false;
            if matches!(op, SimdBinImmOp::Vpclmulqdq) {
                if all_abs_bytes_pub(&a, 16) && all_abs_bytes_pub(&b, 16) {
                    if let Some(pvec) = alloc_fresh_pub_vec(nodes, num_vars, bctx, cur_var, 16) {
                        out = pvec;
                        used_fresh = true;
                        proof { lemma_chain_fresh_vars(bctx, start_var, mid_var, *cur_var); }
                    } else {
                        let mut i: usize = 0;
                        while i < 16
                            invariant i <= 16,
                                forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                                forall|k: int| 0 <= k < (i as int) ==> out@[k] == AbsByte::Secret,
                                forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                            decreases 16 - i,
                        {
                            out[i] = AbsByte::Secret;
                            i += 1;
                        }
                    }
                } else {
                    let mut i: usize = 0;
                    while i < 16
                        invariant i <= 16,
                            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                            forall|k: int| 0 <= k < (i as int) ==> out@[k] == AbsByte::Secret,
                            forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        decreases 16 - i,
                    {
                        out[i] = AbsByte::Secret;
                        i += 1;
                    }
                }
            } else {
                let mut i: usize = 0;
                while i < n_out
                    invariant i <= n_out, n_out == 16 || n_out == 32,
                        !(matches!(op, SimdBinImmOp::Vpclmulqdq)),
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(a@[k], nodes@.len() as int),
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(b@[k], nodes@.len() as int),
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                        forall|k: int| (i as int) <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
                        forall|k: int| 0 <= k < (i as int) ==> out@[k] == ({
                            let lane = (k / 16) * 16;
                            let lo = k % 16;
                            match op {
                                SimdBinImmOp::Vpalignr => {
                                    let idx = lo + (imm as int);
                                    if idx < 16 { b@[lane + idx] } else if idx < 32 { a@[lane + idx - 16] } else { AbsByte::Const(0u8) }
                                }
                                SimdBinImmOp::Vperm2i128 => {
                                    let sel = if k < 16 { imm & 0x0fu8 } else { (imm >> 4u8) & 0x0fu8 };
                                    if (sel & 0x08u8) != 0u8 { AbsByte::Const(0u8) }
                                    else {
                                        let s2 = sel & 3u8;
                                        if s2 == 0 { a@[lo] } else if s2 == 1 { a@[16 + lo] } else if s2 == 2 { b@[lo] } else { b@[16 + lo] }
                                    }
                                }
                                SimdBinImmOp::Vinserti128 => {
                                    if (imm & 1u8) != 0u8 { if k < 16 { a@[k] } else { b@[k - 16] } }
                                    else { if k < 16 { b@[k] } else { a@[k] } }
                                }
                                SimdBinImmOp::Vpblendd => if ((imm >> ((k / 4) as u8)) & 1u8) != 0u8 { b@[k] } else { a@[k] },
                                _ => if ((imm >> ((lo / 2) as u8)) & 1u8) != 0u8 { b@[k] } else { a@[k] },
                            }
                        }),
                    decreases n_out - i,
                {
                    let lane = (i / 16) * 16;
                    let lo = i % 16;
                    out[i] = match op {
                        SimdBinImmOp::Vpalignr => {
                            let idx = lo + (imm as usize);
                            if idx < 16 { b[lane + idx] } else if idx < 32 { a[lane + idx - 16] } else { AbsByte::Const(0u8) }
                        }
                        SimdBinImmOp::Vperm2i128 => {
                            let sel = if i < 16 { imm & 0x0fu8 } else { (imm >> 4u8) & 0x0fu8 };
                            if (sel & 0x08u8) != 0u8 { AbsByte::Const(0u8) }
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
            write_sym_ymm_reg(ymm, dst, &out);
            core.rip = fallthrough;
            proof {
                assert forall|env: PubEnv|
                    num_vars < 65535 && env.vars.len() >= (start_var as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && crate::symbolic::edge::spec_state_var_bounds_ok(nodes@, regions@, old_core, ovs, start_var)
                    && spec_abs_ymm_var_bounds_ok(nodes@, old_ymm.bytes@, start_var)
                    implies #[trigger] spec_step_sym_simd_sound_at(
                        nodes@, regions@, old_core, old_ymm, ovs, start_var,
                        *core, *ymm, ovs, *cur_var, si, inst_len, env,
                    )
                by {
                    reveal(spec_step_inst_ct);
                    reveal(spec_step_simd_ct);
                    let rel_pre = spec_instantiate_rel_with_ymm(nodes@, regions@, old_core.regs@, old_ymm.bytes@, old_core.flags, old_core.rip, ovs, env);
                    let a_rel = spec_read_ymm_rel(rel_pre.ymm.unwrap(), src1);
                    let (e1, b_rel) = if !src2_is_mem {
                        (env, spec_read_ymm_rel(rel_pre.ymm.unwrap(), src2_reg))
                    } else {
                        let mc = hint.mem_src.unwrap();
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        assert(spec_eval_addr_ct(rel_pre, src2_mem, fallthrough) == Some(ea));
                        lemma_mem_access_valid_n_to_bytes(nodes@, regions@, n_load as nat, mc, env, rel_pre);
                        assert(spec_mem_access_valid_n(nodes@, regions@, n_load as int, mc, env));
                        let e1 = lemma_read_vec_mem_choose(nodes@, regions@, ovs, b@, mc, n_load as int, start_var, mid_var, env);
                        let bv = spec_read_vec_mem_rel(rel_pre, ea, n_load as nat).unwrap();
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, b@[k], e1), bv[k]) by {
                            if k < (n_load as int) { lemma_all_u64_set_contains(((ea as int) + k) as u64); }
                        };
                        (e1, bv)
                    };
                    assert forall|k: int| 0 <= k < 32 implies spec_instantiate_byte(nodes@, #[trigger] a@[k], e1) == a_rel[k] by {
                        assert(a@[k] == old_ymm.bytes@[(src1 as int) * 32 + k]);
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, a@[k], start_var, e1, env);
                    };
                    let val_ry = spec_eval_simd_bin_imm_rel(op, is_256, a_rel, b_rel, imm);
                    let post_env = if used_fresh {
                        assert forall|k: int| 0 <= k < 16 implies (#[trigger] a_rel[k]) is Public by {
                            lemma_pub_byte_subsumes_is_pub(nodes@, a@[k], a_rel[k], e1);
                        };
                        assert forall|k: int| 0 <= k < 16 implies (#[trigger] b_rel[k]) is Public by {
                            lemma_pub_byte_subsumes_is_pub(nodes@, b@[k], b_rel[k], e1);
                        };
                        assert(spec_all_pub_32(a_rel, 16).is_some() && spec_all_pub_32(b_rel, 16).is_some());
                        lemma_fresh_pub_vec_subsumes_target(nodes@, out@, val_ry, e1, mid_var as int, 16)
                    } else {
                        assert forall|k: int| 0 <= k < 32 implies sec_byte_subsumes(#[trigger] spec_instantiate_byte(nodes@, out@[k], e1), val_ry[k]) by {};
                        e1
                    };
                    assert(post_env.pub_mem == env.pub_mem && post_env.vars.len() >= (*cur_var as nat));
                    assert(forall|v: int| 0 <= v < (start_var as int) && v < env.vars.len() ==> post_env.vars[v] == env.vars[v]);
                    lemma_instantiate_rel_with_ymm_var_bound(nodes@, num_vars as int, regions@, old_core, old_ymm.bytes@, ovs, start_var, post_env, env);
                    assert forall|k: int| 0 <= k < 512 implies spec_instantiate_byte(nodes@, #[trigger] old_ymm.bytes@[k], post_env) == spec_instantiate_byte(nodes@, old_ymm.bytes@[k], env) by {
                        lemma_instantiate_byte_var_bound(nodes@, num_vars as int, old_ymm.bytes@[k], start_var, post_env, env);
                    };
                    lemma_write_ymm_subsumes(nodes@, old_ymm.bytes@, ymm.bytes@, out@, rel_pre.ymm.unwrap(), val_ry, dst, env, post_env);
                    lemma_rel_subsumes_ymm_only(nodes@, regions@, old_core, old_ymm, *core, *ymm, ovs, si, inst_len, env, post_env);
                };
            }
            true
        }
        _ => false,
    }
}

/// Symbolic single-instruction transfer for `X86Inst::Simd(si)` inside a `uses_simd == true` leaf.
///
/// Dispatches to verified per-class helpers and exposes `spec_step_sym_simd_sound_at` for every
/// accepted instruction.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn step_sym_simd_inst(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    ymm: &mut SymYmmState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    si: SimdInst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_abs_ymm_wf(old(ymm).bytes@, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + 8,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_abs_ymm_wf(final(ymm).bytes@, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && spec_simd_store_mem_ok(nodes@, regions@, bctx.region_invs@, steps@, rdata_base, rdata@, *old(core), si, inst_len, *hint)
            && (forall|env: PubEnv|
                num_vars < 65535
                && env.vars.len() >= (*old(cur_var) as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && crate::symbolic::edge::spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), *old(cur_var),
                )
                && spec_abs_ymm_var_bounds_ok(nodes@, old(ymm).bytes@, *old(cur_var))
                ==> #[trigger] spec_step_sym_simd_sound_at(
                    nodes@, regions@, *old(core), *old(ymm), old(overrides)@.subrange(0, *old(ov_len) as int),
                    *old(cur_var), *final(core), *final(ymm), final(overrides)@.subrange(0, *final(ov_len) as int),
                    *final(cur_var), si, inst_len, env,
                ))
        ),
{
    match si {
        SimdInst::Vzeroupper
        | SimdInst::Vzeroall
        | SimdInst::PxorSse { .. }
        | SimdInst::VmovdquReg { .. }
        | SimdInst::VmovdqaReg { .. } => step_sym_simd_reg_move_ops(
            nodes, num_vars, regions, rdata_base, rdata, core, ymm, overrides, *ov_len, bctx, cur_var, si, inst_len,
        ),
        SimdInst::VmovdquStore { .. }
        | SimdInst::VmovdqaStore { .. }
        | SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. }
        | SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. }
        | SimdInst::Vextracti128 { dst_is_mem: true, .. } => step_sym_simd_mem_store_ops(
            nodes, num_vars, regions, steps, rdata_base, rdata, core, ymm, overrides, ov_len, bctx, *cur_var, si, inst_len, hint,
        ),
        SimdInst::VmovdquLoad { .. }
        | SimdInst::VmovdqaLoad { .. }
        | SimdInst::VmovdFromXmm { dst: RegOrMem::Reg(_), .. }
        | SimdInst::VmovqFromXmm { dst: RegOrMem::Reg(_), .. }
        | SimdInst::Vextracti128 { dst_is_mem: false, .. } => step_sym_simd_mem_load_ops(
            nodes, num_vars, regions, steps, rdata_base, rdata, core, ymm, overrides, *ov_len, bctx, cur_var, si, inst_len, hint,
        ),
        SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. } => step_sym_simd_vmov_to_xmm_ops(
            nodes, num_vars, regions, steps, rdata_base, rdata, core, ymm, overrides, *ov_len, bctx, cur_var, si, inst_len, hint,
        ),
        SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. } => step_sym_simd_broadcast_ops(
            nodes, num_vars, regions, steps, rdata_base, rdata, core, ymm, overrides, *ov_len, bctx, cur_var, si, inst_len, hint,
        ),
        SimdInst::SimdBin { .. } | SimdInst::SimdShiftImm { .. } => step_sym_simd_bin_shift_ops(
            nodes, num_vars, regions, steps, rdata_base, rdata, core, ymm, overrides, *ov_len, bctx, cur_var, si, inst_len, hint,
        ),
        SimdInst::SimdShuffleImm { .. } => step_sym_simd_shuffle_binimm_ops(
            nodes, num_vars, regions, steps, rdata_base, rdata, core, ymm, overrides, *ov_len, bctx, cur_var, si, inst_len, hint,
        ),
        SimdInst::SimdBinImm { .. } => step_sym_simd_binimm_op(
            nodes, num_vars, regions, steps, rdata_base, rdata, core, ymm, overrides, *ov_len, bctx, cur_var, si, inst_len, hint,
        ),
    }
}

fn check_vec_mem_readable(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    n: u64,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        1 <= n <= 32,
    ensures
        ok ==> (
            (mc.region_idx as int) < regions@.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> #[trigger] spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env))
        ),
{
    if (mc.addr_node as usize) >= nodes.len() {
        return false;
    }
    check_mem_access_in_bounds_n(nodes, num_vars, regions, rdata_base, rdata, steps, n, mc)
}

fn check_vec_mem_writable_no_sink(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    n: u64,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        1 <= n <= 32,
    ensures
        ok ==> (
            (mc.region_idx as int) < regions@.len()
            && spec_region_is_writable(regions@[mc.region_idx as int].kind)
            && !regions@[mc.region_idx as int].is_sink
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> #[trigger] spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env))
        ),
{
    if !check_vec_mem_readable(nodes, num_vars, regions, rdata_base, rdata, steps, n, mc) {
        return false;
    }
    let ri = mc.region_idx as usize;
    if ri >= regions.len() {
        return false;
    }
    let reg = regions[ri];
    region_is_writable_exec(reg.kind) && !reg.is_sink
}

fn read_vec_mem_abs(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    n: u64,
    mc: &MemAccessCert,
) -> (out: [AbsByte; 32])
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        1 <= n <= 32,
    ensures
        (*old(cur_var) as int) <= (*final(cur_var) as int),
        (*final(cur_var) as int) <= (*old(cur_var) as int) + (((n as usize) + 7) / 8) as int,
        ((*final(cur_var) > *old(cur_var)) ==> (
            (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
        )),
        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
        forall|env: PubEnv|
            spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            && (mc.region_idx as int) < regions@.len()
            && #[trigger] spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
            && env.vars.len() >= (*old(cur_var) as nat)
            ==> (exists|post_env: PubEnv| #[trigger] spec_read_vec_mem_post_env_ok(
                nodes@, regions@, overrides@.subrange(0, ov_len as int),
                out@, *mc, n as int, *old(cur_var), *final(cur_var), env, post_env,
            )),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let mut out = [AbsByte::Const(0u8); 32];
    let ri = mc.region_idx as usize;
    if ri >= regions.len() {
        let mut s: usize = 0;
        while s < (n as usize)
            invariant s <= (n as usize), n <= 32,
                forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nodes@.len() as int),
                forall|k: int| 0 <= k < s ==> out@[k] == AbsByte::Secret,
                forall|k: int| s <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
            decreases (n as usize) - s,
        {
            out[s] = AbsByte::Secret;
            s += 1;
        }
        return out;
    }
    let reg = regions[ri];
    proof {
        assert(spec_region_wf(regions@[ri as int], nodes@.len() as int));
    }
    // Dynamic `.rdata` / `PublicRo` loads (e.g., `vpbroadcastq ymm0, [rdx + r12*8]` on `KECCAK_RC`)
    // and public `PubUnknown` dynamic loads without secret overrides produce fresh public vars.
    let all_pub_load = match mc.const_off {
        None => match reg.kind {
            RegionKind::ImageRdata | RegionKind::PublicRo => true,
            _ if region_uses_overrides_exec(reg.kind) && !reg.is_dma => {
                let sub = match mc.sub_range {
                    None => None,
                    Some(sr) => Some((sr.lo as u64, sr.hi as u64)),
                };
                matches!(reg.default_class, RegionDefault::PubUnknown)
                    && check_region_overrides_all_pub(overrides, ov_len, mc.region_idx, sub)
            }
            _ => false,
        },
        Some(base_off) => {
            if matches!(reg.kind, RegionKind::PublicRo) {
                true
            } else if region_uses_overrides_exec(reg.kind) && !reg.is_dma && matches!(reg.default_class, RegionDefault::PubUnknown) {
                let base_u64 = base_off as u64;
                if base_u64 <= (u32::MAX as u64) - n {
                    check_region_overrides_all_pub(overrides, ov_len, mc.region_idx, Some((base_u64, base_u64 + n)))
                } else {
                    false
                }
            } else {
                false
            }
        }
    };
    if all_pub_load {
        let ghost start_var = *cur_var as int;
        if let Some(pvec) = alloc_fresh_pub_vec(nodes, num_vars, bctx, cur_var, n as usize) {
            proof {
                    assert forall|env: PubEnv|
                        spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && (mc.region_idx as int) < regions@.len()
                        && #[trigger] spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
                        && env.vars.len() >= (start_var as nat)
                        implies exists|post_env: PubEnv| #[trigger] spec_read_vec_mem_post_env_ok(
                            nodes@, regions@, ovs, pvec@, *mc, n as int, start_var as u16, *cur_var, env, post_env,
                        )
                    by {
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let bs = Seq::new(n as nat, |i: int| {
                        let a = (ea as int + i) as u64;
                        match spec_scan_region_byte(nodes@, regions@, ovs, env, a, 0) {
                            SecByte::Public(v) => v,
                            _ => 0u8,
                        }
                    });
                    assert forall|i: int| 0 <= i < (n as int) implies
                        spec_scan_region_byte(nodes@, regions@, ovs, env, ((ea as int) + i) as u64, 0) == SecByte::Public(bs[i])
                    by {
                        let a = (ea as int + i) as u64;
                        assert(spec_region_contains(rbase, rlen, a));
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs, env, ri as int, a, 0);
                        match reg.kind {
                            RegionKind::ImageRdata | RegionKind::PublicRo => {}
                            _ => {
                                let off = (a as int) - (rbase as int);
                                let ov_opt = spec_lookup_override_opt(ovs, mc.region_idx, off);
                                if mc.const_off.is_none() {
                                    match mc.sub_range {
                                        None => {
                                            if let Some(ov_v) = ov_opt {
                                                assert(spec_abs_byte_is_pub(ov_v));
                                            }
                                        }
                                        Some(sr) => {
                                            assert((sr.lo as int) <= off && off < (sr.hi as int));
                                            if let Some(ov_v) = ov_opt {
                                                assert(spec_abs_byte_is_pub(ov_v));
                                            }
                                        }
                                    }
                                } else {
                                    let base_off = mc.const_off.unwrap();
                                    let lo_u = base_off as u64;
                                    let hi_u = (lo_u + n) as u64;
                                    assert(lo_u <= (u32::MAX as u64) - n);
                                    assert((lo_u as int) <= off && off < (hi_u as int));
                                    assert(spec_lookup_override_opt(ovs, mc.region_idx, off) == ov_opt);
                                    match spec_lookup_override_opt(ovs, mc.region_idx, off) {
                                        None => {}
                                        Some(v) => assert(spec_abs_byte_is_pub(v)),
                                    }
                                }
                            }
                        }
                    };
                    let post_env = spec_extend_vars_with_vec(env, start_var, n as int, bs);
                    lemma_extend_vars_with_vec_matches(nodes@, pvec@, env, start_var, n as int, bs);
                    assert(post_env.vars.len() >= (*cur_var as nat));
                    assert(spec_read_vec_mem_post_env_ok(
                        nodes@, regions@, ovs, pvec@, *mc, n as int, start_var as u16, *cur_var, env, post_env,
                    ));
                };
            }
            return pvec;
        }
    }
    let nn = nodes.len();
    let mut i: usize = 0;
    while i < (n as usize)
        invariant
            i <= (n as usize), n <= 32,
            nn == nodes@.len(),
            ri < regions@.len(),
            mc.region_idx as usize == ri,
            reg == regions@[ri as int],
            (reg.base_node as usize) < nodes@.len(),
            out@.len() == 32,
            ov_len <= overrides@.len(),
            ovs == overrides@.subrange(0, ov_len as int),
            spec_overrides_wf(ovs, regions@.len() as int, nn as int),
            forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(out@[k], nn as int),
            forall|k: int| i <= k < 32 ==> out@[k] == AbsByte::Const(0u8),
            forall|env: PubEnv, k: int|
                0 <= k < i
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
                ==> sec_byte_subsumes(
                    #[trigger] spec_instantiate_byte(nodes@, out@[k], env),
                    spec_scan_region_byte(
                        nodes@, regions@, ovs, env,
                        ((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + k) as u64, 0,
                    ),
                ),
        decreases (n as usize) - i,
    {
        let ab = match mc.const_off {
            Some(base_off) => {
                let off_u64 = (base_off as u64) + (i as u64);
                if off_u64 <= (u32::MAX as u64) {
                    let off = off_u64 as u32;
                    if matches!(reg.kind, RegionKind::ImageRdata) {
                        if let SymNode::Const(rb) = nodes[reg.base_node as usize] {
                            let vma = rb.wrapping_add(off as u64);
                            if vma >= rdata_base && vma - rdata_base < (rdata.len() as u64) {
                                AbsByte::Const(rdata[(vma - rdata_base) as usize])
                            } else {
                                AbsByte::Secret
                            }
                        } else {
                            AbsByte::Secret
                        }
                    } else if region_uses_overrides_exec(reg.kind) && !reg.is_dma {
                        let cand = lookup_override_abs_exec(overrides, ov_len, mc.region_idx, off);
                        if check_abs_byte_wf(cand, nn) { cand } else { AbsByte::Secret }
                    } else {
                        AbsByte::Secret
                    }
                } else {
                    AbsByte::Secret
                }
            }
            None => AbsByte::Secret,
        };
        out[i] = ab;
        proof {
            assert forall|env: PubEnv|
                spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
                implies sec_byte_subsumes(
                    spec_instantiate_byte(nodes@, out@[i as int], env),
                    spec_scan_region_byte(
                        nodes@, regions@, ovs, env,
                        ((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + (i as int)) as u64, 0,
                    ),
                )
            by {
                if ab != AbsByte::Secret {
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let a = ((ea as int) + (i as int)) as u64;
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    assert(spec_region_contains(rbase, rlen, a));
                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs, env, ri as int, a, 0);
                    let base_off = mc.const_off.unwrap();
                    let off = (base_off as int) + (i as int);
                    assert((a as int) == (rbase as int) + off);
                    if matches!(reg.kind, RegionKind::ImageRdata) {
                        if let SymNode::Const(rb) = nodes@[reg.base_node as int] {
                            lemma_eval_const_node(nodes@, reg.base_node as nat, rb, env);
                            assert(rbase == rb);
                            let vma = rb.wrapping_add(off as u64);
                            assert(vma == a);
                            lemma_all_u64_set_contains(a);
                            assert(env.pub_mem[a] == rdata@[(vma as int) - (rdata_base as int)]);
                        }
                    } else if spec_region_uses_overrides(reg.kind) && !reg.is_dma {
                        lemma_lookup_override_abs_eq_opt(ovs, mc.region_idx, off);
                        let ov_opt = spec_lookup_override_opt(ovs, mc.region_idx, off);
                        let cand = spec_lookup_override_abs(ovs, mc.region_idx, off);
                        match ov_opt {
                            None => {
                                assert(cand == AbsByte::Secret);
                                assert(ab == AbsByte::Secret);
                                assert(false);
                            }
                            Some(ov_v) => {
                                assert(cand == ov_v);
                                assert(ab == ov_v);
                            }
                        }
                    }
                }
            };
        }
        i += 1;
    }
    proof {
        assert forall|env: PubEnv|
            spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            && (mc.region_idx as int) < regions@.len()
            && #[trigger] spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
            && env.vars.len() >= (*old(cur_var) as nat)
            implies exists|post_env: PubEnv| #[trigger] spec_read_vec_mem_post_env_ok(
                nodes@, regions@, ovs, out@, *mc, n as int, *old(cur_var), *final(cur_var), env, post_env,
            )
        by {
            assert(spec_read_vec_mem_post_env_ok(
                nodes@, regions@, ovs, out@, *mc, n as int, *old(cur_var), *final(cur_var), env, env,
            ));
        };
    }
    out
}

pub open spec fn spec_region_invs_disjoint_vec_write(
    region_invs: Seq<RegionValInv>,
    mc: MemAccessCert,
    n: int,
) -> bool {
    forall|ii: int| 0 <= ii < region_invs.len() && (#[trigger] region_invs[ii]).region_idx == mc.region_idx ==> (
        match mc.const_off {
            Some(off) => ((off as int) + n <= (region_invs[ii].start_off as int))
                || ((off as int) >= (region_invs[ii].end_off as int)),
            None => false,
        }
    )
}

pub open spec fn spec_simd_is_mem_store(si: SimdInst) -> bool {
    matches!(
        si,
        SimdInst::VmovdquStore { .. }
            | SimdInst::VmovdqaStore { .. }
            | SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. }
            | SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. }
            | SimdInst::Vextracti128 { dst_is_mem: true, .. }
    )
}

pub open spec fn spec_simd_store_len(si: SimdInst) -> int {
    match si {
        SimdInst::VmovdquStore { is_256, .. } | SimdInst::VmovdqaStore { is_256, .. } => if is_256 { 32 } else { 16 },
        SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. } => 4,
        SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. } => 8,
        SimdInst::Vextracti128 { dst_is_mem: true, .. } => 16,
        _ => 0,
    }
}

pub open spec fn spec_simd_store_addr(si: SimdInst) -> MemAddr {
    match si {
        SimdInst::VmovdquStore { dst, .. } | SimdInst::VmovdqaStore { dst, .. } => dst,
        SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(a), .. } => a,
        SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(a), .. } => a,
        SimdInst::Vextracti128 { dst_is_mem: true, dst_mem, .. } => dst_mem,
        _ => MemAddr { base: None, index: None, disp: 0, rip_rel: false },
    }
}

pub open spec fn spec_simd_store_mem_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    si: SimdInst,
    inst_len: u64,
    hint: InstCertHint,
) -> bool {
    !spec_simd_is_mem_store(si) || (
        match hint.mem_dst {
            None => false,
            Some(mc) =>
                (mc.region_idx as int) < regions.len()
                && spec_region_is_writable(regions[mc.region_idx as int].kind)
                && !regions[mc.region_idx as int].is_sink
                && !regions[mc.region_idx as int].is_dma
                && spec_region_invs_disjoint_vec_write(region_invs, mc, spec_simd_store_len(si))
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                    && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
                    ==> spec_mem_access_valid_n(nodes, regions, spec_simd_store_len(si), mc, env))
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                    ==> spec_eval_addr_ct(
                        spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, Seq::empty(), env),
                        spec_simd_store_addr(si),
                        core.rip.wrapping_add(inst_len),
                    ) == Some(spec_eval_node(nodes, mc.addr_node as nat, env)))
        }
    )
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn write_vec_mem_abs(
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    n: u64,
    val: &[AbsByte; 32],
    mc: &MemAccessCert,
    Ghost(rdata_base): Ghost<u64>,
    Ghost(rdata): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(val@[k], nodes@.len() as int),
        1 <= n <= 32,
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && (mc.region_idx as int) < regions@.len()
            && spec_region_is_writable(regions@[mc.region_idx as int].kind)
            && !regions@[mc.region_idx as int].is_sink
            && !regions@[mc.region_idx as int].is_dma
            && spec_region_invs_disjoint_vec_write(region_invs@, *mc, n as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && (forall|env: PubEnv|
                spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata, env)
                && spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
                ==> ({
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let new_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                    let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes@, regions@, old_ovs, env, a, 0));
                    let m_post = Map::new(spec_all_u64_set(), |a: u64|
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                            spec_instantiate_byte(nodes@, val@[(a as int) - (ea as int)], env)
                        } else {
                            m_pre[a]
                        });
                    let env_post = spec_sync_rw_pub_mem(env, m_post);
                    forall|a: u64| #[trigger] spec_region_addr_readable(nodes@, regions@, env, a) ==>
                        sec_byte_subsumes(
                            spec_scan_region_byte(nodes@, regions@, new_ovs, env_post, a, 0),
                            m_post[a],
                        )
                }))
        ),
{
    let ri = mc.region_idx as usize;
    if ri >= regions.len() {
        return false;
    }
    let reg = regions[ri];
    if !region_is_writable_exec(reg.kind) || reg.is_sink || reg.is_dma {
        return false;
    }
    // Reject vector writes overlapping any `RegionValInv` slot on this region.
    let mut ii: usize = 0;
    while ii < region_invs.len()
        invariant
            ii <= region_invs@.len(),
            forall|j: int| 0 <= j < (ii as int) && (#[trigger] region_invs@[j]).region_idx == mc.region_idx ==> (
                match mc.const_off {
                    Some(off) => ((off as int) + (n as int) <= (region_invs@[j].start_off as int))
                        || ((off as int) >= (region_invs@[j].end_off as int)),
                    None => false,
                }
            ),
        decreases region_invs@.len() - ii,
    {
        if region_invs[ii].region_idx == mc.region_idx {
            let inv = region_invs[ii];
            let disj = match mc.const_off {
                Some(off) => {
                    if (off as u64) <= u64::MAX - n {
                        let end = (off as u64) + n;
                        end <= (inv.start_off as u64) || (off as u64) >= (inv.end_off as u64)
                    } else {
                        false
                    }
                }
                None => false,
            };
            if !disj {
                return false;
            }
        }
        ii += 1;
    }
    match mc.const_off {
        Some(base_off) => {
            let ghost orig_ovs = overrides@.subrange(0, *ov_len as int);
            if region_uses_overrides_exec(reg.kind) && !reg.is_dma {
                let mut i: usize = 0;
                while i < (n as usize)
                    invariant
                        i <= (n as usize), n <= 32,
                        ri < regions@.len(),
                        mc.region_idx as usize == ri,
                        !regions@[ri as int].is_dma,
                        reg == regions@[ri as int],
                        spec_region_is_writable(reg.kind),
                        spec_region_uses_overrides(reg.kind),
                        overrides@.len() == old(overrides)@.len(),
                        *ov_len <= overrides@.len(),
                        spec_overrides_wf(overrides@.subrange(0, *ov_len as int), regions@.len() as int, nodes@.len() as int),
                        spec_overrides_default_compat(regions@, overrides@.subrange(0, *ov_len as int)),
                        forall|k: int| 0 <= k < 32 ==> #[trigger] spec_abs_byte_wf(val@[k], nodes@.len() as int),
                        forall|k: int| 0 <= k < i ==>
                            #[trigger] spec_lookup_override_opt(
                                overrides@.subrange(0, *ov_len as int),
                                mc.region_idx,
                                (base_off as int) + k,
                            ) == Some(val@[k]),
                        forall|qr: u8, qo: int|
                            !(qr == mc.region_idx && (base_off as int) <= qo && qo < (base_off as int) + (i as int)) ==>
                                #[trigger] spec_lookup_override_opt(
                                    overrides@.subrange(0, *ov_len as int),
                                    qr,
                                    qo,
                                ) == spec_lookup_override_opt(orig_ovs, qr, qo),
                    decreases (n as usize) - i,
                {
                    let off_u64 = (base_off as u64) + (i as u64);
                    if off_u64 > (u32::MAX as u64) {
                        return false;
                    }
                    let off = off_u64 as u32;
                    let ab = if check_region_default_is_pub(reg.default_class, off) && !check_abs_byte_is_pub(val[i]) {
                        return false;
                    } else {
                        val[i]
                    };
                    if !set_override_byte_exec(overrides, ov_len, mc.region_idx, off, ab, Ghost(regions@), Ghost(nodes@.len() as int)) {
                        return false;
                    }
                    i += 1;
                }
            }
            proof {
                let new_ovs = overrides@.subrange(0, *ov_len as int);
                assert forall|env: PubEnv|
                    spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata, env)
                    && spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
                    implies ({
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes@, regions@, orig_ovs, env, a, 0));
                        let m_post = Map::new(spec_all_u64_set(), |a: u64|
                            if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                                spec_instantiate_byte(nodes@, val@[(a as int) - (ea as int)], env)
                            } else {
                                m_pre[a]
                            });
                        let env_post = spec_sync_rw_pub_mem(env, m_post);
                        forall|a: u64| #[trigger] spec_region_addr_readable(nodes@, regions@, env, a) ==>
                            sec_byte_subsumes(
                                spec_scan_region_byte(nodes@, regions@, new_ovs, env_post, a, 0),
                                m_post[a],
                            )
                    })
                by {
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes@, regions@, orig_ovs, env, a, 0));
                    let m_post = Map::new(spec_all_u64_set(), |a: u64|
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                            spec_instantiate_byte(nodes@, val@[(a as int) - (ea as int)], env)
                        } else {
                            m_pre[a]
                        });
                    let env_post = spec_sync_rw_pub_mem(env, m_post);
                    lemma_regions_env_valid_sync_rw(nodes@, regions@, rdata_base, rdata, env, env_post);
                    assert(env_post.vars =~= env.vars && env_post.pub_mem == env.pub_mem);
                    let env_sync_pre = spec_sync_rw_pub_mem(env, m_pre);
                    assert(env_post.vars == env_sync_pre.vars && env_post.pub_mem == env_sync_pre.pub_mem);
                    assert forall|a: u64| #[trigger] spec_region_addr_readable(nodes@, regions@, env, a) implies
                        sec_byte_subsumes(
                            spec_scan_region_byte(nodes@, regions@, new_ovs, env_post, a, 0),
                            m_post[a],
                        )
                    by {
                        lemma_all_u64_set_contains(a);
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                            let k = (a as int) - (ea as int);
                            assert(0 <= k < (n as int) && ((ea + k) as u64) == a);
                            assert(spec_region_contains(rbase, rlen, a));
                            lemma_eval_node_same_sym(nodes@, reg.base_node as nat, env_post, env);
                            lemma_eval_node_same_sym(nodes@, reg.len_node as nat, env_post, env);
                            assert(spec_region_contains(spec_region_base(nodes@, reg, env_post), spec_region_len(nodes@, reg, env_post), a));
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, new_ovs, env_post, ri as int, a, 0);
                            if spec_region_uses_overrides(reg.kind) && !reg.is_dma {
                                let k = (a as int) - (ea as int);
                                assert((a as int) - (rbase as int) == (base_off as int) + k);
                                assert(spec_lookup_override_opt(new_ovs, mc.region_idx, (a as int) - (rbase as int)) == Some(val@[k]));
                                if let AbsByte::PubExpr { node, .. } = val@[k] {
                                    lemma_eval_node_same_sym(nodes@, node as nat, env_post, env);
                                }
                                assert(spec_instantiate_byte(nodes@, val@[k], env_post) == spec_instantiate_byte(nodes@, val@[k], env));
                            }
                        } else {
                            let ra = choose|ra: int| 0 <= ra < regions@.len()
                                && spec_region_contains(spec_region_base(nodes@, #[trigger] regions@[ra], env), spec_region_len(nodes@, regions@[ra], env), a);
                            lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_post, env);
                            lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_post, env);
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, orig_ovs, env, ra, a, 0);
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, new_ovs, env_post, ra, a, 0);
                            if ra == (ri as int) {
                                let off = (a as int) - (rbase as int);
                                assert(!( (base_off as int) <= off && off < (base_off as int) + (n as int) ));
                                assert(spec_lookup_override_opt(new_ovs, mc.region_idx, off) == spec_lookup_override_opt(orig_ovs, mc.region_idx, off));
                            } else {
                                assert(!spec_regions_may_overlap(regions@[ra].kind, reg.kind));
                                assert(spec_lookup_override_opt(new_ovs, ra as u8, (a as int) - (spec_region_base(nodes@, regions@[ra], env) as int))
                                    == spec_lookup_override_opt(orig_ovs, ra as u8, (a as int) - (spec_region_base(nodes@, regions@[ra], env) as int)));
                            }
                            lemma_scan_region_byte_sync_unchanged(nodes@, regions@, orig_ovs, env, a, 0);
                            assert(env_post.rw_pub_mem[a] == env_sync_pre.rw_pub_mem[a]);
                            lemma_regions_env_valid_sync_rw(nodes@, regions@, rdata_base, rdata, env, env_sync_pre);
                            lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_sync_pre, env);
                            lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_sync_pre, env);
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, orig_ovs, env_sync_pre, ra, a, 0);
                            lemma_region_one_byte_same_sym_rw(nodes@, regions@[ra], ra as u8, orig_ovs, env_post, env_sync_pre, a);
                            assert(spec_region_one_byte(nodes@, regions@[ra], ra as u8, new_ovs, env_post, a)
                                == spec_region_one_byte(nodes@, regions@[ra], ra as u8, orig_ovs, env_post, a));
                        }
                    };
                };
            }
            true
        }
        None => {
            if region_default_has_any_pub(reg.default_class) && !all_abs_bytes_pub(val, n as usize) {
                return false;
            }
            let ghost orig_ovs = overrides@.subrange(0, *ov_len as int);
            let ghost wipe_lo: u64 = match mc.sub_range { Some(sr) => sr.lo as u64, None => 0u64 };
            let ghost wipe_hi: u64 = match mc.sub_range { Some(sr) => sr.hi as u64, None => ((u32::MAX as u64) + 1u64) as u64 };
            if region_uses_overrides_exec(reg.kind) && !reg.is_dma {
                match mc.sub_range {
                    Some(sr) => {
                        wipe_region_subrange_exec(
                            overrides, ov_len, mc.region_idx, sr.lo as u64, sr.hi as u64,
                            Ghost(regions@), Ghost(nodes@.len() as int),
                        );
                    }
                    None => {
                        wipe_region_subrange_exec(
                            overrides, ov_len, mc.region_idx, 0u64, (u32::MAX as u64) + 1,
                            Ghost(regions@), Ghost(nodes@.len() as int),
                        );
                    }
                }
            }
            proof {
                let new_ovs = overrides@.subrange(0, *ov_len as int);
                assert forall|env: PubEnv|
                    spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata, env)
                    && spec_mem_access_valid_n(nodes@, regions@, n as int, *mc, env)
                    implies ({
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes@, regions@, orig_ovs, env, a, 0));
                        let m_post = Map::new(spec_all_u64_set(), |a: u64|
                            if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                                spec_instantiate_byte(nodes@, val@[(a as int) - (ea as int)], env)
                            } else {
                                m_pre[a]
                            });
                        let env_post = spec_sync_rw_pub_mem(env, m_post);
                        forall|a: u64| #[trigger] spec_region_addr_readable(nodes@, regions@, env, a) ==>
                            sec_byte_subsumes(
                                spec_scan_region_byte(nodes@, regions@, new_ovs, env_post, a, 0),
                                m_post[a],
                            )
                    })
                by {
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let m_pre = Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes@, regions@, orig_ovs, env, a, 0));
                    let m_post = Map::new(spec_all_u64_set(), |a: u64|
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                            spec_instantiate_byte(nodes@, val@[(a as int) - (ea as int)], env)
                        } else {
                            m_pre[a]
                        });
                    let env_post = spec_sync_rw_pub_mem(env, m_post);
                    lemma_regions_env_valid_sync_rw(nodes@, regions@, rdata_base, rdata, env, env_post);
                    assert(env_post.vars =~= env.vars && env_post.pub_mem == env.pub_mem);
                    let env_sync_pre = spec_sync_rw_pub_mem(env, m_pre);
                    assert(env_post.vars == env_sync_pre.vars && env_post.pub_mem == env_sync_pre.pub_mem);
                    assert forall|a: u64| #[trigger] spec_region_addr_readable(nodes@, regions@, env, a) implies
                        sec_byte_subsumes(
                            spec_scan_region_byte(nodes@, regions@, new_ovs, env_post, a, 0),
                            m_post[a],
                        )
                    by {
                        lemma_all_u64_set_contains(a);
                        let ra = choose|ra: int| 0 <= ra < regions@.len()
                            && spec_region_contains(spec_region_base(nodes@, #[trigger] regions@[ra], env), spec_region_len(nodes@, regions@[ra], env), a);
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
                            let k = (a as int) - (ea as int);
                            assert(0 <= k < (n as int) && ((ea + k) as u64) == a);
                            assert(spec_region_contains(rbase, rlen, a));
                            lemma_eval_node_same_sym(nodes@, reg.base_node as nat, env_post, env);
                            lemma_eval_node_same_sym(nodes@, reg.len_node as nat, env_post, env);
                            assert(spec_region_contains(spec_region_base(nodes@, reg, env_post), spec_region_len(nodes@, reg, env_post), a));
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, new_ovs, env_post, ri as int, a, 0);
                            if spec_region_uses_overrides(reg.kind) && !reg.is_dma {
                                let off = (a as int) - (rbase as int);
                                if mc.sub_range.is_some() {
                                    let sr = mc.sub_range.unwrap();
                                    assert((sr.lo as int) <= off && off < (sr.hi as int));
                                    assert((wipe_lo as int) <= off && off < (wipe_hi as int));
                                    assert(spec_lookup_override_opt(new_ovs, mc.region_idx, off).is_none());
                                } else {
                                    lemma_lookup_override_opt_in_seq(new_ovs, mc.region_idx, off);
                                    if off <= (u32::MAX as int) {
                                        assert((wipe_lo as int) <= off && off < (wipe_hi as int));
                                    }
                                    assert(spec_lookup_override_opt(new_ovs, mc.region_idx, off).is_none());
                                }
                                if spec_region_default_is_pub(reg.default_class, off) {
                                    assert(spec_abs_byte_is_pub(val@[(a as int) - (ea as int)]));
                                    if let AbsByte::PubExpr { node, .. } = val@[(a as int) - (ea as int)] {
                                        lemma_eval_node_same_sym(nodes@, node as nat, env_post, env);
                                    }
                                    assert(match m_post[a] { SecByte::Public(v) => env_post.rw_pub_mem[a] == v, _ => false });
                                }
                            }
                        } else {
                            lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_post, env);
                            lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_post, env);
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, orig_ovs, env, ra, a, 0);
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, new_ovs, env_post, ra, a, 0);
                            if ra == (ri as int) && spec_region_uses_overrides(reg.kind) && !reg.is_dma {
                                let off = (a as int) - (rbase as int);
                                if (wipe_lo as int) <= off && off < (wipe_hi as int) {
                                    assert(spec_lookup_override_opt(new_ovs, mc.region_idx, off).is_none());
                                    if spec_region_default_is_pub(reg.default_class, off) {
                                        lemma_lookup_override_opt_in_seq(orig_ovs, mc.region_idx, off);
                                        if let Some(ov_v) = spec_lookup_override_opt(orig_ovs, mc.region_idx, off) {
                                            assert(spec_abs_byte_is_pub(ov_v));
                                        }
                                        assert(match m_post[a] { SecByte::Public(v) => env_post.rw_pub_mem[a] == v, _ => false });
                                    }
                                } else {
                                    assert(spec_lookup_override_opt(new_ovs, mc.region_idx, off) == spec_lookup_override_opt(orig_ovs, mc.region_idx, off));
                                    lemma_scan_region_byte_sync_unchanged(nodes@, regions@, orig_ovs, env, a, 0);
                                    assert(env_post.rw_pub_mem[a] == env_sync_pre.rw_pub_mem[a]);
                                    lemma_regions_env_valid_sync_rw(nodes@, regions@, rdata_base, rdata, env, env_sync_pre);
                                    lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_sync_pre, env);
                                    lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_sync_pre, env);
                                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, orig_ovs, env_sync_pre, ra, a, 0);
                                    lemma_region_one_byte_same_sym_rw(nodes@, regions@[ra], ra as u8, orig_ovs, env_post, env_sync_pre, a);
                                }
                            } else {
                                if ra != (ri as int) {
                                    assert(!spec_regions_may_overlap(regions@[ra].kind, reg.kind));
                                    assert(spec_lookup_override_opt(new_ovs, ra as u8, (a as int) - (spec_region_base(nodes@, regions@[ra], env) as int))
                                        == spec_lookup_override_opt(orig_ovs, ra as u8, (a as int) - (spec_region_base(nodes@, regions@[ra], env) as int)));
                                }
                                lemma_scan_region_byte_sync_unchanged(nodes@, regions@, orig_ovs, env, a, 0);
                                assert(env_post.rw_pub_mem[a] == env_sync_pre.rw_pub_mem[a]);
                                lemma_regions_env_valid_sync_rw(nodes@, regions@, rdata_base, rdata, env, env_sync_pre);
                                lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_sync_pre, env);
                                lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_sync_pre, env);
                                lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata, orig_ovs, env_sync_pre, ra, a, 0);
                                lemma_region_one_byte_same_sym_rw(nodes@, regions@[ra], ra as u8, orig_ovs, env_post, env_sync_pre, a);
                            }
                        }
                    };
                };
            }
            true
        }
    }
}

} // verus!
