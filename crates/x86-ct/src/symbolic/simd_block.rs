//! Verified basic-block checker (`check_simd_leaf_block_cert`) for `uses_simd == true`
//! leaf functions.
//!
//! Pure scalar functions (`uses_simd == false`) never execute this path and pay zero
//! vector-state overhead. Every `uses_simd == true` leaf function must:
//! - have no `alt_exit`, no `isr_frame_region`, no `pub_ranges`, no `releases`,
//! - execute strictly with `IF == Const(false)` and no `Call` / `Hlt` / `Iretq` / `Ud2` / `Rep` / ext ops,
//! - step `X86Inst::Simd(si)` via `step_sym_simd_inst` (preserving `spec_step_sym_simd_sound_at`,
//!   alignment, `!is_sink`, `!is_dma`, and `region_invs` disjointness),
//! - satisfy `func.block_entry_ymms[tb]` on every intra-function edge (with any `PubExpr` node
//!   strictly within `0..func.entry_func_node_len`), and
//! - satisfy zero-residue `func.exit_ymm` (`XMM6..15[127:0] == CallerXmm`, all volatile & upper
//!   halves `Const(0)`) on every `Ret`.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::isa::simd::*;
use crate::symbolic::block::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::simd::*;
use crate::symbolic::step::*;
use crate::symbolic::term::*;
use vstd::prelude::*;

verus! {

/// Checks `target` subsumes `actual` byte-for-byte, and that every `PubExpr` node in
/// `target` lies strictly inside the shared function-entry DAG prefix `0..entry_func_node_len`
/// so it evaluates identically under any `next_env` agreeing with `env` on `0..func.num_func_vars`.
pub open spec fn spec_ymm_edge_subsumes(
    target: Seq<AbsByte>,
    actual: Seq<AbsByte>,
    entry_func_node_len: int,
) -> bool {
    target.len() == 512
        && actual.len() == 512
        && (forall|i: int| 0 <= i < 512 ==> (
            #[trigger] spec_abs_byte_subsumes(target[i], actual[i])
            && match target[i] {
                AbsByte::PubExpr { node, .. } => (node as int) < entry_func_node_len,
                _ => true,
            }
        ))
}

pub fn check_ymm_edge_subsumes_exec(
    target: &SymYmmState,
    actual: &SymYmmState,
    entry_func_node_len: u16,
) -> (ok: bool)
    ensures
        ok ==> spec_ymm_edge_subsumes(target.bytes@, actual.bytes@, entry_func_node_len as int),
{
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            forall|k: int| 0 <= k < i ==> (
                #[trigger] spec_abs_byte_subsumes(target.bytes@[k], actual.bytes@[k])
                && match target.bytes@[k] {
                    AbsByte::PubExpr { node, .. } => (node as int) < (entry_func_node_len as int),
                    _ => true,
                }
            ),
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
            ) => n1 == n2 && b1 == b2 && n1 < entry_func_node_len,
            _ => false,
        };
        if !ok {
            return false;
        }
        proof {
            assert(spec_abs_byte_subsumes(target.bytes@[i as int], actual.bytes@[i as int]));
            assert(match target.bytes@[i as int] {
                AbsByte::PubExpr { node, .. } => (node as int) < (entry_func_node_len as int),
                _ => true,
            });
            assert forall|k: int| 0 <= k < (i as int) + 1 implies (
                #[trigger] spec_abs_byte_subsumes(target.bytes@[k], actual.bytes@[k])
                && match target.bytes@[k] {
                    AbsByte::PubExpr { node, .. } => (node as int) < (entry_func_node_len as int),
                    _ => true,
                }
            ) by {
                if k == (i as int) {
                    assert(spec_abs_byte_subsumes(target.bytes@[i as int], actual.bytes@[i as int]));
                }
            };
        }
        i += 1;
    }
    true
}

/// Checks whether `target` matches `actual` byte-for-byte with zero `PubExpr` nodes (used at `Ret`).
proof fn lemma_exit_ymm_subsumes_matches(
    nodes_exit: Seq<SymNode>,
    nodes_cur: Seq<SymNode>,
    target: Seq<AbsByte>,
    actual: Seq<AbsByte>,
    env_cur: PubEnv,
    exit_env: PubEnv,
    param_env: Seq<u8>,
    s_ymm: Seq<u8>,
)
    requires
        target.len() == 512,
        actual.len() == 512,
        spec_simd_exit_ymm_ok(target),
        forall|i: int| 0 <= i < 512 ==> #[trigger] spec_abs_byte_subsumes(target[i], actual[i]),
        s_ymm.len() == 512,
        forall|i: int| 0 <= i < 512 ==> sec_byte_matches(
            #[trigger] spec_instantiate_byte(nodes_cur, actual[i], env_cur),
            param_env,
            s_ymm[i],
        ),
    ensures
        forall|i: int| 0 <= i < 512 ==> sec_byte_matches(
            #[trigger] spec_instantiate_byte(nodes_exit, target[i], exit_env),
            param_env,
            s_ymm[i],
        ),
{
    assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(
        #[trigger] spec_instantiate_byte(nodes_exit, target[i], exit_env),
        param_env,
        s_ymm[i],
    ) by {
        assert(target[i] == spec_simd_exit_ymm_abs(i));
        assert(spec_abs_byte_subsumes(target[i], actual[i]));
        match target[i] {
            AbsByte::Const(c) => {
                assert(actual[i] == AbsByte::Const(c));
                assert(spec_instantiate_byte(nodes_exit, target[i], exit_env) == spec_instantiate_byte(nodes_cur, actual[i], env_cur));
            }
            AbsByte::CallerXmm(s) => {
                assert(actual[i] == AbsByte::CallerXmm(s));
                assert(spec_instantiate_byte(nodes_exit, target[i], exit_env) == spec_instantiate_byte(nodes_cur, actual[i], env_cur));
            }
            _ => assert(false),
        }
    };
}

proof fn lemma_mask_subset_zero_implies_subset(sub: u64, sup: u64)
    requires
        spec_mask_subset(sub, 0u64),
    ensures
        spec_mask_subset(sub, sup),
{
    assert forall|r: int| 0 <= r < 64 && spec_mask_has_region(sub, r) implies spec_mask_has_region(sup, r) by {
        lemma_mask_has_region_zero(r);
        assert(false);
    };
}

proof fn lemma_untouched_mem_holds_subset_zero(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    mask: u64,
    env: PubEnv,
    s_entry: SpecConcreteState,
    s_cur: SpecConcreteState,
)
    requires
        spec_mask_subset(mask, 0u64),
    ensures
        spec_untouched_mem_holds(nodes, regions, mask, env, s_entry, s_cur),
{
    lemma_untouched_mem_holds_zero(nodes, regions, env, s_entry, s_cur);
    lemma_untouched_mem_holds_subset(nodes, regions, mask, 0u64, env, s_entry, s_cur);
}

/// Proves `forall|i: int| 0 <= i < 512 ==> sec_byte_matches(spec_instantiate_byte(nodes, ymm[i], env), param_env, s_ymm[i])`
/// from `rel_matches(rel_y, param_env, s_dma)` and `s_ymm == s_dma.ymm`.
proof fn lemma_rel_ymm_bytes_match(
    nodes: Seq<SymNode>,
    ymm: Seq<AbsByte>,
    env: PubEnv,
    rel_y: SpecRelState,
    param_env: Seq<u8>,
    s_dma: SpecConcreteState,
    s_ymm: Seq<u8>,
)
    requires
        ymm.len() == 512,
        rel_y.ymm == Some(spec_instantiate_ymm(nodes, ymm, env)),
        rel_matches(rel_y, param_env, s_dma),
        s_ymm == s_dma.ymm,
    ensures
        forall|i: int| 0 <= i < 512 ==> sec_byte_matches(
            #[trigger] spec_instantiate_byte(nodes, ymm[i], env),
            param_env,
            s_ymm[i],
        ),
{
    let ry = spec_instantiate_ymm(nodes, ymm, env);
    assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(
        #[trigger] spec_instantiate_byte(nodes, ymm[i], env),
        param_env,
        s_ymm[i],
    ) by {
        assert(ry[i] == spec_instantiate_byte(nodes, ymm[i], env));
        assert(rel_y.ymm == Some(ry));
        assert(s_ymm[i] == s_dma.ymm[i]);
    };
}

/// Bridges `spec_ymm_edge_subsumes` and `spec_abs_ymm_wf` to the shared function-entry prefix.
proof fn lemma_ymm_edge_subsumes_wf(
    target: Seq<AbsByte>,
    actual: Seq<AbsByte>,
    entry_func_node_len: int,
    full_node_len: int,
)
    requires
        spec_ymm_edge_subsumes(target, actual, entry_func_node_len),
        spec_abs_ymm_wf(target, full_node_len),
    ensures
        spec_abs_ymm_wf(target, entry_func_node_len),
{
    assert forall|i: int| 0 <= i < 512 implies #[trigger] spec_abs_byte_wf(target[i], entry_func_node_len) by {
        assert(spec_abs_byte_wf(target[i], full_node_len));
        assert(spec_abs_byte_subsumes(target[i], actual[i]));
        if let AbsByte::PubExpr { node, .. } = target[i] {
            assert((node as int) < entry_func_node_len);
        }
    };
}

/// Proves `spec_instantiate_ymm` depends only on `env.vars` and `env.pub_mem`.
proof fn lemma_instantiate_ymm_same_sym(
    nodes: Seq<SymNode>,
    ymm: Seq<AbsByte>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        ymm.len() == 512,
        spec_abs_ymm_wf(ymm, nodes.len() as int),
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_instantiate_ymm(nodes, ymm, env1) == spec_instantiate_ymm(nodes, ymm, env2),
{
    assert forall|i: int| 0 <= i < 512 implies
        spec_instantiate_byte(nodes, ymm[i], env1) == spec_instantiate_byte(nodes, ymm[i], env2)
    by {
        assert(spec_abs_byte_wf(ymm[i], nodes.len() as int));
        if let AbsByte::PubExpr { node, .. } = ymm[i] {
            lemma_eval_node_same_sym(nodes, node as nat, env1, env2);
        }
    };
    assert(spec_instantiate_ymm(nodes, ymm, env1) =~= spec_instantiate_ymm(nodes, ymm, env2));
}

/// Bridges `spec_ymm_edge_subsumes` across a block edge where `next_env` agrees with `env_cur`
/// on `0..func.num_func_vars` and both DAGs share `0..entry_func_node_len`.
proof fn lemma_edge_ymm_subsumes_matches(
    func: FuncCert<'_>,
    cur_nodes: Seq<SymNode>,
    next_nodes: Seq<SymNode>,
    target: Seq<AbsByte>,
    actual: Seq<AbsByte>,
    env_cur: PubEnv,
    next_env: PubEnv,
    param_env: Seq<u8>,
    s_ymm: Seq<u8>,
)
    requires
        spec_ymm_edge_subsumes(target, actual, func.entry_func_node_len as int),
        spec_abs_ymm_wf(target, func.entry_func_node_len as int),
        (func.entry_func_node_len as nat) <= func.func_nodes@.len(),
        spec_nodes_wf(func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.num_func_vars as int),
        (func.entry_func_node_len as nat) <= cur_nodes.len(),
        (func.entry_func_node_len as nat) <= next_nodes.len(),
        cur_nodes.subrange(0, func.entry_func_node_len as int) == func.func_nodes@.subrange(0, func.entry_func_node_len as int),
        next_nodes.subrange(0, func.entry_func_node_len as int) == func.func_nodes@.subrange(0, func.entry_func_node_len as int),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env_cur),
        s_ymm.len() == 512,
        forall|i: int| 0 <= i < 512 ==> sec_byte_matches(
            #[trigger] spec_instantiate_byte(cur_nodes, actual[i], env_cur),
            param_env,
            s_ymm[i],
        ),
    ensures
        forall|i: int| 0 <= i < 512 ==> sec_byte_matches(
            #[trigger] spec_instantiate_byte(next_nodes, target[i], next_env),
            param_env,
            s_ymm[i],
        ),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(
        #[trigger] spec_instantiate_byte(next_nodes, target[i], next_env),
        param_env,
        s_ymm[i],
    ) by {
        assert(spec_abs_byte_subsumes(target[i], actual[i]));
        match target[i] {
            AbsByte::Secret => {}
            AbsByte::Const(c) => {
                assert(actual[i] == AbsByte::Const(c));
                assert(spec_instantiate_byte(next_nodes, target[i], next_env) == spec_instantiate_byte(cur_nodes, actual[i], env_cur));
            }
            AbsByte::Param(p) => {
                assert(actual[i] == AbsByte::Param(p));
                assert(spec_instantiate_byte(next_nodes, target[i], next_env) == spec_instantiate_byte(cur_nodes, actual[i], env_cur));
            }
            AbsByte::CallerXmm(s) => {
                assert(actual[i] == AbsByte::CallerXmm(s));
                assert(spec_instantiate_byte(next_nodes, target[i], next_env) == spec_instantiate_byte(cur_nodes, actual[i], env_cur));
            }
            AbsByte::PubExpr { node, byte_idx } => {
                assert(actual[i] == AbsByte::PubExpr { node, byte_idx });
                assert((node as int) < (func.entry_func_node_len as int));
                lemma_eval_node_prefix(entry_fn, cur_nodes, node as nat, env_cur);
                lemma_eval_node_prefix(entry_fn, next_nodes, node as nat, next_env);
                lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, node as nat, next_env, env_cur);
                assert(spec_instantiate_byte(next_nodes, target[i], next_env) == spec_instantiate_byte(cur_nodes, actual[i], env_cur));
            }
        }
    };
}

proof fn lemma_read_mem_rel_ymm(rel: SpecRelState, ry: Seq<SecByte>, addr: u64, w: Width)
    requires rel.ymm.is_none(),
    ensures spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..rel }, addr, w) == spec_read_mem_rel(rel, addr, w),
{
    reveal(spec_read_mem_rel);
}

proof fn lemma_write_mem_rel_ymm(rel: SpecRelState, ry: Seq<SecByte>, addr: u64, w: Width, sw: SecWord)
    requires rel.ymm.is_none(),
    ensures spec_write_mem_rel(SpecRelState { ymm: Some(ry), ..rel }, addr, w, sw) == spec_write_mem_rel(rel, addr, w, sw),
{
    reveal(spec_write_mem_rel);
}

proof fn lemma_write_loc_ct_ymm(rel: SpecRelState, ry: Seq<SecByte>, loc: DstLoc, w: Width, has_rex: bool, sw: SecWord, flags: RelFlags, next_rip: u64)
    requires rel.ymm.is_none(),
    ensures ({
        let rel_y = SpecRelState { ymm: Some(ry), ..rel };
        match spec_write_loc_ct(rel, loc, w, has_rex, sw, flags, next_rip) {
            None => spec_write_loc_ct(rel_y, loc, w, has_rex, sw, flags, next_rip).is_none(),
            Some(p) => p.ymm.is_none()
                && spec_write_loc_ct(rel_y, loc, w, has_rex, sw, flags, next_rip)
                    == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    }),
{
    reveal(spec_write_loc_ct);
    reveal(spec_write_mem_rel);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_obs_preserves_ymm_group_a(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
            | X86Inst::Cqo { .. } | X86Inst::Lea { .. } | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. }),
    ensures
        spec_step_obs_raw_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel }) == spec_step_obs_raw_ct(inst, inst_len, rel),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    reveal(spec_step_obs_raw_ct);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            assert(spec_step_mov_basic_obs_ct(inst, inst_len, rel_y) == spec_step_mov_basic_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_mov_basic_obs_ct); };
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            assert(spec_step_sext_lea_obs_ct(inst, inst_len, rel_y) == spec_step_sext_lea_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_sext_lea_obs_ct); };
        }
        X86Inst::AluBin { .. } => {
            assert(spec_step_alu_bin_obs_ct(inst, inst_len, rel_y) == spec_step_alu_bin_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_alu_bin_obs_ct); };
        }
        X86Inst::AluUnary { .. } => {
            assert(spec_step_alu_unary_obs_ct(inst, inst_len, rel_y) == spec_step_alu_unary_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_alu_unary_obs_ct); };
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_scalar_obs_preserves_ymm_group_b1(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }
            | X86Inst::Mul { .. } | X86Inst::Div { .. } | X86Inst::Mulx { .. } | X86Inst::Adcx { .. }
            | X86Inst::Adox { .. }),
    ensures
        spec_step_obs_raw_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel }) == spec_step_obs_raw_ct(inst, inst_len, rel),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    reveal(spec_step_obs_raw_ct);
    match inst {
        X86Inst::Shift { .. } => {
            assert(spec_step_shift_obs_ct(inst, inst_len, rel_y) == spec_step_shift_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_shift_obs_ct); };
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            assert(spec_step_dshift_bt_obs_ct(inst, inst_len, rel_y) == spec_step_dshift_bt_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_dshift_bt_obs_ct); };
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            assert(spec_step_mul_div_obs_ct(inst, inst_len, rel_y) == spec_step_mul_div_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_mul_div_obs_ct); };
        }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
            assert(spec_step_bmi2_adx_obs_ct(inst, inst_len, rel_y) == spec_step_bmi2_adx_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_bmi2_adx_obs_ct); };
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_scalar_obs_preserves_ymm_group_b2(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }
            | X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave | X86Inst::Jmp { .. }
            | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret | X86Inst::Xchg { .. }
            | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
    ensures
        spec_step_obs_raw_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel }) == spec_step_obs_raw_ct(inst, inst_len, rel),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    reveal(spec_step_obs_raw_ct);
    match inst {
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            assert(spec_step_misc_cond_obs_ct(inst, inst_len, rel_y) == spec_step_misc_cond_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_misc_cond_obs_ct); };
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            assert(spec_step_stack_branch_obs_ct(inst, inst_len, rel_y) == spec_step_stack_branch_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_stack_branch_obs_ct); };
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            assert(spec_step_rmw_obs_ct(inst, inst_len, rel_y) == spec_step_rmw_obs_ct(inst, inst_len, rel)) by { reveal(spec_step_rmw_obs_ct); };
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_scalar_obs_preserves_ymm(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
    ry: Seq<SecByte>,
)
    requires
        rel.ymm.is_none(),
        !matches!(inst, X86Inst::Simd(_) | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq),
        !matches!(inst, X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_obs_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel }) == spec_step_obs_ct(inst, inst_len, rel),
{
    lemma_scalar_step_preserves_ymm_ct(inst, inst_len, rel, ry);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
        | X86Inst::Cqo { .. } | X86Inst::Lea { .. } | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => {
            lemma_scalar_obs_preserves_ymm_group_a(inst, inst_len, rel, ry);
        }
        X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }
        | X86Inst::Mul { .. } | X86Inst::Div { .. } | X86Inst::Mulx { .. } | X86Inst::Adcx { .. }
        | X86Inst::Adox { .. } => {
            lemma_scalar_obs_preserves_ymm_group_b1(inst, inst_len, rel, ry);
        }
        _ => {
            lemma_scalar_obs_preserves_ymm_group_b2(inst, inst_len, rel, ry);
        }
    }
    reveal(spec_step_obs_ct);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_misc_cond(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }),
        spec_step_misc_cond_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_misc_cond_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_misc_cond_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_misc_cond_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|a: u64, w: Width| spec_read_mem_rel(rel_y, a, w) == spec_read_mem_rel(rel, a, w) by { lemma_read_mem_rel_ymm(rel, ry, a, w); };
    assert forall|loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64|
        match #[trigger] spec_write_loc_ct(rel, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(rel_y, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(rel_y, loc, w, hr, sw, fl, nr) == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(rel, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_misc_cond_ct);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_xchg_xadd(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Xchg { .. } | X86Inst::Xadd { .. }),
        spec_step_rmw_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_rmw_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_rmw_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_rmw_ct(inst, inst_len, rel).unwrap() }),
{
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, a: u64, w: Width, sw: SecWord| r.ymm.is_none() implies
        #[trigger] spec_write_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w, sw) == spec_write_mem_rel(r, a, w, sw)
    by { lemma_write_mem_rel_ymm(r, ry, a, w, sw); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_rmw_ct);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_scalar_step_preserves_ymm_cmpxchg(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Cmpxchg { .. }),
        spec_step_rmw_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_rmw_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_rmw_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_rmw_ct(inst, inst_len, rel).unwrap() }),
{
    reveal(spec_step_rmw_ct);
    if let X86Inst::Cmpxchg { width, has_rex, dst, src_reg } = inst {
        let fallthrough = rel.rip.wrapping_add(inst_len);
        let rel_y = SpecRelState { ymm: Some(ry), ..rel };
        reveal(spec_resolve_rm_ct);
        let (loc, _) = spec_resolve_rm_ct(rel, dst, width, fallthrough).unwrap();
        if let DstLoc::MemLoc(ea) = loc {
            lemma_read_mem_rel_ymm(rel, ry, ea, width);
        }
        let sw_d = spec_read_loc_ct(rel, loc, width, has_rex).unwrap();
        let sw_s = spec_read_reg_rel(rel.regs, src_reg, width, has_rex);
        let sw_acc = spec_read_reg_rel(rel.regs, 0u8, width, true);
        let v_acc = spec_word_to_public(sw_acc, width).unwrap();
        let vd = spec_word_to_public(sw_d, width).unwrap();
        let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, false);
        let eq = f_out.zf;
        let rf_out = RelFlags {
            cf: SecBit::Public(f_out.cf),
            pf: SecBit::Public(f_out.pf),
            af: SecBit::Public(f_out.af),
            zf: SecBit::Public(f_out.zf),
            sf: SecBit::Public(f_out.sf),
            of: SecBit::Public(f_out.of),
            df: rel.flags.df,
        };
        match loc {
            DstLoc::MemLoc(_) => {
                let regs_acc = if eq { rel.regs } else { spec_write_reg_rel(rel.regs, 0u8, width, true, sw_d) };
                let rel_acc = SpecRelState { regs: regs_acc, ..rel };
                let sw_w = if eq { sw_s } else { sw_d };
                assert(SpecRelState { regs: regs_acc, ..rel_y } == SpecRelState { ymm: Some(ry), ..rel_acc });
                lemma_write_loc_ct_ymm(rel_acc, ry, loc, width, has_rex, sw_w, rf_out, fallthrough);
            }
            DstLoc::RegLoc(_) => {
                if eq {
                    lemma_write_loc_ct_ymm(rel, ry, loc, width, has_rex, sw_s, rf_out, fallthrough);
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_scalar_step_preserves_ymm_rmw(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
        spec_step_rmw_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_rmw_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_rmw_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_rmw_ct(inst, inst_len, rel).unwrap() }),
{
    match inst {
        X86Inst::Cmpxchg { .. } => lemma_scalar_step_preserves_ymm_cmpxchg(inst, inst_len, rel, ry),
        _ => lemma_scalar_step_preserves_ymm_xchg_xadd(inst, inst_len, rel, ry),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_mov(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
            | X86Inst::Cqo { .. } | X86Inst::Lea { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            assert(spec_step_mov_basic_ct(inst, inst_len, rel).unwrap().ymm.is_none()
                && spec_step_mov_basic_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_mov_basic_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_mov_basic_ct); };
        }
        _ => {
            assert(spec_step_sext_lea_ct(inst, inst_len, rel).unwrap().ymm.is_none()
                && spec_step_sext_lea_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_sext_lea_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_sext_lea_ct); };
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_scalar_step_preserves_ymm_alu_bin_reg(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        match inst {
            X86Inst::AluBin { dst: RegOrMem::Reg(_), .. } => true,
            _ => false,
        },
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_alu_bin_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_alu_bin_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_alu_bin_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_alu_bin_ct); };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_scalar_step_preserves_ymm_alu_bin_mem_cmp(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        match inst {
            X86Inst::AluBin { bin_op, dst: RegOrMem::Mem(_), .. } => bin_op == AluOp::Cmp || bin_op == AluOp::Test,
            _ => false,
        },
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    reveal(spec_step_inst_ct);
    assert(spec_step_alu_bin_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_alu_bin_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_alu_bin_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_alu_bin_ct); };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_scalar_step_preserves_ymm_alu_bin_mem_wr(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        match inst {
            X86Inst::AluBin { bin_op, dst: RegOrMem::Mem(_), .. } => bin_op != AluOp::Cmp && bin_op != AluOp::Test,
            _ => false,
        },
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_alu_bin_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_alu_bin_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_alu_bin_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_alu_bin_ct); };
}

proof fn lemma_scalar_step_preserves_ymm_alu_bin_mem(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        match inst {
            X86Inst::AluBin { dst: RegOrMem::Mem(_), .. } => true,
            _ => false,
        },
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    match inst {
        X86Inst::AluBin { bin_op: AluOp::Cmp, .. } | X86Inst::AluBin { bin_op: AluOp::Test, .. } => {
            lemma_scalar_step_preserves_ymm_alu_bin_mem_cmp(inst, inst_len, rel, ry);
        }
        _ => {
            lemma_scalar_step_preserves_ymm_alu_bin_mem_wr(inst, inst_len, rel, ry);
        }
    }
}

proof fn lemma_scalar_step_preserves_ymm_alu_bin(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::AluBin { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    match inst {
        X86Inst::AluBin { dst: RegOrMem::Reg(_), .. } => lemma_scalar_step_preserves_ymm_alu_bin_reg(inst, inst_len, rel, ry),
        _ => lemma_scalar_step_preserves_ymm_alu_bin_mem(inst, inst_len, rel, ry),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_alu_unary(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::AluUnary { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_alu_unary_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_alu_unary_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_alu_unary_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_alu_unary_ct); };
}

proof fn lemma_scalar_step_preserves_ymm_alu(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::AluBin { .. } | X86Inst::AluUnary { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    match inst {
        X86Inst::AluBin { .. } => lemma_scalar_step_preserves_ymm_alu_bin(inst, inst_len, rel, ry),
        _ => lemma_scalar_step_preserves_ymm_alu_unary(inst, inst_len, rel, ry),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_shift(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Shift { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_shift_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_shift_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_shift_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_shift_ct); };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_dshift_bt(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_dshift_bt_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_dshift_bt_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_dshift_bt_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_dshift_bt_ct); };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_mul_div(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Mul { .. } | X86Inst::Div { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_mul_div_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_mul_div_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_mul_div_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_mul_div_ct); };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_bmi2_adx(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_bmi2_adx_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_bmi2_adx_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_bmi2_adx_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_bmi2_adx_ct); };
}

proof fn lemma_scalar_step_preserves_ymm_shift_mul(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }
            | X86Inst::Mul { .. } | X86Inst::Div { .. } | X86Inst::Mulx { .. } | X86Inst::Adcx { .. }
            | X86Inst::Adox { .. }),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    match inst {
        X86Inst::Shift { .. } => lemma_scalar_step_preserves_ymm_shift(inst, inst_len, rel, ry),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => lemma_scalar_step_preserves_ymm_dshift_bt(inst, inst_len, rel, ry),
        X86Inst::Mul { .. } | X86Inst::Div { .. } => lemma_scalar_step_preserves_ymm_mul_div(inst, inst_len, rel, ry),
        _ => lemma_scalar_step_preserves_ymm_bmi2_adx(inst, inst_len, rel, ry),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_preserves_ymm_branch(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        matches!(inst, X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    let rel_y = SpecRelState { ymm: Some(ry), ..rel };
    assert forall|r: SpecRelState, a: u64, w: Width| r.ymm.is_none() implies
        #[trigger] spec_read_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w) == spec_read_mem_rel(r, a, w)
    by { lemma_read_mem_rel_ymm(r, ry, a, w); };
    assert forall|r: SpecRelState, a: u64, w: Width, sw: SecWord| r.ymm.is_none() implies
        #[trigger] spec_write_mem_rel(SpecRelState { ymm: Some(ry), ..r }, a, w, sw) == spec_write_mem_rel(r, a, w, sw)
    by { lemma_write_mem_rel_ymm(r, ry, a, w, sw); };
    assert forall|r: SpecRelState, loc: DstLoc, w: Width, hr: bool, sw: SecWord, fl: RelFlags, nr: u64| r.ymm.is_none() implies
        match #[trigger] spec_write_loc_ct(r, loc, w, hr, sw, fl, nr) {
            None => spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr).is_none(),
            Some(p) => p.ymm.is_none() && spec_write_loc_ct(SpecRelState { ymm: Some(ry), ..r }, loc, w, hr, sw, fl, nr)
                == Some(SpecRelState { ymm: Some(ry), ..p }),
        }
    by { lemma_write_loc_ct_ymm(r, ry, loc, w, hr, sw, fl, nr); };
    reveal(spec_step_inst_ct);
    assert(spec_step_stack_branch_ct(inst, inst_len, rel).unwrap().ymm.is_none()
        && spec_step_stack_branch_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..spec_step_stack_branch_ct(inst, inst_len, rel).unwrap() })) by { reveal(spec_step_stack_branch_ct); };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_scalar_step_preserves_ymm_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState, ry: Seq<SecByte>)
    requires
        rel.ymm.is_none(),
        !matches!(inst, X86Inst::Simd(_) | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq),
        !matches!(inst, X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        spec_step_inst_ct(inst, inst_len, rel).unwrap().ymm.is_none(),
        spec_step_inst_ct(inst, inst_len, SpecRelState { ymm: Some(ry), ..rel })
            == Some(SpecRelState { ymm: Some(ry), ..spec_step_inst_ct(inst, inst_len, rel).unwrap() }),
{
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
        | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            lemma_scalar_step_preserves_ymm_mov(inst, inst_len, rel, ry);
        }
        X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => {
            lemma_scalar_step_preserves_ymm_alu(inst, inst_len, rel, ry);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            reveal(spec_step_inst_ct);
            lemma_scalar_step_preserves_ymm_misc_cond(inst, inst_len, rel, ry);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(spec_step_inst_ct);
            lemma_scalar_step_preserves_ymm_rmw(inst, inst_len, rel, ry);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            lemma_scalar_step_preserves_ymm_branch(inst, inst_len, rel, ry);
        }
        _ => {
            lemma_scalar_step_preserves_ymm_shift_mul(inst, inst_len, rel, ry);
        }
    }
}

pub(crate) proof fn lemma_scalar_step_preserves_ymm(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
    ry: Seq<SecByte>,
)
    requires
        rel.ymm.is_none(),
        !matches!(inst, X86Inst::Simd(_) | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq),
        !matches!(inst, X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
        spec_step_inst_ct(inst, inst_len, rel).is_some(),
    ensures
        ({
            let rel_y = SpecRelState { ymm: Some(ry), ..rel };
            let post = spec_step_inst_ct(inst, inst_len, rel).unwrap();
            post.ymm.is_none()
                && spec_step_inst_ct(inst, inst_len, rel_y) == Some(SpecRelState { ymm: Some(ry), ..post })
                && spec_step_obs_ct(inst, inst_len, rel_y) == spec_step_obs_ct(inst, inst_len, rel)
        }),
{
    lemma_scalar_step_preserves_ymm_ct(inst, inst_len, rel, ry);
    lemma_scalar_obs_preserves_ymm(inst, inst_len, rel, ry);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_eval_preserves_ymm_a(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    s_post: SpecConcreteState,
    obs: SpecObs,
)
    requires
        matches!(inst, X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
            | X86Inst::Cqo { .. } | X86Inst::Lea { .. } | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. }),
        eval_inst_ext_spec(inst, inst_len, ext, s) == Some((s_post, obs)),
    ensures
        s_post.ymm == s.ymm,
        s_post.irq_handler_rip == s.irq_handler_rip,
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => { reveal(eval_mov_basic_spec); }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => { reveal(eval_sext_lea_spec); }
        X86Inst::AluBin { .. } => { reveal(eval_alu_bin_spec); }
        X86Inst::AluUnary { .. } => { reveal(eval_alu_unary_spec); }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_eval_preserves_ymm_b(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    s_post: SpecConcreteState,
    obs: SpecObs,
)
    requires
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }
            | X86Inst::Mul { .. } | X86Inst::Div { .. } | X86Inst::Mulx { .. } | X86Inst::Adcx { .. }
            | X86Inst::Adox { .. } | X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }
            | X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
            | X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
        eval_inst_ext_spec(inst, inst_len, ext, s) == Some((s_post, obs)),
    ensures
        s_post.ymm == s.ymm,
        s_post.irq_handler_rip == s.irq_handler_rip,
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    match inst {
        X86Inst::Shift { .. } => { reveal(eval_shift_spec); }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => { reveal(eval_dshift_bt_spec); }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => { reveal(eval_mul_div_spec); }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => { reveal(eval_bmi2_adx_spec); }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => { reveal(eval_misc_cond_spec); }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => { reveal(eval_stack_branch_spec); }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => { reveal(eval_rmw_spec); }
        _ => {}
    }
}

proof fn lemma_scalar_eval_preserves_ymm(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    s_post: SpecConcreteState,
    obs: SpecObs,
)
    requires
        !matches!(inst, X86Inst::Simd(_) | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq),
        !matches!(inst, X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
        eval_inst_ext_spec(inst, inst_len, ext, s) == Some((s_post, obs)),
    ensures
        s_post.ymm == s.ymm,
        s_post.irq_handler_rip == s.irq_handler_rip,
{
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
        | X86Inst::Cqo { .. } | X86Inst::Lea { .. } | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => {
            lemma_scalar_eval_preserves_ymm_a(inst, inst_len, ext, s, s_post, obs);
        }
        _ => {
            lemma_scalar_eval_preserves_ymm_b(inst, inst_len, ext, s, s_post, obs);
        }
    }
}

proof fn lemma_mem_helpers_irq_irrel(s1: SpecConcreteState, s2: SpecConcreteState)
    requires
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
    ensures
        forall|addr: MemAddr, nr: u64|
            #[trigger] spec_eval_addr_concrete(s2, addr, nr) == spec_eval_addr_concrete(s1, addr, nr),
        forall|ea: u64, w: Width|
            #[trigger] spec_read_mem_concrete(s2, ea, w) == spec_read_mem_concrete(s1, ea, w),
        forall|ea: u64, w: Width, val: u64|
            #[trigger] spec_write_mem_concrete(s2, ea, w, val) == spec_write_mem_concrete(s1, ea, w, val),
        forall|loc: DstLoc, w: Width, hr: bool|
            #[trigger] spec_read_loc_concrete(s2, loc, w, hr) == spec_read_loc_concrete(s1, loc, w, hr),
        forall|ea: u64, n: nat|
            #[trigger] spec_read_vec_mem_concrete(s2, ea, n) == spec_read_vec_mem_concrete(s1, ea, n),
        forall|ea: u64, n: nat, val: Seq<u8>|
            #[trigger] spec_write_vec_mem_concrete(s2, ea, n, val) == spec_write_vec_mem_concrete(s1, ea, n, val),
        forall|loc: DstLoc, w: Width, hr: bool, val: u64, fl: ArchFlags, nr: u64|
            match (#[trigger] spec_write_loc_concrete(s1, loc, w, hr, val, fl, nr), spec_write_loc_concrete(s2, loc, w, hr, val, fl, nr)) {
                (None, None) => true,
                (Some(n1), Some(n2)) => n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 }),
                _ => false,
            },
{
    assert forall|addr: MemAddr, nr: u64|
        #[trigger] spec_eval_addr_concrete(s2, addr, nr) == spec_eval_addr_concrete(s1, addr, nr)
    by {};
    assert forall|ea: u64, w: Width|
        #[trigger] spec_read_mem_concrete(s2, ea, w) == spec_read_mem_concrete(s1, ea, w)
    by { reveal(spec_read_mem_concrete); };
    assert forall|ea: u64, w: Width, val: u64|
        #[trigger] spec_write_mem_concrete(s2, ea, w, val) == spec_write_mem_concrete(s1, ea, w, val)
    by { reveal(spec_write_mem_concrete); };
    assert forall|loc: DstLoc, w: Width, hr: bool|
        #[trigger] spec_read_loc_concrete(s2, loc, w, hr) == spec_read_loc_concrete(s1, loc, w, hr)
    by { reveal(spec_read_mem_concrete); };
    assert forall|ea: u64, n: nat|
        #[trigger] spec_read_vec_mem_concrete(s2, ea, n) == spec_read_vec_mem_concrete(s1, ea, n)
    by {};
    assert forall|ea: u64, n: nat, val: Seq<u8>|
        #[trigger] spec_write_vec_mem_concrete(s2, ea, n, val) == spec_write_vec_mem_concrete(s1, ea, n, val)
    by {};
    assert forall|loc: DstLoc, w: Width, hr: bool, val: u64, fl: ArchFlags, nr: u64|
        match (#[trigger] spec_write_loc_concrete(s1, loc, w, hr, val, fl, nr), spec_write_loc_concrete(s2, loc, w, hr, val, fl, nr)) {
            (None, None) => true,
            (Some(n1), Some(n2)) => n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 }),
            _ => false,
        }
    by { reveal(spec_write_loc_concrete); };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_inst_irq_irrel_mov(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
            | X86Inst::Cqo { .. } | X86Inst::Lea { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    lemma_mem_helpers_irq_irrel(s1, s2);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => { reveal(eval_mov_basic_spec); }
        _ => { reveal(eval_sext_lea_spec); }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_alu(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::AluBin { .. } | X86Inst::AluUnary { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    lemma_mem_helpers_irq_irrel(s1, s2);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    match inst {
        X86Inst::AluBin { .. } => { reveal(eval_alu_bin_spec); }
        _ => { reveal(eval_alu_unary_spec); }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_shift(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    lemma_mem_helpers_irq_irrel(s1, s2);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    match inst {
        X86Inst::Shift { .. } => { reveal(eval_shift_spec); }
        _ => { reveal(eval_dshift_bt_spec); }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_mul_bmi(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::Mul { .. } | X86Inst::Div { .. } | X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    lemma_mem_helpers_irq_irrel(s1, s2);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    match inst {
        X86Inst::Mul { .. } | X86Inst::Div { .. } => { reveal(eval_mul_div_spec); }
        _ => { reveal(eval_bmi2_adx_spec); }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_misc(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    lemma_mem_helpers_irq_irrel(s1, s2);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_misc_cond_spec);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_stack(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    lemma_mem_helpers_irq_irrel(s1, s2);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_stack_branch_spec);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_eval_inst_irq_irrel_rmw(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    assert forall|a: SpecConcreteState, b: SpecConcreteState, loc: DstLoc, w: Width, hr: bool, val: u64, fl: ArchFlags, nr: u64|
        b == (SpecConcreteState { irq_handler_rip: b.irq_handler_rip, ..a }) implies
        match (#[trigger] spec_write_loc_concrete(a, loc, w, hr, val, fl, nr), #[trigger] spec_write_loc_concrete(b, loc, w, hr, val, fl, nr)) {
            (None, None) => true,
            (Some(n1), Some(n2)) => n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 }),
            _ => false,
        }
    by {
        reveal(spec_write_loc_concrete);
        reveal(spec_write_mem_concrete);
    };
    assert forall|a: SpecConcreteState, b: SpecConcreteState, ea: u64, w: Width|
        b == (SpecConcreteState { irq_handler_rip: b.irq_handler_rip, ..a }) implies
        #[trigger] spec_read_mem_concrete(b, ea, w) == #[trigger] spec_read_mem_concrete(a, ea, w)
    by { reveal(spec_read_mem_concrete); };
    assert forall|a: SpecConcreteState, b: SpecConcreteState, ea: u64, w: Width, val: u64|
        b == (SpecConcreteState { irq_handler_rip: b.irq_handler_rip, ..a }) implies
        #[trigger] spec_write_mem_concrete(b, ea, w, val) == #[trigger] spec_write_mem_concrete(a, ea, w, val)
    by { reveal(spec_write_mem_concrete); };
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_eval_inst_irq_irrel_simd_ls(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si,
            SimdInst::VmovdquLoad { .. } | SimdInst::VmovdquStore { .. }
            | SimdInst::VmovdqaLoad { .. } | SimdInst::VmovdqaStore { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_simd_inst_spec);
    assert(s2.regs == s1.regs && s2.ymm == s1.ymm && s2.flags == s1.flags && s2.if_flag == s1.if_flag);
    assert(s2.rip == s1.rip && s2.mem == s1.mem && s2.mem_readable == s1.mem_readable);
    assert(s2.mem_writable == s1.mem_writable && s2.mem_sink == s1.mem_sink);
    let ft = s1.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdquLoad { src: a, .. }
        | SimdInst::VmovdquStore { dst: a, .. }
        | SimdInst::VmovdqaLoad { src: a, .. }
        | SimdInst::VmovdqaStore { dst: a, .. } => {
            assert(spec_eval_addr_concrete(s2, a, ft) == spec_eval_addr_concrete(s1, a, ft));
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_eval_inst_irq_irrel_simd_movdq(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si,
            SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
            | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_simd_inst_spec);
    reveal(spec_read_mem_concrete);
    reveal(spec_write_mem_concrete);
    assert(s2.regs == s1.regs && s2.ymm == s1.ymm && s2.flags == s1.flags && s2.if_flag == s1.if_flag);
    assert(s2.rip == s1.rip && s2.mem == s1.mem && s2.mem_readable == s1.mem_readable);
    assert(s2.mem_writable == s1.mem_writable && s2.mem_sink == s1.mem_sink);
    let ft = s1.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdToXmm { src: RegOrMem::Mem(a), .. }
        | SimdInst::VmovqToXmm { src: RegOrMem::Mem(a), .. }
        | SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(a), .. }
        | SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(a), .. } => {
            assert(spec_eval_addr_concrete(s2, a, ft) == spec_eval_addr_concrete(s1, a, ft));
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_simd_bcast(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si, SimdInst::Vpbroadcast { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_simd_inst_spec);
    assert(s2.regs == s1.regs && s2.ymm == s1.ymm && s2.flags == s1.flags && s2.if_flag == s1.if_flag);
    assert(s2.rip == s1.rip && s2.mem == s1.mem && s2.mem_readable == s1.mem_readable);
    assert(s2.mem_writable == s1.mem_writable && s2.mem_sink == s1.mem_sink);
    let ft = s1.rip.wrapping_add(inst_len);
    match si {
        SimdInst::Vpbroadcast { elem, src_is_mem: true, src_mem: a, .. } => {
            assert(spec_eval_addr_concrete(s2, a, ft) == spec_eval_addr_concrete(s1, a, ft));
            if let Some(ea) = spec_eval_addr_concrete(s1, a, ft) {
                assert(spec_read_mem_concrete(s2, ea, spec_elem_width(elem)) == spec_read_mem_concrete(s1, ea, spec_elem_width(elem))) by {
                    reveal(spec_read_mem_concrete);
                };
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_simd_bcasti128(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si, SimdInst::Vbroadcasti128 { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_simd_inst_spec);
    assert(s2.regs == s1.regs && s2.ymm == s1.ymm && s2.flags == s1.flags && s2.if_flag == s1.if_flag);
    assert(s2.rip == s1.rip && s2.mem == s1.mem && s2.mem_readable == s1.mem_readable);
    assert(s2.mem_writable == s1.mem_writable && s2.mem_sink == s1.mem_sink);
    let ft = s1.rip.wrapping_add(inst_len);
    match si {
        SimdInst::Vbroadcasti128 { src: a, .. } => {
            assert(spec_eval_addr_concrete(s2, a, ft) == spec_eval_addr_concrete(s1, a, ft));
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_inst_irq_irrel_simd_extracti128(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si, SimdInst::Vextracti128 { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_simd_inst_spec);
    assert(s2.regs == s1.regs && s2.ymm == s1.ymm && s2.flags == s1.flags && s2.if_flag == s1.if_flag);
    assert(s2.rip == s1.rip && s2.mem == s1.mem && s2.mem_readable == s1.mem_readable);
    assert(s2.mem_writable == s1.mem_writable && s2.mem_sink == s1.mem_sink);
    let ft = s1.rip.wrapping_add(inst_len);
    match si {
        SimdInst::Vextracti128 { dst_is_mem: true, dst_mem: a, .. } => {
            assert(spec_eval_addr_concrete(s2, a, ft) == spec_eval_addr_concrete(s1, a, ft));
        }
        _ => {}
    }
}

proof fn lemma_eval_inst_irq_irrel_simd_bcast_ext(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si,
            SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. }
            | SimdInst::Vextracti128 { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    match si {
        SimdInst::Vpbroadcast { .. } => lemma_eval_inst_irq_irrel_simd_bcast(si, inst_len, ext, s1, s2),
        SimdInst::Vbroadcasti128 { .. } => lemma_eval_inst_irq_irrel_simd_bcasti128(si, inst_len, ext, s1, s2),
        _ => lemma_eval_inst_irq_irrel_simd_extracti128(si, inst_len, ext, s1, s2),
    }
}

proof fn lemma_eval_inst_irq_irrel_simd_mbe(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si,
            SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
            | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }
            | SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. }
            | SimdInst::Vextracti128 { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    match si {
        SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
        | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. } => {
            lemma_eval_inst_irq_irrel_simd_movdq(si, inst_len, ext, s1, s2);
        }
        _ => lemma_eval_inst_irq_irrel_simd_bcast_ext(si, inst_len, ext, s1, s2),
    }
}

proof fn lemma_eval_inst_irq_irrel_simd_mem(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        matches!(si,
            SimdInst::VmovdquLoad { .. } | SimdInst::VmovdquStore { .. }
            | SimdInst::VmovdqaLoad { .. } | SimdInst::VmovdqaStore { .. }
            | SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
            | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }
            | SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. }
            | SimdInst::Vextracti128 { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    match si {
        SimdInst::VmovdquLoad { .. } | SimdInst::VmovdquStore { .. }
        | SimdInst::VmovdqaLoad { .. } | SimdInst::VmovdqaStore { .. } => {
            lemma_eval_inst_irq_irrel_simd_ls(si, inst_len, ext, s1, s2);
        }
        _ => lemma_eval_inst_irq_irrel_simd_mbe(si, inst_len, ext, s1, s2),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_eval_inst_irq_irrel_simd_reg(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        !matches!(si,
            SimdInst::VmovdquLoad { .. } | SimdInst::VmovdquStore { .. }
            | SimdInst::VmovdqaLoad { .. } | SimdInst::VmovdqaStore { .. }
            | SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
            | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }
            | SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. }
            | SimdInst::Vextracti128 { .. }),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_simd_inst_spec);
    assert(s2.regs == s1.regs && s2.ymm == s1.ymm && s2.flags == s1.flags && s2.if_flag == s1.if_flag);
    assert(s2.rip == s1.rip && s2.mem == s1.mem && s2.mem_readable == s1.mem_readable);
    assert(s2.mem_writable == s1.mem_writable && s2.mem_sink == s1.mem_sink);
    let ft = s1.rip.wrapping_add(inst_len);
    match si {
        SimdInst::SimdBin { src2_is_mem: true, src2_mem: a, .. }
        | SimdInst::SimdShuffleImm { src_is_mem: true, src_mem: a, .. }
        | SimdInst::SimdBinImm { src2_is_mem: true, src2_mem: a, .. } => {
            assert(spec_eval_addr_concrete(s2, a, ft) == spec_eval_addr_concrete(s1, a, ft));
        }
        _ => {}
    }
}

proof fn lemma_eval_inst_irq_irrel_simd(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    match si {
        SimdInst::VmovdquLoad { .. } | SimdInst::VmovdquStore { .. }
        | SimdInst::VmovdqaLoad { .. } | SimdInst::VmovdqaStore { .. }
        | SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. }
        | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }
        | SimdInst::Vpbroadcast { .. } | SimdInst::Vbroadcasti128 { .. }
        | SimdInst::Vextracti128 { .. } => lemma_eval_inst_irq_irrel_simd_mem(si, inst_len, ext, s1, s2),
        _ => lemma_eval_inst_irq_irrel_simd_reg(si, inst_len, ext, s1, s2),
    }
}

proof fn lemma_eval_inst_irq_irrel(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        !matches!(inst, X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq
            | X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. }
            | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        eval_inst_ext_spec(inst, inst_len, ext, s2).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s1).is_some(),
        ({
            let n1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let n2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 })
        }),
{
    match inst {
        X86Inst::Simd(si) => lemma_eval_inst_irq_irrel_simd(si, inst_len, ext, s1, s2),
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
        | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            lemma_eval_inst_irq_irrel_mov(inst, inst_len, ext, s1, s2);
        }
        X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => {
            lemma_eval_inst_irq_irrel_alu(inst, inst_len, ext, s1, s2);
        }
        X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            lemma_eval_inst_irq_irrel_shift(inst, inst_len, ext, s1, s2);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } | X86Inst::Mulx { .. } | X86Inst::Adcx { .. }
        | X86Inst::Adox { .. } => {
            lemma_eval_inst_irq_irrel_mul_bmi(inst, inst_len, ext, s1, s2);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            lemma_eval_inst_irq_irrel_misc(inst, inst_len, ext, s1, s2);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            lemma_eval_inst_irq_irrel_stack(inst, inst_len, ext, s1, s2);
        }
        _ => {
            lemma_eval_inst_irq_irrel_rmw(inst, inst_len, ext, s1, s2);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_simd_store_mem_frame(
    si: SimdInst,
    inst_len: u64,
    ea: u64,
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
    obs: SpecObs,
)
    requires
        spec_simd_is_mem_store(si),
        spec_eval_addr_concrete(s_pre, spec_simd_store_addr(si), s_pre.rip.wrapping_add(inst_len)) == Some(ea),
        eval_simd_inst_spec(si, inst_len, s_pre) == Some((s_post, obs)),
    ensures
        forall|a: u64| (a as int) < (ea as int) || (a as int) >= (ea as int) + spec_simd_store_len(si) ==>
            s_post.mem[a] == s_pre.mem[a],
{
    reveal(eval_simd_inst_spec);
    reveal(spec_write_mem_concrete);
    assert forall|a: u64| (a as int) < (ea as int) || (a as int) >= (ea as int) + spec_simd_store_len(si) implies
        s_post.mem[a] == s_pre.mem[a]
    by {
        lemma_all_u64_set_contains(a);
        match si {
            SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. } => {
                assert(spec_simd_store_len(si) == 4);
            }
            SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. } => {
                assert(spec_simd_store_len(si) == 8);
            }
            SimdInst::VmovdquStore { is_256, .. } | SimdInst::VmovdqaStore { is_256, .. } => {
                assert(spec_simd_store_len(si) == if is_256 { 32int } else { 16int });
            }
            SimdInst::Vextracti128 { dst_is_mem: true, .. } => {
                assert(spec_simd_store_len(si) == 16);
            }
            _ => {
                assert(false);
            }
        }
    };
}

/// Checks that `s_post` preserves `spec_region_invs_hold` across a single SIMD step whose
/// memory writes (if any) satisfy `spec_simd_store_mem_ok`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_simd_step_preserves_region_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    si: SimdInst,
    inst_len: u64,
    hint: InstCertHint,
    env: PubEnv,
    pe: Seq<u8>,
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_region_invs_basic_wf(region_invs, regions, nodes),
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_simd_store_mem_ok(nodes, regions, region_invs, steps, rdata_base, rdata, core, si, inst_len, hint),
        spec_simd_is_mem_store(si) ==> spec_mem_access_valid_n(nodes, regions, spec_simd_store_len(si), hint.mem_dst.unwrap(), env),
        spec_region_invs_hold(nodes, regions, region_invs, env, s_pre),
        rel_matches(
            spec_instantiate_rel_with_ymm(nodes, regions, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env),
            pe,
            s_pre,
        ),
        eval_simd_inst_spec(si, inst_len, s_pre) == Some((s_post, spec_step_simd_obs_ct(si, inst_len, spec_instantiate_rel_with_ymm(nodes, regions, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env)))),
    ensures
        spec_region_invs_hold(nodes, regions, region_invs, env, s_post),
{
    if !spec_simd_is_mem_store(si) {
        assert(s_post.mem == s_pre.mem) by { reveal(eval_simd_inst_spec); };
        assert forall|ii: int| 0 <= ii < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[ii], env, s_post)
        by {
            assert(spec_single_region_inv_holds(nodes, regions, region_invs[ii], env, s_pre));
        };
        return;
    }
    let mc = hint.mem_dst.unwrap();
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
    let n = spec_simd_store_len(si);
    let mr = mc.region_idx as int;
    let reg_m = regions[mr];
    let base_m = spec_region_base(nodes, reg_m, env);
    let len_m = spec_region_len(nodes, reg_m, env);
    let rel_no_ymm = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, Seq::empty(), env);
    let rel_y = spec_instantiate_rel_with_ymm(nodes, regions, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env);
    assert(rel_y.regs == rel_no_ymm.regs && rel_y.rip == rel_no_ymm.rip);
    assert(spec_eval_addr_ct(rel_y, spec_simd_store_addr(si), core.rip.wrapping_add(inst_len)) == Some(ea));
    assert(spec_eval_addr_concrete(s_pre, spec_simd_store_addr(si), s_pre.rip.wrapping_add(inst_len)) == Some(ea)) by {
        lemma_eval_addr_ct_sound(rel_y, pe, s_pre, spec_simd_store_addr(si), core.rip.wrapping_add(inst_len), ea);
    };
    let obs = spec_step_simd_obs_ct(si, inst_len, rel_y);
    lemma_simd_store_mem_frame(si, inst_len, ea, s_pre, s_post, obs);
    assert(spec_mem_access_valid_n(nodes, regions, n, mc, env));
    assert(1 <= n);
    assert(spec_region_contains(base_m, len_m, ((ea + 0) as u64)));
    assert(spec_region_contains(base_m, len_m, ((ea + (n - 1)) as u64)));
    assert((base_m as int) <= (ea as int) && (ea as int) + n <= (base_m as int) + (len_m as int));
    assert(len_m > 0u64);
    assert forall|ii: int| 0 <= ii < region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[ii], env, s_post)
    by {
        let inv = region_invs[ii];
        assert(spec_region_inv_basic_wf(region_invs[ii], regions, nodes));
        assert(spec_single_region_inv_holds(nodes, regions, inv, env, s_pre));
        let ri = inv.region_idx as int;
        assert(0 <= ri < regions.len());
        let reg_i = regions[ri];
        let base_i = spec_region_base(nodes, reg_i, env);
        let len_i = spec_region_len(nodes, reg_i, env);
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv, len_i, off) implies
            spec_inv_value_ok(
                nodes, regions, inv, env,
                spec_post_mem_word_concrete(s_post.mem, (base_i + off) as u64, inv.spec_width()),
            )
        by {
            assert(spec_inv_value_ok(
                nodes, regions, inv, env,
                spec_post_mem_word_concrete(s_pre.mem, (base_i + off) as u64, inv.spec_width()),
            ));
            let sb = inv.spec_slot_bytes();
            let w_bytes = inv.spec_width().spec_bytes();
            assert((inv.start_off as int) <= off && off + sb <= (inv.end_off as int) && off + sb <= (len_i as int));
            assert(1 <= w_bytes && w_bytes <= sb);
            assert(len_i > 0u64);
            assert forall|j: int| 0 <= j < w_bytes implies
                #[trigger] s_post.mem[((base_i as int) + off + j) as u64] == s_pre.mem[((base_i as int) + off + j) as u64]
            by {
                let a = ((base_i as int) + off + j) as u64;
                if ri == mr {
                    assert(mc.const_off.is_some());
                    let coff = mc.const_off.unwrap() as int;
                    assert((ea as int) == (base_m as int) + coff);
                    assert(coff + n <= (inv.start_off as int) || coff >= (inv.end_off as int));
                    assert((a as int) < (ea as int) || (a as int) >= (ea as int) + n);
                } else {
                    assert(!spec_regions_may_overlap(reg_i.kind, reg_m.kind));
                    assert(spec_ranges_disjoint(base_i, len_i as nat, base_m, len_m as nat));
                    assert((base_i as int) + (len_i as int) <= (base_m as int) || (base_m as int) + (len_m as int) <= (base_i as int));
                    assert((a as int) < (ea as int) || (a as int) >= (ea as int) + n);
                }
            };
            assert(spec_post_mem_word_concrete(s_post.mem, (base_i + off) as u64, inv.spec_width())
                == spec_post_mem_word_concrete(s_pre.mem, (base_i + off) as u64, inv.spec_width()));
        };
    };
}

proof fn lemma_fresh_vars_assumptions_ok_scalar(
    func: FuncCert<'_>,
    scalar_func: FuncCert<'_>,
    b: BlockCert<'_>,
    idx: nat,
    ac: nat,
)
    requires
        scalar_func.regions == func.regions,
        scalar_func.region_invs == func.region_invs,
        scalar_func.num_func_vars == func.num_func_vars,
        scalar_func.func_nodes == func.func_nodes,
        scalar_func.preconditions == func.preconditions,
        scalar_func.precond_steps == func.precond_steps,
        spec_fresh_vars_assumptions_ok(func, b, idx, ac),
    ensures
        spec_fresh_vars_assumptions_ok(scalar_func, b, idx, ac),
    decreases b.fresh_vars@.len() - idx,
{
    if idx < b.fresh_vars@.len() {
        assert(spec_fresh_var_decl_step(scalar_func, b, idx, ac) == spec_fresh_var_decl_step(func, b, idx, ac));
        match spec_fresh_var_decl_step(func, b, idx, ac) {
            Some(next_ac) => lemma_fresh_vars_assumptions_ok_scalar(func, scalar_func, b, idx + 1, next_ac),
            None => assert(false),
        }
    }
}

proof fn lemma_scalar_func_wf(
    func: FuncCert<'_>,
    scalar_func: FuncCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        !scalar_func.uses_simd,
        scalar_func.block_entry_ymms@.len() == 0,
        scalar_func.exit_ymm.is_none(),
        scalar_func.entry_rip == func.entry_rip,
        scalar_func.expected_irq_rip == func.expected_irq_rip,
        scalar_func.isr_frame_region == func.isr_frame_region,
        scalar_func.num_func_vars == func.num_func_vars,
        scalar_func.num_exit_vars == func.num_exit_vars,
        scalar_func.entry_func_node_len == func.entry_func_node_len,
        scalar_func.ret_addr_node == func.ret_addr_node,
        scalar_func.func_nodes == func.func_nodes,
        scalar_func.preconditions == func.preconditions,
        scalar_func.precond_steps == func.precond_steps,
        scalar_func.postconditions == func.postconditions,
        scalar_func.regions == func.regions,
        scalar_func.region_invs == func.region_invs,
        scalar_func.entry_core == func.entry_core,
        scalar_func.entry_overrides == func.entry_overrides,
        scalar_func.exit_core == func.exit_core,
        scalar_func.exit_overrides == func.exit_overrides,
        scalar_func.alt_exit == func.alt_exit,
        scalar_func.blocks == func.blocks,
    ensures
        spec_func_wf(scalar_func, rdata_base, rdata),
{
    assert forall|bi: int| 0 <= bi < scalar_func.blocks@.len() implies
        spec_block_header_wf(scalar_func, #[trigger] scalar_func.blocks@[bi])
    by {
        assert(spec_block_header_wf(func, func.blocks@[bi]));
        lemma_fresh_vars_assumptions_ok_scalar(func, scalar_func, func.blocks@[bi], 0, func.blocks@[bi].num_entry_assumptions as nat);
    };
}

/// Checks that no release point in `rps` matches `rip`.
fn check_no_release_at_rip(rps: &[ReleasePointSpec], rip: u64) -> (ok: bool)
    ensures
        ok ==> (forall|i: int| 0 <= i < rps@.len() ==> (#[trigger] rps@[i]).rip != rip),
{
    let mut i: usize = 0;
    while i < rps.len()
        invariant
            0 <= i <= rps@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] rps@[k]).rip != rip,
        decreases rps@.len() - i,
    {
        if rps[i].rip == rip {
            return false;
        }
        i += 1;
    }
    true
}

/// Proves `spec_collect_releases_at_rip(rps, s) == Some(Seq::empty())` when no release matches `s.rip`.
proof fn lemma_collect_releases_empty_at_rip(rps: Seq<ReleasePointSpec>, s: SpecConcreteState)
    requires
        forall|i: int| 0 <= i < rps.len() ==> (#[trigger] rps[i]).rip != s.rip,
    ensures
        spec_collect_releases_at_rip(rps, s) == Some(Seq::<ReleasedValue>::empty()),
    decreases rps.len(),
{
    if rps.len() > 0 {
        lemma_collect_releases_empty_at_rip(rps.drop_last(), s);
        let rp = rps.last();
        assert(rp == rps[rps.len() - 1]);
        assert(rp.rip != s.rip);
    }
}

proof fn lemma_exec_one_step_no_rel(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
    inst: X86Inst,
    inst_len: u64,
    s_next: SpecConcreteState,
    obs: SpecObs,
)
    requires
        ({
            let ext = spec_ext_head(ext_tape);
            let s_dma = spec_apply_dma(s, ext.dma_writes);
            (forall|i: int| 0 <= i < rps.len() ==> (#[trigger] rps[i]).rip != s_dma.rip)
                && spec_fetch_decode(code, code_base, s_dma.rip) == Some((inst, inst_len))
                && eval_inst_ext_spec(inst, inst_len, ext, s_dma) == Some((s_next, obs))
        }),
    ensures
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, 1)
            == Some(ConcreteExecTrace {
                final_state: s_next,
                obs: seq![obs],
                released: Seq::empty(),
            }),
{
    let ext = spec_ext_head(ext_tape);
    let rest_tape = spec_ext_tail(ext_tape);
    let s_dma = spec_apply_dma(s, ext.dma_writes);
    lemma_collect_releases_empty_at_rip(rps, s_dma);
    assert(spec_exec_concrete_steps(code, code_base, rps, rest_tape, s_next, 0)
        == Some(ConcreteExecTrace { final_state: s_next, obs: Seq::empty(), released: Seq::empty() }));
    assert(seq![obs].add(Seq::empty()) =~= seq![obs]);
    assert(Seq::<ReleasedValue>::empty().add(Seq::empty()) =~= Seq::<ReleasedValue>::empty());
}

/// Per-trace step body of `spec_simd_block_hints_inv`, factored cleanly so Verus matches
/// triggers identically across `lemma_simd_hints_inv_zero`, `lemma_simd_step_extends_inv`,
/// and `lemma_scalar_step_extends_inv`.
pub open spec fn spec_simd_block_hints_inv_at(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    cur_var: u16,
    idx: nat,
    single_trace: bool,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
) -> bool {
    (env.vars.len() >= (block.num_entry_vars as nat)
        && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
        && spec_all_constraints_hold(
            block.nodes@,
            block.assumptions@.subrange(0, block.num_entry_assumptions as int),
            env,
        )
        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
        && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
        && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
        && spec_expected_irq_matches(func, s1)
        && spec_expected_irq_matches(func, s2)
        && (single_trace ==> s1 == s2 && param_env1 == param_env2))
    ==> (
        (forall|t: nat| t <= idx ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ))
        && (forall|t: nat| t <= idx ==> ({
            let tr1 = #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            tr1.released.len() == 0
                && tr2.released.len() == 0
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        }))
        && ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx).unwrap();
            let s1_i = tr1.final_state;
            let s2_i = tr2.final_state;
            exists|env_cur: PubEnv|
                env_cur.vars.len() >= (cur_var as nat)
                && env_cur.pub_mem == env.pub_mem
                && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
                && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
                && rel_matches(
                    spec_instantiate_rel_with_ymm(
                        block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_cur,
                    ),
                    param_env1,
                    s1_i,
                )
                && rel_matches(
                    spec_instantiate_rel_with_ymm(
                        block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_cur,
                    ),
                    param_env2,
                    s2_i,
                )
                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_i)
                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_i)
                && spec_expected_irq_matches(func, s1_i)
                && spec_expected_irq_matches(func, s2_i)
        })
    )
}

/// Inductive loop invariant for straight-line instructions `0..idx` in a `uses_simd == true` leaf.
pub open spec fn spec_simd_block_hints_inv(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    cur_var: u16,
    idx: nat,
    single_trace: bool,
) -> bool {
    idx <= block.inst_hints@.len()
        && block.num_entry_vars <= cur_var
        && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
                rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx)
            ]
            spec_simd_block_hints_inv_at(
                func, m3_func_opt, block, b_idx, code, code_base, rps, rdata_base, rdata,
                core, ymm, ovs, cur_var, idx, single_trace,
                env, param_env1, param_env2, ext_tape, s1, s2,
            ))
}

#[verifier::rlimit(40)]
proof fn lemma_simd_hints_inv_zero(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    single_trace: bool,
)
    requires
        func.uses_simd,
        func.block_entry_ymms@.len() == func.blocks@.len(),
        0 <= b_idx < func.blocks@.len(),
        block == func.blocks@[b_idx],
        spec_func_wf(func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func_opt),
        spec_block_header_wf(func, block),
        spec_eff_m3_entry_prs(m3_func_opt, b_idx).len() == 0,
        block.assumptions@.subrange(0, block.num_entry_assumptions as int) == block.assumptions@,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
    ensures
        spec_simd_block_hints_inv(
            func, m3_func_opt, block, b_idx, code, code_base, rps, rdata_base, rdata,
            block.entry_core, func.block_entry_ymms@[b_idx], block.entry_overrides@,
            block.num_entry_vars, 0, single_trace,
        ),
{
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 0)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@.subrange(0, block.num_entry_assumptions as int), env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= 0 ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat| t <= 0 ==> ({
                let tr1 = #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                tr1.released.len() == 0
                    && tr2.released.len() == 0
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            }))
            && ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 0).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, 0).unwrap();
                let s1_i = tr1.final_state;
                let s2_i = tr2.final_state;
                exists|env_cur: PubEnv|
                    env_cur.vars.len() >= (block.num_entry_vars as nat)
                    && env_cur.pub_mem == env.pub_mem
                    && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
                    && rel_matches(
                        spec_instantiate_rel_with_ymm(
                            block.nodes@, func.regions@, block.entry_core.regs@, func.block_entry_ymms@[b_idx].bytes@, block.entry_core.flags, block.entry_core.rip, block.entry_overrides@, env_cur,
                        ),
                        param_env1,
                        s1_i,
                    )
                    && rel_matches(
                        spec_instantiate_rel_with_ymm(
                            block.nodes@, func.regions@, block.entry_core.regs@, func.block_entry_ymms@[b_idx].bytes@, block.entry_core.flags, block.entry_core.rip, block.entry_overrides@, env_cur,
                        ),
                        param_env2,
                        s2_i,
                    )
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_i)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_i)
                    && spec_expected_irq_matches(func, s1_i)
                    && spec_expected_irq_matches(func, s2_i)
            })
        )
    by {
        assert(spec_env_rdata_ok(rdata_base, rdata, env));
        assert(spec_all_constraints_hold(block.nodes@, block.assumptions@, env));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env));
        let eff = spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env);
        let inst_y = spec_instantiate_rel_with_ymm(
            block.nodes@, func.regions@, block.entry_core.regs@, func.block_entry_ymms@[b_idx].bytes@,
            block.entry_core.flags, block.entry_core.rip, block.entry_overrides@, env,
        );
        match m3_func_opt {
            None => assert(eff == inst_y),
            Some(mf) => {
                assert(mf.blocks@[b_idx].entry_pub_ranges@.len() == 0);
                assert(spec_with_pub_ranges(block.nodes@, func.regions@, mf.blocks@[b_idx].entry_pub_ranges@, env, spec_block_entry_rel(func, block, env)) == spec_block_entry_rel(func, block, env));
                assert(eff == inst_y);
            }
        }
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 0).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, 0).is_some());
        let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 0).unwrap();
        let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, 0).unwrap();
        assert(tr1.obs == tr2.obs && tr1.released.len() == 0 && tr2.released.len() == 0);
        assert(tr1.final_state == s1 && tr2.final_state == s2);
        assert(s1.rip == block.entry_core.rip && s2.rip == block.entry_core.rip);
        assert(spec_env_agrees_func_prefix(block.num_entry_vars as nat, env, env));
    };
}

/// Checks `spec_block_inst_rip(code, code_base, entry_rip, k)` is preserved across one decoded step.
proof fn lemma_simd_block_rip_step(
    code: Seq<u8>,
    code_base: u64,
    entry_rip: u64,
    k: nat,
    rip_k: u64,
    inst: X86Inst,
    inst_len: u64,
)
    requires
        spec_block_inst_rip(code, code_base, entry_rip, k) == Some(rip_k),
        spec_fetch_decode(code, code_base, rip_k) == Some((inst, inst_len)),
    ensures
        spec_block_inst_rip(code, code_base, entry_rip, k + 1) == Some(rip_k.wrapping_add(inst_len)),
{
    reveal(spec_block_inst_rip);
}

proof fn lemma_simd_regions_env_valid_prefix(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        env1.pub_mem == env2.pub_mem,
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env1, env2),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env2),
    ensures
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env1),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    assert(entry_fn =~= block.nodes@.subrange(0, func.entry_func_node_len as int));
    assert forall|r: int| 0 <= r < func.regions@.len() implies ({
        let reg = #[trigger] func.regions@[r];
        let base1 = spec_eval_node(block.nodes@, reg.base_node as nat, env1);
        let len1 = spec_eval_node(block.nodes@, reg.len_node as nat, env1);
        let base2 = spec_eval_node(block.nodes@, reg.base_node as nat, env2);
        let len2 = spec_eval_node(block.nodes@, reg.len_node as nat, env2);
        base1 == base2 && len1 == len2
    }) by {
        let reg = func.regions@[r];
        assert(spec_region_wf(reg, func.entry_func_node_len as int));
        lemma_eval_node_prefix(entry_fn, block.nodes@, reg.base_node as nat, env1);
        lemma_eval_node_prefix(entry_fn, block.nodes@, reg.base_node as nat, env2);
        lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, reg.base_node as nat, env1, env2);
        lemma_eval_node_prefix(entry_fn, block.nodes@, reg.len_node as nat, env1);
        lemma_eval_node_prefix(entry_fn, block.nodes@, reg.len_node as nat, env2);
        lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, reg.len_node as nat, env1, env2);
    };
}

proof fn lemma_simd_constraints_env_prefix(
    nodes: Seq<SymNode>,
    num_vars: nat,
    node_len: nat,
    cs: Seq<Constraint>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        node_len <= nodes.len(),
        spec_nodes_wf(nodes.subrange(0, node_len as int), num_vars as int),
        spec_constraints_wf(cs, node_len as int),
        spec_env_agrees_func_prefix(num_vars, env1, env2),
        spec_all_constraints_hold(nodes, cs, env2),
    ensures
        spec_all_constraints_hold(nodes, cs, env1),
{
    let sub = nodes.subrange(0, node_len as int);
    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] spec_eval_constraint(nodes, cs[i], env1) by {
        assert(spec_eval_constraint(nodes, cs[i], env2));
        assert(spec_constraint_wf(cs[i], node_len as int));
        match cs[i] {
            Constraint::Eq { a, b }
            | Constraint::Ne { a, b }
            | Constraint::Ule { a, b }
            | Constraint::Ult { a, b }
            | Constraint::NoOverflowAdd { a, b }
            | Constraint::RegionValid { base: a, len: b } => {
                lemma_eval_node_prefix(sub, nodes, a as nat, env1);
                lemma_eval_node_prefix(sub, nodes, a as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, a as nat, env1, env2);
                lemma_eval_node_prefix(sub, nodes, b as nat, env1);
                lemma_eval_node_prefix(sub, nodes, b as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, b as nat, env1, env2);
            }
            Constraint::Disjoint { b1, l1, b2, l2 } => {
                lemma_eval_node_prefix(sub, nodes, b1 as nat, env1);
                lemma_eval_node_prefix(sub, nodes, b1 as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, b1 as nat, env1, env2);
                lemma_eval_node_prefix(sub, nodes, l1 as nat, env1);
                lemma_eval_node_prefix(sub, nodes, l1 as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, l1 as nat, env1, env2);
                lemma_eval_node_prefix(sub, nodes, b2 as nat, env1);
                lemma_eval_node_prefix(sub, nodes, b2 as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, b2 as nat, env1, env2);
                lemma_eval_node_prefix(sub, nodes, l2 as nat, env1);
                lemma_eval_node_prefix(sub, nodes, l2 as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, l2 as nat, env1, env2);
            }
            Constraint::FlagEq { flag_node, .. } => {
                lemma_eval_node_prefix(sub, nodes, flag_node as nat, env1);
                lemma_eval_node_prefix(sub, nodes, flag_node as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, flag_node as nat, env1, env2);
            }
            Constraint::DivValid { lo, hi, div, .. } => {
                lemma_eval_node_prefix(sub, nodes, lo as nat, env1);
                lemma_eval_node_prefix(sub, nodes, lo as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, lo as nat, env1, env2);
                lemma_eval_node_prefix(sub, nodes, hi as nat, env1);
                lemma_eval_node_prefix(sub, nodes, hi as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, hi as nat, env1, env2);
                lemma_eval_node_prefix(sub, nodes, div as nat, env1);
                lemma_eval_node_prefix(sub, nodes, div as nat, env2);
                lemma_eval_node_env_prefix(sub, num_vars, div as nat, env1, env2);
            }
        }
    };
}

proof fn lemma_simd_no_overrides_on_dma(regions: Seq<MemRegionSpec>, ovs: Seq<TrackedMemByte>)
    requires
        spec_overrides_default_compat(regions, ovs),
    ensures
        spec_no_overrides_on_dma(regions, ovs),
{
    assert forall|k: int| 0 <= k < ovs.len() implies
        !(#[trigger] ovs[k].region_idx < regions.len() && regions[ovs[k].region_idx as int].is_dma)
    by {
        if (ovs[k].region_idx as int) < regions.len() && regions[ovs[k].region_idx as int].is_dma {
            assert(!spec_overrides_default_compat(regions, ovs));
        }
    };
}

proof fn lemma_instantiate_rel_with_ymm_dma(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    ymm: Seq<AbsByte>,
    flags: SymFlags,
    rip: u64,
    ovs: Seq<TrackedMemByte>,
    env: PubEnv,
    dma_writes: Seq<(u64, u8)>,
)
    requires
        ymm.len() == 512,
        spec_abs_ymm_wf(ymm, nodes.len() as int),
    ensures
        ({
            let rel_no = spec_instantiate_rel(nodes, regions, regs, flags, rip, ovs, env);
            let env_dma = PubEnv {
                rw_pub_mem: spec_apply_dma_mem(rel_no.mem_dma, env.rw_pub_mem, dma_writes),
                ..env
            };
            let rel_y = spec_instantiate_rel_with_ymm(nodes, regions, regs, ymm, flags, rip, ovs, env);
            let rel_y_dma = spec_instantiate_rel_with_ymm(nodes, regions, regs, ymm, flags, rip, ovs, env_dma);
            let rel_no_dma = spec_instantiate_rel(nodes, regions, regs, flags, rip, ovs, env_dma);
            rel_y_dma.mem_dma == rel_no_dma.mem_dma
                && rel_y_dma.ymm == rel_y.ymm
                && rel_y_dma == SpecRelState { ymm: rel_y.ymm, ..rel_no_dma }
        }),
{
    let rel_no = spec_instantiate_rel(nodes, regions, regs, flags, rip, ovs, env);
    let env_dma = PubEnv {
        rw_pub_mem: spec_apply_dma_mem(rel_no.mem_dma, env.rw_pub_mem, dma_writes),
        ..env
    };
    lemma_instantiate_ymm_same_sym(nodes, ymm, env_dma, env);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_simd_preserves_irq(
    si: SimdInst,
    inst_len: u64,
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
)
    requires
        eval_simd_inst_spec(si, inst_len, s_pre).is_some(),
        eval_simd_inst_spec(si, inst_len, s_pre).unwrap().0 == s_post,
    ensures
        s_post.irq_handler_rip == s_pre.irq_handler_rip,
{
    reveal(eval_simd_inst_spec);
}

proof fn lemma_eval_inst_ext_simd_eq(
    si: SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_spec(X86Inst::Simd(si), inst_len, s).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s) == eval_inst_spec(X86Inst::Simd(si), inst_len, s),
        eval_simd_inst_spec(si, inst_len, s).is_some(),
        eval_simd_inst_spec(si, inst_len, s).unwrap().0 == eval_inst_spec(X86Inst::Simd(si), inst_len, s).unwrap().0,
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_simd_step_extends_inv(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    pre_ymm: SymYmmState,
    pre_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_core: SymCoreState,
    post_ymm: SymYmmState,
    post_ovs: Seq<TrackedMemByte>,
    post_cur_var: u16,
    si: SimdInst,
    inst_len: u64,
    hint: InstCertHint,
    idx: nat,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_region_invs_basic_wf(func.region_invs@, func.regions@, block.nodes@),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        block.assumptions@.subrange(0, block.num_entry_assumptions as int) == block.assumptions@,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        idx < block.inst_hints@.len(),
        pre_cur_var <= post_cur_var,
        spec_fetch_decode(code, code_base, pre_core.rip) == Some((X86Inst::Simd(si), inst_len)),
        forall|i: int| 0 <= i < rps.len() ==> (#[trigger] rps[i]).rip != pre_core.rip,
        spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, pre_ovs, pre_cur_var),
        spec_abs_ymm_wf(pre_ymm.bytes@, block.nodes@.len() as int),
        spec_abs_ymm_var_bounds_ok(block.nodes@, pre_ymm.bytes@, pre_cur_var),
        spec_simd_store_mem_ok(block.nodes@, func.regions@, func.region_invs@, block.steps@, rdata_base, rdata, pre_core, si, inst_len, hint),
        forall|env: PubEnv|
            env.vars.len() >= (pre_cur_var as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, pre_ovs, pre_cur_var)
            && spec_abs_ymm_var_bounds_ok(block.nodes@, pre_ymm.bytes@, pre_cur_var)
            ==> #[trigger] spec_step_sym_simd_sound_at(
                block.nodes@, func.regions@, pre_core, pre_ymm, pre_ovs, pre_cur_var,
                post_core, post_ymm, post_ovs, post_cur_var, si, inst_len, env,
            ),
        spec_simd_block_hints_inv(
            func, m3_func_opt, block, b_idx, code, code_base, rps, rdata_base, rdata,
            pre_core, pre_ymm, pre_ovs, pre_cur_var, idx, single_trace,
        ),
    ensures
        spec_simd_block_hints_inv(
            func, m3_func_opt, block, b_idx, code, code_base, rps, rdata_base, rdata,
            post_core, post_ymm, post_ovs, post_cur_var, idx + 1, single_trace,
        ),
{
    let ent_assumps = block.assumptions@.subrange(0, block.num_entry_assumptions as int);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_simd_no_overrides_on_dma(func.regions@, pre_ovs);
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(block.nodes@, ent_assumps, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= idx + 1 ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat| t <= idx + 1 ==> ({
                let tr1 = #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                tr1.released.len() == 0
                    && tr2.released.len() == 0
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            }))
            && ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx + 1).unwrap();
                let s1_i = tr1.final_state;
                let s2_i = tr2.final_state;
                exists|env_cur: PubEnv|
                    env_cur.vars.len() >= (post_cur_var as nat)
                    && env_cur.pub_mem == env.pub_mem
                    && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
                    && rel_matches(
                        spec_instantiate_rel_with_ymm(
                            block.nodes@, func.regions@, post_core.regs@, post_ymm.bytes@, post_core.flags, post_core.rip, post_ovs, env_cur,
                        ),
                        param_env1,
                        s1_i,
                    )
                    && rel_matches(
                        spec_instantiate_rel_with_ymm(
                            block.nodes@, func.regions@, post_core.regs@, post_ymm.bytes@, post_core.flags, post_core.rip, post_ovs, env_cur,
                        ),
                        param_env2,
                        s2_i,
                    )
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_i)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_i)
                    && spec_expected_irq_matches(func, s1_i)
                    && spec_expected_irq_matches(func, s2_i)
            })
        )
    by {
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx).is_some());
        let tr1_i = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx).unwrap();
        let tr2_i = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx).unwrap();
        let s1_i = tr1_i.final_state;
        let s2_i = tr2_i.final_state;
        let env_pre = choose|env_cur: PubEnv|
            env_cur.vars.len() >= (pre_cur_var as nat)
            && env_cur.pub_mem == env.pub_mem
            && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
            && rel_matches(
                spec_instantiate_rel_with_ymm(
                    block.nodes@, func.regions@, pre_core.regs@, pre_ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_cur,
                ),
                param_env1,
                s1_i,
            )
            && rel_matches(
                spec_instantiate_rel_with_ymm(
                    block.nodes@, func.regions@, pre_core.regs@, pre_ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_cur,
                ),
                param_env2,
                s2_i,
            )
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_i)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_i)
            && spec_expected_irq_matches(func, s1_i)
            && spec_expected_irq_matches(func, s2_i);

        let ext = spec_ext_head(spec_ext_drop(ext_tape, idx));
        let rel_no = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_pre);
        let env_dma = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_no.mem_dma, env_pre.rw_pub_mem, ext.dma_writes),
            ..env_pre
        };
        let s1_dma = spec_apply_dma(s1_i, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2_i, ext.dma_writes);
        lemma_apply_dma_preserves_rel_and_invs(
            block.nodes@, func.regions@, func.region_invs@, entry_fn, func.precond_steps@,
            rdata_base, rdata, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs,
            env_pre, param_env1, param_env2, s1_i, s2_i, ext.dma_writes,
        );
        lemma_instantiate_rel_with_ymm_dma(
            block.nodes@, func.regions@, pre_core.regs@, pre_ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_pre, ext.dma_writes,
        );
        assert(spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_dma, env));
        lemma_simd_constraints_env_prefix(
            block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, env_dma, env,
        );
        assert(spec_all_constraints_hold(block.nodes@, block.assumptions@, env_dma));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_dma));
        assert(spec_step_sym_simd_sound_at(
            block.nodes@, func.regions@, pre_core, pre_ymm, pre_ovs, pre_cur_var,
            post_core, post_ymm, post_ovs, post_cur_var, si, inst_len, env_dma,
        ));
        let rel_dma = spec_instantiate_rel_with_ymm(
            block.nodes@, func.regions@, pre_core.regs@, pre_ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_dma,
        );
        let post_env = choose|post_env: PubEnv|
            post_env.vars.len() >= (post_cur_var as nat)
            && post_env.pub_mem == env_dma.pub_mem
            && (forall|v: int| 0 <= v < (pre_cur_var as int) && v < env_dma.vars.len() ==> post_env.vars[v] == env_dma.vars[v])
            && spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_dma).is_some()
            && rel_subsumes(
                spec_instantiate_rel_with_ymm(
                    block.nodes@, func.regions@, post_core.regs@, post_ymm.bytes@, post_core.flags, post_core.rip, post_ovs, post_env,
                ),
                spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_dma).unwrap(),
            );
        assert(spec_step_simd_ct(si, inst_len, rel_dma).is_some()) by { reveal(spec_step_inst_ct); };
        let rel_step = spec_step_simd_ct(si, inst_len, rel_dma).unwrap();
        assert(spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_dma) == Some(rel_step)) by { reveal(spec_step_inst_ct); };
        lemma_step_ct_noninterference(X86Inst::Simd(si), inst_len, rel_dma, rel_step, param_env1, param_env2, s1_dma, s2_dma);
        let (s1_next, obs1) = eval_inst_spec(X86Inst::Simd(si), inst_len, s1_dma).unwrap();
        let (s2_next, obs2) = eval_inst_spec(X86Inst::Simd(si), inst_len, s2_dma).unwrap();
        lemma_simd_step_ct_noninterference(si, inst_len, rel_dma, param_env1, s1_dma);
        lemma_simd_step_ct_noninterference(si, inst_len, rel_dma, param_env2, s2_dma);
        lemma_eval_inst_ext_simd_eq(si, inst_len, ext, s1_dma);
        lemma_eval_inst_ext_simd_eq(si, inst_len, ext, s2_dma);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, idx), s1_i, X86Inst::Simd(si), inst_len, s1_next, obs1);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, idx), s2_i, X86Inst::Simd(si), inst_len, s2_next, obs2);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, idx, 1);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, idx, 1);
        let tr1_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx + 1).unwrap();
        assert(tr1_n.final_state == s1_next && tr2_n.final_state == s2_next);
        assert(tr1_n.released =~= tr1_i.released.add(Seq::empty()) && tr1_n.released.len() == 0);
        assert(tr2_n.released =~= tr2_i.released.add(Seq::empty()) && tr2_n.released.len() == 0);
        assert(tr1_n.obs =~= tr1_i.obs.add(seq![obs1]) && tr2_n.obs =~= tr2_i.obs.add(seq![obs2]));
        assert(tr1_n.obs == tr2_n.obs && tr1_n.final_state.rip == tr2_n.final_state.rip);
        assert(forall|t: nat| t <= idx + 1 ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ));
        assert(forall|t: nat| t <= idx + 1 ==> ({
            let tr1 = #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            tr1.released.len() == 0
                && tr2.released.len() == 0
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        }));
        lemma_eval_simd_preserves_irq(si, inst_len, s1_dma, s1_next);
        lemma_eval_simd_preserves_irq(si, inst_len, s2_dma, s2_next);
        assert(spec_expected_irq_matches(func, s1_next) && spec_expected_irq_matches(func, s2_next));

        assert(spec_env_agrees_func_prefix(block.num_entry_vars as nat, post_env, env));
        lemma_simd_regions_env_valid_prefix(func, block, rdata_base, rdata, post_env, env);
        lemma_simd_constraints_env_prefix(
            block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, post_env, env,
        );
        assert(spec_env_rdata_ok(rdata_base, rdata, post_env));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, post_env));
        lemma_simd_step_preserves_region_invs(
            block.nodes@, func.regions@, func.region_invs@, block.steps@, rdata_base, rdata,
            pre_core, pre_ymm, pre_ovs, si, inst_len, hint, env_dma, param_env1, s1_dma, s1_next,
        );
        lemma_simd_step_preserves_region_invs(
            block.nodes@, func.regions@, func.region_invs@, block.steps@, rdata_base, rdata,
            pre_core, pre_ymm, pre_ovs, si, inst_len, hint, env_dma, param_env2, s2_dma, s2_next,
        );
        lemma_region_invs_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@,
            func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata,
            env_dma, post_env, s1_next,
        );
        lemma_region_invs_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@,
            func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata,
            env_dma, post_env, s2_next,
        );
        lemma_rel_subsumes_matches(
            spec_instantiate_rel_with_ymm(
                block.nodes@, func.regions@, post_core.regs@, post_ymm.bytes@, post_core.flags, post_core.rip, post_ovs, post_env,
            ),
            rel_step, param_env1, s1_next,
        );
        lemma_rel_subsumes_matches(
            spec_instantiate_rel_with_ymm(
                block.nodes@, func.regions@, post_core.regs@, post_ymm.bytes@, post_core.flags, post_core.rip, post_ovs, post_env,
            ),
            rel_step, param_env2, s2_next,
        );
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_scalar_step_extends_inv(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    ymm: SymYmmState,
    pre_ovs: Seq<TrackedMemByte>,
    cur_var: u16,
    post_core: SymCoreState,
    post_ovs: Seq<TrackedMemByte>,
    inst: X86Inst,
    inst_len: u64,
    idx: nat,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_region_invs_basic_wf(func.region_invs@, func.regions@, block.nodes@),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        spec_abs_ymm_wf(ymm.bytes@, block.nodes@.len() as int),
        block.assumptions@.subrange(0, block.num_entry_assumptions as int) == block.assumptions@,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        idx < block.inst_hints@.len(),
        !matches!(inst, X86Inst::Simd(_) | X86Inst::Sti | X86Inst::Cli | X86Inst::Hlt | X86Inst::Iretq
            | X86Inst::Call { .. } | X86Inst::Ret | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Ud2
            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::PortOut { .. }
            | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc),
        spec_fetch_decode(code, code_base, pre_core.rip) == Some((inst, inst_len)),
        forall|i: int| 0 <= i < rps.len() ==> (#[trigger] rps[i]).rip != pre_core.rip,
        forall|env: PubEnv|
            spec_step_env_ok(block.nodes@, func.regions@, block.steps@, rdata_base, rdata, pre_ovs, None, env)
            ==> ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env,
                );
                spec_rel_step_post_ok(
                    block.nodes@, func.regions@, func.region_invs@, post_core, post_ovs,
                    inst, inst_len, env, rel_pre, spec_step_inst_ct(inst, inst_len, rel_pre),
                )
            }),
        spec_simd_block_hints_inv(
            func, m3_func_opt, block, b_idx, code, code_base, rps, rdata_base, rdata,
            pre_core, ymm, pre_ovs, cur_var, idx, single_trace,
        ),
    ensures
        spec_simd_block_hints_inv(
            func, m3_func_opt, block, b_idx, code, code_base, rps, rdata_base, rdata,
            post_core, ymm, post_ovs, cur_var, idx + 1, single_trace,
        ),
{
    let ent_assumps = block.assumptions@.subrange(0, block.num_entry_assumptions as int);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_simd_no_overrides_on_dma(func.regions@, pre_ovs);
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(block.nodes@, ent_assumps, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= idx + 1 ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat| t <= idx + 1 ==> ({
                let tr1 = #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                tr1.released.len() == 0
                    && tr2.released.len() == 0
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            }))
            && ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx + 1).unwrap();
                let s1_i = tr1.final_state;
                let s2_i = tr2.final_state;
                exists|env_cur: PubEnv|
                    env_cur.vars.len() >= (cur_var as nat)
                    && env_cur.pub_mem == env.pub_mem
                    && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
                    && rel_matches(
                        spec_instantiate_rel_with_ymm(
                            block.nodes@, func.regions@, post_core.regs@, ymm.bytes@, post_core.flags, post_core.rip, post_ovs, env_cur,
                        ),
                        param_env1,
                        s1_i,
                    )
                    && rel_matches(
                        spec_instantiate_rel_with_ymm(
                            block.nodes@, func.regions@, post_core.regs@, ymm.bytes@, post_core.flags, post_core.rip, post_ovs, env_cur,
                        ),
                        param_env2,
                        s2_i,
                    )
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_i)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_i)
                    && spec_expected_irq_matches(func, s1_i)
                    && spec_expected_irq_matches(func, s2_i)
            })
        )
    by {
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx).is_some());
        let tr1_i = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx).unwrap();
        let tr2_i = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx).unwrap();
        let s1_i = tr1_i.final_state;
        let s2_i = tr2_i.final_state;
        let env_pre = choose|env_cur: PubEnv|
            env_cur.vars.len() >= (cur_var as nat)
            && env_cur.pub_mem == env.pub_mem
            && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
            && rel_matches(
                spec_instantiate_rel_with_ymm(
                    block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_cur,
                ),
                param_env1,
                s1_i,
            )
            && rel_matches(
                spec_instantiate_rel_with_ymm(
                    block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_cur,
                ),
                param_env2,
                s2_i,
            )
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_i)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_i)
            && spec_expected_irq_matches(func, s1_i)
            && spec_expected_irq_matches(func, s2_i);

        let ext = spec_ext_head(spec_ext_drop(ext_tape, idx));
        let rel_no = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_pre);
        let env_dma = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_no.mem_dma, env_pre.rw_pub_mem, ext.dma_writes),
            ..env_pre
        };
        let s1_dma = spec_apply_dma(s1_i, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2_i, ext.dma_writes);
        lemma_apply_dma_preserves_rel_and_invs(
            block.nodes@, func.regions@, func.region_invs@, entry_fn, func.precond_steps@,
            rdata_base, rdata, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs,
            env_pre, param_env1, param_env2, s1_i, s2_i, ext.dma_writes,
        );
        lemma_instantiate_rel_with_ymm_dma(
            block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_pre, ext.dma_writes,
        );
        assert(spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_dma, env));
        lemma_simd_constraints_env_prefix(
            block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, env_dma, env,
        );
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_dma));
        assert(spec_step_env_ok(block.nodes@, func.regions@, block.steps@, rdata_base, rdata, pre_ovs, None, env_dma));
        let rel_dma_no = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_dma);
        assert(spec_rel_step_post_ok(
            block.nodes@, func.regions@, func.region_invs@, post_core, post_ovs,
            inst, inst_len, env_dma, rel_dma_no, spec_step_inst_ct(inst, inst_len, rel_dma_no),
        ));
        let rel_step_no = spec_step_inst_ct(inst, inst_len, rel_dma_no).unwrap();
        let ry = spec_instantiate_ymm(block.nodes@, ymm.bytes@, env_dma);
        let rel_dma_y = spec_instantiate_rel_with_ymm(
            block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_dma,
        );
        assert(rel_dma_y == SpecRelState { ymm: Some(ry), ..rel_dma_no });
        lemma_scalar_step_preserves_ymm(inst, inst_len, rel_dma_no, ry);
        let rel_step_y = SpecRelState { ymm: Some(ry), ..rel_step_no };
        assert(spec_step_inst_ct(inst, inst_len, rel_dma_y) == Some(rel_step_y));

        lemma_step_ext_single_refinement(inst, inst_len, ext, rel_dma_y, rel_step_y, param_env1, s1_dma);
        lemma_step_ext_single_refinement(inst, inst_len, ext, rel_dma_y, rel_step_y, param_env2, s2_dma);
        let (s1_next, obs1) = eval_inst_ext_spec(inst, inst_len, ext, s1_dma).unwrap();
        let (s2_next, obs2) = eval_inst_ext_spec(inst, inst_len, ext, s2_dma).unwrap();
        lemma_collect_releases_empty_at_rip(rps, s1_dma);
        lemma_collect_releases_empty_at_rip(rps, s2_dma);
        assert(s1_dma.rip == pre_core.rip && s2_dma.rip == pre_core.rip);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, idx), s1_i, inst, inst_len, s1_next, obs1);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, idx), s2_i, inst, inst_len, s2_next, obs2);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, idx, 1);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, idx, 1);
        let tr1_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx + 1).unwrap();
        assert(tr1_n.final_state == s1_next && tr2_n.final_state == s2_next);
        assert(tr1_n.released =~= tr1_i.released.add(Seq::empty()) && tr1_n.released.len() == 0);
        assert(tr2_n.released =~= tr2_i.released.add(Seq::empty()) && tr2_n.released.len() == 0);
        assert(tr1_n.obs =~= tr1_i.obs.add(seq![obs1]) && tr2_n.obs =~= tr2_i.obs.add(seq![obs2]));
        assert(tr1_n.obs == tr2_n.obs && tr1_n.final_state.rip == tr2_n.final_state.rip);
        assert(forall|t: nat| t <= idx + 1 ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ));
        assert(forall|t: nat| t <= idx + 1 ==> ({
            let tr1 = #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            tr1.released.len() == 0
                && tr2.released.len() == 0
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        }));

        let env_post = spec_sync_rw_pub_mem(env_dma, rel_step_no.mem);
        assert(env_post.vars == env_dma.vars && env_post.pub_mem == env_dma.pub_mem);
        assert(spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_post, env));
        lemma_simd_regions_env_valid_prefix(func, block, rdata_base, rdata, env_post, env);
        lemma_simd_constraints_env_prefix(
            block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, env_post, env,
        );
        assert(spec_env_rdata_ok(rdata_base, rdata, env_post));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_post));

        assert(rel_step_y == SpecRelState { ymm: Some(ry), ..rel_step_no });
        assert(rel_matches(rel_step_y, param_env1, s1_next));
        assert(rel_matches(rel_step_y, param_env2, s2_next));
        assert(rel_matches(rel_step_no, param_env1, s1_next)) by {
            assert(rel_step_no.regs == rel_step_y.regs);
            assert(rel_step_no.mem == rel_step_y.mem);
            assert(rel_step_no.mem_readable == rel_step_y.mem_readable);
            assert(rel_step_no.flags == rel_step_y.flags);
            assert(rel_step_no.rip == rel_step_y.rip);
            assert(rel_step_no.ymm.is_none());
        };
        assert(rel_matches(rel_step_no, param_env2, s2_next)) by {
            assert(rel_step_no.regs == rel_step_y.regs);
            assert(rel_step_no.mem == rel_step_y.mem);
            assert(rel_step_no.mem_readable == rel_step_y.mem_readable);
            assert(rel_step_no.flags == rel_step_y.flags);
            assert(rel_step_no.rip == rel_step_y.rip);
            assert(rel_step_no.ymm.is_none());
        };
        lemma_step_ext_single_refinement(inst, inst_len, ext, rel_dma_y, rel_step_y, param_env1, s1_dma);
        lemma_step_ext_single_refinement(inst, inst_len, ext, rel_dma_y, rel_step_y, param_env2, s2_dma);
        assert(eval_inst_ext_spec(inst, inst_len, ext, s1_dma) == Some((s1_next, spec_step_obs_ct(inst, inst_len, rel_dma_no))));
        assert(eval_inst_ext_spec(inst, inst_len, ext, s2_dma) == Some((s2_next, spec_step_obs_ct(inst, inst_len, rel_dma_no))));
        assert(spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_post, s1_next));
        assert(spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_post, s2_next));
        lemma_scalar_eval_preserves_ymm(inst, inst_len, ext, s1_dma, s1_next, obs1);
        lemma_scalar_eval_preserves_ymm(inst, inst_len, ext, s2_dma, s2_next, obs2);
        assert(spec_expected_irq_matches(func, s1_next) && spec_expected_irq_matches(func, s2_next));

        let rel_post_no = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_post);
        let rel_post_y = spec_instantiate_rel_with_ymm(
            block.nodes@, func.regions@, post_core.regs@, ymm.bytes@, post_core.flags, post_core.rip, post_ovs, env_post,
        );
        lemma_instantiate_ymm_same_sym(block.nodes@, ymm.bytes@, env_post, env_dma);
        assert(rel_post_y == SpecRelState { ymm: Some(ry), ..rel_post_no });
        assert(rel_subsumes(rel_post_y, rel_step_y));
        lemma_rel_subsumes_matches(rel_post_y, rel_step_y, param_env1, s1_next);
        lemma_rel_subsumes_matches(rel_post_y, rel_step_y, param_env2, s2_next);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_simd_m2_extend_prefix_safe(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    post_core: SymCoreState,
    post_ymm: SymYmmState,
    post_ovs: Seq<TrackedMemByte>,
    post_cur_var: u16,
    idx: nat,
    single_trace: bool,
)
    requires
        func.uses_simd,
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        func.regions@.len() >= 1,
        spec_region_wf(func.regions@[0], block.nodes@.len() as int),
        spec_m2_simd_block_prefix_safe(func, block, b_idx, code, code_base, rdata_base, rdata, idx),
        spec_simd_block_hints_inv(
            func, None, block, b_idx, code, code_base, Seq::empty(), rdata_base, rdata,
            post_core, post_ymm, post_ovs, post_cur_var, idx + 1, single_trace,
        ),
        spec_block_inst_rip(code, code_base, block.entry_core.rip, idx + 1) == Some(post_core.rip),
        forall|k: nat| k <= idx ==>
            match #[trigger] spec_block_inst_rip(code, code_base, block.entry_core.rip, k) {
                Some(r) => match spec_fetch_decode(code, code_base, r) {
                    Some((inst, _)) => !matches!(inst, X86Inst::Sti | X86Inst::Cli | X86Inst::Jmp { .. }
                        | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
                        | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq
                        | X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. }
                        | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
                    None => false,
                },
                None => false,
            },
        spec_sym_rsp_bounded_by_region(
            block.nodes@, block.steps@, func.regions@[0].base_node, func.regions@[0].len_node, post_core.regs@,
        ),
    ensures
        spec_m2_simd_block_prefix_safe(func, block, b_idx, code, code_base, rdata_base, rdata, idx + 1),
{
    assert forall|env: PubEnv, param_env: Seq<u8>, ext_tape: Seq<ExtStepInput>, s: SpecConcreteState, t: nat|
        #![trigger rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env, s),
                   spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t)]
        t <= idx + 1
            && env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && (spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env) as int)
                <= (u64::MAX as int)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env, s)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s)
        implies ({
            let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
            let sb = spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env);
            let sl = spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env);
            let rsp_t = spec_read_reg_concrete(tr_t.final_state.regs, 4u8, Width::W64, true);
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
                && spec_block_inst_rip(code, code_base, block.entry_core.rip, t) == Some(tr_t.final_state.rip)
                && sb <= rsp_t
                && (rsp_t as int) <= (sb as int) + (sl as int)
        })
    by {
        if t > idx {
            let s_with_irq = match func.expected_irq_rip {
                None => s,
                Some(h) => SpecConcreteState { irq_handler_rip: h, ..s },
            };
            assert(s_with_irq.mem == s.mem);
            assert(spec_expected_irq_matches(func, s_with_irq));
            assert(rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env, s_with_irq));
            assert(spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s_with_irq)) by {
                assert forall|ii: int| 0 <= ii < func.region_invs@.len() implies
                    #[trigger] spec_single_region_inv_holds(block.nodes@, func.regions@, func.region_invs@[ii], env, s_with_irq)
                by {
                    assert(spec_single_region_inv_holds(block.nodes@, func.regions@, func.region_invs@[ii], env, s));
                };
            };
            assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s_with_irq, idx + 1).is_some());
            let env_cur = choose|env_cur: PubEnv|
                env_cur.vars.len() >= (post_cur_var as nat)
                && env_cur.pub_mem == env.pub_mem
                && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
                && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
                && rel_matches(
                    spec_instantiate_rel_with_ymm(
                        block.nodes@, func.regions@, post_core.regs@, post_ymm.bytes@, post_core.flags, post_core.rip, post_ovs, env_cur,
                    ),
                    param_env,
                    spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s_with_irq, idx + 1).unwrap().final_state,
                )
                && spec_region_invs_hold(
                    block.nodes@, func.regions@, func.region_invs@, env_cur,
                    spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s_with_irq, idx + 1).unwrap().final_state,
                );
            let tr_irq = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s_with_irq, idx + 1).unwrap();
            lemma_stack_region_nodes_agree(func, block, rdata_base, rdata, env, env_cur);
            lemma_exec_steps_irq_handler_irrel(code, code_base, block.entry_core.rip, 0, Seq::empty(), ext_tape, s, s_with_irq, idx + 1);
            let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx + 1).unwrap();
            assert(tr_t.final_state.rip == tr_irq.final_state.rip);
            assert(tr_t.final_state.regs == tr_irq.final_state.regs);
            assert(spec_block_inst_rip(code, code_base, block.entry_core.rip, idx + 1) == Some(post_core.rip));
            assert(tr_irq.final_state.rip == post_core.rip);
            let sb = spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env_cur);
            let sl = spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env_cur);
            let rsp_t = spec_read_reg_concrete(tr_irq.final_state.regs, 4u8, Width::W64, true);
            assert(spec_sym_rsp_bounded_by_region(
                block.nodes@, block.steps@, func.regions@[0].base_node, func.regions@[0].len_node, post_core.regs@,
            ));
            assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur));
            let rel_irq = spec_instantiate_rel_with_ymm(
                block.nodes@, func.regions@, post_core.regs@, post_ymm.bytes@, post_core.flags, post_core.rip, post_ovs, env_cur,
            );
            assert(rel_matches(rel_irq, param_env, tr_irq.final_state));
            assert(spec_rsp_bytes_match(block.nodes@, post_core.regs@, env_cur, param_env, tr_irq.final_state.regs)) by {
                assert forall|k: int| 0 <= k < 8 implies #[trigger] sec_byte_matches(
                    spec_instantiate_byte(block.nodes@, post_core.regs@[32 + k], env_cur), param_env, tr_irq.final_state.regs[32 + k],
                ) by {
                    assert(sec_byte_matches(rel_irq.regs[32 + k], param_env, tr_irq.final_state.regs[32 + k]));
                };
            };
            assert(tr_irq.final_state.regs.len() == 128);
            assert(sb <= rsp_t && (rsp_t as int) <= (sb as int) + (sl as int));
            assert(spec_read_reg_concrete(tr_t.final_state.regs, 4u8, Width::W64, true) == rsp_t);
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_inst_linear_rip_a(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s: SpecConcreteState, n: SpecConcreteState, o: SpecObs,
)
    requires
        matches!(inst, X86Inst::Simd(_) | X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
            | X86Inst::Cqo { .. } | X86Inst::Lea { .. } | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. }),
        eval_inst_ext_spec(inst, inst_len, ext, s) == Some((n, o)),
    ensures
        n.rip == s.rip.wrapping_add(inst_len),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    match inst {
        X86Inst::Simd(_) => reveal(eval_simd_inst_spec),
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => reveal(eval_mov_basic_spec),
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => reveal(eval_sext_lea_spec),
        X86Inst::AluBin { .. } => reveal(eval_alu_bin_spec),
        _ => reveal(eval_alu_unary_spec),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_inst_linear_rip_b(
    inst: X86Inst, inst_len: u64, ext: ExtStepInput, s: SpecConcreteState, n: SpecConcreteState, o: SpecObs,
)
    requires
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }
            | X86Inst::Mul { .. } | X86Inst::Div { .. } | X86Inst::Mulx { .. } | X86Inst::Adcx { .. }
            | X86Inst::Adox { .. } | X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }
            | X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
        eval_inst_ext_spec(inst, inst_len, ext, s) == Some((n, o)),
    ensures
        n.rip == s.rip.wrapping_add(inst_len),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    match inst {
        X86Inst::Shift { .. } => reveal(eval_shift_spec),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => reveal(eval_dshift_bt_spec),
        X86Inst::Mul { .. } | X86Inst::Div { .. } => reveal(eval_mul_div_spec),
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => reveal(eval_bmi2_adx_spec),
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => reveal(eval_misc_cond_spec),
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave => reveal(eval_stack_branch_spec),
        _ => reveal(eval_rmw_spec),
    }
}

proof fn lemma_eval_inst_linear_rip(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    n: SpecConcreteState,
    o: SpecObs,
)
    requires
        !matches!(inst, X86Inst::Sti | X86Inst::Cli | X86Inst::Jmp { .. }
            | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq
            | X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. }
            | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
        eval_inst_ext_spec(inst, inst_len, ext, s) == Some((n, o)),
    ensures
        n.rip == s.rip.wrapping_add(inst_len),
{
    match inst {
        X86Inst::Simd(_) | X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }
        | X86Inst::Cqo { .. } | X86Inst::Lea { .. } | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => {
            lemma_eval_inst_linear_rip_a(inst, inst_len, ext, s, n, o);
        }
        _ => {
            lemma_eval_inst_linear_rip_b(inst, inst_len, ext, s, n, o);
        }
    }
}

proof fn lemma_exec_steps_irq_handler_irrel(
    code: Seq<u8>,
    code_base: u64,
    entry_rip: u64,
    step_off: nat,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    steps: nat,
)
    requires
        rps.len() == 0,
        spec_block_inst_rip(code, code_base, entry_rip, step_off) == Some(s2.rip),
        forall|k: nat| step_off <= k < step_off + steps ==>
            match #[trigger] spec_block_inst_rip(code, code_base, entry_rip, k) {
                Some(r) => match spec_fetch_decode(code, code_base, r) {
                    Some((inst, _)) => !matches!(inst, X86Inst::Sti | X86Inst::Cli | X86Inst::Jmp { .. }
                        | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
                        | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq
                        | X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. }
                        | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
                    None => false,
                },
                None => false,
            },
        s2 == (SpecConcreteState { irq_handler_rip: s2.irq_handler_rip, ..s1 }),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, steps).is_some(),
    ensures
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, steps).is_some(),
        ({
            let t1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, steps).unwrap();
            let t2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, steps).unwrap();
            t1.final_state.regs == t2.final_state.regs
                && t1.final_state.ymm == t2.final_state.ymm
                && t1.final_state.flags == t2.final_state.flags
                && t1.final_state.rip == t2.final_state.rip
                && t1.final_state.mem == t2.final_state.mem
        }),
    decreases steps,
{
    if steps > 0 {
        let ext = spec_ext_head(ext_tape);
        let d1 = spec_apply_dma(s1, ext.dma_writes);
        let d2 = spec_apply_dma(s2, ext.dma_writes);
        assert(d2 == (SpecConcreteState { irq_handler_rip: d2.irq_handler_rip, ..d1 }));
        assert(d2.rip == s2.rip);
        let (inst, inst_len) = spec_fetch_decode(code, code_base, d2.rip).unwrap();
        assert(spec_block_inst_rip(code, code_base, entry_rip, step_off) == Some(d2.rip));
        assert(!matches!(inst, X86Inst::Sti | X86Inst::Cli | X86Inst::Jmp { .. }
            | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq
            | X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. }
            | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2));
        lemma_eval_inst_irq_irrel(inst, inst_len, ext, d1, d2);
        let (n1, o1) = eval_inst_ext_spec(inst, inst_len, ext, d1).unwrap();
        let (n2, o2) = eval_inst_ext_spec(inst, inst_len, ext, d2).unwrap();
        assert(n2 == (SpecConcreteState { irq_handler_rip: n2.irq_handler_rip, ..n1 }));
        lemma_eval_inst_linear_rip(inst, inst_len, ext, d2, n2, o2);
        assert(spec_block_inst_rip(code, code_base, entry_rip, step_off + 1) == Some(n2.rip)) by {
            lemma_simd_block_rip_step(code, code_base, entry_rip, step_off, d2.rip, inst, inst_len);
        };
        lemma_exec_steps_irq_handler_irrel(code, code_base, entry_rip, step_off + 1, rps, spec_ext_tail(ext_tape), n1, n2, (steps - 1) as nat);
    }
}

proof fn lemma_simd_m2_zero_prefix_safe(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        func.uses_simd,
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        func.regions@.len() >= 1,
        spec_region_wf(func.regions@[0], block.nodes@.len() as int),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        block.assumptions@.subrange(0, block.num_entry_assumptions as int) == block.assumptions@,
        spec_sym_rsp_bounded_by_region(
            block.nodes@, block.steps@, func.regions@[0].base_node, func.regions@[0].len_node, block.entry_core.regs@,
        ),
    ensures
        spec_m2_simd_block_prefix_safe(func, block, b_idx, code, code_base, rdata_base, rdata, 0),
{
    assert forall|env: PubEnv, param_env: Seq<u8>, ext_tape: Seq<ExtStepInput>, s: SpecConcreteState, t: nat|
        #![trigger rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env, s),
                   spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t)]
        t <= 0
            && env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && (spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env) as int)
                <= (u64::MAX as int)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env, s)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s)
        implies ({
            let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
            let sb = spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env);
            let sl = spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env);
            let rsp_t = spec_read_reg_concrete(tr_t.final_state.regs, 4u8, Width::W64, true);
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
                && spec_block_inst_rip(code, code_base, block.entry_core.rip, t) == Some(tr_t.final_state.rip)
                && sb <= rsp_t
                && (rsp_t as int) <= (sb as int) + (sl as int)
        })
    by {
        assert(spec_env_rdata_ok(rdata_base, rdata, env));
        assert(spec_all_constraints_hold(block.nodes@, block.assumptions@, env));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env));
        reveal(spec_block_inst_rip);
        let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
        let eff = spec_eff_m3_block_entry_rel(func, block, None, b_idx, env);
        assert(spec_rsp_bytes_match(block.nodes@, block.entry_core.regs@, env, param_env, tr_t.final_state.regs)) by {
            assert forall|k: int| 0 <= k < 8 implies #[trigger] sec_byte_matches(
                spec_instantiate_byte(block.nodes@, block.entry_core.regs@[32 + k], env), param_env, tr_t.final_state.regs[32 + k],
            ) by {
                assert(sec_byte_matches(eff.regs[32 + k], param_env, s.regs[32 + k]));
            };
        };
        assert(spec_sym_rsp_bounded_by_region(
            block.nodes@, block.steps@, func.regions@[0].base_node, func.regions@[0].len_node, block.entry_core.regs@,
        ));
    };
}

proof fn lemma_simd_leaf_if_ok(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
)
    requires
        block.entry_core.flags.if_flag == AbsFlag::Const(false),
        !matches!(block.term, BlockTermCert::Hlt(_)),
        forall|k: nat| k < block.inst_hints@.len() ==>
            match #[trigger] spec_block_inst_rip(code, code_base, block.entry_core.rip, k) {
                Some(r) => match spec_fetch_decode(code, code_base, r) {
                    Some((X86Inst::Sti, _)) | None => false,
                    Some(_) => true,
                },
                None => false,
            },
    ensures
        spec_m2_m3_block_if_ok(func, block, b_idx, code, code_base),
{
}

proof fn lemma_simd_leaf_release_prefix_eq(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
)
    requires
        forall|t: nat| t <= m ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ),
        forall|t: nat| t <= m ==> ({
            let tr1 = #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            tr1.released.len() == 0
                && tr2.released.len() == 0
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        }),
    ensures
        forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            #![trigger
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            ]
            t <= m
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                    == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            ==> ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                tr1.released == tr2.released
                    && suf1 == suf2
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            }),
{
    assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
        #![trigger
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
        ]
        t <= m
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
        implies ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            tr1.released == tr2.released
                && suf1 == suf2
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        })
    by {
        let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
        let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
        assert(tr1.released =~= Seq::empty());
        assert(tr2.released =~= Seq::empty());
        assert(tr1.released.add(suf1) =~= suf1);
        assert(tr2.released.add(suf2) =~= suf2);
    };
}

/// Helper: proves `spec_m3_block_local_sound_core` for `BlockTermCert::Jmp` or `BlockTermCert::Jcc`
/// in a `uses_simd == true` leaf function.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_simd_term_branch_sound(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    scalar_func: FuncCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    cur_var: u16,
    term_inst: X86Inst,
    term_len: u64,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        funcs[fn_idx].uses_simd,
        funcs[fn_idx].isr_frame_region.is_none(),
        funcs[fn_idx].block_entry_ymms@.len() == funcs[fn_idx].blocks@.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_func_wf(scalar_func, rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        !scalar_func.uses_simd,
        scalar_func.entry_rip == funcs[fn_idx].entry_rip,
        scalar_func.num_func_vars == funcs[fn_idx].num_func_vars,
        scalar_func.num_exit_vars == funcs[fn_idx].num_exit_vars,
        scalar_func.entry_func_node_len == funcs[fn_idx].entry_func_node_len,
        scalar_func.func_nodes == funcs[fn_idx].func_nodes,
        scalar_func.preconditions == funcs[fn_idx].preconditions,
        scalar_func.precond_steps == funcs[fn_idx].precond_steps,
        scalar_func.regions == funcs[fn_idx].regions,
        scalar_func.region_invs == funcs[fn_idx].region_invs,
        scalar_func.blocks == funcs[fn_idx].blocks,
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Jmp { .. } | BlockTermCert::Jcc { .. } => true,
            _ => false,
        },
        spec_block_header_wf(funcs[fn_idx], funcs[fn_idx].blocks@[b_idx]),
        spec_overrides_wf(ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, ovs),
        spec_abs_ymm_wf(ymm.bytes@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        funcs[fn_idx].blocks@[b_idx].assumptions@.subrange(0, funcs[fn_idx].blocks@[b_idx].num_entry_assumptions as int) == funcs[fn_idx].blocks@[b_idx].assumptions@,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].steps@, funcs[fn_idx].blocks@[b_idx].steps@.len() as int, e),
        !matches!(term_inst, X86Inst::Simd(_) | X86Inst::Sti | X86Inst::Cli | X86Inst::Hlt | X86Inst::Iretq
            | X86Inst::Call { .. } | X86Inst::Ud2 | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::PortOut { .. }
            | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc),
        spec_fetch_decode(code, code_base, core.rip) == Some((term_inst, term_len)),
        forall|i: int| 0 <= i < rps.len() ==> (#[trigger] rps[i]).rip != core.rip,
        spec_simd_block_hints_inv(
            funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), funcs[fn_idx].blocks@[b_idx], b_idx,
            code, code_base, rps, rdata_base, rdata, core, ymm, ovs, cur_var,
            funcs[fn_idx].blocks@[b_idx].inst_hints@.len(), single_trace,
        ),
        forall|env: PubEnv|
            env.vars.len() >= (funcs[fn_idx].num_func_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_steps_hold_prefix(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].steps@, funcs[fn_idx].blocks@[b_idx].steps@.len() as int, env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
            ==> spec_step_inst_ct(
                term_inst, term_len,
                #[trigger] spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, core.regs@, core.flags, core.rip, ovs, env),
            ).is_some(),
        forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s1_pre),
               eval_inst_ext_spec(term_inst, term_len, ext, s2_pre),
               rel_matches(spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, core.regs@, core.flags, core.rip, ovs, env), param_env1, s1_pre),
               rel_matches(spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, core.regs@, core.flags, core.rip, ovs, env), param_env2, s2_pre),
               rel_matches(spec_step_inst_ct(term_inst, term_len, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, core.regs@, core.flags, core.rip, ovs, env)).unwrap(), param_env1, s1_post),
               rel_matches(spec_step_inst_ct(term_inst, term_len, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, core.regs@, core.flags, core.rip, ovs, env)).unwrap(), param_env2, s2_post)]
            ({
                let func = funcs[fn_idx];
                let block = func.blocks@[b_idx];
                let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
                let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
                    && rel_matches(rel_pre, param_env1, s1_pre)
                    && rel_matches(rel_pre, param_env2, s2_pre)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                    && eval_inst_ext_spec(term_inst, term_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                    && eval_inst_ext_spec(term_inst, term_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                    && rel_matches(rel_step, param_env1, s1_post)
                    && rel_matches(rel_step, param_env2, s2_post)
                    && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
            }) ==> exists|next_b: int, next_env: PubEnv|
                #![trigger spec_eff_m3_block_entry_rel(scalar_func, funcs[fn_idx].blocks@[next_b], spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b, next_env)]
            ({
                let func = funcs[fn_idx];
                let block = func.blocks@[b_idx];
                let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
                0 <= next_b < func.blocks@.len()
                    && spec_ymm_edge_subsumes(func.block_entry_ymms@[next_b].bytes@, ymm.bytes@, func.entry_func_node_len as int)
                    && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), 0u64)
                    && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1_pre, s1_post)
                    && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2_pre, s2_post)
                    && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_post)
                    && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
            }),
    ensures
        spec_m3_block_local_sound_core(
            funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace,
        ),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len();
    let m: nat = (nh + 1) as nat;
    let ent_assumps = block.assumptions@.subrange(0, block.num_entry_assumptions as int);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_simd_no_overrides_on_dma(func.regions@, ovs);

    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(block.nodes@, ent_assumps, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released && suf1 == suf2 && tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
                    && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m)
                    && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m)
                    && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_m)
                    && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                    && spec_expected_irq_matches(func, s1_m)
                    && spec_expected_irq_matches(func, s2_m)
                    && spec_isr_frame_inv_holds(func, next_env, s1_m)
                    && spec_isr_frame_inv_holds(func, next_env, s2_m)
            })
        )
    by {
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).is_some());
        let tr1_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let s1_n = tr1_n.final_state;
        let s2_n = tr2_n.final_state;
        let env_pre = choose|env_cur: PubEnv|
            env_cur.vars.len() >= (cur_var as nat)
            && env_cur.pub_mem == env.pub_mem
            && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
            && rel_matches(spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_cur), param_env1, s1_n)
            && rel_matches(spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_cur), param_env2, s2_n)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_n)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_n)
            && spec_expected_irq_matches(func, s1_n)
            && spec_expected_irq_matches(func, s2_n);

        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let rel_no = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_pre);
        let env_dma = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_no.mem_dma, env_pre.rw_pub_mem, ext.dma_writes),
            ..env_pre
        };
        let s1_dma = spec_apply_dma(s1_n, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2_n, ext.dma_writes);
        lemma_apply_dma_preserves_rel_and_invs(
            block.nodes@, func.regions@, func.region_invs@, entry_fn, func.precond_steps@,
            rdata_base, rdata, core.regs@, core.flags, core.rip, ovs,
            env_pre, param_env1, param_env2, s1_n, s2_n, ext.dma_writes,
        );
        lemma_instantiate_rel_with_ymm_dma(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_pre, ext.dma_writes);
        assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dma, env));
        lemma_simd_constraints_env_prefix(func.func_nodes@, func.num_func_vars as nat, func.entry_func_node_len as nat, func.preconditions@, env_dma, env);
        lemma_simd_constraints_env_prefix(block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, env_dma, env);
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_dma));
        let rel_dma_no = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_dma);
        let ry = spec_instantiate_ymm(block.nodes@, ymm.bytes@, env_dma);
        let rel_dma_y = spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_dma);
        assert(spec_step_inst_ct(term_inst, term_len, rel_dma_no).is_some());
        let rel_step_no = spec_step_inst_ct(term_inst, term_len, rel_dma_no).unwrap();
        let rel_step_y = SpecRelState { ymm: Some(ry), ..rel_step_no };
        lemma_scalar_step_preserves_ymm(term_inst, term_len, rel_dma_no, ry);
        lemma_step_single_refinement(term_inst, term_len, rel_dma_y, rel_step_y, param_env1, s1_dma);
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_dma_y, rel_step_y, param_env1, s1_dma);
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_dma_y, rel_step_y, param_env2, s2_dma);
        let (s1_m, obs1) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();
        let (s2_m, obs2) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();
        assert(eval_inst_ext_spec(term_inst, term_len, ext, s1_dma) == Some((s1_m, spec_step_obs_ct(term_inst, term_len, rel_dma_no))));
        assert(eval_inst_ext_spec(term_inst, term_len, ext, s2_dma) == Some((s2_m, spec_step_obs_ct(term_inst, term_len, rel_dma_no))));
        assert(s1_dma.rip == core.rip && s2_dma.rip == core.rip);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, nh), s1_n, term_inst, term_len, s1_m, obs1);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, nh), s2_n, term_inst, term_len, s2_m, obs2);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, nh, 1);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, nh, 1);
        lemma_simd_leaf_release_prefix_eq(code, code_base, rps, ext_tape, s1, s2, m);

        assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dma, env));
        assert(rel_matches(rel_step_no, param_env1, s1_m));
        assert(rel_matches(rel_step_no, param_env2, s2_m));
        let (next_b, next_env) = choose|next_b: int, next_env: PubEnv|
            0 <= next_b < func.blocks@.len()
            && spec_ymm_edge_subsumes(func.block_entry_ymms@[next_b].bytes@, ymm.bytes@, func.entry_func_node_len as int)
            && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env_dma)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
            && spec_all_constraints_hold(
                func.blocks@[next_b].nodes@,
                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                next_env,
            )
            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
            && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), 0u64)
            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1_dma, s1_m)
            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2_dma, s2_m)
            && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_m)
            && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_m)
            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m);
        lemma_scalar_eval_preserves_ymm(term_inst, term_len, ext, s1_dma, s1_m, obs1);
        lemma_scalar_eval_preserves_ymm(term_inst, term_len, ext, s2_dma, s2_m, obs2);
        assert(spec_expected_irq_matches(func, s1_m) && spec_expected_irq_matches(func, s2_m));
        assert(spec_block_header_wf(func, func.blocks@[next_b]));
        assert(spec_abs_ymm_wf(func.block_entry_ymms@[next_b].bytes@, func.blocks@[next_b].entry_node_len as int));
        lemma_ymm_edge_subsumes_wf(
            func.block_entry_ymms@[next_b].bytes@, ymm.bytes@,
            func.entry_func_node_len as int, func.blocks@[next_b].entry_node_len as int,
        );
        assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= func.func_nodes@.subrange(0, func.entry_func_node_len as int));
        assert(func.blocks@[next_b].nodes@.subrange(0, func.entry_func_node_len as int) =~= func.func_nodes@.subrange(0, func.entry_func_node_len as int));
        lemma_rel_ymm_bytes_match(block.nodes@, ymm.bytes@, env_dma, rel_dma_y, param_env1, s1_dma, s1_m.ymm);
        lemma_rel_ymm_bytes_match(block.nodes@, ymm.bytes@, env_dma, rel_dma_y, param_env2, s2_dma, s2_m.ymm);
        lemma_edge_ymm_subsumes_matches(
            func, block.nodes@, func.blocks@[next_b].nodes@,
            func.block_entry_ymms@[next_b].bytes@, ymm.bytes@,
            env_dma, next_env, param_env1, s1_m.ymm,
        );
        lemma_edge_ymm_subsumes_matches(
            func, block.nodes@, func.blocks@[next_b].nodes@,
            func.block_entry_ymms@[next_b].bytes@, ymm.bytes@,
            env_dma, next_env, param_env2, s2_m.ymm,
        );
        lemma_mask_subset_zero_implies_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx));
        lemma_untouched_mem_holds_subset_zero(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m);
        lemma_untouched_mem_holds_subset_zero(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m);
        assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env));
        assert(spec_isr_frame_inv_holds(func, next_env, s1_m) && spec_isr_frame_inv_holds(func, next_env, s2_m));
        assert(rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_m));
        assert(rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_m));
        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        assert(tr1_m.final_state == s1_m && tr2_m.final_state == s2_m);
        assert(tr1_m.obs == tr2_m.obs && tr1_m.released.len() == 0 && tr2_m.released.len() == 0 && s1_m.rip == s2_m.rip);
    };
}

/// Helper: proves single-step `ext` refinement + observation/RIP equality for a scalar
/// terminator instruction inside a `uses_simd == true` leaf function.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_simd_term_ret_step_pair(
    term_inst: X86Inst,
    term_len: u64,
    ext: ExtStepInput,
    rel_dma_no: SpecRelState,
    rel_step_no: SpecRelState,
    rel_dma_y: SpecRelState,
    rel_step_y: SpecRelState,
    ry: Seq<SecByte>,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_dma: SpecConcreteState,
    s2_dma: SpecConcreteState,
)
    requires
        rel_dma_no.ymm.is_none(),
        rel_step_no.ymm.is_none(),
        rel_dma_y == (SpecRelState { ymm: Some(ry), ..rel_dma_no }),
        rel_step_y == (SpecRelState { ymm: Some(ry), ..rel_step_no }),
        spec_step_inst_ct(term_inst, term_len, rel_dma_no) == Some(rel_step_no),
        spec_step_inst_ct(term_inst, term_len, rel_dma_y) == Some(rel_step_y),
        spec_step_obs_ct(term_inst, term_len, rel_dma_y) == spec_step_obs_ct(term_inst, term_len, rel_dma_no),
        rel_matches(rel_dma_y, param_env1, s1_dma),
        rel_matches(rel_dma_y, param_env2, s2_dma),
    ensures
        eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).is_some(),
        eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).is_some(),
        eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap().1 == spec_step_obs_ct(term_inst, term_len, rel_dma_no),
        eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap().1 == spec_step_obs_ct(term_inst, term_len, rel_dma_no),
        eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap().1 == eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap().1,
        rel_matches(rel_dma_no, param_env1, s1_dma),
        rel_matches(rel_dma_no, param_env2, s2_dma),
        rel_matches(rel_step_y, param_env1, eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap().0),
        rel_matches(rel_step_y, param_env2, eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap().0),
        rel_matches(rel_step_no, param_env1, eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap().0),
        rel_matches(rel_step_no, param_env2, eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap().0),
        eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap().0.rip == rel_step_no.rip,
        eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap().0.rip == rel_step_no.rip,
{
    lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_dma_y, rel_step_y, param_env1, s1_dma);
    lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_dma_y, rel_step_y, param_env2, s2_dma);
}

/// Helper: proves `spec_m3_block_local_sound_core` for `BlockTermCert::Ret` in a `uses_simd == true` leaf function.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
proof fn lemma_simd_term_ret_sound(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    scalar_func: FuncCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    ymm: SymYmmState,
    ovs: Seq<TrackedMemByte>,
    cur_var: u16,
    term_inst: X86Inst,
    term_len: u64,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        funcs[fn_idx].uses_simd,
        funcs[fn_idx].alt_exit.is_none(),
        funcs[fn_idx].isr_frame_region.is_none(),
        funcs[fn_idx].exit_ymm.is_some(),
        funcs[fn_idx].block_entry_ymms@.len() == funcs[fn_idx].blocks@.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_func_wf(scalar_func, rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        !scalar_func.uses_simd,
        scalar_func.entry_rip == funcs[fn_idx].entry_rip,
        scalar_func.num_func_vars == funcs[fn_idx].num_func_vars,
        scalar_func.num_exit_vars == funcs[fn_idx].num_exit_vars,
        scalar_func.entry_func_node_len == funcs[fn_idx].entry_func_node_len,
        scalar_func.ret_addr_node == funcs[fn_idx].ret_addr_node,
        scalar_func.func_nodes == funcs[fn_idx].func_nodes,
        scalar_func.preconditions == funcs[fn_idx].preconditions,
        scalar_func.postconditions == funcs[fn_idx].postconditions,
        scalar_func.regions == funcs[fn_idx].regions,
        scalar_func.region_invs == funcs[fn_idx].region_invs,
        scalar_func.exit_core == funcs[fn_idx].exit_core,
        scalar_func.exit_overrides == funcs[fn_idx].exit_overrides,
        scalar_func.alt_exit.is_none(),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Ret { .. } => true,
            _ => false,
        },
        spec_block_header_wf(funcs[fn_idx], funcs[fn_idx].blocks@[b_idx]),
        spec_overrides_wf(ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, ovs),
        spec_abs_ymm_wf(ymm.bytes@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        funcs[fn_idx].blocks@[b_idx].assumptions@.subrange(0, funcs[fn_idx].blocks@[b_idx].num_entry_assumptions as int) == funcs[fn_idx].blocks@[b_idx].assumptions@,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].steps@, funcs[fn_idx].blocks@[b_idx].steps@.len() as int, e),
        !matches!(term_inst, X86Inst::Simd(_) | X86Inst::Sti | X86Inst::Cli | X86Inst::Hlt | X86Inst::Iretq
            | X86Inst::Call { .. } | X86Inst::Ud2 | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::PortOut { .. }
            | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc),
        spec_fetch_decode(code, code_base, core.rip) == Some((term_inst, term_len)),
        forall|i: int| 0 <= i < rps.len() ==> (#[trigger] rps[i]).rip != core.rip,
        forall|i: int| 0 <= i < 512 ==> #[trigger] spec_abs_byte_subsumes(funcs[fn_idx].exit_ymm.unwrap().bytes@[i], ymm.bytes@[i]),
        spec_simd_block_hints_inv(
            funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), funcs[fn_idx].blocks@[b_idx], b_idx,
            code, code_base, rps, rdata_base, rdata, core, ymm, ovs, cur_var,
            funcs[fn_idx].blocks@[b_idx].inst_hints@.len(), single_trace,
        ),
        forall|env: PubEnv|
            env.vars.len() >= (funcs[fn_idx].num_func_vars as nat)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_steps_hold_prefix(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].steps@, funcs[fn_idx].blocks@[b_idx].steps@.len() as int, env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
            ==> ({
                let func = funcs[fn_idx];
                let block = func.blocks@[b_idx];
                let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
                let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                spec_step_inst_ct(term_inst, term_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(scalar_func, m3_func_opt, false, exit_env), rel_step)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(term_inst, term_len, ext, s_pre) == Some((s_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> spec_func_region_invs_hold(scalar_func, exit_env, s_post))
                    })
            }),
    ensures
        spec_m3_block_local_sound_core(
            funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace,
        ),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len();
    let m: nat = (nh + 1) as nat;
    let ent_assumps = block.assumptions@.subrange(0, block.num_entry_assumptions as int);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_simd_no_overrides_on_dma(func.regions@, ovs);

    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(block.nodes@, ent_assumps, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released && suf1 == suf2 && tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==>
                    s1_m.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                    && s2_m.rip == s1_m.rip
                    && (exists|use_alt: bool, exit_env: PubEnv|
                        spec_func_exit_ok(func, use_alt)
                        && exit_env.vars.len() >= (func.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
                        && (use_alt ==> false)
                        && #[trigger] rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env1, s1_m)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env2, s2_m)
                        && spec_func_region_invs_hold(func, exit_env, s1_m)
                        && spec_func_region_invs_hold(func, exit_env, s2_m))
            })
        )
    by {
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).is_some());
        let tr1_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let s1_n = tr1_n.final_state;
        let s2_n = tr2_n.final_state;
        let env_pre = choose|env_cur: PubEnv|
            env_cur.vars.len() >= (cur_var as nat)
            && env_cur.pub_mem == env.pub_mem
            && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
            && rel_matches(spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_cur), param_env1, s1_n)
            && rel_matches(spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_cur), param_env2, s2_n)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_n)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_n)
            && spec_expected_irq_matches(func, s1_n)
            && spec_expected_irq_matches(func, s2_n);

        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let rel_no = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_pre);
        let env_dma = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_no.mem_dma, env_pre.rw_pub_mem, ext.dma_writes),
            ..env_pre
        };
        let s1_dma = spec_apply_dma(s1_n, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2_n, ext.dma_writes);
        lemma_apply_dma_preserves_rel_and_invs(
            block.nodes@, func.regions@, func.region_invs@, entry_fn, func.precond_steps@,
            rdata_base, rdata, core.regs@, core.flags, core.rip, ovs,
            env_pre, param_env1, param_env2, s1_n, s2_n, ext.dma_writes,
        );
        lemma_instantiate_rel_with_ymm_dma(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_pre, ext.dma_writes);
        assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dma, env));
        lemma_simd_constraints_env_prefix(func.func_nodes@, func.num_func_vars as nat, func.entry_func_node_len as nat, func.preconditions@, env_dma, env);
        lemma_simd_constraints_env_prefix(block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, env_dma, env);
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_dma));
        let rel_dma_no = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_dma);
        let ry = spec_instantiate_ymm(block.nodes@, ymm.bytes@, env_dma);
        let rel_dma_y = spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, core.regs@, ymm.bytes@, core.flags, core.rip, ovs, env_dma);
        assert(spec_step_inst_ct(term_inst, term_len, rel_dma_no).is_some());
        let rel_step_no = spec_step_inst_ct(term_inst, term_len, rel_dma_no).unwrap();
        let rel_step_y = SpecRelState { ymm: Some(ry), ..rel_step_no };
        lemma_scalar_step_preserves_ymm(term_inst, term_len, rel_dma_no, ry);
        lemma_simd_term_ret_step_pair(
            term_inst, term_len, ext, rel_dma_no, rel_step_no, rel_dma_y, rel_step_y, ry,
            param_env1, param_env2, s1_dma, s2_dma,
        );
        let (s1_m, obs1) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();
        let (s2_m, obs2) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();
        assert(s1_dma.rip == core.rip && s2_dma.rip == core.rip);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, nh), s1_n, term_inst, term_len, s1_m, obs1);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, nh), s2_n, term_inst, term_len, s2_m, obs2);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, nh, 1);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, nh, 1);
        lemma_simd_leaf_release_prefix_eq(code, code_base, rps, ext_tape, s1, s2, m);

        lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.ret_addr_node as nat, env_dma, env);
        lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env_dma);
        lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env);

        let exit_env = choose|exit_env: PubEnv|
            exit_env.vars.len() >= (func.num_exit_vars as nat)
            && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env_dma)
            && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
            && rel_subsumes(spec_eff_m3_func_exit_rel_k(scalar_func, m3_func_opt, false, exit_env), rel_step_no)
            && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext_i: ExtStepInput|
                #![trigger eval_inst_ext_spec(term_inst, term_len, ext_i, s_pre), rel_matches(rel_step_no, param_env, s_post)]
                spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_dma, s_pre)
                    && rel_matches(rel_dma_no, param_env, s_pre)
                    && eval_inst_ext_spec(term_inst, term_len, ext_i, s_pre) == Some((s_post, spec_step_obs_ct(term_inst, term_len, rel_dma_no)))
                    && rel_matches(rel_step_no, param_env, s_post)
                ==> spec_func_region_invs_hold(scalar_func, exit_env, s_post));
        lemma_rel_subsumes_matches(spec_eff_m3_func_exit_rel_k(scalar_func, m3_func_opt, false, exit_env), rel_step_no, param_env1, s1_m);
        lemma_rel_subsumes_matches(spec_eff_m3_func_exit_rel_k(scalar_func, m3_func_opt, false, exit_env), rel_step_no, param_env2, s2_m);
        lemma_scalar_eval_preserves_ymm(term_inst, term_len, ext, s1_dma, s1_m, obs1);
        lemma_scalar_eval_preserves_ymm(term_inst, term_len, ext, s2_dma, s2_m, obs2);
        lemma_rel_ymm_bytes_match(block.nodes@, ymm.bytes@, env_dma, rel_dma_y, param_env1, s1_dma, s1_m.ymm);
        lemma_rel_ymm_bytes_match(block.nodes@, ymm.bytes@, env_dma, rel_dma_y, param_env2, s2_dma, s2_m.ymm);
        lemma_exit_ymm_subsumes_matches(
            func.func_nodes@, block.nodes@, func.exit_ymm.unwrap().bytes@, ymm.bytes@,
            env_dma, exit_env, param_env1, s1_m.ymm,
        );
        lemma_exit_ymm_subsumes_matches(
            func.func_nodes@, block.nodes@, func.exit_ymm.unwrap().bytes@, ymm.bytes@,
            env_dma, exit_env, param_env2, s2_m.ymm,
        );
        assert(eval_inst_ext_spec(term_inst, term_len, ext, s1_dma) == Some((s1_m, spec_step_obs_ct(term_inst, term_len, rel_dma_no))));
        assert(eval_inst_ext_spec(term_inst, term_len, ext, s2_dma) == Some((s2_m, spec_step_obs_ct(term_inst, term_len, rel_dma_no))));
        assert(rel_matches(rel_dma_no, param_env1, s1_dma) && rel_matches(rel_dma_no, param_env2, s2_dma));
        assert(rel_matches(rel_step_no, param_env1, s1_m) && rel_matches(rel_step_no, param_env2, s2_m));
        assert(spec_func_region_invs_hold(scalar_func, exit_env, s1_m));
        assert(spec_func_region_invs_hold(scalar_func, exit_env, s2_m));
        assert(spec_func_region_invs_hold(func, exit_env, s1_m));
        assert(spec_func_region_invs_hold(func, exit_env, s2_m));
        assert(spec_func_exit_ok(func, false));
        assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env));
        assert(s1_m.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env));
        assert(s2_m.rip == s1_m.rip);
        assert(rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, false, exit_env), param_env1, s1_m));
        assert(rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, false, exit_env), param_env2, s2_m));
    };
}

/// Tiny non-existential helper for `lemma_simd_term_fallthrough_edge`:
/// upgrades a scalar `block_entry_rel` match for `env_dst` into the SIMD
/// `block_entry_rel` match plus `dst` invariants.
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_simd_term_fallthrough_one_rel(
    func: FuncCert<'_>,
    scalar_func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    b_idx: int,
    tb: int,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    ymm: SymYmmState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    env_dma: PubEnv,
    env_ext: PubEnv,
    env_dst: PubEnv,
    param_env: Seq<u8>,
    s_dma: SpecConcreteState,
    s_m: SpecConcreteState,
)
    requires
        0 <= b_idx < func.blocks@.len(),
        0 <= tb < func.blocks@.len(),
        func.uses_simd,
        func.isr_frame_region.is_none(),
        func.block_entry_ymms@.len() == func.blocks@.len(),
        spec_m3_func_opt_block_lt(m3_func_opt, tb),
        spec_func_wf(func, rdata_base, rdata),
        spec_func_wf(scalar_func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func_opt),
        !scalar_func.uses_simd,
        scalar_func.entry_rip == func.entry_rip,
        scalar_func.num_func_vars == func.num_func_vars,
        scalar_func.num_exit_vars == func.num_exit_vars,
        scalar_func.entry_func_node_len == func.entry_func_node_len,
        scalar_func.func_nodes == func.func_nodes,
        scalar_func.preconditions == func.preconditions,
        scalar_func.precond_steps == func.precond_steps,
        scalar_func.regions == func.regions,
        scalar_func.region_invs == func.region_invs,
        scalar_func.blocks == func.blocks,
        spec_block_header_wf(func, func.blocks@[b_idx]),
        spec_regions_wf(func.regions@, func.blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, func.blocks@[b_idx].nodes@.len() as int),
        spec_abs_ymm_wf(ymm.bytes@, func.blocks@[b_idx].nodes@.len() as int),
        spec_ymm_edge_subsumes(func.block_entry_ymms@[tb].bytes@, ymm.bytes@, func.entry_func_node_len as int),
        env_ext.vars == env_dma.vars,
        env_ext.pub_mem == env_dma.pub_mem,
        env_dst.vars.len() == (func.blocks@[tb].num_vars as nat),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_ext),
        spec_regions_env_valid(func.blocks@[b_idx].nodes@, func.regions@, rdata_base, rdata, env_ext),
        spec_steps_hold_prefix(func.blocks@[b_idx].nodes@, func.blocks@[b_idx].steps@, func.blocks@[b_idx].steps@.len() as int, env_ext),
        rel_subsumes(
            spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[tb], m3_func_opt, tb, env_dst),
            spec_instantiate_rel(func.blocks@[b_idx].nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext),
        ),
        rel_matches(
            spec_instantiate_rel(func.blocks@[b_idx].nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext),
            param_env, s_m,
        ),
        rel_matches(
            spec_instantiate_rel_with_ymm(func.blocks@[b_idx].nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_dma),
            param_env, s_dma,
        ),
        s_m.ymm == s_dma.ymm,
    ensures
        rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[tb], m3_func_opt, tb, env_dst), param_env, s_m),
{
    let block = func.blocks@[b_idx];
    let dst = func.blocks@[tb];
    let rel_src = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext);
    lemma_rel_subsumes_matches(spec_eff_m3_block_entry_rel(scalar_func, dst, m3_func_opt, tb, env_dst), rel_src, param_env, s_m);
    lemma_instantiate_ymm_same_sym(block.nodes@, ymm.bytes@, env_dma, env_ext);
    assert(spec_block_header_wf(func, dst));
    assert(spec_abs_ymm_wf(func.block_entry_ymms@[tb].bytes@, dst.entry_node_len as int));
    lemma_ymm_edge_subsumes_wf(
        func.block_entry_ymms@[tb].bytes@, ymm.bytes@,
        func.entry_func_node_len as int, dst.entry_node_len as int,
    );
    assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= func.func_nodes@.subrange(0, func.entry_func_node_len as int));
    assert(dst.nodes@.subrange(0, func.entry_func_node_len as int) =~= func.func_nodes@.subrange(0, func.entry_func_node_len as int));
    let rel_dma_y = spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_dma);
    lemma_rel_ymm_bytes_match(block.nodes@, ymm.bytes@, env_dma, rel_dma_y, param_env, s_dma, s_m.ymm);
    lemma_edge_ymm_subsumes_matches(
        func, block.nodes@, dst.nodes@, func.block_entry_ymms@[tb].bytes@, ymm.bytes@,
        env_dma, env_dst, param_env, s_m.ymm,
    );
    assert(rel_matches(spec_eff_m3_block_entry_rel(func, dst, m3_func_opt, tb, env_dst), param_env, s_m));
}

/// Tiny non-existential helper for `lemma_simd_term_fallthrough_edge`:
/// checks `dst`'s entry assumptions, untouched mask, region invariants, and ISR frame invariant.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_simd_term_fallthrough_dst_invs(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    b_idx: int,
    tb: int,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    env_ext: PubEnv,
    env_dst: PubEnv,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
)
    requires
        0 <= b_idx < func.blocks@.len(),
        0 <= tb < func.blocks@.len(),
        func.uses_simd,
        func.isr_frame_region.is_none(),
        spec_m3_func_opt_block_lt(m3_func_opt, tb),
        spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, tb), 0u64),
        spec_func_wf(func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func_opt),
        spec_block_header_wf(func, func.blocks@[b_idx]),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ext, env),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_ext),
        env_ext.vars.len() >= (func.num_func_vars as nat),
        env_dst.vars.len() == (func.blocks@[tb].num_vars as nat),
        spec_all_constraints_hold(func.blocks@[tb].nodes@, func.blocks@[tb].assumptions@, env_dst),
        spec_region_invs_hold(func.blocks@[b_idx].nodes@, func.regions@, func.region_invs@, env_ext, s1_m),
        spec_region_invs_hold(func.blocks@[b_idx].nodes@, func.regions@, func.region_invs@, env_ext, s2_m),
    ensures
        env_dst.vars.len() >= (func.blocks@[tb].num_entry_vars as nat),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env),
        spec_all_constraints_hold(
            func.blocks@[tb].nodes@,
            func.blocks@[tb].assumptions@.subrange(0, func.blocks@[tb].num_entry_assumptions as int),
            env_dst,
        ),
        spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, tb), spec_eff_m3_untouched(m3_func_opt, b_idx)),
        spec_untouched_mem_holds(func.blocks@[tb].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, tb), env_dst, s1, s1_m),
        spec_untouched_mem_holds(func.blocks@[tb].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, tb), env_dst, s2, s2_m),
        spec_region_invs_hold(func.blocks@[tb].nodes@, func.regions@, func.region_invs@, env_dst, s1_m),
        spec_region_invs_hold(func.blocks@[tb].nodes@, func.regions@, func.region_invs@, env_dst, s2_m),
        spec_isr_frame_inv_holds(func, env_dst, s1_m),
        spec_isr_frame_inv_holds(func, env_dst, s2_m),
{
    let block = func.blocks@[b_idx];
    let dst = func.blocks@[tb];
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_mask_subset_zero_implies_subset(spec_eff_m3_untouched(m3_func_opt, tb), spec_eff_m3_untouched(m3_func_opt, b_idx));
    lemma_untouched_mem_holds_subset_zero(dst.nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, tb), env_dst, s1, s1_m);
    lemma_untouched_mem_holds_subset_zero(dst.nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, tb), env_dst, s2, s2_m);
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, block.nodes@, dst.nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata,
        env_ext, env_dst, s1_m,
    );
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, block.nodes@, dst.nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata,
        env_ext, env_dst, s2_m,
    );
    assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env));
    assert(spec_all_constraints_hold(dst.nodes@, dst.assumptions@.subrange(0, dst.num_entry_assumptions as int), env_dst)) by {
        assert forall|i: int| 0 <= i < dst.num_entry_assumptions as int
            implies spec_eval_constraint(dst.nodes@, dst.assumptions@[i], env_dst)
        by {
            assert(0 <= i < dst.assumptions@.len());
        };
    };
}

/// Helper for `lemma_simd_term_fallthrough_sound`: establishes the successor block
/// witness `(tb, env_dst)` from the post-terminator state `(s1_m, s2_m)` and `env_ext`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_simd_term_fallthrough_edge(
    func: FuncCert<'_>,
    scalar_func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    b_idx: int,
    tb: int,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    ymm: SymYmmState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    env: PubEnv,
    env_dma: PubEnv,
    env_ext: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    s1_dma: SpecConcreteState,
    s2_dma: SpecConcreteState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
)
    requires
        0 <= b_idx < func.blocks@.len(),
        0 <= tb < func.blocks@.len(),
        func.uses_simd,
        func.isr_frame_region.is_none(),
        func.block_entry_ymms@.len() == func.blocks@.len(),
        spec_m3_func_opt_block_lt(m3_func_opt, tb),
        spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, tb), 0u64),
        spec_func_wf(func, rdata_base, rdata),
        spec_func_wf(scalar_func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func_opt),
        !scalar_func.uses_simd,
        scalar_func.entry_rip == func.entry_rip,
        scalar_func.num_func_vars == func.num_func_vars,
        scalar_func.num_exit_vars == func.num_exit_vars,
        scalar_func.entry_func_node_len == func.entry_func_node_len,
        scalar_func.func_nodes == func.func_nodes,
        scalar_func.preconditions == func.preconditions,
        scalar_func.precond_steps == func.precond_steps,
        scalar_func.regions == func.regions,
        scalar_func.region_invs == func.region_invs,
        scalar_func.blocks == func.blocks,
        spec_block_header_wf(func, func.blocks@[b_idx]),
        spec_regions_wf(func.regions@, func.blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, func.blocks@[b_idx].nodes@.len() as int),
        spec_abs_ymm_wf(ymm.bytes@, func.blocks@[b_idx].nodes@.len() as int),
        spec_ymm_edge_subsumes(func.block_entry_ymms@[tb].bytes@, ymm.bytes@, func.entry_func_node_len as int),
        env_ext.vars == env_dma.vars,
        env_ext.pub_mem == env_dma.pub_mem,
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ext, env),
        env_ext.vars.len() >= (func.num_func_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ext),
        spec_regions_env_valid(func.blocks@[b_idx].nodes@, func.regions@, rdata_base, rdata, env_ext),
        spec_steps_hold_prefix(func.blocks@[b_idx].nodes@, func.blocks@[b_idx].steps@, func.blocks@[b_idx].steps@.len() as int, env_ext),
        rel_matches(
            spec_instantiate_rel(func.blocks@[b_idx].nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext),
            param_env1, s1_m,
        ),
        rel_matches(
            spec_instantiate_rel(func.blocks@[b_idx].nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext),
            param_env2, s2_m,
        ),
        rel_matches(
            spec_instantiate_rel_with_ymm(func.blocks@[b_idx].nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_dma),
            param_env1, s1_dma,
        ),
        rel_matches(
            spec_instantiate_rel_with_ymm(func.blocks@[b_idx].nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_dma),
            param_env2, s2_dma,
        ),
        s1_m.ymm == s1_dma.ymm,
        s2_m.ymm == s2_dma.ymm,
        spec_region_invs_hold(func.blocks@[b_idx].nodes@, func.regions@, func.region_invs@, env_ext, s1_m),
        spec_region_invs_hold(func.blocks@[b_idx].nodes@, func.regions@, func.region_invs@, env_ext, s2_m),
        spec_expected_irq_matches(func, s1_m),
        spec_expected_irq_matches(func, s2_m),
        exists|env_dst: PubEnv|
            #![trigger spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[tb], m3_func_opt, tb, env_dst)]
        ({
            let block = func.blocks@[b_idx];
            let dst = func.blocks@[tb];
            let rel_src = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext);
            env_dst.vars.len() == (dst.num_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_ext)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata, env_dst)
                && rel_subsumes(spec_eff_m3_block_entry_rel(scalar_func, dst, m3_func_opt, tb, env_dst), rel_src)
        }),
    ensures
        exists|next_b: int, next_env: PubEnv|
            0 <= next_b < func.blocks@.len()
            && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
            && spec_all_constraints_hold(
                func.blocks@[next_b].nodes@,
                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                next_env,
            )
            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
            && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m)
            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m)
            && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_m)
            && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_m)
            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
            && spec_expected_irq_matches(func, s1_m)
            && spec_expected_irq_matches(func, s2_m)
            && spec_isr_frame_inv_holds(func, next_env, s1_m)
            && spec_isr_frame_inv_holds(func, next_env, s2_m),
{
    let block = func.blocks@[b_idx];
    let dst = func.blocks@[tb];
    let rel_src = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext);
    let env_dst = choose|env_dst: PubEnv|
        env_dst.vars.len() == (dst.num_vars as nat)
        && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_ext)
        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
        && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
        && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata, env_dst)
        && rel_subsumes(spec_eff_m3_block_entry_rel(scalar_func, dst, m3_func_opt, tb, env_dst), rel_src);
    lemma_simd_term_fallthrough_one_rel(
        func, scalar_func, m3_func_opt, b_idx, tb, rdata_base, rdata,
        pre_core, post_core, ymm, pre_ovs, post_ovs,
        env_dma, env_ext, env_dst, param_env1, s1_dma, s1_m,
    );
    lemma_simd_term_fallthrough_one_rel(
        func, scalar_func, m3_func_opt, b_idx, tb, rdata_base, rdata,
        pre_core, post_core, ymm, pre_ovs, post_ovs,
        env_dma, env_ext, env_dst, param_env2, s2_dma, s2_m,
    );
    lemma_simd_term_fallthrough_dst_invs(
        func, m3_func_opt, b_idx, tb, rdata_base, rdata,
        env, env_ext, env_dst, s1, s2, s1_m, s2_m,
    );
    assert(rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[tb], m3_func_opt, tb, env_dst), param_env1, s1_m));
}

/// Helper: proves `spec_m3_block_local_sound_core` for `BlockTermCert::Fallthrough` in a
/// `uses_simd == true` leaf function (with `cur_var` unchanged and `used_pr == None`, `bound_load == None`).
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_simd_term_fallthrough_sound(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    scalar_func: FuncCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    ymm: SymYmmState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    cur_var: u16,
    term_inst: X86Inst,
    term_len: u64,
    tb: int,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        0 <= tb < funcs[fn_idx].blocks@.len(),
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        funcs[fn_idx].uses_simd,
        funcs[fn_idx].isr_frame_region.is_none(),
        funcs[fn_idx].block_entry_ymms@.len() == funcs[fn_idx].blocks@.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        spec_m3_func_opt_block_lt(spec_m3_opt_at(m3_funcs_opt, fn_idx), tb),
        spec_mask_subset(spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), tb), 0u64),
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_func_wf(scalar_func, rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        !scalar_func.uses_simd,
        scalar_func.entry_rip == funcs[fn_idx].entry_rip,
        scalar_func.num_func_vars == funcs[fn_idx].num_func_vars,
        scalar_func.num_exit_vars == funcs[fn_idx].num_exit_vars,
        scalar_func.entry_func_node_len == funcs[fn_idx].entry_func_node_len,
        scalar_func.func_nodes == funcs[fn_idx].func_nodes,
        scalar_func.preconditions == funcs[fn_idx].preconditions,
        scalar_func.precond_steps == funcs[fn_idx].precond_steps,
        scalar_func.regions == funcs[fn_idx].regions,
        scalar_func.region_invs == funcs[fn_idx].region_invs,
        scalar_func.blocks == funcs[fn_idx].blocks,
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Fallthrough { .. } => true,
            _ => false,
        },
        spec_block_header_wf(funcs[fn_idx], funcs[fn_idx].blocks@[b_idx]),
        spec_overrides_wf(pre_ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, pre_ovs),
        spec_abs_ymm_wf(ymm.bytes@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_ymm_edge_subsumes(funcs[fn_idx].block_entry_ymms@[tb].bytes@, ymm.bytes@, funcs[fn_idx].entry_func_node_len as int),
        funcs[fn_idx].blocks@[b_idx].assumptions@.subrange(0, funcs[fn_idx].blocks@[b_idx].num_entry_assumptions as int) == funcs[fn_idx].blocks@[b_idx].assumptions@,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].steps@, funcs[fn_idx].blocks@[b_idx].steps@.len() as int, e),
        !matches!(term_inst, X86Inst::Simd(_) | X86Inst::Sti | X86Inst::Cli | X86Inst::Hlt | X86Inst::Iretq
            | X86Inst::Call { .. } | X86Inst::Ud2 | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::PortOut { .. }
            | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc),
        spec_fetch_decode(code, code_base, pre_core.rip) == Some((term_inst, term_len)),
        forall|i: int| 0 <= i < rps.len() ==> (#[trigger] rps[i]).rip != pre_core.rip,
        spec_simd_block_hints_inv(
            funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), funcs[fn_idx].blocks@[b_idx], b_idx,
            code, code_base, rps, rdata_base, rdata, pre_core, ymm, pre_ovs, cur_var,
            funcs[fn_idx].blocks@[b_idx].inst_hints@.len(), single_trace,
        ),
        forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s1), eval_inst_ext_spec(term_inst, term_len, ext, s2),
               rel_matches(spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env), param_env1, s1),
               rel_matches(spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env), param_env2, s2)]
            ({
                let func = funcs[fn_idx];
                let block = func.blocks@[b_idx];
                let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env);
                spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
                    && rel_matches(rel_pre, param_env1, s1)
                    && rel_matches(rel_pre, param_env2, s2)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            }) ==> ({
                let func = funcs[fn_idx];
                let block = func.blocks@[b_idx];
                let env_ext = spec_m3_post_env(block.nodes@, func.regions@, pre_core, pre_ovs, cur_var, cur_var, None, None, term_inst, term_len, ext, env);
                let opt1 = eval_inst_ext_spec(term_inst, term_len, ext, s1);
                let opt2 = eval_inst_ext_spec(term_inst, term_len, ext, s2);
                let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext);
                opt1.is_some()
                    && opt2.is_some()
                    && opt1.unwrap().1 == opt2.unwrap().1
                    && opt1.unwrap().0.rip == post_core.rip
                    && opt2.unwrap().0.rip == post_core.rip
                    && rel_matches(rel_post, param_env1, opt1.unwrap().0)
                    && rel_matches(rel_post, param_env2, opt2.unwrap().0)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_ext, opt1.unwrap().0)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_ext, opt2.unwrap().0)
            }),
        forall|env_src: PubEnv|
            env_src.vars.len() >= (funcs[fn_idx].num_func_vars as nat)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env_src)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env_src)
                && spec_steps_hold_prefix(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].steps@, funcs[fn_idx].blocks@[b_idx].steps@.len() as int, env_src)
            ==> exists|env_dst: PubEnv|
                #![trigger spec_eff_m3_block_entry_rel(scalar_func, funcs[fn_idx].blocks@[tb], spec_m3_opt_at(m3_funcs_opt, fn_idx), tb, env_dst)]
            ({
                let func = funcs[fn_idx];
                let block = func.blocks@[b_idx];
                let dst = func.blocks@[tb];
                let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
                let rel_src = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_src);
                env_dst.vars.len() == (dst.num_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_src)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                    && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                    && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata, env_dst)
                    && rel_subsumes(spec_eff_m3_block_entry_rel(scalar_func, dst, m3_func_opt, tb, env_dst), rel_src)
            }),
    ensures
        spec_m3_block_local_sound_core(
            funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace,
        ),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let dst = func.blocks@[tb];
    let nh: nat = block.inst_hints@.len();
    let m: nat = (nh + 1) as nat;
    let ent_assumps = block.assumptions@.subrange(0, block.num_entry_assumptions as int);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_simd_no_overrides_on_dma(func.regions@, pre_ovs);

    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(block.nodes@, ent_assumps, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released && suf1 == suf2 && tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
                    && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m)
                    && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m)
                    && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_m)
                    && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                    && spec_expected_irq_matches(func, s1_m)
                    && spec_expected_irq_matches(func, s2_m)
                    && spec_isr_frame_inv_holds(func, next_env, s1_m)
                    && spec_isr_frame_inv_holds(func, next_env, s2_m)
            })
        )
    by {
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).is_some());
        let tr1_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let s1_n = tr1_n.final_state;
        let s2_n = tr2_n.final_state;
        let env_pre = choose|env_cur: PubEnv|
            env_cur.vars.len() >= (cur_var as nat)
            && env_cur.pub_mem == env.pub_mem
            && spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_cur, env)
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur)
            && rel_matches(spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_cur), param_env1, s1_n)
            && rel_matches(spec_instantiate_rel_with_ymm(block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_cur), param_env2, s2_n)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_n)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_n)
            && spec_expected_irq_matches(func, s1_n)
            && spec_expected_irq_matches(func, s2_n);

        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let rel_no = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_pre);
        let env_dma = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_no.mem_dma, env_pre.rw_pub_mem, ext.dma_writes),
            ..env_pre
        };
        let s1_dma = spec_apply_dma(s1_n, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2_n, ext.dma_writes);
        lemma_apply_dma_preserves_rel_and_invs(
            block.nodes@, func.regions@, func.region_invs@, entry_fn, func.precond_steps@,
            rdata_base, rdata, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs,
            env_pre, param_env1, param_env2, s1_n, s2_n, ext.dma_writes,
        );
        lemma_instantiate_rel_with_ymm_dma(block.nodes@, func.regions@, pre_core.regs@, ymm.bytes@, pre_core.flags, pre_core.rip, pre_ovs, env_pre, ext.dma_writes);
        assert(spec_env_agrees_func_prefix(block.num_entry_vars as nat, env_dma, env));
        lemma_simd_constraints_env_prefix(block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, env_dma, env);
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_dma));
        let env_ext = spec_m3_post_env(block.nodes@, func.regions@, pre_core, pre_ovs, cur_var, cur_var, None, None, term_inst, term_len, ext, env_dma);
        let (s1_m, obs1) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();
        let (s2_m, obs2) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();
        lemma_scalar_eval_preserves_ymm(term_inst, term_len, ext, s1_dma, s1_m, obs1);
        lemma_scalar_eval_preserves_ymm(term_inst, term_len, ext, s2_dma, s2_m, obs2);
        assert(s1_dma.rip == pre_core.rip && s2_dma.rip == pre_core.rip);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, nh), s1_n, term_inst, term_len, s1_m, obs1);
        lemma_exec_one_step_no_rel(code, code_base, rps, spec_ext_drop(ext_tape, nh), s2_n, term_inst, term_len, s2_m, obs2);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, nh, 1);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, nh, 1);
        lemma_simd_leaf_release_prefix_eq(code, code_base, rps, ext_tape, s1, s2, m);

        assert(env_ext.vars == env_dma.vars && env_ext.pub_mem == env_dma.pub_mem);
        assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ext, env));
        lemma_simd_constraints_env_prefix(func.func_nodes@, func.num_func_vars as nat, func.entry_func_node_len as nat, func.preconditions@, env_ext, env);
        lemma_simd_constraints_env_prefix(block.nodes@, block.num_entry_vars as nat, block.entry_node_len as nat, ent_assumps, env_ext, env);
        lemma_simd_regions_env_valid_prefix(func, block, rdata_base, rdata, env_ext, env);
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ext));
        lemma_simd_term_fallthrough_edge(
            func, scalar_func, m3_func_opt, b_idx, tb, rdata_base, rdata,
            pre_core, post_core, ymm, pre_ovs, post_ovs, env, env_dma, env_ext,
            param_env1, param_env2, s1, s2, s1_dma, s2_dma, s1_m, s2_m,
        );
        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        assert(tr1_m.final_state == s1_m && tr2_m.final_state == s2_m);
        assert(tr1_m.obs == tr2_m.obs && tr1_m.released.len() == 0 && tr2_m.released.len() == 0 && s1_m.rip == s2_m.rip);
    };
}

/// Verifies a single basic block of a `uses_simd == true` leaf function, establishing
/// `spec_symbolic_block_local_sound`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub fn check_simd_leaf_block_cert(
    funcs: &[FuncCert<'_>],
    m3_funcs: Option<&[M3FuncCert<'_>]>,
    fn_idx: usize,
    b_idx: usize,
    rps: &[ReleasePointSpec],
    code: &[u8],
    code_base: u64,
    rdata_base: u64,
    rdata: &[u8],
    policy: SymbolicPolicy,
) -> (ok: bool)
    requires
        policy.spec_valid(),
        policy.allow_releases <==> m3_funcs.is_some(),
        !policy.allow_releases ==> rps@.len() == 0,
        fn_idx < funcs@.len(),
        funcs@[fn_idx as int].uses_simd,
        spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
        forall|fi: int| 0 <= fi < funcs@.len() ==>
            spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@)
            && spec_m3_func_opt_wf(funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fi)),
        b_idx < funcs@[fn_idx as int].blocks@.len(),
        (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> spec_symbolic_block_local_sound(
            funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
            code@, code_base, rdata_base, rdata@, rps@, policy,
        ),
{
    let func = &funcs[fn_idx];
    let m3_func = m3_func_opt_at(m3_funcs, fn_idx);
    let block = &func.blocks[b_idx];
    let m3_block = &m3_block_or_empty(m3_func, b_idx);
    proof {
        assert(spec_func_wf(*func, rdata_base, rdata@));
        assert(spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)));
        assert(spec_block_header_wf(*func, *block));
        assert(spec_eff_m3_func_wf_block_part(*func, *block, *m3_block, policy.allow_releases));
    }
    if !func.uses_simd
        || func.alt_exit.is_some()
        || func.isr_frame_region.is_some()
        || func.block_entry_ymms.len() != func.blocks.len()
        || func.exit_ymm.is_none()
        || block.num_vars == 65535
        || block.nodes.len() > MAX_BLOCK_NODES
        || block.assumptions.len() != block.num_entry_assumptions as usize
        || block.entry_overrides.len() > MAX_OVERRIDES
        || m3_block.entry_pub_ranges.len() > 0
        || m3_block.term_pub_range_load.is_some()
        || m3_block.term_pub_range_write.is_some()
        || matches!(block.term, BlockTermCert::Hlt(_))
        || (policy.diverging_root && !abs_flag_eq_exec(block.entry_core.flags.if_flag, AbsFlag::Const(false)))
    {
        return false;
    }
    if policy.check_cfi_and_stack && (policy.allow_releases || func.regions.len() == 0) {
        return false;
    }
    if !check_proof_steps_rdata(block.nodes, block.num_vars, block.assumptions, block.steps, rdata_base, rdata) {
        return false;
    }
    let mut var_bounds = [0u16; MAX_BLOCK_NODES];
    if !compute_node_var_bounds_exec(block.nodes, block.num_vars, &mut var_bounds) {
        return false;
    }
    if policy.allow_releases {
        let mut ci: usize = 0;
        while ci < m3_block.inst_certs.len()
            invariant 0 <= ci <= m3_block.inst_certs@.len(),
            decreases m3_block.inst_certs@.len() - ci,
        {
            if !m3_block.inst_certs[ci].releases.is_empty()
                || m3_block.inst_certs[ci].pub_range_load.is_some()
                || m3_block.inst_certs[ci].pub_range_write.is_some()
            {
                return false;
            }
            ci += 1;
        }
    }

    let mut cur_var: u16 = block.num_entry_vars;
    let mut core = block.entry_core;
    let mut ymm = func.block_entry_ymms[b_idx];
    let mut overrides = [TrackedMemByte { region_idx: 0, off: 0, val: AbsByte::Secret }; MAX_OVERRIDES];
    let mut ov_len: usize = block.entry_overrides.len();
    let mut oi: usize = 0;
    while oi < ov_len
        invariant
            0 <= oi <= ov_len,
            ov_len == block.entry_overrides@.len(),
            ov_len <= MAX_OVERRIDES,
            forall|k: int| 0 <= k < oi ==> #[trigger] overrides@[k] == block.entry_overrides@[k],
        decreases ov_len - oi,
    {
        overrides[oi] = block.entry_overrides[oi];
        oi += 1;
    }

    let ghost full_len = block.nodes@.len() as int;
    let ghost ent_len = block.entry_node_len as int;
    let scalar_func = FuncCert {
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        ..*func
    };
    proof {
        lemma_scalar_func_wf(*func, scalar_func, rdata_base, rdata@);
        assert(overrides@.subrange(0, ov_len as int) =~= block.entry_overrides@);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, full_len);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, block.nodes@,
        );
        lemma_overrides_wf_monotone(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, ent_len, full_len);
        assert(spec_regions_wf(func.regions@, block.nodes@.len() as int));
        assert(spec_abs_ymm_wf(func.block_entry_ymms@[b_idx as int].bytes@, ent_len));
        assert forall|i: int| 0 <= i < 512 implies #[trigger] spec_abs_byte_wf(ymm.bytes@[i], full_len) by {
            assert(spec_abs_byte_wf(func.block_entry_ymms@[b_idx as int].bytes@[i], ent_len));
        };
        assert(block.assumptions@.subrange(0, block.num_entry_assumptions as int) =~= block.assumptions@);
        assert forall|i: int| 0 <= i < 128 implies #[trigger] spec_abs_byte_wf(core.regs@[i], full_len) by {
            assert(spec_abs_byte_wf(block.entry_core.regs@[i], ent_len));
        };
        lemma_simd_hints_inv_zero(
            *func, spec_m3_func_opt_of_ref(m3_func), *block, b_idx as int,
            code@, code_base, rps@, rdata_base, rdata@, policy.single_trace,
        );
    }

    if policy.check_cfi_and_stack {
        proof { assert(spec_region_wf(func.regions@[0], full_len)); }
        if !check_sym_rsp_in_stack_region(
            block.nodes, block.num_vars, block.steps,
            func.regions[0].base_node, func.regions[0].len_node, &core.regs,
        ) {
            return false;
        }
        proof {
            lemma_simd_m2_zero_prefix_safe(
                *func, *block, b_idx as int, code@, code_base, rdata_base, rdata@,
            );
        }
    }

    let bctx = StepBlockCtx {
        num_entry_vars: block.num_entry_vars,
        fresh_vars: block.fresh_vars,
        region_invs: func.region_invs,
    };

    let num_hints = block.inst_hints.len();
    let mut idx: usize = 0;
    while idx < num_hints
        invariant
            0 <= idx <= num_hints,
            num_hints == block.inst_hints@.len(),
            fn_idx < funcs@.len(),
            b_idx < func.blocks@.len(),
            block.nodes@.len() <= MAX_BLOCK_NODES,
            (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            func == &funcs@[fn_idx as int],
            func.uses_simd,
            block == &func.blocks@[b_idx as int],
            spec_func_wf(*func, rdata_base, rdata@),
            block.assumptions@.subrange(0, block.num_entry_assumptions as int) == block.assumptions@,
            forall|e: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata@, e)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
                ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
            policy.check_cfi_and_stack ==> func.regions@.len() >= 1 && m3_func.is_none() && rps@.len() == 0,
            spec_nodes_wf(block.nodes@, block.num_vars as int),
            spec_regions_wf(func.regions@, block.nodes@.len() as int),
            bctx.region_invs == func.region_invs,
            spec_region_invs_basic_wf(func.region_invs@, func.regions@, block.nodes@),
            spec_abs_regs_wf(core.regs@, block.nodes@.len() as int),
            spec_sym_flags_wf(core.flags, block.nodes@.len() as int),
            spec_abs_ymm_wf(ymm.bytes@, block.nodes@.len() as int),
            forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
            ov_len <= overrides@.len(),
            spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, block.nodes@.len() as int),
            spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
            policy.diverging_root ==> core.flags.if_flag == AbsFlag::Const(false),
            block.num_entry_vars <= cur_var,
            spec_block_inst_rip(code@, code_base, block.entry_core.rip, idx as nat) == Some(core.rip),
            forall|k: nat| k < (idx as nat) ==>
                match #[trigger] spec_block_inst_rip(code@, code_base, block.entry_core.rip, k) {
                    Some(r) => match spec_fetch_decode(code@, code_base, r) {
                        Some((inst, _)) => !matches!(inst, X86Inst::Sti | X86Inst::Cli | X86Inst::Jmp { .. }
                            | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
                            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::Iretq
                            | X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. }
                            | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2),
                        None => false,
                    },
                    None => false,
                },
            forall|k: nat| k <= (idx as nat) ==>
                match #[trigger] spec_block_inst_rip(code@, code_base, block.entry_core.rip, k) {
                    Some(r) => (k < (idx as nat)) ==> spec_fetch_decode(code@, code_base, r).is_some(),
                    None => false,
                },
            policy.check_cfi_and_stack ==> spec_m2_simd_block_prefix_safe(
                *func, *block, b_idx as int, code@, code_base, rdata_base, rdata@, idx as nat,
            ),
            spec_simd_block_hints_inv(
                *func, spec_m3_func_opt_of_ref(m3_func), *block, b_idx as int,
                code@, code_base, rps@, rdata_base, rdata@,
                core, ymm, overrides@.subrange(0, ov_len as int), cur_var, idx as nat, policy.single_trace,
            ),
        decreases num_hints - idx,
    {
        if !check_no_release_at_rip(rps, core.rip) {
            return false;
        }
        let Some((inst, inst_len)) = check_decode_at(code, code_base, core.rip) else {
            return false;
        };
        if matches!(
            inst,
            X86Inst::Sti | X86Inst::Cli | X86Inst::Hlt | X86Inst::Iretq
                | X86Inst::Call { .. } | X86Inst::Ret | X86Inst::Jmp { .. }
                | X86Inst::Jcc { .. } | X86Inst::Ud2
                | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }
                | X86Inst::PortOut { .. }
                | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. }
                | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc
        ) {
            return false;
        }
        let hint = &block.inst_hints[idx];
        let ghost pre_core = core;
        let ghost pre_ymm = ymm;
        let ghost pre_ovs = overrides@.subrange(0, ov_len as int);
        let pre_var_exec = cur_var;

        if !check_state_var_bounds_exec(block.nodes, func.regions, &core, &overrides, ov_len, &var_bounds, cur_var)
            || !check_abs_ymm_var_bounds_exec(block.nodes, &ymm, &var_bounds, cur_var)
        {
            return false;
        }

        match inst {
            X86Inst::Simd(si) => {
                if !step_sym_simd_inst(
                    block.nodes, block.num_vars, func.regions, block.steps,
                    rdata_base, rdata, &mut core, &mut ymm, &mut overrides, &mut ov_len,
                    bctx, &mut cur_var, si, inst_len, hint,
                ) || (policy.diverging_root && !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(false))) {
                    return false;
                }
                proof {
                    lemma_simd_step_extends_inv(
                        *func, spec_m3_func_opt_of_ref(m3_func), *block, b_idx as int,
                        code@, code_base, rps@, rdata_base, rdata@,
                        pre_core, pre_ymm, pre_ovs, pre_var_exec,
                        core, ymm, overrides@.subrange(0, ov_len as int), cur_var,
                        si, inst_len, *hint, idx as nat, policy.single_trace,
                    );
                }
            }
            _ => {
                let mut bound_load: Option<FreshLoadBind> = None;
                let s_ok = step_sym_inst(
                    block.nodes, block.num_vars, func.regions, block.steps,
                    rdata_base, rdata, &mut core, &mut overrides, &mut ov_len,
                    bctx, &mut cur_var, &mut bound_load, inst, inst_len, hint,
                );
                if !s_ok || bound_load.is_some() || cur_var != pre_var_exec
                    || (policy.diverging_root && !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(false)))
                {
                    return false;
                }
                proof {
                    assert forall|env: PubEnv|
                        spec_step_env_ok(block.nodes@, func.regions@, block.steps@, rdata_base, rdata@, pre_ovs, None, env)
                        implies ({
                            let rel_pre = #[trigger] spec_instantiate_rel(
                                block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env,
                            );
                            spec_rel_step_post_ok(
                                block.nodes@, func.regions@, func.region_invs@, core, overrides@.subrange(0, ov_len as int),
                                inst, inst_len, env, rel_pre, spec_step_inst_ct(inst, inst_len, rel_pre),
                            )
                        })
                    by {
                        assert(spec_step_env_ok(block.nodes@, func.regions@, block.steps@, rdata_base, rdata@, pre_ovs, None, env));
                    };
                    lemma_scalar_step_extends_inv(
                        *func, spec_m3_func_opt_of_ref(m3_func), *block, b_idx as int,
                        code@, code_base, rps@, rdata_base, rdata@,
                        pre_core, pre_ymm, pre_ovs, pre_var_exec,
                        core, overrides@.subrange(0, ov_len as int),
                        inst, inst_len, idx as nat, policy.single_trace,
                    );
                }
            }
        }
        proof {
            lemma_simd_block_rip_step(code@, code_base, block.entry_core.rip, idx as nat, pre_core.rip, inst, inst_len);
        }
        if policy.check_cfi_and_stack {
            proof { assert(spec_region_wf(func.regions@[0], block.nodes@.len() as int)); }
            if !check_sym_rsp_in_stack_region(
                block.nodes, block.num_vars, block.steps,
                func.regions[0].base_node, func.regions[0].len_node, &core.regs,
            ) {
                return false;
            }
            proof {
                assert(spec_m3_func_opt_of_ref(m3_func) == None);
                assert(rps@ =~= Seq::empty());
                lemma_simd_m2_extend_prefix_safe(
                    *func, *block, b_idx as int, code@, code_base, rdata_base, rdata@,
                    core, ymm, overrides@.subrange(0, ov_len as int), cur_var, idx as nat, policy.single_trace,
                );
            }
        }
        idx += 1;
    }

    if !check_no_release_at_rip(rps, core.rip) {
        return false;
    }
    let Some((term_inst, term_len)) = check_decode_at(code, code_base, core.rip) else {
        return false;
    };
    if matches!(term_inst, X86Inst::Simd(_) | X86Inst::Sti | X86Inst::Cli | X86Inst::Hlt | X86Inst::Iretq | X86Inst::Call { .. } | X86Inst::Ud2 | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } | X86Inst::PortOut { .. } | X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } | X86Inst::Cpuid | X86Inst::Rdtsc) {
        return false;
    }
    if !check_untouched_mask_wf_exec(0u64, scalar_func.regions) {
        return false;
    }
    proof {
        if policy.diverging_root {
            lemma_simd_leaf_if_ok(*func, *block, b_idx as int, code@, code_base);
        }
        if policy.check_cfi_and_stack {
            assert(spec_m2_block_safety_funcs(funcs@, fn_idx as int, b_idx as int, code@, code_base, rdata_base, rdata@));
        }
    }
    let empty_prs = [PubMemRange { region_idx: 0, off_node: 0, len_node: 0 }; MAX_PUB_RANGES];
    let empty_er: &[M3EdgeRangeMap] = &[];
    match block.term {
        BlockTermCert::Jmp { ref edge } => {
            if !check_m3_term_jmp(
                &scalar_func, m3_func, rdata_base, rdata, block.nodes, block.num_vars, block.steps,
                &core, &overrides, ov_len, &empty_prs, 0, 0u64, term_inst, term_len, None, edge, empty_er,
            ) {
                return false;
            }
            let tb = edge.target_block as usize;
            if tb >= func.block_entry_ymms.len()
                || !check_ymm_edge_subsumes_exec(&func.block_entry_ymms[tb], &ymm, func.entry_func_node_len)
            {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    env.vars.len() >= (func.num_func_vars as nat)
                        && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                        && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    implies spec_step_inst_ct(
                        term_inst, term_len,
                        #[trigger] spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env),
                    ).is_some()
                by {
                    let rel_b = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                    assert(spec_with_pub_ranges(block.nodes@, func.regions@, empty_prs@.subrange(0, 0), env, rel_b) == rel_b);
                };
                assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                        s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                        s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                    #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s1_pre),
                       eval_inst_ext_spec(term_inst, term_len, ext, s2_pre),
                       rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env), param_env1, s1_pre),
                       rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env), param_env2, s2_pre),
                       rel_matches(spec_step_inst_ct(term_inst, term_len, spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)).unwrap(), param_env1, s1_post),
                       rel_matches(spec_step_inst_ct(term_inst, term_len, spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)).unwrap(), param_env2, s2_post)]
                    ({
                        let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                        let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                        env.vars.len() >= (func.num_func_vars as nat)
                            && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                            && rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(term_inst, term_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                            && eval_inst_ext_spec(term_inst, term_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                            && (policy.single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                    }) ==> exists|next_b: int, next_env: PubEnv|
                        #![trigger spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env)]
                    ({
                        let m3_func_opt = spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int);
                        0 <= next_b < func.blocks@.len()
                            && spec_ymm_edge_subsumes(func.block_entry_ymms@[next_b].bytes@, ymm.bytes@, func.entry_func_node_len as int)
                            && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                func.blocks@[next_b].nodes@,
                                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                            && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), 0u64)
                            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1_pre, s1_post)
                            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2_pre, s2_post)
                            && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_post)
                            && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_post)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
                    })
                by {
                    let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                    assert(spec_with_pub_ranges(block.nodes@, func.regions@, empty_prs@.subrange(0, 0), env, rel_pre) == rel_pre);
                };
                lemma_simd_term_branch_sound(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int, scalar_func,
                    code@, code_base, rps@, rdata_base, rdata@,
                    core, ymm, overrides@.subrange(0, ov_len as int), cur_var, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Jcc { cond_node, flag_eq_step, ref taken_edge, ref not_taken_edge } => {
            if !check_m3_term_jcc(
                &scalar_func, m3_func, rdata_base, rdata, block.nodes, block.num_vars, block.steps,
                &core, &overrides, ov_len, &empty_prs, 0, 0u64, term_inst, term_len, None,
                cond_node, flag_eq_step, taken_edge, not_taken_edge, empty_er, empty_er, policy.single_trace,
            ) {
                return false;
            }
            if let Some(te) = taken_edge {
                let tb = te.target_block as usize;
                if tb >= func.block_entry_ymms.len()
                    || !check_ymm_edge_subsumes_exec(&func.block_entry_ymms[tb], &ymm, func.entry_func_node_len)
                {
                    return false;
                }
            }
            if let Some(nte) = not_taken_edge {
                let tb = nte.target_block as usize;
                if tb >= func.block_entry_ymms.len()
                    || !check_ymm_edge_subsumes_exec(&func.block_entry_ymms[tb], &ymm, func.entry_func_node_len)
                {
                    return false;
                }
            }
            proof {
                assert forall|env: PubEnv|
                    env.vars.len() >= (func.num_func_vars as nat)
                        && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                        && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    implies spec_step_inst_ct(
                        term_inst, term_len,
                        #[trigger] spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env),
                    ).is_some()
                by {
                    let rel_b = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                    assert(spec_with_pub_ranges(block.nodes@, func.regions@, empty_prs@.subrange(0, 0), env, rel_b) == rel_b);
                };
                assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                        s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                        s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                    #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s1_pre),
                       eval_inst_ext_spec(term_inst, term_len, ext, s2_pre),
                       rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env), param_env1, s1_pre),
                       rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env), param_env2, s2_pre),
                       rel_matches(spec_step_inst_ct(term_inst, term_len, spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)).unwrap(), param_env1, s1_post),
                       rel_matches(spec_step_inst_ct(term_inst, term_len, spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)).unwrap(), param_env2, s2_post)]
                    ({
                        let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                        let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                        env.vars.len() >= (func.num_func_vars as nat)
                            && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                            && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                            && rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(term_inst, term_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                            && eval_inst_ext_spec(term_inst, term_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                            && (policy.single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                    }) ==> exists|next_b: int, next_env: PubEnv|
                        #![trigger spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env)]
                    ({
                        let m3_func_opt = spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int);
                        0 <= next_b < func.blocks@.len()
                            && spec_ymm_edge_subsumes(func.block_entry_ymms@[next_b].bytes@, ymm.bytes@, func.entry_func_node_len as int)
                            && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                func.blocks@[next_b].nodes@,
                                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                            && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), 0u64)
                            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1_pre, s1_post)
                            && spec_untouched_mem_holds(func.blocks@[next_b].nodes@, func.regions@, spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2_pre, s2_post)
                            && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_post)
                            && rel_matches(spec_eff_m3_block_entry_rel(scalar_func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_post)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
                    })
                by {
                    let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                    assert(spec_with_pub_ranges(block.nodes@, func.regions@, empty_prs@.subrange(0, 0), env, rel_pre) == rel_pre);
                };
                lemma_simd_term_branch_sound(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int, scalar_func,
                    code@, code_base, rps@, rdata_base, rdata@,
                    core, ymm, overrides@.subrange(0, ov_len as int), cur_var, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Fallthrough { ref last_hint, ref edge } => {
            let mut pr_buf = empty_prs;
            let mut pr_len: usize = 0;
            let mut bound_load: Option<FreshLoadBind> = None;
            let mut used_pr: Option<u8> = None;
            let ghost pre_core = core;
            let ghost pre_ovs = overrides@.subrange(0, ov_len as int);
            let pre_var_exec = cur_var;
            if !check_m3_term_fallthrough(
                &scalar_func, m3_func, rdata_base, rdata, block.nodes, block.num_vars, block.steps,
                &mut core, &mut overrides, &mut ov_len, &mut pr_buf, &mut pr_len,
                bctx, &mut cur_var, &var_bounds, &mut bound_load, &mut used_pr,
                0u64, term_inst, term_len, last_hint, None, None, edge, empty_er,
            ) {
                return false;
            }
            if bound_load.is_some() || used_pr.is_some() || pr_len != 0 || cur_var != pre_var_exec {
                return false;
            }
            let tb = edge.target_block as usize;
            if tb >= func.block_entry_ymms.len()
                || !check_ymm_edge_subsumes_exec(&func.block_entry_ymms[tb], &ymm, func.entry_func_node_len)
            {
                return false;
            }
            proof {
                assert forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                    #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s1), eval_inst_ext_spec(term_inst, term_len, ext, s2),
                       rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env), param_env1, s1),
                       rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env), param_env2, s2)]
                    ({
                        let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env);
                        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                            && rel_matches(rel_pre, param_env1, s1)
                            && rel_matches(rel_pre, param_env2, s2)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
                    }) ==> ({
                        let env_ext = spec_m3_post_env(block.nodes@, func.regions@, pre_core, pre_ovs, pre_var_exec, pre_var_exec, None, None, term_inst, term_len, ext, env);
                        let opt1 = eval_inst_ext_spec(term_inst, term_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(term_inst, term_len, ext, s2);
                        let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env_ext);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == core.rip
                            && opt2.unwrap().0.rip == core.rip
                            && rel_matches(rel_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_post, param_env2, opt2.unwrap().0)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_ext, opt1.unwrap().0)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_ext, opt2.unwrap().0)
                    })
                by {
                    let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env);
                    assert(spec_with_pub_ranges(block.nodes@, func.regions@, empty_prs@.subrange(0, 0), env, rel_pre) == rel_pre);
                    let env_ext = spec_m3_post_env(block.nodes@, func.regions@, pre_core, pre_ovs, pre_var_exec, pre_var_exec, None, None, term_inst, term_len, ext, env);
                    let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env_ext);
                    assert(spec_with_pub_ranges(block.nodes@, func.regions@, pr_buf@.subrange(0, pr_len as int), env_ext, rel_post) == rel_post);
                };
                lemma_simd_term_fallthrough_sound(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int, scalar_func,
                    code@, code_base, rps@, rdata_base, rdata@,
                    pre_core, core, ymm, pre_ovs, overrides@.subrange(0, ov_len as int),
                    pre_var_exec, term_inst, term_len, tb as int, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Ret {
            use_alt_exit, rsp_hint, ref ret_mem, ret_val_eq_step, new_rsp_raw_node, new_rsp_node, new_rsp_eq_step,
            exit_extra_var_subst, exit_extra_node_map, exit_postcond_proofs, exit_reg_eq_steps,
            exit_flag_eq_steps, exit_ov_eq_steps,
        } => {
            if use_alt_exit {
                return false;
            }
            let Some(ref ey) = func.exit_ymm else { return false; };
            if !check_ymm_subsumes_exec(ey, &ymm) {
                return false;
            }
            if !check_m3_term_ret(
                &scalar_func, m3_func, rdata_base, rdata, block.nodes, block.num_vars, block.steps,
                &core, &overrides, ov_len, &empty_prs, 0, 0u64, term_inst, term_len, None,
                false, rsp_hint, ret_mem, ret_val_eq_step, new_rsp_raw_node, new_rsp_node, new_rsp_eq_step,
                exit_extra_var_subst, exit_extra_node_map, exit_postcond_proofs, exit_reg_eq_steps,
                exit_flag_eq_steps, exit_ov_eq_steps, empty_er,
            ) {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    env.vars.len() >= (func.num_func_vars as nat)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                        && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    implies ({
                        let m3_func_opt = spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int);
                        let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                        spec_step_inst_ct(term_inst, term_len, rel_pre).is_some()
                            && ({
                                let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                                rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                                    && exists|exit_env: PubEnv|
                                        exit_env.vars.len() >= (func.num_exit_vars as nat)
                                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                        && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                        && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(scalar_func, m3_func_opt, false, exit_env), rel_step)
                                        && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                            #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                            spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s_pre)
                                                && rel_matches(rel_pre, param_env, s_pre)
                                                && eval_inst_ext_spec(term_inst, term_len, ext, s_pre) == Some((s_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                                                && rel_matches(rel_step, param_env, s_post)
                                            ==> spec_func_region_invs_hold(scalar_func, exit_env, s_post))
                            })
                    })
                by {
                    let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env);
                    assert(spec_with_pub_ranges(block.nodes@, func.regions@, empty_prs@.subrange(0, 0), env, rel_pre) == rel_pre);
                };
                lemma_simd_term_ret_sound(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int, scalar_func,
                    code@, code_base, rps@, rdata_base, rdata@,
                    core, ymm, overrides@.subrange(0, ov_len as int), cur_var, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Call(_) | BlockTermCert::Rep(_) | BlockTermCert::Iretq(_) | BlockTermCert::Hlt(_) | BlockTermCert::Ud2Unreachable(_) => false,
    }
}

} // verus!
