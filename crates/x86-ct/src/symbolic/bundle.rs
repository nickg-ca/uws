//! Unified `SymbolicPolicy`, `SteadyStateLayout`, call-graph acyclicity,
//! 512 KiB stack-bound checks, `check_symbolic_bundle`, and mutual fuel induction.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::block::*;
pub use crate::symbolic::cert::SymbolicPolicy;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use crate::symbolic::term::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// 1. Frozen M2 Specification Types & Predicates (`docs/design.md` §6.3)
// ============================================================================

/// Post-boot steady-state machine layout and entry invariant (`H-BOOT-1`) for M2 & M3.
pub struct SteadyStateLayout {
    pub stack_top: u64,
    pub run_network_rip: u64,
    pub isr_entry_rip: u64,
    pub sentinel_rip: u64,
    pub num_func_vars: u16,
    pub func_nodes: Seq<SymNode>,
    pub preconditions: Seq<Constraint>,
    pub regions: Seq<MemRegionSpec>,
    pub region_invs: Seq<RegionValInv>,
    pub entry_core: SymCoreState,
    pub entry_overrides: Seq<TrackedMemByte>,
}

/// Zero-allocation executable companion to `SteadyStateLayout` for `check_m2_bundle`.
#[derive(Clone, Copy, Debug)]
pub struct SteadyStateLayoutExec<'a> {
    pub stack_top: u64,
    pub run_network_rip: u64,
    pub isr_entry_rip: u64,
    pub sentinel_rip: u64,
    pub num_func_vars: u16,
    pub func_nodes: &'a [SymNode],
    pub preconditions: &'a [Constraint],
    pub regions: &'a [MemRegionSpec],
    pub region_invs: &'a [RegionValInv],
    pub entry_core: SymCoreState,
    pub entry_overrides: &'a [TrackedMemByte],
}

impl<'a> SteadyStateLayoutExec<'a> {
    pub open spec fn view(&self) -> SteadyStateLayout {
        SteadyStateLayout {
            stack_top: self.stack_top,
            run_network_rip: self.run_network_rip,
            isr_entry_rip: self.isr_entry_rip,
            sentinel_rip: self.sentinel_rip,
            num_func_vars: self.num_func_vars,
            func_nodes: self.func_nodes@,
            preconditions: self.preconditions@,
            regions: self.regions@,
            region_invs: self.region_invs@,
            entry_core: self.entry_core,
            entry_overrides: self.entry_overrides@,
        }
    }
}


pub open spec fn spec_layout_entry_rel(
    layout: SteadyStateLayout,
    env: PubEnv,
) -> SpecRelState {
    spec_with_irq_rip(
        spec_instantiate_rel(
            layout.func_nodes,
            layout.regions,
            layout.entry_core.regs@,
            layout.entry_core.flags,
            layout.entry_core.rip,
            layout.entry_overrides,
            env,
        ),
        Some(layout.isr_entry_rip),
    )
}

/// Stated post-boot assumption `H-BOOT-1`:
/// At entry to `run_network`, the 512 KiB kernel stack `[stack_top - 512 KiB, stack_top)` is mapped
/// readable/writable, `.rdata` matches the linked PE32+ image, the IDT IRQ handler points to
/// `layout.isr_entry_rip`, `DF == false`, and `s0` satisfies `layout`'s steady-state regions
/// (including Virtio DMA rings/RX buffers as `PubUnknown` under value invariants), preconditions,
/// and entry register/override state.
pub open spec fn spec_h_boot_1(
    layout: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    s0: SpecConcreteState,
) -> bool {
    layout.stack_top >= 512u64 * 1024u64
        && (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1
        && s0.rip == layout.run_network_rip
        && s0.irq_handler_rip == layout.isr_entry_rip
        && !s0.flags.df
        && (forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s0.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && s0.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && !s0.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64])
        && (exists|env: PubEnv, param_env: Seq<u8>|
            env.vars.len() >= (layout.num_func_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(layout.func_nodes, layout.preconditions, env)
            && spec_regions_env_valid(layout.func_nodes, layout.regions, rdata_base, rdata, env)
            && #[trigger] rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env, s0)
            && spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s0))
}

/// True iff `rip` is the start address of a decoded instruction listed in some basic block of `bundle`.
pub open spec fn spec_cert_listed_inst_boundary(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rip: u64,
) -> bool {
    exists|fi: int, bi: int, k: nat|
        0 <= fi < bundle.funcs@.len()
        && 0 <= bi < bundle.funcs@[fi].blocks@.len()
        && k <= bundle.funcs@[fi].blocks@[bi].inst_hints@.len()
        && #[trigger] spec_block_inst_rip(code, code_base, bundle.funcs@[fi].blocks@[bi].entry_core.rip, k) == Some(rip)
        && spec_fetch_decode(code, code_base, rip).is_some()
}

/// True iff the raw x86-64 machine-code bytes at `rip` encode an indirect `CALL` or `JMP`
/// (`0xFF /2`, `0xFF /3`, `0xFF /4`, or `0xFF /5` after legacy/REX prefixes).
pub open spec fn spec_inst_is_indirect_branch(
    code: Seq<u8>,
    code_base: u64,
    rip: u64,
) -> bool {
    if rip < code_base || (rip as int) - (code_base as int) >= code.len() || code.len() > usize::MAX as int {
        false
    } else {
        let off = (rip as int) - (code_base as int);
        let (pos0, _has_66, _has_f2, _has_f3, _has_lock) =
            spec_scan_prefixes(code, off, 15, false, false, false, false);
        let pos = if pos0 < code.len() && (code[pos0] & 0xf0u8) == 0x40u8 {
            pos0 + 1
        } else {
            pos0
        };
        if pos + 1 < code.len() && code[pos] == 0xffu8 {
            let ext_f = (code[pos + 1] >> 3u8) & 7u8;
            ext_f == 2u8 || ext_f == 3u8 || ext_f == 4u8 || ext_f == 5u8
        } else {
            false
        }
    }
}

proof fn lemma_scan_prefixes_ge(
    code: Seq<u8>,
    pos: int,
    left: nat,
    has_66: bool,
    has_f2: bool,
    has_f3: bool,
    has_lock: bool,
)
    requires
        pos >= 0,
    ensures
        spec_scan_prefixes(code, pos, left, has_66, has_f2, has_f3, has_lock).0 >= pos,
    decreases left,
{
    if left > 0 && pos < code.len() {
        let b = code[pos];
        if b == 0x66 || b == 0xf2 || b == 0xf3 || b == 0xf0 || b == 0x2e || b == 0x3e {
            lemma_scan_prefixes_ge(
                code,
                pos + 1,
                (left - 1) as nat,
                has_66 || b == 0x66,
                has_f2 || b == 0xf2,
                has_f3 || b == 0xf3,
                has_lock || b == 0xf0,
            );
        }
    }
}

/// Every `spec_fetch_decode`-accepted instruction is provably not an indirect `CALL`/`JMP` (`0xFF /2../5`).
pub proof fn lemma_decoded_not_indirect_branch(
    code: Seq<u8>,
    code_base: u64,
    rip: u64,
)
    requires
        spec_fetch_decode(code, code_base, rip).is_some(),
    ensures
        !spec_inst_is_indirect_branch(code, code_base, rip),
{
    reveal(spec_decode_after_prefixes);
    reveal(spec_decode_primary_high);
    reveal(spec_decode_primary_c0_ff);
    reveal(spec_decode_primary_e0_ff);
    reveal(spec_decode_modrm);
    let off = (rip as int) - (code_base as int);
    lemma_scan_prefixes_ge(code, off, 15, false, false, false, false);
    let (pos0, has_66, has_f2, has_f3, _has_lock) =
        spec_scan_prefixes(code, off, 15, false, false, false, false);
    assert(pos0 >= 0 && !has_f2);
    if pos0 < code.len() {
        let b0 = code[pos0];
        assert(((b0 & 0xf0u8) == 0x40u8) == (0x40u8 <= b0 && b0 <= 0x4fu8)) by (bit_vector);
    }
    let pos = if pos0 < code.len() && (code[pos0] & 0xf0u8) == 0x40u8 {
        pos0 + 1
    } else {
        pos0
    };
    if pos + 1 < code.len() && code[pos] == 0xffu8 {
        let modrm = code[pos + 1];
        let ext_f = (modrm >> 3u8) & 7u8;
        if ext_f == 2u8 || ext_f == 3u8 || ext_f == 4u8 || ext_f == 5u8 {
            assert(spec_decode_after_prefixes(code, off, pos0, rip, has_66, has_f3).is_none());
        }
    }
}

/// Static call-graph acyclicity: every `Call` and `Hlt` IRQ edge strictly increases the function index
/// in `bundle.funcs`, forming a strict topological order (DAG) with zero cycles.
pub open spec fn spec_call_graph_acyclic(bundle: CertBundle<'_>) -> bool {
    forall|fi: int, bi: int|
        0 <= fi < bundle.funcs@.len()
        && 0 <= bi < (#[trigger] bundle.funcs@[fi]).blocks@.len()
        ==> match (#[trigger] bundle.funcs@[fi].blocks@[bi]).term {
            BlockTermCert::Call(cc) =>
                fi < (cc.callee_idx as int) && (cc.callee_idx as int) < bundle.funcs@.len(),
            BlockTermCert::Hlt(hc) => match hc.irq {
                None => true,
                Some(ic) =>
                    fi < (ic.isr_idx as int) && (ic.isr_idx as int) < bundle.funcs@.len(),
            },
            _ => true,
        }
}

/// Static call/IRQ edge predicate between function indices `u -> v` in `bundle`.
pub open spec fn spec_static_call_edge(bundle: CertBundle<'_>, u: int, v: int) -> bool {
    0 <= u < bundle.funcs@.len()
        && 0 <= v < bundle.funcs@.len()
        && exists|bi: int|
            0 <= bi < bundle.funcs@[u].blocks@.len()
            && match (#[trigger] bundle.funcs@[u].blocks@[bi]).term {
                BlockTermCert::Call(cc) => cc.callee_idx as int == v,
                BlockTermCert::Hlt(hc) => match hc.irq {
                    None => false,
                    Some(ic) => ic.isr_idx as int == v,
                },
                _ => false,
            }
}

/// Corollary: `spec_call_graph_acyclic(bundle)` rules out every non-empty directed cycle in the call graph.
pub proof fn lemma_call_graph_acyclic_no_cycle(
    bundle: CertBundle<'_>,
    path: Seq<int>,
)
    requires
        spec_call_graph_acyclic(bundle),
        path.len() >= 2,
        forall|i: int| 0 <= i < path.len() - 1 ==>
            #[trigger] spec_static_call_edge(bundle, path[i], path[i + 1]),
    ensures
        path[0] < path[path.len() - 1],
    decreases path.len(),
{
    assert(0 <= 0int && 0int < path.len() - 1);
    assert(spec_static_call_edge(bundle, path[0int], path[0int + 1]));
    if path.len() > 2 {
        let tail = path.subrange(1, path.len() as int);
        assert forall|i: int| 0 <= i < tail.len() - 1 implies
            #[trigger] spec_static_call_edge(bundle, tail[i], tail[i + 1])
        by {
            let k: int = i + 1;
            assert(0 <= k < path.len() - 1);
            assert(spec_static_call_edge(bundle, path[k], path[k + 1]));
            assert(tail[i] == path[k] && tail[i + 1] == path[k + 1]);
        };
        lemma_call_graph_acyclic_no_cycle(bundle, tail);
    }
}



// ============================================================================
// 4. Function Stack-Bounds, Layout Match, Acyclicity, and Top-Level M2 Checker
// ============================================================================

/// Executable equality helpers for comparing `layout` against `bundle.funcs[0]`.
fn mem_region_spec_eq_exec(x: MemRegionSpec, y: MemRegionSpec) -> (eq: bool)
    ensures eq == (x == y),
{
    region_kind_eq_exec(x.kind, y.kind)
        && x.base_node == y.base_node
        && x.len_node == y.len_node
        && region_default_eq_exec(x.default_class, y.default_class)
        && x.is_sink == y.is_sink
        && x.is_dma == y.is_dma
}

fn region_val_inv_kind_eq_exec(x: RegionValInvKind, y: RegionValInvKind) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (
            RegionValInvKind::WordRange { width: w1, lo: l1, hi: h1 },
            RegionValInvKind::WordRange { width: w2, lo: l2, hi: h2 },
        ) => width_eq_exec(w1, w2) && l1 == l2 && h1 == h2,
        (
            RegionValInvKind::PtrInRegion {
                target_region: t1,
                min_rem_len: m1,
                min_rem_const_node: c1,
                target_len_bound_step: s1,
            },
            RegionValInvKind::PtrInRegion {
                target_region: t2,
                min_rem_len: m2,
                min_rem_const_node: c2,
                target_len_bound_step: s2,
            },
        ) => t1 == t2 && m1 == m2 && c1 == c2 && s1 == s2,
        _ => false,
    }
}

fn region_val_inv_eq_exec(x: RegionValInv, y: RegionValInv) -> (eq: bool)
    ensures eq == (x == y),
{
    x.region_idx == y.region_idx
        && x.start_off == y.start_off
        && x.end_off == y.end_off
        && x.stride == y.stride
        && x.field_off == y.field_off
        && region_val_inv_kind_eq_exec(x.kind, y.kind)
}

fn sym_flags_eq_exec(x: SymFlags, y: SymFlags) -> (eq: bool)
    ensures eq == (x == y),
{
    abs_flag_eq_exec(x.cf, y.cf)
        && abs_flag_eq_exec(x.pf, y.pf)
        && abs_flag_eq_exec(x.af, y.af)
        && abs_flag_eq_exec(x.zf, y.zf)
        && abs_flag_eq_exec(x.sf, y.sf)
        && abs_flag_eq_exec(x.of, y.of)
        && abs_flag_eq_exec(x.df, y.df)
        && abs_flag_eq_exec(x.if_flag, y.if_flag)
}

fn sym_core_state_eq_exec(x: &SymCoreState, y: &SymCoreState) -> (eq: bool)
    ensures eq == (*x == *y),
{
    if x.rip != y.rip || !sym_flags_eq_exec(x.flags, y.flags) {
        return false;
    }
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            forall|k: int| 0 <= k < i ==> x.regs@[k] == y.regs@[k],
        decreases 128 - i,
    {
        if !abs_byte_eq_exec(x.regs[i], y.regs[i]) {
            return false;
        }
        i += 1;
    }
    proof {
        assert(x.regs@ =~= y.regs@);
        assert(x.regs == y.regs);
    }
    true
}

fn tracked_mem_byte_eq_exec(x: TrackedMemByte, y: TrackedMemByte) -> (eq: bool)
    ensures eq == (x == y),
{
    x.region_idx == y.region_idx && x.off == y.off && abs_byte_eq_exec(x.val, y.val)
}

/// Root function `bundle.funcs[0]` matches `layout` exactly.
pub open spec fn spec_layout_matches_root_func(
    bundle: CertBundle<'_>,
    layout: SteadyStateLayout,
) -> bool {
    layout.stack_top >= 512u64 * 1024u64
        && bundle.funcs@.len() >= 1
        && !bundle.funcs@[0].uses_simd
        && bundle.funcs@[0].entry_rip == layout.run_network_rip
        && bundle.funcs@[0].expected_irq_rip == Some(layout.isr_entry_rip)
        && bundle.funcs@[0].num_func_vars == layout.num_func_vars
        && bundle.funcs@[0].func_nodes@ == layout.func_nodes
        && bundle.funcs@[0].preconditions@ == layout.preconditions
        && bundle.funcs@[0].regions@ == layout.regions
        && bundle.funcs@[0].region_invs@ == layout.region_invs
        && bundle.funcs@[0].entry_core == layout.entry_core
        && bundle.funcs@[0].entry_overrides@ == layout.entry_overrides
}

pub(crate) fn check_layout_matches_root_func(
    bundle: &CertBundle<'_>,
    layout: &SteadyStateLayoutExec<'_>,
) -> (ok: bool)
    ensures
        ok ==> spec_layout_matches_root_func(*bundle, layout@),
{
    if layout.stack_top < 512u64 * 1024u64 || bundle.funcs.len() == 0 {
        return false;
    }
    let root = &bundle.funcs[0];
    if root.uses_simd || root.entry_rip != layout.run_network_rip {
        return false;
    }
    match root.expected_irq_rip {
        Some(r) => {
            if r != layout.isr_entry_rip {
                return false;
            }
        }
        None => return false,
    }
    if root.num_func_vars != layout.num_func_vars
        || root.func_nodes.len() != layout.func_nodes.len()
        || root.preconditions.len() != layout.preconditions.len()
        || root.regions.len() != layout.regions.len()
        || root.region_invs.len() != layout.region_invs.len()
        || root.entry_overrides.len() != layout.entry_overrides.len()
        || !sym_core_state_eq_exec(&root.entry_core, &layout.entry_core)
    {
        return false;
    }
    let mut i: usize = 0;
    while i < root.func_nodes.len()
        invariant
            0 <= i <= root.func_nodes@.len(),
            root.func_nodes@.len() == layout.func_nodes@.len(),
            forall|k: int| 0 <= k < i ==> root.func_nodes@[k] == layout.func_nodes@[k],
        decreases root.func_nodes@.len() - i,
    {
        if !sym_node_eq(root.func_nodes[i], layout.func_nodes[i]) {
            return false;
        }
        i += 1;
    }
    let mut j: usize = 0;
    while j < root.preconditions.len()
        invariant
            0 <= j <= root.preconditions@.len(),
            root.preconditions@.len() == layout.preconditions@.len(),
            forall|k: int| 0 <= k < j ==> root.preconditions@[k] == layout.preconditions@[k],
        decreases root.preconditions@.len() - j,
    {
        if !constraint_eq_exec(root.preconditions[j], layout.preconditions[j]) {
            return false;
        }
        j += 1;
    }
    let mut r: usize = 0;
    while r < root.regions.len()
        invariant
            0 <= r <= root.regions@.len(),
            root.regions@.len() == layout.regions@.len(),
            forall|k: int| 0 <= k < r ==> root.regions@[k] == layout.regions@[k],
        decreases root.regions@.len() - r,
    {
        if !mem_region_spec_eq_exec(root.regions[r], layout.regions[r]) {
            return false;
        }
        r += 1;
    }
    let mut v: usize = 0;
    while v < root.region_invs.len()
        invariant
            0 <= v <= root.region_invs@.len(),
            root.region_invs@.len() == layout.region_invs@.len(),
            forall|k: int| 0 <= k < v ==> root.region_invs@[k] == layout.region_invs@[k],
        decreases root.region_invs@.len() - v,
    {
        if !region_val_inv_eq_exec(root.region_invs[v], layout.region_invs[v]) {
            return false;
        }
        v += 1;
    }
    let mut o: usize = 0;
    while o < root.entry_overrides.len()
        invariant
            0 <= o <= root.entry_overrides@.len(),
            root.entry_overrides@.len() == layout.entry_overrides@.len(),
            forall|k: int| 0 <= k < o ==> root.entry_overrides@[k] == layout.entry_overrides@[k],
        decreases root.entry_overrides@.len() - o,
    {
        if !tracked_mem_byte_eq_exec(root.entry_overrides[o], layout.entry_overrides[o]) {
            return false;
        }
        o += 1;
    }
    proof {
        assert(root.func_nodes@ =~= layout.func_nodes@);
        assert(root.preconditions@ =~= layout.preconditions@);
        assert(root.regions@ =~= layout.regions@);
        assert(root.region_invs@ =~= layout.region_invs@);
        assert(root.entry_overrides@ =~= layout.entry_overrides@);
    }
    true
}

/// Per-function 512 KiB stack-bound specification:
/// - For every non-ISR function: `regions[0]` is a `StackFrame` lying inside
///   `[stack_top - 512 KiB + 128, stack_top]` (leaving >= 64 B headroom above `stack_floor`
///   for x86-64 hardware interrupt alignment + 40-byte frame + <= 8 B ISR scratch).
/// - For an ISR function: satisfies `spec_isr_func_shape_ok(func, s)` with `s <= 8`.
pub open spec fn spec_m2_func_stack_ok(
    func: FuncCert<'_>,
    stack_top: u64,
) -> bool {
    stack_top >= 512u64 * 1024u64
        && func.regions@.len() >= 1
        && func.regions@[0].kind == RegionKind::StackFrame
        && match func.isr_frame_region {
            Some(_) => exists|s: u32| s <= 8u32 && #[trigger] spec_isr_func_shape_ok(func, s),
            None => forall|env: PubEnv|
                spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && (spec_eval_node(func.func_nodes@, func.regions@[0].base_node as nat, env) as int)
                    + (spec_eval_node(func.func_nodes@, func.regions@[0].len_node as nat, env) as int)
                    <= (u64::MAX as int) + 1
                ==> (
                    spec_m2_non_isr_stack_floor(stack_top)
                        <= spec_eval_node(func.func_nodes@, func.regions@[0].base_node as nat, env)
                    && (spec_eval_node(func.func_nodes@, func.regions@[0].base_node as nat, env) as int)
                        + (spec_eval_node(func.func_nodes@, func.regions@[0].len_node as nat, env) as int)
                        <= (stack_top as int)
                ),
        }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn check_m2_func_stack_ok(
    func: &FuncCert<'_>,
    stack_top: u64,
    rdata_base: u64,
    rdata: &[u8],
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
    ensures
        ok ==> spec_m2_func_stack_ok(*func, stack_top),
{
    if stack_top < 512u64 * 1024u64 || func.regions.len() == 0 {
        return false;
    }
    if !region_kind_eq_exec(func.regions[0].kind, RegionKind::StackFrame) {
        return false;
    }
    if func.isr_frame_region.is_some() {
        if func.func_nodes.len() != 8 {
            return false;
        }
        let s_u64 = match func.func_nodes[3] {
            SymNode::Const(c) => c,
            _ => return false,
        };
        if s_u64 > 8u64 {
            return false;
        }
        let s_u32 = s_u64 as u32;
        if !check_isr_func_shape_exec(func, s_u32) {
            return false;
        }
        proof {
            assert(s_u32 <= 8u32 && spec_isr_func_shape_ok(*func, s_u32));
        }
        return true;
    }

    // Non-ISR function: check lower bound `non_isr_floor <= sb` and upper bound `sb + sl <= stack_top`.
    let non_isr_floor: u64 = (stack_top - 512u64 * 1024u64) + 128u64;
    let nodes = func.func_nodes;
    let steps = func.precond_steps;
    let sb = func.regions[0].base_node;
    let sl = func.regions[0].len_node;
    if (sb as usize) >= nodes.len() || (sl as usize) >= nodes.len() {
        return false;
    }

    // Part A: lower bound `non_isr_floor <= sb`.
    let mut lo_ok = false;
    if let SymNode::Const(sb_c) = nodes[sb as usize] {
        if non_isr_floor <= sb_c {
            lo_ok = true;
            proof {
                assert forall|env: PubEnv|
                    spec_all_constraints_hold(nodes@, func.preconditions@, env)
                implies non_isr_floor <= spec_eval_node(nodes@, sb as nat, env) by {
                    lemma_eval_const_node(nodes@, sb as nat, sb_c, env);
                };
            }
        }
    }
    if !lo_ok {
        let mut si: usize = 0;
        while si < steps.len()
            invariant
                0 <= si <= steps@.len(),
                spec_func_wf(*func, rdata_base, rdata@),
                nodes == func.func_nodes,
                steps == func.precond_steps,
                (sb as int) < nodes@.len(),
                (sl as int) < nodes@.len(),
                lo_ok ==> forall|env: PubEnv|
                    spec_all_constraints_hold(nodes@, func.preconditions@, env)
                    ==> non_isr_floor <= spec_eval_node(nodes@, sb as nat, env),
            decreases steps@.len() - si,
        {
            if let Constraint::Ule { a, b } = steps[si].out {
                if b == sb && (a as usize) < nodes.len() {
                    if let SymNode::Const(ca) = nodes[a as usize] {
                        if non_isr_floor <= ca {
                            lo_ok = true;
                            proof {
                                assert forall|env: PubEnv|
                                    spec_all_constraints_hold(nodes@, func.preconditions@, env)
                                implies non_isr_floor <= spec_eval_node(nodes@, sb as nat, env) by {
                                    assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
                                    assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                                    lemma_eval_const_node(nodes@, a as nat, ca, env);
                                };
                            }
                            break;
                        }
                    }
                }
            }
            si += 1;
        }
    }
    if !lo_ok {
        return false;
    }

    // Part B: upper bound `sb + sl <= stack_top`.
    // Case B1: both `sb` and `sl` are constants.
    if let (SymNode::Const(sb_c), SymNode::Const(sl_c)) = (nodes[sb as usize], nodes[sl as usize]) {
        if (sb_c as u128) + (sl_c as u128) <= (stack_top as u128) {
            proof {
                assert forall|env: PubEnv|
                    spec_all_constraints_hold(nodes@, func.preconditions@, env)
                    && (spec_eval_node(nodes@, sb as nat, env) as int)
                        + (spec_eval_node(nodes@, sl as nat, env) as int)
                        <= (u64::MAX as int) + 1
                implies (
                    spec_m2_non_isr_stack_floor(stack_top) <= spec_eval_node(nodes@, sb as nat, env)
                    && (spec_eval_node(nodes@, sb as nat, env) as int)
                        + (spec_eval_node(nodes@, sl as nat, env) as int)
                        <= (stack_top as int)
                ) by {
                    lemma_eval_const_node(nodes@, sb as nat, sb_c, env);
                    lemma_eval_const_node(nodes@, sl as nat, sl_c, env);
                };
            }
            return true;
        }
    }

    // Case B2: `sl == Const(sl_c)` with `sl_c <= stack_top` and `steps` proves `Ule(sb, Const(c_max))`
    // where `c_max <= stack_top - sl_c`.
    if let SymNode::Const(sl_c) = nodes[sl as usize] {
        if sl_c <= stack_top {
            let max_sb = stack_top - sl_c;
            let mut si: usize = 0;
            while si < steps.len()
                invariant
                    0 <= si <= steps@.len(),
                    spec_func_wf(*func, rdata_base, rdata@),
                    func.regions@.len() >= 1,
                    func.regions@[0].kind == RegionKind::StackFrame,
                    func.isr_frame_region.is_none(),
                    sb == func.regions@[0].base_node,
                    sl == func.regions@[0].len_node,
                    nodes == func.func_nodes,
                    steps == func.precond_steps,
                    (sb as int) < nodes@.len(),
                    (sl as int) < nodes@.len(),
                    nodes@[sl as int] == SymNode::Const(sl_c),
                    sl_c <= stack_top,
                    max_sb == stack_top - sl_c,
                    stack_top >= 512u64 * 1024u64,
                    non_isr_floor == spec_m2_non_isr_stack_floor(stack_top),
                    lo_ok,
                    forall|env: PubEnv|
                        spec_all_constraints_hold(nodes@, func.preconditions@, env)
                        ==> non_isr_floor <= spec_eval_node(nodes@, sb as nat, env),
                decreases steps@.len() - si,
            {
                if let Constraint::Ule { a, b } = steps[si].out {
                    if a == sb && (b as usize) < nodes.len() {
                        if let SymNode::Const(cb) = nodes[b as usize] {
                            if cb <= max_sb {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_all_constraints_hold(nodes@, func.preconditions@, env)
                                        && (spec_eval_node(nodes@, sb as nat, env) as int)
                                            + (spec_eval_node(nodes@, sl as nat, env) as int)
                                            <= (u64::MAX as int) + 1
                                    implies (
                                        spec_m2_non_isr_stack_floor(stack_top) <= spec_eval_node(nodes@, sb as nat, env)
                                        && (spec_eval_node(nodes@, sb as nat, env) as int)
                                            + (spec_eval_node(nodes@, sl as nat, env) as int)
                                            <= (stack_top as int)
                                    ) by {
                                        assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
                                        assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                                        lemma_eval_const_node(nodes@, sl as nat, sl_c, env);
                                        lemma_eval_const_node(nodes@, b as nat, cb, env);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
                si += 1;
            }
        }
    }

    // Case B3: `steps` proves `Ule(end_n, Const(ct))` (`ct <= stack_top`) AND `Ule(sb, end_n)`
    // (which rules out 64-bit wrap since `sb >= 128 > 0` implies `end_n != 0`), where `end_n` is
    // `Add(sb, sl)` or `AddrVal(Some(sb), None, _, sl_c, MAX)`.
    let mut si: usize = 0;
    while si < steps.len()
        invariant
            0 <= si <= steps@.len(),
            spec_func_wf(*func, rdata_base, rdata@),
            func.regions@.len() >= 1,
            func.regions@[0].kind == RegionKind::StackFrame,
            func.isr_frame_region.is_none(),
            sb == func.regions@[0].base_node,
            sl == func.regions@[0].len_node,
            nodes == func.func_nodes,
            steps == func.precond_steps,
            (sb as int) < nodes@.len(),
            (sl as int) < nodes@.len(),
            stack_top >= 512u64 * 1024u64,
            non_isr_floor == spec_m2_non_isr_stack_floor(stack_top),
            lo_ok,
            forall|env: PubEnv|
                spec_all_constraints_hold(nodes@, func.preconditions@, env)
                ==> non_isr_floor <= spec_eval_node(nodes@, sb as nat, env),
        decreases steps@.len() - si,
    {
        if let Constraint::Ule { a: end_n, b: top_n } = steps[si].out {
            if (end_n as usize) < nodes.len() && (top_n as usize) < nodes.len() {
                if let SymNode::Const(ct) = nodes[top_n as usize] {
                    if ct <= stack_top && steps_has_ule(steps, sb, end_n) {
                        let is_end = match nodes[end_n as usize] {
                            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) } =>
                                (xa == sb && xb == sl) || (xa == sl && xb == sb),
                            SymNode::AddrVal { base: Some(b0), index: None, scale: _, disp, mask } => {
                                if b0 == sb && mask == u64::MAX {
                                    match nodes[sl as usize] {
                                        SymNode::Const(sl_c) => disp == sl_c,
                                        _ => false,
                                    }
                                } else {
                                    false
                                }
                            }
                            _ => false,
                        };
                        if is_end {
                            proof {
                                let j = choose|j: int| 0 <= j < steps@.len() && (#[trigger] steps@[j]).out == (Constraint::Ule { a: sb, b: end_n });
                                assert forall|env: PubEnv|
                                    spec_all_constraints_hold(nodes@, func.preconditions@, env)
                                    && (spec_eval_node(nodes@, sb as nat, env) as int)
                                        + (spec_eval_node(nodes@, sl as nat, env) as int)
                                        <= (u64::MAX as int) + 1
                                implies (
                                    spec_m2_non_isr_stack_floor(stack_top) <= spec_eval_node(nodes@, sb as nat, env)
                                    && (spec_eval_node(nodes@, sb as nat, env) as int)
                                        + (spec_eval_node(nodes@, sl as nat, env) as int)
                                        <= (stack_top as int)
                                ) by {
                                    assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
                                    assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                                    assert(spec_eval_constraint(nodes@, steps@[j].out, env));
                                    lemma_eval_const_node(nodes@, top_n as nat, ct, env);
                                    match nodes@[end_n as int] {
                                        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) } => {
                                            lemma_eval_alu_val_node(nodes@, func.num_exit_vars as int, end_n as nat, AluOp::Add, Width::W64, xa, xb, false, env);
                                            lemma_eval_add_w64(spec_eval_node(nodes@, xa as nat, env), spec_eval_node(nodes@, xb as nat, env));
                                        }
                                        SymNode::AddrVal { base: Some(b0), index: None, scale, disp, mask } => {
                                            lemma_eval_addr_val_node(nodes@, func.num_exit_vars as int, end_n as nat, Some(b0), None, scale, disp, mask, env);
                                            if let SymNode::Const(sl_c) = nodes@[sl as int] {
                                                lemma_eval_const_node(nodes@, sl as nat, sl_c, env);
                                            }
                                            let sbv = spec_eval_node(nodes@, sb as nat, env);
                                            let raw = sbv.wrapping_add(0u64).wrapping_add(disp);
                                            assert((raw & u64::MAX) == raw) by (bit_vector);
                                        }
                                        _ => {}
                                    }
                                };
                            }
                            return true;
                        }
                    }
                }
            }
        }
        si += 1;
    }
    false
}

/// Checks `spec_call_graph_acyclic(bundle)` directly.
pub(crate) fn check_call_graph_acyclic(bundle: &CertBundle<'_>) -> (ok: bool)
    ensures
        ok ==> spec_call_graph_acyclic(*bundle),
{
    let n = bundle.funcs.len();
    let mut fi: usize = 0;
    while fi < n
        invariant
            0 <= fi <= n,
            n == bundle.funcs@.len(),
            forall|f: int, b: int|
                0 <= f < fi && 0 <= b < (#[trigger] bundle.funcs@[f]).blocks@.len()
                ==> match (#[trigger] bundle.funcs@[f].blocks@[b]).term {
                    BlockTermCert::Call(cc) =>
                        f < (cc.callee_idx as int) && (cc.callee_idx as int) < bundle.funcs@.len(),
                    BlockTermCert::Hlt(hc) => match hc.irq {
                        None => true,
                        Some(ic) =>
                            f < (ic.isr_idx as int) && (ic.isr_idx as int) < bundle.funcs@.len(),
                    },
                    _ => true,
                },
        decreases n - fi,
    {
        let nb = bundle.funcs[fi].blocks.len();
        let mut bi: usize = 0;
        while bi < nb
            invariant
                0 <= bi <= nb,
                fi < n,
                n == bundle.funcs@.len(),
                nb == bundle.funcs@[fi as int].blocks@.len(),
                forall|b: int|
                    0 <= b < bi
                    ==> match (#[trigger] bundle.funcs@[fi as int].blocks@[b]).term {
                        BlockTermCert::Call(cc) =>
                            (fi as int) < (cc.callee_idx as int) && (cc.callee_idx as int) < bundle.funcs@.len(),
                        BlockTermCert::Hlt(hc) => match hc.irq {
                            None => true,
                            Some(ic) =>
                                (fi as int) < (ic.isr_idx as int) && (ic.isr_idx as int) < bundle.funcs@.len(),
                        },
                        _ => true,
                    },
            decreases nb - bi,
        {
            match bundle.funcs[fi].blocks[bi].term {
                BlockTermCert::Call(cc) => {
                    if (cc.callee_idx as usize) <= fi || (cc.callee_idx as usize) >= n {
                        return false;
                    }
                }
                BlockTermCert::Hlt(hc) => {
                    if let Some(ic) = hc.irq {
                        if (ic.isr_idx as usize) <= fi || (ic.isr_idx as usize) >= n {
                            return false;
                        }
                    }
                }
                _ => {}
            }
            bi += 1;
        }
        fi += 1;
    }
    true
}

/// Complete M2 steady-state bundle validity predicate established by `check_m2_bundle`.

// ============================================================================
// 5. Inductive M2 Simulation & Frozen Theorem M2 (`docs/design.md` §6.3)
// ============================================================================

/// Helper: every instruction index `0 <= k <= block.inst_hints.len()` of a certified block
/// produces a `spec_cert_listed_inst_boundary` RIP that is not an indirect branch.
pub(crate) proof fn lemma_block_idx_listed(
    bundle: CertBundle<'_>,
    fi: int,
    bi: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    k: nat,
    rip: u64,
)
    requires
        0 <= fi < bundle.funcs@.len(),
        0 <= bi < bundle.funcs@[fi].blocks@.len(),
        spec_m2_block_safety(bundle, fi, bi, code, code_base, rdata_base, rdata),
        k <= bundle.funcs@[fi].blocks@[bi].inst_hints@.len(),
        spec_block_inst_rip(code, code_base, bundle.funcs@[fi].blocks@[bi].entry_core.rip, k) == Some(rip),
    ensures
        spec_cert_listed_inst_boundary(bundle, code, code_base, rip),
        !spec_inst_is_indirect_branch(code, code_base, rip),
{
    assert(spec_fetch_decode(code, code_base, rip).is_some());
    lemma_decoded_not_indirect_branch(code, code_base, rip);
}

/// Helper: for any prefix `0 <= t <= nh` of a block, every emitted observation `0 <= j < t`
/// has listed boundary `rip`, listed boundary `next_rip`, and `!spec_inst_is_indirect_branch`.
pub(crate) proof fn lemma_block_prefix_cfi(
    bundle: CertBundle<'_>,
    fi: int,
    bi: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    param_env: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
    t: nat,
)
    requires
        0 <= fi < bundle.funcs@.len(),
        0 <= bi < bundle.funcs@[fi].blocks@.len(),
        spec_m2_block_safety(bundle, fi, bi, code, code_base, rdata_base, rdata),
        t <= bundle.funcs@[fi].blocks@[bi].inst_hints@.len(),
        env.vars.len() >= (bundle.funcs@[fi].blocks@[bi].num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[fi].func_nodes@, bundle.funcs@[fi].preconditions@, env),
        spec_all_constraints_hold(
            bundle.funcs@[fi].blocks@[bi].nodes@,
            bundle.funcs@[fi].blocks@[bi].assumptions@.subrange(0, bundle.funcs@[fi].blocks@[bi].num_entry_assumptions as int),
            env,
        ),
        spec_regions_env_valid(bundle.funcs@[fi].blocks@[bi].nodes@, bundle.funcs@[fi].regions@, rdata_base, rdata, env),
        (spec_eval_node(bundle.funcs@[fi].blocks@[bi].nodes@, bundle.funcs@[fi].regions@[0].base_node as nat, env) as int)
            + (spec_eval_node(bundle.funcs@[fi].blocks@[bi].nodes@, bundle.funcs@[fi].regions@[0].len_node as nat, env) as int)
            <= (u64::MAX as int),
        rel_matches(spec_eff_m3_block_entry_rel(bundle.funcs@[fi], bundle.funcs@[fi].blocks@[bi], None, bi, env), param_env, s),
        spec_region_invs_hold(bundle.funcs@[fi].blocks@[bi].nodes@, bundle.funcs@[fi].regions@, bundle.funcs@[fi].region_invs@, env, s),
    ensures
        spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some(),
        ({
            let tr = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
            tr.obs.len() == t
                && (forall|j: int| 0 <= j < tr.obs.len() ==> (
                    spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] tr.obs[j]).rip)
                    && spec_cert_listed_inst_boundary(bundle, code, code_base, tr.obs[j].next_rip)
                    && !spec_inst_is_indirect_branch(code, code_base, tr.obs[j].rip)
                ))
        }),
    decreases t,
{
    let func = bundle.funcs@[fi];
    let block = func.blocks@[bi];
    let nh: nat = block.inst_hints@.len();
    assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, nh).is_some());
    assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some());
    if t > 0 {
        let tm1: nat = (t - 1) as nat;
        lemma_block_prefix_cfi(bundle, fi, bi, code, code_base, rdata_base, rdata, env, param_env, ext_tape, s, tm1);
        lemma_exec_steps_snoc(code, code_base, Seq::empty(), ext_tape, s, tm1);
        let tr_prev = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, tm1).unwrap();
        let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
        lemma_block_idx_listed(bundle, fi, bi, code, code_base, rdata_base, rdata, tm1, tr_prev.final_state.rip);
        lemma_block_idx_listed(bundle, fi, bi, code, code_base, rdata_base, rdata, t, tr_t.final_state.rip);
        assert forall|j: int| 0 <= j < tr_t.obs.len() implies (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] tr_t.obs[j]).rip)
            && spec_cert_listed_inst_boundary(bundle, code, code_base, tr_t.obs[j].next_rip)
            && !spec_inst_is_indirect_branch(code, code_base, tr_t.obs[j].rip)
        ) by {
            if j < (tm1 as int) {
                assert(tr_t.obs[j] == tr_prev.obs[j]);
            }
        };
    }
}

/// Helper: derives the ISR's `regions[0]` bounds `[stack_floor, stack_top]` from `spec_isr_func_shape_ok`
/// and `s_m.rsp >= stack_floor + 9 && s_m.rsp <= stack_top`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_isr_stack_region_bounds(
    isr: FuncCert<'_>,
    s_scratch: u32,
    stack_top: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    env_isr: PubEnv,
    param_env: Seq<u8>,
    s_isr: SpecConcreteState,
)
    requires
        stack_top >= 512u64 * 1024u64,
        s_scratch <= 8u32,
        spec_func_wf(isr, rdata_base, rdata),
        spec_isr_func_shape_ok(isr, s_scratch),
        env_isr.vars.len() >= (isr.num_func_vars as nat),
        rel_matches(spec_block_entry_rel(isr, isr.blocks@[0], env_isr), param_env, s_isr),
        add(spec_m2_stack_floor(stack_top), 9u64) <= spec_read_reg_concrete(s_isr.regs, 4u8, Width::W64, true),
        spec_read_reg_concrete(s_isr.regs, 4u8, Width::W64, true) <= stack_top,
    ensures
        spec_m2_stack_floor(stack_top) <= spec_eval_node(isr.func_nodes@, isr.regions@[0].base_node as nat, env_isr),
        (spec_eval_node(isr.func_nodes@, isr.regions@[0].base_node as nat, env_isr) as int)
            + (spec_eval_node(isr.func_nodes@, isr.regions@[0].len_node as nat, env_isr) as int)
            <= (stack_top as int),
{
    reveal(spec_isr_func_shape_ok);
    let blk0 = isr.blocks@[0];
    assert(spec_block_header_wf(isr, blk0));
    let entry_fn = isr.func_nodes@.subrange(0, isr.entry_func_node_len as int);
    assert(entry_fn =~= isr.func_nodes@);
    assert(entry_fn =~= blk0.nodes@.subrange(0, 8));
    assert forall|j: int| 0 <= j < 8 implies
        #[trigger] blk0.entry_core.regs@[32 + j] == (AbsByte::PubExpr { node: 1u16, byte_idx: j as u8 })
    by {
        assert(isr.entry_core.regs@[32 + j] == (AbsByte::PubExpr { node: 1u16, byte_idx: j as u8 }));
    };
    let rel_blk = spec_block_entry_rel(isr, blk0, env_isr);
    assert forall|j: int| 0 <= j < 8 implies
        #[trigger] sec_byte_matches(spec_instantiate_byte(blk0.nodes@, blk0.entry_core.regs@[32 + j], env_isr), param_env, s_isr.regs[32 + j])
    by {
        assert(0 <= 32 + j < 128);
        assert(rel_blk.regs[32 + j] == spec_instantiate_byte(blk0.nodes@, blk0.entry_core.regs@[32 + j], env_isr));
        assert(sec_byte_matches(rel_blk.regs[32 + j], param_env, s_isr.regs[32 + j]));
    };
    lemma_rsp_matches_pub_node(
        blk0.nodes@, blk0.entry_core.regs@, env_isr, param_env, s_isr.regs, 1u16,
    );
    lemma_eval_node_prefix(entry_fn, blk0.nodes@, 1nat, env_isr);
    let frame_rsp = spec_eval_node(isr.func_nodes@, 1nat, env_isr);
    assert(frame_rsp == spec_read_reg_concrete(s_isr.regs, 4u8, Width::W64, true));
    lemma_eval_const_node(isr.func_nodes@, 3nat, s_scratch as u64, env_isr);
    lemma_eval_addr_val_node(
        isr.func_nodes@,
        isr.num_exit_vars as int,
        4nat,
        Some(1u16),
        None,
        1u8,
        0u64.wrapping_sub(s_scratch as u64),
        u64::MAX,
        env_isr,
    );
    let sb = spec_eval_node(isr.func_nodes@, 4nat, env_isr);
    let sl = spec_eval_node(isr.func_nodes@, 3nat, env_isr);
    assert(sl == s_scratch as u64);
    let raw_sb = frame_rsp.wrapping_add(0u64).wrapping_add(0u64.wrapping_sub(s_scratch as u64));
    assert((raw_sb & u64::MAX) == raw_sb && raw_sb == frame_rsp.wrapping_add(0u64.wrapping_sub(s_scratch as u64))) by (bit_vector)
        requires raw_sb == frame_rsp.wrapping_add(0u64).wrapping_add(0u64.wrapping_sub(s_scratch as u64));
    assert(sb == frame_rsp.wrapping_add(0u64.wrapping_sub(s_scratch as u64)));
    let floor = spec_m2_stack_floor(stack_top);
    assert(floor + 9 <= frame_rsp && frame_rsp <= stack_top);
    assert(sb == (frame_rsp - (s_scratch as u64)) as u64);
    assert(floor <= sb && (sb as int) + (sl as int) <= (stack_top as int));
}

/// Helper: concatenating two CFI-valid observation traces preserves full CFI validity.
pub(crate) proof fn lemma_concat_m2_obs_cfi_full(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    a: Seq<SpecObs>,
    b: Seq<SpecObs>,
    ab: Seq<SpecObs>,
)
    requires
        ab =~= a + b,
        forall|t: int| 0 <= t < a.len() ==> (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] a[t]).rip)
            && spec_cert_listed_inst_boundary(bundle, code, code_base, a[t].next_rip)
            && !spec_inst_is_indirect_branch(code, code_base, a[t].rip)
        ),
        forall|t: int| 0 <= t < b.len() ==> (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] b[t]).rip)
            && spec_cert_listed_inst_boundary(bundle, code, code_base, b[t].next_rip)
            && !spec_inst_is_indirect_branch(code, code_base, b[t].rip)
        ),
    ensures
        forall|t: int| 0 <= t < ab.len() ==> (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] ab[t]).rip)
            && spec_cert_listed_inst_boundary(bundle, code, code_base, ab[t].next_rip)
            && !spec_inst_is_indirect_branch(code, code_base, ab[t].rip)
        ),
{
    assert forall|t: int| 0 <= t < ab.len() implies (
        spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] ab[t]).rip)
        && spec_cert_listed_inst_boundary(bundle, code, code_base, ab[t].next_rip)
        && !spec_inst_is_indirect_branch(code, code_base, ab[t].rip)
    ) by {
        if t < a.len() {
            assert(ab[t] == a[t]);
        } else {
            assert(ab[t] == b[t - a.len()]);
        }
    };
}

/// Helper: concatenating a full CFI-valid prefix `a` with a returning suffix `b` preserves
/// returning CFI validity (all `rip`s listed & non-indirect, all `next_rip`s except the last listed).
pub(crate) proof fn lemma_concat_m2_obs_cfi_ret(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    a: Seq<SpecObs>,
    b: Seq<SpecObs>,
    ab: Seq<SpecObs>,
)
    requires
        b.len() >= 1,
        ab =~= a + b,
        forall|t: int| 0 <= t < a.len() ==> (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] a[t]).rip)
            && spec_cert_listed_inst_boundary(bundle, code, code_base, a[t].next_rip)
            && !spec_inst_is_indirect_branch(code, code_base, a[t].rip)
        ),
        forall|t: int| 0 <= t < b.len() ==> (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] b[t]).rip)
            && !spec_inst_is_indirect_branch(code, code_base, b[t].rip)
            && (t < b.len() - 1 ==> spec_cert_listed_inst_boundary(bundle, code, code_base, b[t].next_rip))
        ),
    ensures
        ab[ab.len() - 1] == b[b.len() - 1],
        forall|t: int| 0 <= t < ab.len() ==> (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] ab[t]).rip)
            && !spec_inst_is_indirect_branch(code, code_base, ab[t].rip)
            && (t < ab.len() - 1 ==> spec_cert_listed_inst_boundary(bundle, code, code_base, ab[t].next_rip))
        ),
{
    assert forall|t: int| 0 <= t < ab.len() implies (
        spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] ab[t]).rip)
        && !spec_inst_is_indirect_branch(code, code_base, ab[t].rip)
        && (t < ab.len() - 1 ==> spec_cert_listed_inst_boundary(bundle, code, code_base, ab[t].next_rip))
    ) by {
        if t < a.len() {
            assert(ab[t] == a[t]);
        } else {
            assert(ab[t] == b[t - a.len()]);
        }
    };
}

/// Case A of M2 inductive simulation: `fuel` steps execute without returning.

/// Pure unified bundle validity specification parameterized by `SymbolicPolicy`.
#[verifier::opaque]
pub open spec fn spec_symbolic_bundle_valid(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    rps: Seq<ReleasePointSpec>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
) -> bool {
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    policy.spec_valid()
        && (policy.allow_releases <==> bundle.m3_funcs.is_some())
        && (!policy.allow_releases ==> rps.len() == 0)
        && (policy.diverging_root <==> layout_opt.is_some())
        && (policy.check_cfi_and_stack ==> policy.diverging_root && !policy.allow_releases)
        && (code_base as int) + (code.len() as int) <= (u64::MAX as int) + 1
        && (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1
        && (!policy.diverging_root ==> (
            (sentinel_rip < code_base || (sentinel_rip as int) >= (code_base as int) + code.len())
            && bundle.funcs@[0].isr_frame_region.is_none()
            && bundle.funcs@[0].alt_exit.is_none()
            && bundle.funcs@[0].func_nodes@[bundle.funcs@[0].ret_addr_node as int] == SymNode::Const(sentinel_rip)
        ))
        && bundle.funcs@.len() >= 1
        && (!policy.allow_releases ==> spec_irq_cert_idx_ok(bundle))
        && spec_m3_funcs_opt_len_eq(bundle.funcs@, m3_funcs_opt)
        && (policy.allow_releases ==>
            spec_eff_m3_func_entry_prs(spec_m3_opt_at(m3_funcs_opt, 0)).len() == 0)
        && (match layout_opt {
            None => true,
            Some(layout) =>
                spec_layout_matches_root_func(bundle, layout)
                && spec_call_graph_acyclic(bundle)
                && (forall|bi: int| 0 <= bi < bundle.funcs@[0].blocks@.len() ==> match (#[trigger] bundle.funcs@[0].blocks@[bi]).term {
                    BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_) => false,
                    _ => true,
                })
                && (policy.check_cfi_and_stack ==> (
                    (forall|fi: int, bi: int|
                        0 <= fi < bundle.funcs@.len() && 0 <= bi < bundle.funcs@[fi].blocks@.len()
                        ==> match (#[trigger] bundle.funcs@[fi].blocks@[bi]).term {
                            BlockTermCert::Call(cc) => bundle.funcs@[cc.callee_idx as int].isr_frame_region.is_none(),
                            _ => true,
                        })
                    && (forall|fi: int| 0 <= fi < bundle.funcs@.len() ==>
                        spec_m2_func_stack_ok(#[trigger] bundle.funcs@[fi], layout.stack_top))
                )),
        })
        && (forall|fi: int| 0 <= fi < bundle.funcs@.len() ==>
            spec_func_wf(#[trigger] bundle.funcs@[fi], rdata_base, rdata)
            && spec_m3_func_opt_wf(bundle.funcs@[fi], spec_m3_opt_at(m3_funcs_opt, fi)))
        && (forall|fi: int, bi: int|
            0 <= fi < bundle.funcs@.len() && 0 <= bi < bundle.funcs@[fi].blocks@.len()
            ==> #[trigger] spec_symbolic_block_local_sound(
                bundle.funcs@, m3_funcs_opt, fi, bi, code, code_base, rdata_base, rdata, rps, policy,
            ))
}

/// Top-level unified Verus-verified bundle checker across Milestones M1, M2, and M3.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn check_symbolic_bundle(
    bundle: &CertBundle<'_>,
    layout_opt: Option<&SteadyStateLayoutExec<'_>>,
    rps: &[ReleasePointSpec],
    code: &[u8],
    code_base: u64,
    rdata: &[u8],
    rdata_base: u64,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
) -> (ok: bool)
    requires
        policy.spec_valid(),
    ensures
        ok ==> spec_symbolic_bundle_valid(
            *bundle,
            match layout_opt { Some(l) => Some(l@), None => None },
            rps@, code@, code_base, rdata@, rdata_base, sentinel_rip, policy,
        ),
{
    if policy.allow_releases != bundle.m3_funcs.is_some()
        || (!policy.allow_releases && !rps.is_empty())
        || (policy.diverging_root != layout_opt.is_some())
        || (policy.check_cfi_and_stack && (!policy.diverging_root || policy.allow_releases))
    {
        return false;
    }
    if (code_base as u128) + (code.len() as u128) > (u64::MAX as u128) + 1u128
        || (rdata_base as u128) + (rdata.len() as u128) > (u64::MAX as u128) + 1u128
    {
        return false;
    }
    if bundle.funcs.len() == 0 {
        return false;
    }
    if !policy.diverging_root {
        let code_end_u128 = (code_base as u128) + (code.len() as u128);
        if (sentinel_rip as u128) >= (code_base as u128) && (sentinel_rip as u128) < code_end_u128 {
            return false;
        }
        let root = &bundle.funcs[0];
        if root.isr_frame_region.is_some()
            || root.alt_exit.is_some()
            || (root.ret_addr_node as usize) >= root.func_nodes.len()
            || !sym_node_eq(root.func_nodes[root.ret_addr_node as usize], SymNode::Const(sentinel_rip))
        {
            return false;
        }
    }
    if !policy.allow_releases && !check_irq_cert_idx_exec(bundle) {
        return false;
    }
    if let Some(m3_funcs) = bundle.m3_funcs {
        if m3_funcs.len() != bundle.funcs.len() || !m3_funcs[0].entry_pub_ranges.is_empty() {
            return false;
        }
    }
    let nf = bundle.funcs.len();
    let mut fi: usize = 0;
    while fi < nf
        invariant
            0 <= fi <= nf,
            nf == bundle.funcs@.len(),
            policy.allow_releases <==> bundle.m3_funcs.is_some(),
            spec_m3_funcs_opt_len_eq(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs)),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            forall|f: int| 0 <= f < fi ==>
                spec_func_wf(#[trigger] bundle.funcs@[f], rdata_base, rdata@)
                && spec_m3_func_opt_wf(bundle.funcs@[f], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), f)),
        decreases nf - fi,
    {
        if !check_func_wf_exec(&bundle.funcs[fi], rdata_base, rdata) {
            return false;
        }
        if let Some(m3_funcs) = bundle.m3_funcs {
            if !check_m3_func_wf_exec(&bundle.funcs[fi], &m3_funcs[fi]) {
                return false;
            }
        }
        fi += 1;
    }

    if let Some(layout) = layout_opt {
        if !check_layout_matches_root_func(bundle, layout) || !check_call_graph_acyclic(bundle) {
            return false;
        }
        let nb0 = bundle.funcs[0].blocks.len();
        let mut b0: usize = 0;
        while b0 < nb0
            invariant
                0 <= b0 <= nb0,
                bundle.funcs@.len() >= 1,
                nb0 == bundle.funcs@[0].blocks@.len(),
                forall|bi: int| 0 <= bi < b0 ==> match (#[trigger] bundle.funcs@[0].blocks@[bi]).term {
                    BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_) => false,
                    _ => true,
                },
            decreases nb0 - b0,
        {
            if matches!(bundle.funcs[0].blocks[b0].term, BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_)) {
                return false;
            }
            b0 += 1;
        }
        if policy.check_cfi_and_stack {
            let mut sf: usize = 0;
            while sf < nf
                invariant
                    0 <= sf <= nf,
                    nf == bundle.funcs@.len(),
                    spec_call_graph_acyclic(*bundle),
                    (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
                    forall|f: int| 0 <= f < nf ==> spec_func_wf(#[trigger] bundle.funcs@[f], rdata_base, rdata@),
                    forall|f: int| 0 <= f < sf ==> spec_m2_func_stack_ok(#[trigger] bundle.funcs@[f], layout.stack_top),
                    forall|f: int, b: int|
                        0 <= f < sf && 0 <= b < bundle.funcs@[f].blocks@.len()
                        ==> match (#[trigger] bundle.funcs@[f].blocks@[b]).term {
                            BlockTermCert::Call(cc) => bundle.funcs@[cc.callee_idx as int].isr_frame_region.is_none(),
                            _ => true,
                        },
                decreases nf - sf,
            {
                if !check_m2_func_stack_ok(&bundle.funcs[sf], layout.stack_top, rdata_base, rdata) {
                    return false;
                }
                let nb = bundle.funcs[sf].blocks.len();
                let mut sb: usize = 0;
                while sb < nb
                    invariant
                        0 <= sb <= nb,
                        sf < nf,
                        nf == bundle.funcs@.len(),
                        nb == bundle.funcs@[sf as int].blocks@.len(),
                        spec_call_graph_acyclic(*bundle),
                        forall|f: int, b: int|
                            0 <= f < sf && 0 <= b < bundle.funcs@[f].blocks@.len()
                            ==> match (#[trigger] bundle.funcs@[f].blocks@[b]).term {
                                BlockTermCert::Call(cc) => bundle.funcs@[cc.callee_idx as int].isr_frame_region.is_none(),
                                _ => true,
                            },
                        forall|b: int|
                            0 <= b < sb ==> match (#[trigger] bundle.funcs@[sf as int].blocks@[b]).term {
                                BlockTermCert::Call(cc) => bundle.funcs@[cc.callee_idx as int].isr_frame_region.is_none(),
                                _ => true,
                            },
                    decreases nb - sb,
                {
                    if let BlockTermCert::Call(cc) = bundle.funcs[sf].blocks[sb].term {
                        if (cc.callee_idx as usize) >= nf
                            || bundle.funcs[cc.callee_idx as usize].isr_frame_region.is_some()
                        {
                            return false;
                        }
                    }
                    sb += 1;
                }
                sf += 1;
            }
        }
    }

    let mut fj: usize = 0;
    while fj < nf
        invariant
            0 <= fj <= nf,
            nf == bundle.funcs@.len(),
            policy.spec_valid(),
            policy.allow_releases <==> bundle.m3_funcs.is_some(),
            !policy.allow_releases ==> rps@.len() == 0,
            spec_m3_funcs_opt_len_eq(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs)),
            (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            forall|f: int| 0 <= f < nf ==>
                spec_func_wf(#[trigger] bundle.funcs@[f], rdata_base, rdata@)
                && spec_m3_func_opt_wf(bundle.funcs@[f], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), f)),
            forall|f: int, b: int|
                0 <= f < fj && 0 <= b < bundle.funcs@[f].blocks@.len()
                ==> #[trigger] spec_symbolic_block_local_sound(
                    bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), f, b,
                    code@, code_base, rdata_base, rdata@, rps@, policy,
                ),
        decreases nf - fj,
    {
        let nb = bundle.funcs[fj].blocks.len();
        let mut bi: usize = 0;
        while bi < nb
            invariant
                0 <= bi <= nb,
                fj < nf,
                nf == bundle.funcs@.len(),
                nb == bundle.funcs@[fj as int].blocks@.len(),
                policy.spec_valid(),
                policy.allow_releases <==> bundle.m3_funcs.is_some(),
                !policy.allow_releases ==> rps@.len() == 0,
                spec_m3_funcs_opt_len_eq(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs)),
                (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
                (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
                forall|f: int| 0 <= f < nf ==>
                    spec_func_wf(#[trigger] bundle.funcs@[f], rdata_base, rdata@)
                    && spec_m3_func_opt_wf(bundle.funcs@[f], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), f)),
                forall|f: int, b: int|
                    0 <= f < fj && 0 <= b < bundle.funcs@[f].blocks@.len()
                    ==> #[trigger] spec_symbolic_block_local_sound(
                        bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), f, b,
                        code@, code_base, rdata_base, rdata@, rps@, policy,
                    ),
                forall|b: int|
                    0 <= b < bi
                    ==> #[trigger] spec_symbolic_block_local_sound(
                        bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fj as int, b,
                        code@, code_base, rdata_base, rdata@, rps@, policy,
                    ),
            decreases nb - bi,
        {
            let ok_blk = if bundle.funcs[fj].uses_simd {
                crate::symbolic::simd_block::check_simd_leaf_block_cert(
                    bundle.funcs, bundle.m3_funcs, fj, bi, rps, code, code_base, rdata_base, rdata, policy,
                )
            } else {
                check_symbolic_block_cert(
                    bundle.funcs, bundle.m3_funcs, fj, bi, rps, code, code_base, rdata_base, rdata, policy,
                )
            };
            if !ok_blk {
                return false;
            }
            bi += 1;
        }
        fj += 1;
    }

    proof { reveal(spec_symbolic_bundle_valid); }
    true
}

/// Complete M3 steady-state secrecy bundle validity predicate (specialization of `spec_symbolic_bundle_valid`).
pub open spec fn spec_m3_bundle_valid(
    bundle: CertBundle<'_>,
    layout: SteadyStateLayout,
    rps: Seq<ReleasePointSpec>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
) -> bool {
    spec_symbolic_bundle_valid(
        bundle, Some(layout), rps, code, code_base, rdata, rdata_base, layout.sentinel_rip, SymbolicPolicy::M3,
    )
}

/// Post-boot paired initial-state invariant (`H-BOOT-1` for `(s1, s2)` sharing public inputs).
pub open spec fn spec_h_boot_1_m3_pair(
    layout: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
) -> bool {
    layout.stack_top >= 512u64 * 1024u64
        && (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1
        && s1.rip == layout.run_network_rip
        && s2.rip == layout.run_network_rip
        && s1.irq_handler_rip == layout.isr_entry_rip
        && s2.irq_handler_rip == layout.isr_entry_rip
        && !s1.flags.df
        && !s2.flags.df
        && (forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s1.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && s1.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && !s1.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64])
        && (forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s2.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && s2.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && !s2.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64])
        && (exists|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>|
            #![trigger
                rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env1, s1),
                rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env2, s2)
            ]
            env.vars.len() >= (layout.num_func_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(layout.func_nodes, layout.preconditions, env)
            && spec_regions_env_valid(layout.func_nodes, layout.regions, rdata_base, rdata, env)
            && rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env1, s1)
            && rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env2, s2)
            && spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s1)
            && spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s2))
}

pub open spec fn spec_m2_obs_cfi_full(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    obs: Seq<SpecObs>,
) -> bool {
    forall|t: int| 0 <= t < obs.len() ==> (
        spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] obs[t]).rip)
        && spec_cert_listed_inst_boundary(bundle, code, code_base, obs[t].next_rip)
        && !spec_inst_is_indirect_branch(code, code_base, obs[t].rip)
    )
}

pub open spec fn spec_m2_obs_cfi_ret(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    obs: Seq<SpecObs>,
) -> bool {
    forall|t: int| 0 <= t < obs.len() ==> (
        spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] obs[t]).rip)
        && !spec_inst_is_indirect_branch(code, code_base, obs[t].rip)
        && (t < obs.len() - 1 ==> spec_cert_listed_inst_boundary(bundle, code, code_base, obs[t].next_rip))
    )
}

pub(crate) proof fn lemma_exec_steps_static_maps(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
    steps: nat,
)
    requires
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, steps).is_some(),
    ensures
        ({
            let s_fin = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, steps).unwrap().final_state;
            s_fin.mem_dma == s.mem_dma
                && s_fin.mem_readable == s.mem_readable
                && s_fin.mem_writable == s.mem_writable
                && s_fin.mem_sink == s.mem_sink
        }),
    decreases steps,
{
    if steps > 0 {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s, ext.dma_writes);
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_dma.rip).unwrap();
        let (s_next, _) = eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap();
        lemma_eval_inst_ext_perm_frame(inst, inst_len, ext, s_dma, s_dma);
        lemma_exec_steps_static_maps(code, code_base, rps, rest_tape, s_next, (steps - 1) as nat);
    }
}

pub open spec fn spec_m3_sim_exhausted(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
) -> bool {
    (forall|t: nat| t <= fuel ==> (
        #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
    ))
    && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
        #![trigger
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
        ]
        t <= fuel
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
        ==> ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            tr1.released == tr2.released
                && suf1 == suf2
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        }))
}

pub open spec fn spec_m3_sim_exhausted_full(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    policy: SymbolicPolicy,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
) -> bool {
    spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, fuel)
        && ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
            (!policy.diverging_root ==> spec_fetch_decode(code, code_base, tr1.final_state.rip).is_some())
            && (policy.check_cfi_and_stack ==> (
                tr1.obs.len() == fuel
                && spec_m2_obs_cfi_full(bundle, code, code_base, tr1.obs)
                && spec_m2_stack_floor(layout_opt.unwrap().stack_top) <= spec_read_reg_concrete(tr1.final_state.regs, 4u8, Width::W64, true)
                && spec_read_reg_concrete(tr1.final_state.regs, 4u8, Width::W64, true) <= layout_opt.unwrap().stack_top
            ))
        })
}

pub open spec fn spec_symbolic_sim_returned(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    start_untouched: u64,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
    used_steps: nat,
    use_alt: bool,
    exit_env: PubEnv,
    diverging_root: bool,
) -> bool {
    0 <= fn_idx && fn_idx < funcs.len()
        && spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt)
        && (diverging_root ==> fn_idx > 0)
        && 1 <= used_steps
        && used_steps <= fuel
        && (forall|t: nat| t <= used_steps ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ))
        && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            #![trigger
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            ]
            t <= used_steps
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                    == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            ==> ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                tr1.released == tr2.released
                    && suf1 == suf2
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            }))
        && ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, used_steps).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, used_steps).unwrap();
            let s1_ret = tr1.final_state;
            let s2_ret = tr2.final_state;
            tr1.released == tr2.released
                && tr1.obs == tr2.obs
                && tr1.obs.len() == used_steps
                && tr1.obs[(used_steps - 1) as int].next_rip == s1_ret.rip
                && spec_func_exit_ok(funcs[fn_idx], use_alt)
                && exit_env.vars.len() >= (funcs[fn_idx].num_exit_vars as nat)
                && spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, exit_env, env)
                && spec_all_constraints_hold(
                    funcs[fn_idx].func_nodes@,
                    spec_func_exit_postconditions(funcs[fn_idx], use_alt),
                    exit_env,
                )
                && s1_ret.rip == spec_eval_node(funcs[fn_idx].func_nodes@, funcs[fn_idx].ret_addr_node as nat, env)
                && s2_ret.rip == s1_ret.rip
                && rel_matches(spec_eff_m3_func_exit_rel_k(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), use_alt, exit_env), param_env1, s1_ret)
                && rel_matches(spec_eff_m3_func_exit_rel_k(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), use_alt, exit_env), param_env2, s2_ret)
                && spec_func_region_invs_hold(funcs[fn_idx], exit_env, s1_ret)
                && spec_func_region_invs_hold(funcs[fn_idx], exit_env, s2_ret)
                && (forall|a: u64| !#[trigger] s1.mem_writable[a] && !s1.mem_dma[a] ==> s1_ret.mem[a] == s1.mem[a])
                && (forall|a: u64| !#[trigger] s2.mem_writable[a] && !s2.mem_dma[a] ==> s2_ret.mem[a] == s2.mem[a])
                && (forall|a: u64|
                    !#[trigger] s1.mem_writable[a] && !s2.mem_writable[a]
                        && s1.mem_dma[a] == s2.mem_dma[a]
                        && s1.mem[a] == s2.mem[a]
                    ==> s1_ret.mem[a] == s2_ret.mem[a])
                && s1_ret.mem_dma == s1.mem_dma
                && s2_ret.mem_dma == s2.mem_dma
                && (s1 == s2 ==> s1_ret == s2_ret)
                && (use_alt ==> (
                    spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx)), start_untouched)
                    && spec_untouched_mem_holds(
                        funcs[fn_idx].func_nodes@,
                        funcs[fn_idx].regions@,
                        spec_eff_m3_func_alt_exit_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx)),
                        exit_env,
                        s1,
                        s1_ret,
                    )
                    && spec_untouched_mem_holds(
                        funcs[fn_idx].func_nodes@,
                        funcs[fn_idx].regions@,
                        spec_eff_m3_func_alt_exit_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx)),
                        exit_env,
                        s2,
                        s2_ret,
                    )
                ))
        })
}

pub open spec fn spec_m3_sim_diverged(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
) -> bool {
    exists|k: nat|
        k <= fuel
        && #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, k).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, k).is_some()
        && ({
            let tr1_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, k).unwrap();
            let tr2_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, k).unwrap();
            forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger tr1_k.released.add(suf1), tr2_k.released.add(suf2)]
                tr1_k.released.add(suf1) != tr2_k.released.add(suf2)
        })
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_m3_sim_diverged_prepend(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
    fuel: nat,
)
    requires
        m <= fuel,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().released,
        spec_m3_sim_diverged(
            code, code_base, rps, spec_ext_drop(ext_tape, m),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state,
            (fuel - m) as nat,
        ),
    ensures
        spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1, s2, fuel),
{
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let tail_tape = spec_ext_drop(ext_tape, m);
    let k2 = choose|k2: nat|
        k2 <= (fuel - m) as nat
        && #[trigger] spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr1_m.final_state, k2).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr2_m.final_state, k2).is_some()
        && ({
            let tr1_t = spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr1_m.final_state, k2).unwrap();
            let tr2_t = spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr2_m.final_state, k2).unwrap();
            forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger tr1_t.released.add(suf1), tr2_t.released.add(suf2)]
                tr1_t.released.add(suf1) != tr2_t.released.add(suf2)
        });
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, k2);
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, k2);
    let k = m + k2;
    let tr1_t = spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr1_m.final_state, k2).unwrap();
    let tr2_t = spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr2_m.final_state, k2).unwrap();
    let tr1_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, k).unwrap();
    let tr2_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, k).unwrap();
    assert(k <= fuel && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, k).is_some() && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, k).is_some());
    assert(tr1_k.released =~= tr1_m.released.add(tr1_t.released));
    assert(tr2_k.released =~= tr2_m.released.add(tr2_t.released));
    assert forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
        #![trigger tr1_k.released.add(suf1), tr2_k.released.add(suf2)]
        tr1_k.released.add(suf1) != tr2_k.released.add(suf2)
    by {
        if tr1_k.released.add(suf1) == tr2_k.released.add(suf2) {
            assert(tr1_m.released.add(tr1_t.released.add(suf1)) =~= tr1_k.released.add(suf1));
            assert(tr2_m.released.add(tr2_t.released.add(suf2)) =~= tr2_k.released.add(suf2));
            lemma_seq_common_prefix_cancel(tr1_m.released, tr1_t.released.add(suf1), tr2_t.released.add(suf2));
            assert(false);
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_sim_exhausted_prepend(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
    fuel: nat,
)
    requires
        m <= fuel,
        forall|t: nat| t <= m ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ),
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
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().released,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().obs,
        spec_m3_sim_exhausted(
            code, code_base, rps, spec_ext_drop(ext_tape, m),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state,
            (fuel - m) as nat,
        ),
    ensures
        spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, fuel),
{
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let tail_tape = spec_ext_drop(ext_tape, m);
    assert forall|t: nat| t <= fuel implies (
        #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
    ) by {
        if t > m {
            let k = (t - m) as nat;
            assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr1_m.final_state, k).is_some());
            assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr2_m.final_state, k).is_some());
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, k);
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, k);
        }
    };
    assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
        #![trigger
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
        ]
        t <= fuel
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
        if t > m {
            let k = (t - m) as nat;
            assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some());
            assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some());
            assert(k <= (fuel - m) as nat);
            assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr1_m.final_state, k).is_some());
            assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr2_m.final_state, k).is_some());
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, k);
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, k);
            let tr1_t = spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr1_m.final_state, k).unwrap();
            let tr2_t = spec_exec_concrete_steps(code, code_base, rps, tail_tape, tr2_m.final_state, k).unwrap();
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            assert(tr1.released =~= tr1_m.released.add(tr1_t.released));
            assert(tr2.released =~= tr2_m.released.add(tr2_t.released));
            assert(tr1_m.released.add(tr1_t.released.add(suf1)) =~= tr1.released.add(suf1));
            assert(tr2_m.released.add(tr2_t.released.add(suf2)) =~= tr2.released.add(suf2));
            lemma_seq_common_prefix_cancel(tr1_m.released, tr1_t.released.add(suf1), tr2_t.released.add(suf2));
            assert(tr1_t.released == tr2_t.released && suf1 == suf2 && tr1_t.obs == tr2_t.obs && tr1_t.final_state.rip == tr2_t.final_state.rip);
            assert(tr1.obs =~= tr1_m.obs.add(tr1_t.obs));
            assert(tr2.obs =~= tr2_m.obs.add(tr2_t.obs));
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_m3_perm_substate_sim_exhausted(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    tape: Seq<ExtStepInput>,
    s1_sub: SpecConcreteState,
    s2_sub: SpecConcreteState,
    s1_sup: SpecConcreteState,
    s2_sup: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_perm_substate(s1_sub, s1_sup),
        spec_perm_substate(s2_sub, s2_sup),
        spec_m3_sim_exhausted(code, code_base, rps, tape, s1_sub, s2_sub, fuel),
    ensures
        spec_m3_sim_exhausted(code, code_base, rps, tape, s1_sup, s2_sup, fuel),
{
    assert forall|t: nat| t <= fuel implies (
        #[trigger] spec_exec_concrete_steps(code, code_base, rps, tape, s1_sup, t).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, tape, s2_sup, t).is_some()
    ) by {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape, s1_sub, t).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, tape, s2_sub, t).is_some());
        lemma_exec_steps_perm_frame(code, code_base, rps, tape, s1_sub, s1_sup, t);
        lemma_exec_steps_perm_frame(code, code_base, rps, tape, s2_sub, s2_sup, t);
    };
    assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
        #![trigger
            spec_exec_concrete_steps(code, code_base, rps, tape, s1_sup, t).unwrap().released.add(suf1),
            spec_exec_concrete_steps(code, code_base, rps, tape, s2_sup, t).unwrap().released.add(suf2)
        ]
        t <= fuel
            && spec_exec_concrete_steps(code, code_base, rps, tape, s1_sup, t).unwrap().released.add(suf1)
                == spec_exec_concrete_steps(code, code_base, rps, tape, s2_sup, t).unwrap().released.add(suf2)
        implies ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, tape, s1_sup, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, tape, s2_sup, t).unwrap();
            tr1.released == tr2.released
                && suf1 == suf2
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        })
    by {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape, s1_sub, t).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, tape, s2_sub, t).is_some());
        lemma_exec_steps_perm_frame(code, code_base, rps, tape, s1_sub, s1_sup, t);
        lemma_exec_steps_perm_frame(code, code_base, rps, tape, s2_sub, s2_sup, t);
        let tr1_sub = spec_exec_concrete_steps(code, code_base, rps, tape, s1_sub, t).unwrap();
        let tr2_sub = spec_exec_concrete_steps(code, code_base, rps, tape, s2_sub, t).unwrap();
        assert(tr1_sub.released.add(suf1) == tr2_sub.released.add(suf2));
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_m3_perm_substate_sim_diverged(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    tape: Seq<ExtStepInput>,
    s1_sub: SpecConcreteState,
    s2_sub: SpecConcreteState,
    s1_sup: SpecConcreteState,
    s2_sup: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_perm_substate(s1_sub, s1_sup),
        spec_perm_substate(s2_sub, s2_sup),
        spec_m3_sim_diverged(code, code_base, rps, tape, s1_sub, s2_sub, fuel),
    ensures
        spec_m3_sim_diverged(code, code_base, rps, tape, s1_sup, s2_sup, fuel),
{
    let k = choose|k: nat|
        k <= fuel
        && #[trigger] spec_exec_concrete_steps(code, code_base, rps, tape, s1_sub, k).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, tape, s2_sub, k).is_some()
        && ({
            let tr1_k = spec_exec_concrete_steps(code, code_base, rps, tape, s1_sub, k).unwrap();
            let tr2_k = spec_exec_concrete_steps(code, code_base, rps, tape, s2_sub, k).unwrap();
            forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger tr1_k.released.add(suf1), tr2_k.released.add(suf2)]
                tr1_k.released.add(suf1) != tr2_k.released.add(suf2)
        });
    lemma_exec_steps_perm_frame(code, code_base, rps, tape, s1_sub, s1_sup, k);
    lemma_exec_steps_perm_frame(code, code_base, rps, tape, s2_sub, s2_sup, k);
    let tr1_sup = spec_exec_concrete_steps(code, code_base, rps, tape, s1_sup, k).unwrap();
    let tr2_sup = spec_exec_concrete_steps(code, code_base, rps, tape, s2_sup, k).unwrap();
    let tr1_sub = spec_exec_concrete_steps(code, code_base, rps, tape, s1_sub, k).unwrap();
    let tr2_sub = spec_exec_concrete_steps(code, code_base, rps, tape, s2_sub, k).unwrap();
    assert(tr1_sup.released == tr1_sub.released && tr2_sup.released == tr2_sub.released);
    assert(
        k <= fuel
        && spec_exec_concrete_steps(code, code_base, rps, tape, s1_sup, k).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, tape, s2_sup, k).is_some()
        && (forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            #![trigger tr1_sup.released.add(suf1), tr2_sup.released.add(suf2)]
            tr1_sup.released.add(suf1) != tr2_sup.released.add(suf2))
    );
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_symbolic_sim_returned_prepend(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    rdata_base: u64,
    rdata: Seq<u8>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    env: PubEnv,
    next_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    start_untouched_0: u64,
    next_untouched: u64,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
    fuel: nat,
    k2: nat,
    use_alt: bool,
    exit_env: PubEnv,
    diverging_root: bool,
)
    requires
        0 <= fn_idx && fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        m <= fuel,
        spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, next_env, env),
        spec_mask_subset(next_untouched, start_untouched_0),
        forall|t: nat| t <= m ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ),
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
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().released,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().obs,
        forall|a: u64|
            #[trigger] spec_addr_in_region_mask(funcs[fn_idx].func_nodes@, funcs[fn_idx].regions@, next_untouched, next_env, a)
            ==> (
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state.mem[a] == s1.mem[a]
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state.mem[a] == s2.mem[a]
            ),
        spec_symbolic_sim_returned(
            funcs, m3_funcs_opt, fn_idx,
            code, code_base, rps, spec_ext_drop(ext_tape, m),
            next_env, param_env1, param_env2, next_untouched,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state,
            (fuel - m) as nat, k2, use_alt, exit_env, diverging_root,
        ),
    ensures
        spec_symbolic_sim_returned(
            funcs, m3_funcs_opt, fn_idx,
            code, code_base, rps, ext_tape,
            env, param_env1, param_env2, start_untouched_0,
            s1, s2, fuel, m + k2, use_alt, exit_env, diverging_root,
        ),
{
    let func = funcs[fn_idx];
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let s1_m = tr1_m.final_state;
    let s2_m = tr2_m.final_state;
    let tail_tape = spec_ext_drop(ext_tape, m);
    let tot = m + k2;
    assert forall|t: nat| t <= tot implies (
        #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
    ) by {
        if t > m {
            let rem_t = (t - m) as nat;
            assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, s1_m, rem_t).is_some());
            assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, s2_m, rem_t).is_some());
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, rem_t);
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, rem_t);
        }
    };
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, k2);
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, k2);
    lemma_m3_sim_exhausted_prepend(code, code_base, rps, ext_tape, s1, s2, m, tot);
    lemma_exec_steps_static_maps(code, code_base, rps, ext_tape, s1, tot);
    lemma_exec_steps_static_maps(code, code_base, rps, ext_tape, s2, tot);
    lemma_exec_steps_perm_frame(code, code_base, rps, ext_tape, s1, s1, tot);
    lemma_exec_steps_perm_frame(code, code_base, rps, ext_tape, s2, s2, tot);
    let tr1_tail = spec_exec_concrete_steps(code, code_base, rps, tail_tape, s1_m, k2).unwrap();
    let tr2_tail = spec_exec_concrete_steps(code, code_base, rps, tail_tape, s2_m, k2).unwrap();
    let tr1_tot = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, tot).unwrap();
    let tr2_tot = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, tot).unwrap();
    assert(tr1_tot.released =~= tr1_m.released.add(tr1_tail.released));
    assert(tr2_tot.released =~= tr2_m.released.add(tr2_tail.released));
    assert(tr1_tot.obs =~= tr1_m.obs.add(tr1_tail.obs));
    assert(tr2_tot.obs =~= tr2_m.obs.add(tr2_tail.obs));
    if m == 0 {
        reveal_with_fuel(spec_exec_concrete_steps, 1);
    } else {
        lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, (m - 1) as nat);
    }
    assert(tr1_m.obs.len() == m);
    assert(tr1_tot.obs.len() == tr1_m.obs.len() + tr1_tail.obs.len());
    assert(tr1_tot.obs.len() == tot);
    assert(tr1_tot.obs[(tot - 1) as int] == tr1_tail.obs[(k2 - 1) as int]);
    assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env));
    lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, next_env);
    lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env);
    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.ret_addr_node as nat, next_env, env);
    assert(tr1_tot.final_state.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env));
    assert forall|a: u64|
        !#[trigger] s1.mem_writable[a] && !s2.mem_writable[a]
            && s1.mem_dma[a] == s2.mem_dma[a]
            && s1.mem[a] == s2.mem[a]
        implies tr1_tot.final_state.mem[a] == tr2_tot.final_state.mem[a]
    by {
        lemma_exec_steps_pair_non_writable_agree(code, code_base, rps, ext_tape, s1, s2, tot, a);
    };
    if use_alt {
        let alt_u = spec_eff_m3_func_alt_exit_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx));
        lemma_mask_subset_trans(alt_u, next_untouched, start_untouched_0);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, func.func_nodes@.len() as int);
        assert(func.func_nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
        assert forall|a: u64|
            #[trigger] spec_addr_in_region_mask(func.func_nodes@, func.regions@, alt_u, exit_env, a)
        implies tr1_tot.final_state.mem[a] == s1.mem[a] && tr2_tot.final_state.mem[a] == s2.mem[a] by {
            lemma_untouched_mask_prefix_env_eq(
                entry_fn, func.num_func_vars as nat, func.func_nodes@, func.func_nodes@, func.regions@, alt_u, exit_env, next_env, a,
            );
            lemma_untouched_mem_holds_subset(
                func.func_nodes@, func.regions@, alt_u, next_untouched, next_env, s1, s1_m,
            );
            lemma_untouched_mem_holds_subset(
                func.func_nodes@, func.regions@, alt_u, next_untouched, next_env, s2, s2_m,
            );
            assert(tr1_tail.final_state.mem[a] == s1_m.mem[a]);
            assert(tr2_tail.final_state.mem[a] == s2_m.mem[a]);
            assert(tr1_tot.final_state == tr1_tail.final_state);
            assert(tr2_tot.final_state == tr2_tail.final_state);
        };
    }
}


#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_edge_tail(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    next_b: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    policy: SymbolicPolicy,
    env: PubEnv,
    next_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
    fuel: nat,
)
    requires
        spec_m3_funcs_opt_len_eq(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs)),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        0 <= next_b < bundle.funcs@[fn_idx].blocks@.len(),
        spec_func_wf(bundle.funcs@[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(bundle.funcs@[fn_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx)),
        1 <= m < fuel,
        (policy.check_cfi_and_stack ==> layout_opt.is_some()),
        spec_env_agrees_func_prefix(bundle.funcs@[fn_idx].num_func_vars as nat, next_env, env),
        spec_mask_subset(
            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), next_b),
            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx),
        ),
        forall|t: nat| t <= m ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ),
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
        ({
            let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
            let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
            let s1_m = tr1_m.final_state;
            let s2_m = tr2_m.final_state;
            let tape_m = spec_ext_drop(ext_tape, m);
            let rem = (fuel - m) as nat;
            let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
            let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
            let func = bundle.funcs@[fn_idx];
            tr1_m.released == tr2_m.released
                && tr1_m.obs == tr2_m.obs
                && tr1_m.final_state.rip == tr2_m.final_state.rip
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m,
                )
                && (policy.check_cfi_and_stack ==> spec_m2_obs_cfi_full(bundle, code, code_base, tr1_m.obs))
                && (
                    spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, tape_m, policy, s1_m, s2_m, rem)
                    || spec_m3_sim_diverged(code, code_base, rps, tape_m, s1_m, s2_m, rem)
                    || (exists|used_steps: nat, use_alt: bool, exit_env: PubEnv|
                        #[trigger] spec_symbolic_sim_returned(
                            bundle.funcs@, m3_funcs_opt, fn_idx,
                            code, code_base, rps, tape_m, next_env, param_env1, param_env2,
                            spec_eff_m3_untouched(m3_func_opt, next_b),
                            s1_m, s2_m, rem, used_steps, use_alt, exit_env, policy.diverging_root,
                        )
                        && (policy.check_cfi_and_stack ==>
                            spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, used_steps).unwrap().obs)))
                )
        }),
    ensures
        spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, fuel)
        || spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1, s2, fuel)
        || (exists|used_steps: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx,
                code, code_base, rps, ext_tape, env, param_env1, param_env2,
                spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx),
                s1, s2, fuel, used_steps, use_alt, exit_env, policy.diverging_root,
            )
            && (policy.check_cfi_and_stack ==>
                spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, used_steps).unwrap().obs))),
{
    reveal(spec_symbolic_bundle_valid);
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let func = bundle.funcs@[fn_idx];
    assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some());
    assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some());
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let s1_m = tr1_m.final_state;
    let s2_m = tr2_m.final_state;
    let tape_m = spec_ext_drop(ext_tape, m);
    let rem = (fuel - m) as nat;
    if spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, tape_m, policy, s1_m, s2_m, rem) {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, rem).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, rem).is_some());
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, rem);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, rem);
        lemma_m3_sim_exhausted_prepend(code, code_base, rps, ext_tape, s1, s2, m, fuel);
        let tr1_f = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
        let tr1_r = spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, rem).unwrap();
        assert(tr1_f.final_state == tr1_r.final_state);
        if policy.check_cfi_and_stack {
            lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, (m - 1) as nat);
            assert(tr1_m.obs.len() == m);
            lemma_concat_m2_obs_cfi_full(bundle, code, code_base, tr1_m.obs, tr1_r.obs, tr1_f.obs);
            assert(tr1_f.obs.len() == tr1_m.obs.len() + tr1_r.obs.len());
            assert(tr1_f.obs.len() == fuel);
        }
    } else if spec_m3_sim_diverged(code, code_base, rps, tape_m, s1_m, s2_m, rem) {
        lemma_m3_sim_diverged_prepend(code, code_base, rps, ext_tape, s1, s2, m, fuel);
    } else {
        let (k2, use_alt, exit_env) = choose|k2: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, m3_funcs_opt, fn_idx,
                code, code_base, rps, tape_m, next_env, param_env1, param_env2,
                spec_eff_m3_untouched(m3_func_opt, next_b),
                s1_m, s2_m, rem, k2, use_alt, exit_env, policy.diverging_root,
            )
            && (policy.check_cfi_and_stack ==>
                spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, k2).unwrap().obs));
        let next_u = spec_eff_m3_untouched(m3_func_opt, next_b);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, func.func_nodes@.len() as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, func.blocks@[next_b].nodes@.len() as int);
        assert(func.func_nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
        assert(func.blocks@[next_b].nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
        assert forall|a: u64|
            #[trigger] spec_addr_in_region_mask(func.func_nodes@, func.regions@, next_u, next_env, a)
        implies s1_m.mem[a] == s1.mem[a] && s2_m.mem[a] == s2.mem[a] by {
            lemma_untouched_mask_prefix_env_eq(
                entry_fn, func.num_func_vars as nat, func.func_nodes@, func.blocks@[next_b].nodes@, func.regions@, next_u, next_env, next_env, a,
            );
        };
        lemma_symbolic_sim_returned_prepend(
            bundle.funcs@, m3_funcs_opt, fn_idx, rdata_base, rdata,
            code, code_base, rps, ext_tape, env, next_env, param_env1, param_env2,
            spec_eff_m3_untouched(m3_func_opt, b_idx), next_u,
            s1, s2, m, fuel, k2, use_alt, exit_env, policy.diverging_root,
        );
        if policy.check_cfi_and_stack {
            assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, k2).is_some());
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, k2);
            let tr1_tot = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k2).unwrap();
            let tr1_r = spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, k2).unwrap();
            lemma_concat_m2_obs_cfi_ret(bundle, code, code_base, tr1_m.obs, tr1_r.obs, tr1_tot.obs);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_bundle_block_facts(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    rps: Seq<ReleasePointSpec>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    fi: int,
    bi: int,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fi < bundle.funcs@.len(),
        0 <= bi < bundle.funcs@[fi].blocks@.len(),
    ensures
        policy.spec_valid(),
        policy.allow_releases <==> bundle.m3_funcs.is_some(),
        !policy.allow_releases ==> rps.len() == 0,
        policy.diverging_root <==> layout_opt.is_some(),
        policy.diverging_root && fi == 0 ==> match bundle.funcs@[0].blocks@[bi].term {
            BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_) => false,
            _ => true,
        },
        spec_m3_funcs_opt_len_eq(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs)),
        spec_func_wf(bundle.funcs@[fi], rdata_base, rdata),
        spec_m3_func_opt_wf(bundle.funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fi)),
        spec_symbolic_block_local_sound(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fi, bi, code, code_base, rdata_base, rdata, rps, policy),
        policy.check_cfi_and_stack ==> (
            policy.diverging_root
            && layout_opt.is_some()
            && !policy.allow_releases
            && bundle.m3_funcs.is_none()
            && rps =~= Seq::<ReleasePointSpec>::empty()
            && spec_m2_block_safety(bundle, fi, bi, code, code_base, rdata_base, rdata)
            && spec_m2_func_stack_ok(bundle.funcs@[fi], layout_opt.unwrap().stack_top)
        ),
{
    reveal(spec_symbolic_bundle_valid);
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    assert(spec_symbolic_block_local_sound(bundle.funcs@, m3_funcs_opt, fi, bi, code, code_base, rdata_base, rdata, rps, policy));
    if policy.check_cfi_and_stack {
        assert(rps =~= Seq::<ReleasePointSpec>::empty());
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_bundle_call_facts(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    rps: Seq<ReleasePointSpec>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    fi: int,
    bi: int,
    cidx: int,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        policy.check_cfi_and_stack,
        0 <= fi < bundle.funcs@.len(),
        0 <= bi < bundle.funcs@[fi].blocks@.len(),
        0 <= cidx < bundle.funcs@.len(),
        bundle.funcs@[cidx].blocks@.len() >= 1,
        match bundle.funcs@[fi].blocks@[bi].term {
            BlockTermCert::Call(cc) => cidx == cc.callee_idx as int,
            BlockTermCert::Hlt(_) => true,
            _ => false,
        },
    ensures
        !policy.allow_releases,
        bundle.m3_funcs.is_none(),
        rps =~= Seq::<ReleasePointSpec>::empty(),
        layout_opt.is_some(),
        spec_m2_block_safety(bundle, fi, bi, code, code_base, rdata_base, rdata),
        spec_func_wf(bundle.funcs@[fi], rdata_base, rdata),
        spec_func_wf(bundle.funcs@[cidx], rdata_base, rdata),
        spec_m2_block_safety(bundle, cidx, 0, code, code_base, rdata_base, rdata),
        spec_m2_func_stack_ok(bundle.funcs@[fi], layout_opt.unwrap().stack_top),
        spec_m2_func_stack_ok(bundle.funcs@[cidx], layout_opt.unwrap().stack_top),
        match bundle.funcs@[fi].blocks@[bi].term {
            BlockTermCert::Call(_) => bundle.funcs@[cidx].isr_frame_region.is_none(),
            _ => true,
        },
{
    reveal(spec_symbolic_bundle_valid);
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    assert(spec_symbolic_block_local_sound(bundle.funcs@, m3_funcs_opt, fi, bi, code, code_base, rdata_base, rdata, rps, policy));
    assert(spec_symbolic_block_local_sound(bundle.funcs@, m3_funcs_opt, cidx, 0, code, code_base, rdata_base, rdata, rps, policy));
    assert(rps =~= Seq::<ReleasePointSpec>::empty());
}

/// Unified mutual fuel-induction simulation theorem across Milestones M1, M2, and M3.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_block_ret(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
    m: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        m == (bundle.funcs@[fn_idx].blocks@[b_idx].inst_hints@.len() + 1) as nat,
        fuel >= m,
        policy.diverging_root ==> fn_idx != 0,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        forall|t: nat| t <= m ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ),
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
        policy.single_trace ==> s1 == s2 && param_env1 == param_env2,
        ({
            let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
            let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
            tr1_m.released == tr2_m.released
                && tr1_m.obs == tr2_m.obs
                && tr1_m.final_state.rip == tr2_m.final_state.rip
                && tr1_m.final_state.rip == spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].ret_addr_node as nat, env)
        }),
        policy.check_cfi_and_stack ==>
            spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs),
        ({
            let m3_func_opt = spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx);
            let func = bundle.funcs@[fn_idx];
            let s1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state;
            let s2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state;
            exists|use_alt: bool, exit_env: PubEnv|
                spec_func_exit_ok(func, use_alt)
                && exit_env.vars.len() >= (func.num_exit_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
                && (use_alt ==> (
                    spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(m3_func_opt), spec_eff_m3_untouched(m3_func_opt, b_idx))
                    && spec_untouched_mem_holds(
                        func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s1, s1_m,
                    )
                    && spec_untouched_mem_holds(
                        func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s2, s2_m,
                    )
                ))
                && #[trigger] rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env1, s1_m)
                && rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env2, s2_m)
                && spec_func_region_invs_hold(func, exit_env, s1_m)
                && spec_func_region_invs_hold(func, exit_env, s2_m)
        }),
    ensures
        exists|used_steps: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx,
                code, code_base, rps, ext_tape, env, param_env1, param_env2,
                spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx),
                s1, s2, fuel, used_steps, use_alt, exit_env, policy.diverging_root,
            )
            && (policy.check_cfi_and_stack ==>
                spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, used_steps).unwrap().obs)),
{
    reveal(spec_symbolic_bundle_valid);
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let func = bundle.funcs@[fn_idx];
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let s1_m = tr1_m.final_state;
    let s2_m = tr2_m.final_state;
    let (use_alt, exit_env) = choose|use_alt: bool, exit_env: PubEnv|
        spec_func_exit_ok(func, use_alt)
        && exit_env.vars.len() >= (func.num_exit_vars as nat)
        && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
        && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
        && (use_alt ==> (
            spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(m3_func_opt), spec_eff_m3_untouched(m3_func_opt, b_idx))
            && spec_untouched_mem_holds(
                func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s1, s1_m,
            )
            && spec_untouched_mem_holds(
                func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s2, s2_m,
            )
        ))
        && #[trigger] rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env1, s1_m)
        && rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env2, s2_m)
        && spec_func_region_invs_hold(func, exit_env, s1_m)
        && spec_func_region_invs_hold(func, exit_env, s2_m);
    lemma_exec_steps_static_maps(code, code_base, rps, ext_tape, s1, m);
    lemma_exec_steps_static_maps(code, code_base, rps, ext_tape, s2, m);
    lemma_exec_steps_perm_frame(code, code_base, rps, ext_tape, s1, s1, m);
    lemma_exec_steps_perm_frame(code, code_base, rps, ext_tape, s2, s2, m);
    assert forall|a: u64|
        !#[trigger] s1.mem_writable[a] && !s2.mem_writable[a]
            && s1.mem_dma[a] == s2.mem_dma[a]
            && s1.mem[a] == s2.mem[a]
        implies s1_m.mem[a] == s2_m.mem[a]
    by {
        lemma_exec_steps_pair_non_writable_agree(code, code_base, rps, ext_tape, s1, s2, m, a);
    };
    lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, (m - 1) as nat);
    lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s2, (m - 1) as nat);
    if s1 == s2 {
        assert(s1_m == s2_m);
    }
    assert(tr1_m.obs.len() == m && tr1_m.obs[(m - 1) as int].next_rip == s1_m.rip);
    assert(forall|a: u64| !#[trigger] s1.mem_writable[a] && !s1.mem_dma[a] ==> s1_m.mem[a] == s1.mem[a]);
    assert(forall|a: u64| !#[trigger] s2.mem_writable[a] && !s2.mem_dma[a] ==> s2_m.mem[a] == s2.mem[a]);
    assert(s1_m.mem_dma == s1.mem_dma && s2_m.mem_dma == s2.mem_dma);
    assert(spec_eff_m3_func_exit_rel_k(bundle.funcs@[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), use_alt, exit_env)
        == spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env));
    assert(spec_m3_funcs_opt_len_eq(bundle.funcs@, m3_funcs_opt));
    assert(forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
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
        }));
    assert(spec_symbolic_sim_returned(
        bundle.funcs@, m3_funcs_opt, fn_idx,
        code, code_base, rps, ext_tape, env, param_env1, param_env2,
        spec_eff_m3_untouched(m3_func_opt, b_idx),
        s1, s2, fuel, m, use_alt, exit_env, policy.diverging_root,
    ));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_block_prefix_cfi_step(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env: PubEnv,
    param_env1: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    nh: nat,
    m: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        policy.check_cfi_and_stack,
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        nh == bundle.funcs@[fn_idx].blocks@[b_idx].inst_hints@.len(),
        m == nh + 1,
        env.vars.len() >= (bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, env),
        spec_all_constraints_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].blocks@[b_idx].assumptions@.subrange(0, bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_assumptions as int),
            env,
        ),
        spec_regions_env_valid(bundle.funcs@[fn_idx].blocks@[b_idx].nodes@, bundle.funcs@[fn_idx].regions@, rdata_base, rdata, env),
        rel_matches(
            spec_eff_m3_block_entry_rel(bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env),
            param_env1, s1,
        ),
        spec_region_invs_hold(bundle.funcs@[fn_idx].blocks@[b_idx].nodes@, bundle.funcs@[fn_idx].regions@, bundle.funcs@[fn_idx].region_invs@, env, s1),
        spec_m2_block_safety(bundle, fn_idx, b_idx, code, code_base, rdata_base, rdata),
        spec_m2_stack_floor(layout_opt.unwrap().stack_top)
            <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env),
        (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env) as int)
            + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, env) as int)
            <= (layout_opt.unwrap().stack_top as int),
        forall|t: nat| t <= m ==> #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some(),
    ensures
        ({
            let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
            tr1_m.obs.len() == m
                && tr1_m.obs[(m - 1) as int].next_rip == tr1_m.final_state.rip
                && (forall|t: int| 0 <= t < tr1_m.obs.len() ==> (
                spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] tr1_m.obs[t]).rip)
                && !spec_inst_is_indirect_branch(code, code_base, tr1_m.obs[t].rip)
                && (t < tr1_m.obs.len() - 1 ==> spec_cert_listed_inst_boundary(bundle, code, code_base, tr1_m.obs[t].next_rip))
            ))
        }),
{
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, b_idx);
    let func = bundle.funcs@[fn_idx];
    let block = func.blocks@[b_idx];
    assert(rps =~= Seq::<ReleasePointSpec>::empty());
    lemma_stack_region_nodes_agree(func, block, rdata_base, rdata, env, env);
    lemma_block_prefix_cfi(bundle, fn_idx, b_idx, code, code_base, rdata_base, rdata, env, param_env1, ext_tape, s1, nh);
    lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, nh);
    let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
    lemma_block_idx_listed(bundle, fn_idx, b_idx, code, code_base, rdata_base, rdata, nh, tr1_nh.final_state.rip);
    assert forall|t: int| 0 <= t < tr1_m.obs.len() implies (
        spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] tr1_m.obs[t]).rip)
        && !spec_inst_is_indirect_branch(code, code_base, tr1_m.obs[t].rip)
        && (t < tr1_m.obs.len() - 1 ==> spec_cert_listed_inst_boundary(bundle, code, code_base, tr1_m.obs[t].next_rip))
    ) by {
        if t < nh {
            assert(tr1_m.obs[t] == tr1_nh.obs[t]);
        } else {
            assert(tr1_m.obs[t].rip == tr1_nh.final_state.rip);
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_block_edge_exhausted(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    next_b: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env: PubEnv,
    next_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= next_b < bundle.funcs@[fn_idx].blocks@.len(),
        m >= 1,
        next_env.vars.len() >= (bundle.funcs@[fn_idx].blocks@[next_b].num_entry_vars as nat),
        spec_env_agrees_func_prefix(bundle.funcs@[fn_idx].num_func_vars as nat, next_env, env),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, next_env),
        spec_all_constraints_hold(
            bundle.funcs@[fn_idx].blocks@[next_b].nodes@,
            bundle.funcs@[fn_idx].blocks@[next_b].assumptions@.subrange(0, bundle.funcs@[fn_idx].blocks@[next_b].num_entry_assumptions as int),
            next_env,
        ),
        spec_regions_env_valid(bundle.funcs@[fn_idx].blocks@[next_b].nodes@, bundle.funcs@[fn_idx].regions@, rdata_base, rdata, next_env),
        forall|t: nat| t <= m ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ),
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
        ({
            let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
            let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
            let s1_m = tr1_m.final_state;
            let s2_m = tr2_m.final_state;
            tr1_m.released == tr2_m.released
                && tr1_m.obs == tr2_m.obs
                && tr1_m.final_state.rip == tr2_m.final_state.rip
                && rel_matches(
                    spec_eff_m3_block_entry_rel(bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), next_b, next_env),
                    param_env1, s1_m,
                )
                && rel_matches(
                    spec_eff_m3_block_entry_rel(bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), next_b, next_env),
                    param_env2, s2_m,
                )
                && spec_region_invs_hold(bundle.funcs@[fn_idx].blocks@[next_b].nodes@, bundle.funcs@[fn_idx].regions@, bundle.funcs@[fn_idx].region_invs@, next_env, s1_m)
                && spec_region_invs_hold(bundle.funcs@[fn_idx].blocks@[next_b].nodes@, bundle.funcs@[fn_idx].regions@, bundle.funcs@[fn_idx].region_invs@, next_env, s2_m)
                && spec_expected_irq_matches(bundle.funcs@[fn_idx], s1_m)
                && spec_expected_irq_matches(bundle.funcs@[fn_idx], s2_m)
                && spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], next_env, s1_m)
                && spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], next_env, s2_m)
        }),
        policy.single_trace ==> s1 == s2 && param_env1 == param_env2,
        policy.check_cfi_and_stack ==> (
            spec_m2_stack_floor(layout_opt.unwrap().stack_top)
                <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env)
            && (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, env) as int)
                <= (layout_opt.unwrap().stack_top as int)
            && spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs)
        ),
    ensures
        spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, m),
{
    let func = bundle.funcs@[fn_idx];
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let s1_m = tr1_m.final_state;
    let s2_m = tr2_m.final_state;
    let tape_m = spec_ext_drop(ext_tape, m);
    if policy.single_trace {
        assert(s1_m == s2_m);
    }
    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, next_b);
    if !policy.diverging_root {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, 1).is_some());
    }
    if policy.check_cfi_and_stack {
        lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, (m - 1) as nat);
        lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, env, next_env);
        lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, next_env, next_env);
        lemma_block_idx_listed(bundle, fn_idx, next_b, code, code_base, rdata_base, rdata, 0, s1_m.rip);
        lemma_block_prefix_cfi(bundle, fn_idx, next_b, code, code_base, rdata_base, rdata, next_env, param_env1, tape_m, s1_m, 0);
    }
    assert(spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, m));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
#[allow(clippy::too_many_arguments)]
pub proof fn lemma_symbolic_sim_block(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        env.vars.len() >= (bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, env),
        spec_all_constraints_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].blocks@[b_idx].assumptions@.subrange(
                0,
                bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_assumptions as int,
            ),
            env,
        ),
        spec_regions_env_valid(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].regions@,
            rdata_base,
            rdata,
            env,
        ),
        rel_matches(
            spec_eff_m3_block_entry_rel(bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env),
            param_env1,
            s1,
        ),
        rel_matches(
            spec_eff_m3_block_entry_rel(bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env),
            param_env2,
            s2,
        ),
        spec_region_invs_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].regions@,
            bundle.funcs@[fn_idx].region_invs@,
            env,
            s1,
        ),
        spec_region_invs_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].regions@,
            bundle.funcs@[fn_idx].region_invs@,
            env,
            s2,
        ),
        spec_expected_irq_matches(bundle.funcs@[fn_idx], s1),
        spec_expected_irq_matches(bundle.funcs@[fn_idx], s2),
        spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], env, s1),
        spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], env, s2),
        policy.single_trace ==> s1 == s2 && param_env1 == param_env2,
        policy.check_cfi_and_stack ==> (
            spec_m2_stack_floor(layout_opt.unwrap().stack_top)
                <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env)
            && (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, env) as int)
                <= (layout_opt.unwrap().stack_top as int)
        ),
    ensures
spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, fuel)
        || spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1, s2, fuel)
        || (exists|used_steps: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx,
                code, code_base, rps, ext_tape, env, param_env1, param_env2,
                spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx),
                s1, s2, fuel, used_steps, use_alt, exit_env, policy.diverging_root,
            )
            && (policy.check_cfi_and_stack ==>
                spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, used_steps).unwrap().obs))),
    decreases fuel, 1nat,
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let func = bundle.funcs@[fn_idx];
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len();
    let m: nat = (nh + 1) as nat;

    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, b_idx);

    if policy.check_cfi_and_stack {
        assert(!policy.allow_releases && bundle.m3_funcs.is_none() && rps =~= Seq::<ReleasePointSpec>::empty());
        lemma_stack_region_nodes_agree(func, block, rdata_base, rdata, env, env);
        assert(spec_m2_block_safety(bundle, fn_idx, b_idx, code, code_base, rdata_base, rdata));
    }

    if fuel < m {
        assert forall|t: nat| t <= fuel implies (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ) by {
            assert(t <= m);
        };
        if !policy.diverging_root {
            lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, fuel);
        }
        if policy.check_cfi_and_stack {
            let st = layout_opt.unwrap().stack_top;
            lemma_block_prefix_cfi(bundle, fn_idx, b_idx, code, code_base, rdata_base, rdata, env, param_env1, ext_tape, s1, fuel);
        }
        assert(spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, fuel));
        return;
    }

    let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m);
    let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m);
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    if tr1_m.released != tr2_m.released {
        assert forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            #![trigger tr1_m.released.add(suf1), tr2_m.released.add(suf2)]
            tr1_m.released.add(suf1) != tr2_m.released.add(suf2)
        by {};
        assert(
            m <= fuel
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some()
            && (forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger tr1_m.released.add(suf1), tr2_m.released.add(suf2)]
                tr1_m.released.add(suf1) != tr2_m.released.add(suf2))
        );
        assert(spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1, s2, fuel));
        return;
    }

    assert(tr1_m.released.add(Seq::<ReleasedValue>::empty()) == tr2_m.released.add(Seq::<ReleasedValue>::empty()));
    assert(tr1_m.obs == tr2_m.obs && tr1_m.final_state.rip == tr2_m.final_state.rip);
    let s1_m = tr1_m.final_state;
    let s2_m = tr2_m.final_state;
    let tape_m = spec_ext_drop(ext_tape, m);

    if policy.check_cfi_and_stack {
        lemma_symbolic_sim_block_prefix_cfi_step(
            bundle, layout_opt, fn_idx, b_idx, code, code_base, rps, rdata_base, rdata,
            sentinel_rip, policy, env, param_env1, ext_tape, s1, nh, m,
        );
    }

    match block.term {
        BlockTermCert::Ud2Unreachable(_) => {
            assert(false);
        }
        BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_) => {
            lemma_symbolic_sim_block_ret(
                bundle, layout_opt, fn_idx, b_idx, code, code_base, rps, rdata_base, rdata,
                sentinel_rip, policy, env, param_env1, param_env2, ext_tape, s1, s2, fuel, m,
            );
        }
        BlockTermCert::Jmp { .. }
        | BlockTermCert::Jcc { .. }
        | BlockTermCert::Rep(_)
        | BlockTermCert::Fallthrough { .. } => {
            let (next_b, next_env) = choose|next_b: int, next_env: PubEnv|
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
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m,
                )
                && #[trigger] rel_matches(
                    spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                    param_env1, s1_m,
                )
                && rel_matches(
                    spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                    param_env2, s2_m,
                )
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                && spec_expected_irq_matches(func, s1_m)
                && spec_expected_irq_matches(func, s2_m)
                && spec_isr_frame_inv_holds(func, next_env, s1_m)
                && spec_isr_frame_inv_holds(func, next_env, s2_m);
            if policy.check_cfi_and_stack {
                lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, next_b);
                lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, env, next_env);
        lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, next_env, next_env);
                lemma_block_idx_listed(bundle, fn_idx, next_b, code, code_base, rdata_base, rdata, 0, s1_m.rip);
            }
            if fuel == m {
                lemma_symbolic_sim_block_edge_exhausted(
                    bundle, layout_opt, fn_idx, next_b, code, code_base, rps, rdata_base, rdata,
                    sentinel_rip, policy, env, next_env, param_env1, param_env2, ext_tape, s1, s2, m,
                );
                return;
            }
            let rem = (fuel - m) as nat;
            lemma_symbolic_sim_block(
                bundle, layout_opt, fn_idx, next_b, code, code_base, rps, rdata_base, rdata, sentinel_rip, policy,
                next_env, param_env1, param_env2, tape_m, s1_m, s2_m, rem,
            );
            if policy.check_cfi_and_stack {
                assert(spec_m2_obs_cfi_full(bundle, code, code_base, tr1_m.obs));
            }
            lemma_symbolic_sim_edge_tail(
                bundle, layout_opt, fn_idx, b_idx, next_b, code, code_base, rps, rdata_base, rdata,
                policy, env, next_env, param_env1, param_env2, ext_tape, s1, s2, m, fuel,
            );
        }
        BlockTermCert::Call(_) => {
            lemma_symbolic_sim_call_branch(
                bundle, layout_opt, fn_idx, b_idx, code, code_base, rps, rdata_base, rdata, sentinel_rip, policy,
                env, param_env1, param_env2, ext_tape, s1, s2, fuel,
            );
        }
        BlockTermCert::Hlt(_) => {
            if exists|next_b: int, next_env: PubEnv|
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
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m,
                )
                && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_m)
                && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_m)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                && spec_expected_irq_matches(func, s1_m)
                && spec_expected_irq_matches(func, s2_m)
                && spec_isr_frame_inv_holds(func, next_env, s1_m)
                && spec_isr_frame_inv_holds(func, next_env, s2_m)
            {
                let (next_b, next_env) = choose|next_b: int, next_env: PubEnv|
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
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1, s1_m,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2, s2_m,
                    )
                    && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_m)
                    && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                    && spec_expected_irq_matches(func, s1_m)
                    && spec_expected_irq_matches(func, s2_m)
                    && spec_isr_frame_inv_holds(func, next_env, s1_m)
                    && spec_isr_frame_inv_holds(func, next_env, s2_m);
                if policy.check_cfi_and_stack {
                    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, next_b);
                    lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, env, next_env);
        lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, next_env, next_env);
                    lemma_block_idx_listed(bundle, fn_idx, next_b, code, code_base, rdata_base, rdata, 0, s1_m.rip);
                }
                if fuel == m {
                    lemma_symbolic_sim_block_edge_exhausted(
                        bundle, layout_opt, fn_idx, next_b, code, code_base, rps, rdata_base, rdata,
                        sentinel_rip, policy, env, next_env, param_env1, param_env2, ext_tape, s1, s2, m,
                    );
                    return;
                }
                let rem = (fuel - m) as nat;
                lemma_symbolic_sim_block(
                    bundle, layout_opt, fn_idx, next_b, code, code_base, rps, rdata_base, rdata, sentinel_rip, policy,
                    next_env, param_env1, param_env2, tape_m, s1_m, s2_m, rem,
                );
                if policy.check_cfi_and_stack {
                    assert(spec_m2_obs_cfi_full(bundle, code, code_base, tr1_m.obs));
                }
                lemma_symbolic_sim_edge_tail(
                bundle, layout_opt, fn_idx, b_idx, next_b, code, code_base, rps, rdata_base, rdata,
                policy, env, next_env, param_env1, param_env2, ext_tape, s1, s2, m, fuel,
            );
            } else {
                lemma_symbolic_sim_call_branch(
                    bundle, layout_opt, fn_idx, b_idx, code, code_base, rps, rdata_base, rdata, sentinel_rip, policy,
                    env, param_env1, param_env2, ext_tape, s1, s2, fuel,
                );
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_merge_callee(
    bundle: CertBundle<'_>,
    fn_idx: int,
    cidx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    env_cal: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    pre_call_untouched: u64,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
    rem_cal: nat,
    k_cal: nat,
    use_alt_cal: bool,
    exit_cal_env: PubEnv,
    diverging_root: bool,
)
    requires
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= cidx < bundle.funcs@.len(),
        bundle.funcs@[cidx].blocks@.len() >= 1,
        spec_m3_funcs_opt_len_eq(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs)),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, m),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().released,
        ({
            let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
            let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
            let m3_callee_opt = spec_m3_opt_at(m3_funcs_opt, cidx);
            let func = bundle.funcs@[fn_idx];
            let callee = bundle.funcs@[cidx];
            let s1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state;
            let s2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state;
            let tape_m = spec_ext_drop(ext_tape, m);
            let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee_opt, 0, env_cal);
            let s1_cal_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s1_m
            };
            let s2_cal_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s2_m
            };
            spec_m3_call_witness_valid(
                func, m3_func_opt, callee, m3_callee_opt, rdata_base, rdata,
                env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_cal,
            )
            && spec_symbolic_sim_returned(
                bundle.funcs@, m3_funcs_opt, cidx,
                code, code_base, rps, tape_m, env_cal, spec_callee_param_env(callee, s1_m), spec_callee_param_env(callee, s2_m),
                spec_eff_m3_untouched(m3_callee_opt, 0),
                s1_cal_in, s2_cal_in, rem_cal, k_cal, use_alt_cal, exit_cal_env, diverging_root,
            )
        }),
    ensures
        ({
            let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
            let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
            let m3_callee_opt = spec_m3_opt_at(m3_funcs_opt, cidx);
            let func = bundle.funcs@[fn_idx];
            let callee = bundle.funcs@[cidx];
            let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
            let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
            let s1_m = tr1_m.final_state;
            let s2_m = tr2_m.final_state;
            let tape_m = spec_ext_drop(ext_tape, m);
            let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee_opt, 0, env_cal);
            let s1_cal_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s1_m
            };
            let s2_cal_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s2_m
            };
            let mk = m + k_cal;
            spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, k_cal).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, k_cal).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).is_some()
            && ({
                let tr1_cal = spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, k_cal).unwrap();
                let tr2_cal = spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, k_cal).unwrap();
                let tr1_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap();
                let tr2_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).unwrap();
                let s1_cal_ret = tr1_cal.final_state;
                let s2_cal_ret = tr2_cal.final_state;
                let s1_res = SpecConcreteState { mem_readable: s1_m.mem_readable, mem_writable: s1_m.mem_writable, mem_sink: s1_m.mem_sink, ..s1_cal_ret };
                let s2_res = SpecConcreteState { mem_readable: s2_m.mem_readable, mem_writable: s2_m.mem_writable, mem_sink: s2_m.mem_sink, ..s2_cal_ret };
                spec_m3_call_return_continues(
                    func, m3_func_opt, rdata_base, rdata, env, param_env1, param_env2,
                    pre_call_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
                )
                && spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, mk)
                && tr1_mk.final_state == s1_res
                && tr2_mk.final_state == s2_res
                && tr1_mk.obs == tr1_m.obs.add(tr1_cal.obs)
                && tr2_mk.obs == tr2_m.obs.add(tr2_cal.obs)
                && tr1_mk.released == tr2_mk.released
            })
        }),
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let m3_callee_opt = spec_m3_opt_at(m3_funcs_opt, cidx);
    let func = bundle.funcs@[fn_idx];
    let callee = bundle.funcs@[cidx];
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let s1_m = tr1_m.final_state;
    let s2_m = tr2_m.final_state;
    let tape_m = spec_ext_drop(ext_tape, m);
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee_opt, 0, env_cal);
    let s1_cal_in = SpecConcreteState {
        mem_readable: rel_cal_in.mem_readable,
        mem_writable: rel_cal_in.mem_writable,
        mem_sink: rel_cal_in.mem_sink,
        ..s1_m
    };
    let s2_cal_in = SpecConcreteState {
        mem_readable: rel_cal_in.mem_readable,
        mem_writable: rel_cal_in.mem_writable,
        mem_sink: rel_cal_in.mem_sink,
        ..s2_m
    };
    assert forall|t: nat| t <= k_cal implies (
        #[trigger] spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, t).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, t).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, t).unwrap().obs
            == spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, t).unwrap().obs
        && spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, t).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, t).unwrap().released
        && spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, t).unwrap().final_state.rip
            == spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, t).unwrap().final_state.rip
        && spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, t).unwrap().obs
            == spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, t).unwrap().obs
        && spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, t).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, t).unwrap().released
        && spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, t).unwrap().final_state.rip
            == spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, t).unwrap().final_state.rip
    ) by {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, t).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, t).is_some());
        lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s1_cal_in, s1_m, t);
        lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s2_cal_in, s2_m, t);
    };
    assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, k_cal).is_some());
    assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, k_cal).is_some());
    lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s1_cal_in, s1_m, k_cal);
    lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s2_cal_in, s2_m, k_cal);
    let tr1_cal = spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, k_cal).unwrap();
    let tr2_cal = spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, k_cal).unwrap();
    let s1_cal_ret = tr1_cal.final_state;
    let s2_cal_ret = tr2_cal.final_state;
    if s1_m == s2_m { assert(s1_cal_in == s2_cal_in); }
    assert(spec_m3_call_return_continues(
        func, m3_func_opt, rdata_base, rdata, env, param_env1, param_env2,
        pre_call_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
    ));

    let mk = m + k_cal;
    assert forall|t: nat| t <= mk implies (
        #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
        && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
    ) by {
        if t > m {
            let rem_t = (t - m) as nat;
            assert(rem_t <= k_cal);
            assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, rem_t).is_some());
            assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, rem_t).is_some());
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, rem_t);
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, rem_t);
        }
    };
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, k_cal);
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, k_cal);
    assert(spec_m3_sim_exhausted(code, code_base, rps, tape_m, s1_m, s2_m, k_cal)) by {
        assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            #![trigger
                spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, t).unwrap().released.add(suf1),
                spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, t).unwrap().released.add(suf2)
            ]
            t <= k_cal
                && spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, t).unwrap().released.add(suf1)
                    == spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, t).unwrap().released.add(suf2)
            implies ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, t).unwrap();
                tr1.released == tr2.released
                    && suf1 == suf2
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            })
        by {
            assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, t).is_some());
            assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, t).is_some());
            lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s1_cal_in, s1_m, t);
            lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s2_cal_in, s2_m, t);
            assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, t).unwrap().released.add(suf1)
                == spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, t).unwrap().released.add(suf2));
        };
    };
    lemma_m3_sim_exhausted_prepend(code, code_base, rps, ext_tape, s1, s2, m, mk);
    let tr1_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap();
    let tr2_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).unwrap();
    assert(tr1_mk.released =~= tr1_m.released.add(tr1_cal.released));
    assert(tr2_mk.released =~= tr2_m.released.add(tr2_cal.released));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_after_ret(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    next_b: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    policy: SymbolicPolicy,
    env: PubEnv,
    next_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    pre_call_untouched: u64,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
    mk: nat,
    fuel: nat,
)
    requires
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        0 <= next_b < bundle.funcs@[fn_idx].blocks@.len(),
        spec_m3_funcs_opt_len_eq(bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs)),
        spec_func_wf(bundle.funcs@[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(bundle.funcs@[fn_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx)),
        m <= mk,
        mk < fuel,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).is_some(),
        spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, mk),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).unwrap().released,
        spec_env_agrees_func_prefix(bundle.funcs@[fn_idx].num_func_vars as nat, next_env, env),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, next_env),
        ({
            let m3_func_opt = spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx);
            let func = bundle.funcs@[fn_idx];
            let block = func.blocks@[b_idx];
            let s1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state;
            let s2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state;
            let tr1_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap();
            let tr2_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).unwrap();
            let s1_res = tr1_mk.final_state;
            let s2_res = tr2_mk.final_state;
            let tape_mk = spec_ext_drop(ext_tape, mk);
            let rem_after = (fuel - mk) as nat;
            spec_mask_subset(pre_call_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx))
            && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), pre_call_untouched)
            && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s1, s1_m)
            && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s2, s2_m)
            && spec_untouched_mem_holds(
                func.blocks@[next_b].nodes@, func.regions@,
                spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1_m, s1_res,
            )
            && spec_untouched_mem_holds(
                func.blocks@[next_b].nodes@, func.regions@,
                spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2_m, s2_res,
            )
            && (policy.check_cfi_and_stack ==> (
                (forall|t: int| 0 <= t < tr1_mk.obs.len() ==> (
                    spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] tr1_mk.obs[t]).rip)
                    && spec_cert_listed_inst_boundary(bundle, code, code_base, tr1_mk.obs[t].next_rip)
                    && !spec_inst_is_indirect_branch(code, code_base, tr1_mk.obs[t].rip)
                ))
                && tr1_mk.obs.len() == mk
            ))
            && (spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, tape_mk, policy, s1_res, s2_res, rem_after)
                || spec_m3_sim_diverged(code, code_base, rps, tape_mk, s1_res, s2_res, rem_after)
                || (exists|k2: nat, use_alt: bool, exit_env: PubEnv|
                    #[trigger] spec_symbolic_sim_returned(
                        bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx,
                        code, code_base, rps, tape_mk, next_env, param_env1, param_env2,
                        spec_eff_m3_untouched(m3_func_opt, next_b),
                        s1_res, s2_res, rem_after, k2, use_alt, exit_env, policy.diverging_root,
                    )
                    && (policy.check_cfi_and_stack ==>
                        spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, tape_mk, s1_res, k2).unwrap().obs))))
        }),
    ensures
        spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, fuel)
        || spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1, s2, fuel)
        || (exists|used_steps: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx,
                code, code_base, rps, ext_tape, env, param_env1, param_env2,
                spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx),
                s1, s2, fuel, used_steps, use_alt, exit_env, policy.diverging_root,
            )
            && (policy.check_cfi_and_stack ==>
                spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, used_steps).unwrap().obs))),
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let func = bundle.funcs@[fn_idx];
    let block = func.blocks@[b_idx];
    let s1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state;
    let s2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state;
    let tr1_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap();
    let tr2_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).unwrap();
    let s1_res = tr1_mk.final_state;
    let s2_res = tr2_mk.final_state;
    let tape_mk = spec_ext_drop(ext_tape, mk);
    let rem_after = (fuel - mk) as nat;
    if spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, tape_mk, policy, s1_res, s2_res, rem_after) {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_mk, s1_res, rem_after).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_mk, s2_res, rem_after).is_some());
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, mk, rem_after);
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, mk, rem_after);
        lemma_m3_sim_exhausted_prepend(code, code_base, rps, ext_tape, s1, s2, mk, fuel);
        let tr1_f = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
        let tr1_2 = spec_exec_concrete_steps(code, code_base, rps, tape_mk, s1_res, rem_after).unwrap();
        assert(tr1_f.final_state == tr1_2.final_state);
        if policy.check_cfi_and_stack {
            lemma_concat_m2_obs_cfi_full(bundle, code, code_base, tr1_mk.obs, tr1_2.obs, tr1_f.obs);
            assert(tr1_f.obs.len() == tr1_mk.obs.len() + tr1_2.obs.len());
            assert(tr1_f.obs.len() == fuel);
        }
    } else if spec_m3_sim_diverged(code, code_base, rps, tape_mk, s1_res, s2_res, rem_after) {
        lemma_m3_sim_diverged_prepend(code, code_base, rps, ext_tape, s1, s2, mk, fuel);
    } else {
        let (k2, use_alt, exit_env) = choose|k2: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, m3_funcs_opt, fn_idx,
                code, code_base, rps, tape_mk, next_env, param_env1, param_env2,
                spec_eff_m3_untouched(m3_func_opt, next_b),
                s1_res, s2_res, rem_after, k2, use_alt, exit_env, policy.diverging_root,
            )
            && (policy.check_cfi_and_stack ==>
                spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, tape_mk, s1_res, k2).unwrap().obs));
        let next_u = spec_eff_m3_untouched(m3_func_opt, next_b);
        lemma_mask_subset_trans(next_u, pre_call_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx));
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let next_block = func.blocks@[next_b];
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, func.func_nodes@.len() as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, next_block.nodes@.len() as int);
        assert(func.func_nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
        assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
        assert(next_block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
        assert forall|a: u64|
            #[trigger] spec_addr_in_region_mask(func.func_nodes@, func.regions@, next_u, next_env, a)
        implies s1_res.mem[a] == s1.mem[a] && s2_res.mem[a] == s2.mem[a] by {
            lemma_all_u64_contains(a);
            lemma_untouched_mask_prefix_env_eq(
                entry_fn, func.num_func_vars as nat, func.func_nodes@, next_block.nodes@, func.regions@, next_u, next_env, next_env, a,
            );
            lemma_untouched_mask_prefix_env_eq(
                entry_fn, func.num_func_vars as nat, func.func_nodes@, block.nodes@, func.regions@, next_u, next_env, env, a,
            );
            lemma_untouched_mem_holds_subset(block.nodes@, func.regions@, next_u, pre_call_untouched, env, s1, s1_m);
            lemma_untouched_mem_holds_subset(block.nodes@, func.regions@, next_u, pre_call_untouched, env, s2, s2_m);
        };
        lemma_symbolic_sim_returned_prepend(
            bundle.funcs@, m3_funcs_opt, fn_idx, rdata_base, rdata,
            code, code_base, rps, ext_tape, env, next_env, param_env1, param_env2,
            spec_eff_m3_untouched(m3_func_opt, b_idx), next_u,
            s1, s2, mk, fuel, k2, use_alt, exit_env, policy.diverging_root,
        );
        if policy.check_cfi_and_stack {
            lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, mk, k2);
            let tr1_tot = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk + k2).unwrap();
            let tr1_r = spec_exec_concrete_steps(code, code_base, rps, tape_mk, s1_res, k2).unwrap();
            lemma_concat_m2_obs_cfi_ret(bundle, code, code_base, tr1_mk.obs, tr1_r.obs, tr1_tot.obs);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_m2_entry(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    cidx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env: PubEnv,
    env_cal: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    pre_call_untouched: u64,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
)
    requires
        policy.check_cfi_and_stack,
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        fn_idx < cidx,
        cidx < bundle.funcs@.len(),
        m == (bundle.funcs@[fn_idx].blocks@[b_idx].inst_hints@.len() + 1) as nat,
        bundle.funcs@[fn_idx].isr_frame_region.is_none(),
        match bundle.funcs@[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Call(cc) => cidx == cc.callee_idx as int,
            BlockTermCert::Hlt(_) => true,
            _ => false,
        },
        spec_m2_stack_floor(layout_opt.unwrap().stack_top)
            <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env),
        (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env) as int)
            + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, env) as int)
            <= (layout_opt.unwrap().stack_top as int),
        s1.regs.len() == 128,
        env.vars.len() >= (bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, env),
        spec_all_constraints_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].blocks@[b_idx].assumptions@.subrange(0, bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_assumptions as int),
            env,
        ),
        spec_regions_env_valid(bundle.funcs@[fn_idx].blocks@[b_idx].nodes@, bundle.funcs@[fn_idx].regions@, rdata_base, rdata, env),
        rel_matches(
            spec_eff_m3_block_entry_rel(
                bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx],
                spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env,
            ),
            param_env1, s1,
        ),
        spec_region_invs_hold(bundle.funcs@[fn_idx].blocks@[b_idx].nodes@, bundle.funcs@[fn_idx].regions@, bundle.funcs@[fn_idx].region_invs@, env, s1),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        spec_m2_obs_cfi_ret(
            bundle, code, code_base,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs,
        ),
        ({
            let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
            let s1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state;
            let s2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state;
            spec_m3_call_witness_valid(
                bundle.funcs@[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx),
                bundle.funcs@[cidx], spec_m3_opt_at(m3_funcs_opt, cidx),
                rdata_base, rdata, env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_cal,
            )
        }),
    ensures
        ({
            let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
            let callee = bundle.funcs@[cidx];
            let m3_callee_opt = spec_m3_opt_at(m3_funcs_opt, cidx);
            let s1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state;
            let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee_opt, 0, env_cal);
            let s1_cal_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s1_m
            };
            let st = layout_opt.unwrap().stack_top;
            spec_m2_stack_floor(st)
                <= spec_eval_node(callee.func_nodes@, callee.regions@[0].base_node as nat, env_cal)
            && (spec_eval_node(callee.func_nodes@, callee.regions@[0].base_node as nat, env_cal) as int)
                + (spec_eval_node(callee.func_nodes@, callee.regions@[0].len_node as nat, env_cal) as int)
                <= (st as int)
            && spec_m2_obs_cfi_full(
                bundle, code, code_base,
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs,
            )
            && spec_m2_stack_floor(st) <= spec_read_reg_concrete(s1_cal_in.regs, 4u8, Width::W64, true)
            && spec_read_reg_concrete(s1_cal_in.regs, 4u8, Width::W64, true) <= st
        }),
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let func = bundle.funcs@[fn_idx];
    let block = func.blocks@[b_idx];
    let callee = bundle.funcs@[cidx];
    let m3_callee_opt = spec_m3_opt_at(m3_funcs_opt, cidx);
    let nh: nat = block.inst_hints@.len();
    let s1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state;
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee_opt, 0, env_cal);
    let s1_cal_in = SpecConcreteState {
        mem_readable: rel_cal_in.mem_readable,
        mem_writable: rel_cal_in.mem_writable,
        mem_sink: rel_cal_in.mem_sink,
        ..s1_m
    };
    lemma_bundle_call_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, b_idx, cidx);
    let st = layout_opt.unwrap().stack_top;
    assert(s1_m.rip == callee.blocks@[0].entry_core.rip);
    lemma_block_idx_listed(bundle, cidx, 0, code, code_base, rdata_base, rdata, 0, s1_m.rip);
    lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, nh);
    let tr1_m_obs = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs;
    assert forall|t: int| 0 <= t < tr1_m_obs.len() implies (
        spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] tr1_m_obs[t]).rip)
        && spec_cert_listed_inst_boundary(bundle, code, code_base, tr1_m_obs[t].next_rip)
        && !spec_inst_is_indirect_branch(code, code_base, tr1_m_obs[t].rip)
    ) by {
        if t == tr1_m_obs.len() - 1 {
            assert(tr1_m_obs[t].next_rip == s1_m.rip);
        }
    };
    lemma_stack_region_nodes_agree(callee, callee.blocks@[0], rdata_base, rdata, env_cal, env_cal);
    if matches!(block.term, BlockTermCert::Hlt(_)) {
        lemma_stack_region_nodes_agree(func, block, rdata_base, rdata, env, env);
        assert(spec_m2_func_stack_ok(func, st));
        lemma_exec_steps_snoc(code, code_base, rps, ext_tape, s1, nh);
        lemma_exec_steps_mem_perms(code, code_base, rps, ext_tape, s1, nh);
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let ext_t = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let s1_dma = spec_apply_dma(tr1_nh.final_state, ext_t.dma_writes);
        assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, nh).is_some());
        assert(s1_dma.rip == tr1_nh.final_state.rip);
        assert(s1_dma.regs == tr1_nh.final_state.regs);
        let sb = spec_eval_node(func.func_nodes@, func.regions@[0].base_node as nat, env);
        let sl = spec_eval_node(func.func_nodes@, func.regions@[0].len_node as nat, env);
        assert(spec_m2_non_isr_stack_floor(st) <= sb && (sb as int) + (sl as int) <= (st as int));
        assert(spec_block_inst_rip(code, code_base, block.entry_core.rip, nh) == Some(tr1_nh.final_state.rip));
        let (inst_nh, len_nh) = spec_fetch_decode(code, code_base, s1_dma.rip).unwrap();
        assert(inst_nh == X86Inst::Hlt);
        lemma_hlt_step_rsp_bound(len_nh, ext_t, s1_dma, st);
        assert(eval_inst_ext_spec(X86Inst::Hlt, len_nh, ext_t, s1_dma).unwrap().0 == s1_m);
        assert(s1_cal_in.regs == s1_m.regs);
        assert(spec_m2_func_stack_ok(callee, st));
        if callee.isr_frame_region.is_some() {
            let s_scratch = choose|ss: u32| ss <= 8u32 && #[trigger] spec_isr_func_shape_ok(callee, ss);
            reveal(spec_isr_func_shape_ok);
            assert(!callee.uses_simd);
            lemma_with_pub_ranges_empty(callee.blocks@[0].nodes@, callee.regions@, env_cal, spec_block_entry_rel(callee, callee.blocks@[0], env_cal));
            lemma_isr_stack_region_bounds(callee, s_scratch, st, rdata_base, rdata, env_cal, s1_m.regs, s1_cal_in);
        } else {
            let sb_c = spec_eval_node(callee.func_nodes@, callee.regions@[0].base_node as nat, env_cal);
            let sl_c = spec_eval_node(callee.func_nodes@, callee.regions@[0].len_node as nat, env_cal);
            assert(spec_m2_non_isr_stack_floor(st) <= sb_c && (sb_c as int) + (sl_c as int) <= (st as int));
        }
    } else {
        assert(callee.isr_frame_region.is_none());
        assert(spec_m2_func_stack_ok(callee, st));
        let tape_m = spec_ext_drop(ext_tape, m);
        lemma_with_pub_ranges_empty(callee.blocks@[0].nodes@, callee.regions@, env_cal, spec_block_entry_rel(callee, callee.blocks@[0], env_cal));
        assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), tape_m, s1_cal_in, 0).is_some());
        assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), tape_m, s1_cal_in, 0).unwrap().final_state == s1_cal_in);
        let sb_c = spec_eval_node(callee.func_nodes@, callee.regions@[0].base_node as nat, env_cal);
        let sl_c = spec_eval_node(callee.func_nodes@, callee.regions@[0].len_node as nat, env_cal);
        assert(spec_m2_non_isr_stack_floor(st) <= sb_c && (sb_c as int) + (sl_c as int) <= (st as int));
        assert(spec_m2_stack_floor(st) <= spec_read_reg_concrete(s1_cal_in.regs, 4u8, Width::W64, true));
        assert(spec_read_reg_concrete(s1_cal_in.regs, 4u8, Width::W64, true) <= st);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_callee_exhausted(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    policy: SymbolicPolicy,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    s1_cal_in: SpecConcreteState,
    s2_cal_in: SpecConcreteState,
    m: nat,
    fuel: nat,
)
    requires
        m < fuel,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, m),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().released
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().released,
        spec_perm_substate(s1_cal_in, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state),
        spec_perm_substate(s2_cal_in, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state),
        spec_m3_sim_exhausted_full(
            bundle, layout_opt, code, code_base, rps, spec_ext_drop(ext_tape, m), policy,
            s1_cal_in, s2_cal_in, (fuel - m) as nat,
        ),
        policy.check_cfi_and_stack ==> (
            spec_m2_obs_cfi_full(
                bundle, code, code_base,
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs,
            )
        ),
    ensures
        spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, fuel),
{
    let rem_cal: nat = (fuel - m) as nat;
    let tape_m = spec_ext_drop(ext_tape, m);
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let s1_m = tr1_m.final_state;
    let s2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state;
    lemma_m3_perm_substate_sim_exhausted(code, code_base, rps, tape_m, s1_cal_in, s2_cal_in, s1_m, s2_m, rem_cal);
    assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_m, rem_cal).is_some());
    assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_m, rem_cal).is_some());
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, m, rem_cal);
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, m, rem_cal);
    lemma_m3_sim_exhausted_prepend(code, code_base, rps, ext_tape, s1, s2, m, fuel);
    lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s1_cal_in, s1_m, rem_cal);
    let tr1_f = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
    let tr1_c = spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, rem_cal).unwrap();
    assert(tr1_f.final_state.rip == tr1_c.final_state.rip);
    assert(tr1_f.final_state.regs == tr1_c.final_state.regs);
    if policy.check_cfi_and_stack {
        lemma_exec_steps_mem_perms(code, code_base, rps, ext_tape, s1, m);
        lemma_concat_m2_obs_cfi_full(bundle, code, code_base, tr1_m.obs, tr1_c.obs, tr1_f.obs);
        assert(tr1_f.obs.len() == tr1_m.obs.len() + tr1_c.obs.len());
        assert(tr1_f.obs.len() == fuel);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_at_mk(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    next_b: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env: PubEnv,
    next_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    m: nat,
    k_cal: nat,
    s1_cal_in: SpecConcreteState,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        0 <= next_b < bundle.funcs@[fn_idx].blocks@.len(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        k_cal >= 1,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m + k_cal).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, m), s1_cal_in, k_cal).is_some(),
        env.vars.len() >= (bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_vars as nat),
        spec_env_agrees_func_prefix(bundle.funcs@[fn_idx].num_func_vars as nat, next_env, env),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, next_env),
        spec_all_constraints_hold(
            bundle.funcs@[fn_idx].blocks@[next_b].nodes@,
            bundle.funcs@[fn_idx].blocks@[next_b].assumptions@.subrange(0, bundle.funcs@[fn_idx].blocks@[next_b].num_entry_assumptions as int),
            next_env,
        ),
        spec_regions_env_valid(bundle.funcs@[fn_idx].blocks@[next_b].nodes@, bundle.funcs@[fn_idx].regions@, rdata_base, rdata, next_env),
        spec_regions_env_valid(bundle.funcs@[fn_idx].blocks@[b_idx].nodes@, bundle.funcs@[fn_idx].regions@, rdata_base, rdata, env),
        spec_expected_irq_matches(bundle.funcs@[fn_idx], s1),
        spec_expected_irq_matches(bundle.funcs@[fn_idx], s2),
        spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], env, s1),
        spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], env, s2),
        rel_matches(
            spec_eff_m3_block_entry_rel(
                bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx],
                spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env,
            ),
            param_env1, s1,
        ),
        rel_matches(
            spec_eff_m3_block_entry_rel(
                bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx],
                spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env,
            ),
            param_env2, s2,
        ),
        rel_matches(
            spec_eff_m3_block_entry_rel(
                bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[next_b],
                spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), next_b, next_env,
            ),
            param_env1,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().final_state,
        ),
        rel_matches(
            spec_eff_m3_block_entry_rel(
                bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[next_b],
                spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), next_b, next_env,
            ),
            param_env2,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m + k_cal).unwrap().final_state,
        ),
        spec_region_invs_hold(
            bundle.funcs@[fn_idx].blocks@[next_b].nodes@, bundle.funcs@[fn_idx].regions@,
            bundle.funcs@[fn_idx].region_invs@, next_env,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().final_state,
        ),
        policy.check_cfi_and_stack ==> (
            spec_m2_obs_cfi_full(
                bundle, code, code_base,
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs,
            )
            && spec_m2_obs_cfi_ret(
                bundle, code, code_base,
                spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, m), s1_cal_in, k_cal).unwrap().obs,
            )
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().obs
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs.add(
                    spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, m), s1_cal_in, k_cal).unwrap().obs
                )
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().final_state.rip
                == spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, m), s1_cal_in, k_cal).unwrap().final_state.rip
            && spec_m2_stack_floor(layout_opt.unwrap().stack_top)
                <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env)
            && (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, env) as int)
                <= (layout_opt.unwrap().stack_top as int)
        ),
    ensures
        spec_expected_irq_matches(
            bundle.funcs@[fn_idx],
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().final_state,
        ),
        spec_expected_irq_matches(
            bundle.funcs@[fn_idx],
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m + k_cal).unwrap().final_state,
        ),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().obs.len() == m + k_cal,
        spec_isr_frame_inv_holds(
            bundle.funcs@[fn_idx], next_env,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().final_state,
        ),
        spec_isr_frame_inv_holds(
            bundle.funcs@[fn_idx], next_env,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m + k_cal).unwrap().final_state,
        ),
        policy.check_cfi_and_stack ==> (
            spec_m2_obs_cfi_full(
                bundle, code, code_base,
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m + k_cal).unwrap().obs,
            )
            && spec_m2_stack_floor(layout_opt.unwrap().stack_top)
                <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, next_env)
            && (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, next_env) as int)
                + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, next_env) as int)
                <= (layout_opt.unwrap().stack_top as int)
        ),
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let func = bundle.funcs@[fn_idx];
    let block = func.blocks@[b_idx];
    let mk = m + k_cal;
    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, b_idx);
    if policy.check_cfi_and_stack {
        lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, next_b);
        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr1_cal = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, m), s1_cal_in, k_cal).unwrap();
        let tr1_mk = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap();
        lemma_block_idx_listed(bundle, fn_idx, next_b, code, code_base, rdata_base, rdata, 0, tr1_cal.final_state.rip);
        lemma_exec_steps_snoc(code, code_base, rps, spec_ext_drop(ext_tape, m), s1_cal_in, (k_cal - 1) as nat);
        assert forall|t: int| 0 <= t < tr1_cal.obs.len() implies (
            spec_cert_listed_inst_boundary(bundle, code, code_base, (#[trigger] tr1_cal.obs[t]).rip)
            && spec_cert_listed_inst_boundary(bundle, code, code_base, tr1_cal.obs[t].next_rip)
            && !spec_inst_is_indirect_branch(code, code_base, tr1_cal.obs[t].rip)
        ) by {
            if t == tr1_cal.obs.len() - 1 {
                assert(tr1_cal.obs[t].next_rip == tr1_cal.final_state.rip);
            }
        };
        lemma_concat_m2_obs_cfi_full(bundle, code, code_base, tr1_m.obs, tr1_cal.obs, tr1_mk.obs);
        lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, env, next_env);
        lemma_stack_region_nodes_agree(func, func.blocks@[next_b], rdata_base, rdata, next_env, next_env);
    }
    lemma_m3_isr_frame_inv_preserved_steps(
        func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
        env, next_env, param_env1, ext_tape, Seq::empty(), s1, mk,
    );
    lemma_exec_steps_mem_perms(code, code_base, rps, ext_tape, s1, mk);
    lemma_m3_isr_frame_inv_preserved_steps(
        func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
        env, next_env, param_env2, ext_tape, Seq::empty(), s2, mk,
    );
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_fuel_eq_m(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    cidx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env_cal: PubEnv,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    s1_cal_in: SpecConcreteState,
    ext_tape: Seq<ExtStepInput>,
    m: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        0 <= cidx < bundle.funcs@.len(),
        bundle.funcs@[cidx].blocks@.len() >= 1,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some(),
        spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, m),
        spec_perm_substate(s1_cal_in, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state),
        env_cal.vars.len() >= (bundle.funcs@[cidx].blocks@[0].num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env_cal.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[cidx].func_nodes@, bundle.funcs@[cidx].preconditions@, env_cal),
        spec_all_constraints_hold(
            bundle.funcs@[cidx].blocks@[0].nodes@,
            bundle.funcs@[cidx].blocks@[0].assumptions@.subrange(0, bundle.funcs@[cidx].blocks@[0].num_entry_assumptions as int),
            env_cal,
        ),
        spec_regions_env_valid(bundle.funcs@[cidx].blocks@[0].nodes@, bundle.funcs@[cidx].regions@, rdata_base, rdata, env_cal),
        rel_matches(
            spec_eff_m3_block_entry_rel(
                bundle.funcs@[cidx], bundle.funcs@[cidx].blocks@[0],
                spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), cidx), 0, env_cal,
            ),
            spec_callee_param_env(bundle.funcs@[cidx], spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state),
            s1_cal_in,
        ),
        spec_region_invs_hold(bundle.funcs@[cidx].blocks@[0].nodes@, bundle.funcs@[cidx].regions@, bundle.funcs@[cidx].region_invs@, env_cal, s1_cal_in),
        spec_expected_irq_matches(bundle.funcs@[cidx], s1_cal_in),
        spec_isr_frame_inv_holds(bundle.funcs@[cidx], env_cal, s1_cal_in),
        policy.check_cfi_and_stack ==> (
            spec_m2_obs_cfi_full(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs)
            && spec_m2_stack_floor(layout_opt.unwrap().stack_top) <= spec_read_reg_concrete(s1_cal_in.regs, 4u8, Width::W64, true)
            && spec_read_reg_concrete(s1_cal_in.regs, 4u8, Width::W64, true) <= layout_opt.unwrap().stack_top
        ),
    ensures
        spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, m),
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let s1_m = tr1_m.final_state;
    let tape_m = spec_ext_drop(ext_tape, m);
    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, cidx, 0);
    if !policy.diverging_root {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, 1).is_some());
        lemma_exec_steps_perm_frame(code, code_base, rps, tape_m, s1_cal_in, s1_m, 1);
    }
    if policy.check_cfi_and_stack {
        lemma_exec_steps_mem_perms(code, code_base, rps, ext_tape, s1, m);
        assert(tr1_m.obs.len() == m);
        assert(s1_cal_in.regs == s1_m.regs);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_mk_eq_fuel(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    next_b: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    next_env: PubEnv,
    param_env1: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    mk: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= next_b < bundle.funcs@[fn_idx].blocks@.len(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, mk).is_some(),
        spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1, s2, mk),
        next_env.vars.len() >= (bundle.funcs@[fn_idx].blocks@[next_b].num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, next_env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, next_env),
        spec_all_constraints_hold(
            bundle.funcs@[fn_idx].blocks@[next_b].nodes@,
            bundle.funcs@[fn_idx].blocks@[next_b].assumptions@.subrange(0, bundle.funcs@[fn_idx].blocks@[next_b].num_entry_assumptions as int),
            next_env,
        ),
        spec_regions_env_valid(bundle.funcs@[fn_idx].blocks@[next_b].nodes@, bundle.funcs@[fn_idx].regions@, rdata_base, rdata, next_env),
        rel_matches(
            spec_eff_m3_block_entry_rel(
                bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[next_b],
                spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), next_b, next_env,
            ),
            param_env1,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().final_state,
        ),
        spec_region_invs_hold(
            bundle.funcs@[fn_idx].blocks@[next_b].nodes@, bundle.funcs@[fn_idx].regions@,
            bundle.funcs@[fn_idx].region_invs@, next_env,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().final_state,
        ),
        spec_expected_irq_matches(
            bundle.funcs@[fn_idx],
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().final_state,
        ),
        spec_isr_frame_inv_holds(
            bundle.funcs@[fn_idx], next_env,
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().final_state,
        ),
        policy.check_cfi_and_stack ==> (
            spec_m2_obs_cfi_full(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().obs)
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().obs.len() == mk
            && spec_m2_stack_floor(layout_opt.unwrap().stack_top)
                <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, next_env)
            && (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, next_env) as int)
                + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, next_env) as int)
                <= (layout_opt.unwrap().stack_top as int)
        ),
    ensures
        spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, mk),
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let s1_res = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, mk).unwrap().final_state;
    let tape_mk = spec_ext_drop(ext_tape, mk);
    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, next_b);
    if !policy.diverging_root {
        assert(spec_exec_concrete_steps(code, code_base, rps, tape_mk, s1_res, 1).is_some());
    }
    if policy.check_cfi_and_stack {
        let func = bundle.funcs@[fn_idx];
        let nb = func.blocks@[next_b];
        lemma_stack_region_nodes_agree(func, nb, rdata_base, rdata, next_env, next_env);
        lemma_block_prefix_cfi(bundle, fn_idx, next_b, code, code_base, rdata_base, rdata, next_env, param_env1, tape_mk, s1_res, 0);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_symbolic_sim_call_branch(
    bundle: CertBundle<'_>,
    layout_opt: Option<SteadyStateLayout>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    sentinel_rip: u64,
    policy: SymbolicPolicy,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy),
        0 <= fn_idx < bundle.funcs@.len(),
        0 <= b_idx < bundle.funcs@[fn_idx].blocks@.len(),
        fuel >= (bundle.funcs@[fn_idx].blocks@[b_idx].inst_hints@.len() + 1) as nat,
        env.vars.len() >= (bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].preconditions@, env),
        spec_all_constraints_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].blocks@[b_idx].assumptions@.subrange(
                0,
                bundle.funcs@[fn_idx].blocks@[b_idx].num_entry_assumptions as int,
            ),
            env,
        ),
        spec_regions_env_valid(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].regions@,
            rdata_base,
            rdata,
            env,
        ),
        rel_matches(
            spec_eff_m3_block_entry_rel(bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env),
            param_env1,
            s1,
        ),
        rel_matches(
            spec_eff_m3_block_entry_rel(bundle.funcs@[fn_idx], bundle.funcs@[fn_idx].blocks@[b_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx, env),
            param_env2,
            s2,
        ),
        spec_region_invs_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].regions@,
            bundle.funcs@[fn_idx].region_invs@,
            env,
            s1,
        ),
        spec_region_invs_hold(
            bundle.funcs@[fn_idx].blocks@[b_idx].nodes@,
            bundle.funcs@[fn_idx].regions@,
            bundle.funcs@[fn_idx].region_invs@,
            env,
            s2,
        ),
        spec_expected_irq_matches(bundle.funcs@[fn_idx], s1),
        spec_expected_irq_matches(bundle.funcs@[fn_idx], s2),
        spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], env, s1),
        spec_isr_frame_inv_holds(bundle.funcs@[fn_idx], env, s2),
        policy.single_trace ==> s1 == s2 && param_env1 == param_env2,
        policy.check_cfi_and_stack ==> (
            spec_m2_stack_floor(layout_opt.unwrap().stack_top)
                <= spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env)
            && (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(bundle.funcs@[fn_idx].func_nodes@, bundle.funcs@[fn_idx].regions@[0].len_node as nat, env) as int)
                <= (layout_opt.unwrap().stack_top as int)
            && spec_m2_obs_cfi_ret(
                bundle, code, code_base,
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, (bundle.funcs@[fn_idx].blocks@[b_idx].inst_hints@.len() + 1) as nat).unwrap().obs,
            )
        ),
        bundle.funcs@[fn_idx].isr_frame_region.is_none(),
        match bundle.funcs@[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Call(_) | BlockTermCert::Hlt(_) => true,
            _ => false,
        },
        ({
            let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
            let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
            let func = bundle.funcs@[fn_idx];
            let m: nat = (func.blocks@[b_idx].inst_hints@.len() + 1) as nat;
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
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().released
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().released
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().obs
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().obs
            && (exists|cidx: int, pre_call_untouched: u64, env_cal: PubEnv|
                fn_idx < cidx
                && cidx < bundle.funcs@.len()
                && (match func.blocks@[b_idx].term { BlockTermCert::Call(cc) => cidx == cc.callee_idx as int, _ => true })
                && spec_mask_subset(pre_call_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx))
                && spec_untouched_mem_holds(
                    func.blocks@[b_idx].nodes@, func.regions@, pre_call_untouched, env, s1,
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[b_idx].nodes@, func.regions@, pre_call_untouched, env, s2,
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state,
                )
                && #[trigger] spec_m3_call_witness_valid(
                    func, m3_func_opt, bundle.funcs@[cidx], spec_m3_opt_at(m3_funcs_opt, cidx), rdata_base, rdata,
                    env, param_env1, param_env2, pre_call_untouched,
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state,
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state,
                    env_cal,
                ))
        }),
    ensures
spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, ext_tape, policy, s1, s2, fuel)
        || spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1, s2, fuel)
        || (exists|used_steps: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx,
                code, code_base, rps, ext_tape, env, param_env1, param_env2,
                spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(bundle.m3_funcs), fn_idx), b_idx),
                s1, s2, fuel, used_steps, use_alt, exit_env, policy.diverging_root,
            )
            && (policy.check_cfi_and_stack ==>
                spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, used_steps).unwrap().obs))),
    decreases fuel, 0nat,
{
    let m3_funcs_opt = spec_m3_funcs_opt_of_ref(bundle.m3_funcs);
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let func = bundle.funcs@[fn_idx];
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len();
    let m: nat = (nh + 1) as nat;
    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
    let s1_m = tr1_m.final_state;
    let s2_m = tr2_m.final_state;
    let tape_m = spec_ext_drop(ext_tape, m);
    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, b_idx);

    let (cidx, pre_call_untouched, env_cal) = choose|cidx: int, pre_call_untouched: u64, env_cal: PubEnv|
        fn_idx < cidx
        && cidx < bundle.funcs@.len()
        && (match block.term { BlockTermCert::Call(cc) => cidx == cc.callee_idx as int, _ => true })
        && spec_mask_subset(pre_call_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx))
        && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s1, s1_m)
        && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s2, s2_m)
        && #[trigger] spec_m3_call_witness_valid(
            func, m3_func_opt, bundle.funcs@[cidx], spec_m3_opt_at(m3_funcs_opt, cidx), rdata_base, rdata,
            env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_cal,
        );
    let callee = bundle.funcs@[cidx];
    let m3_callee_opt = spec_m3_opt_at(m3_funcs_opt, cidx);
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee_opt, 0, env_cal);
    let s1_cal_in = SpecConcreteState {
        mem_readable: rel_cal_in.mem_readable,
        mem_writable: rel_cal_in.mem_writable,
        mem_sink: rel_cal_in.mem_sink,
        ..s1_m
    };
    let s2_cal_in = SpecConcreteState {
        mem_readable: rel_cal_in.mem_readable,
        mem_writable: rel_cal_in.mem_writable,
        mem_sink: rel_cal_in.mem_sink,
        ..s2_m
    };

    if policy.check_cfi_and_stack {
        lemma_symbolic_sim_call_m2_entry(
            bundle, layout_opt, fn_idx, b_idx, cidx, code, code_base, rps, rdata_base, rdata,
            sentinel_rip, policy, env, env_cal, param_env1, param_env2, pre_call_untouched,
            ext_tape, s1, s2, m,
        );
    }

    if fuel == m {
        lemma_symbolic_sim_call_fuel_eq_m(
            bundle, layout_opt, fn_idx, b_idx, cidx, code, code_base, rps, rdata_base, rdata,
            sentinel_rip, policy, env_cal, s1, s2, s1_cal_in, ext_tape, m,
        );
        return;
    }

    let rem_cal: nat = (fuel - m) as nat;
    lemma_symbolic_sim_block(
        bundle, layout_opt, cidx, 0, code, code_base, rps, rdata_base, rdata, sentinel_rip, policy,
        env_cal, spec_callee_param_env(callee, s1_m), spec_callee_param_env(callee, s2_m), tape_m, s1_cal_in, s2_cal_in, rem_cal,
    );

    if spec_m3_sim_exhausted_full(bundle, layout_opt, code, code_base, rps, tape_m, policy, s1_cal_in, s2_cal_in, rem_cal) {
        lemma_symbolic_sim_call_callee_exhausted(
            bundle, layout_opt, code, code_base, rps, policy, ext_tape,
            s1, s2, s1_cal_in, s2_cal_in, m, fuel,
        );
        return;
    }

    if spec_m3_sim_diverged(code, code_base, rps, tape_m, s1_cal_in, s2_cal_in, rem_cal) {
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some());
        lemma_m3_perm_substate_sim_diverged(code, code_base, rps, tape_m, s1_cal_in, s2_cal_in, s1_m, s2_m, rem_cal);
        lemma_m3_sim_diverged_prepend(code, code_base, rps, ext_tape, s1, s2, m, fuel);
        return;
    }

    let (k_cal, use_alt_cal, exit_cal_env) = choose|k_cal: nat, use_alt_cal: bool, exit_cal_env: PubEnv|
        #[trigger] spec_symbolic_sim_returned(
            bundle.funcs@, m3_funcs_opt, cidx,
            code, code_base, rps, tape_m, env_cal, spec_callee_param_env(callee, s1_m), spec_callee_param_env(callee, s2_m),
            spec_eff_m3_untouched(m3_callee_opt, 0),
            s1_cal_in, s2_cal_in, rem_cal, k_cal, use_alt_cal, exit_cal_env, policy.diverging_root,
        )
        && (policy.check_cfi_and_stack ==>
            spec_m2_obs_cfi_ret(bundle, code, code_base, spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, k_cal).unwrap().obs));
    lemma_symbolic_sim_call_merge_callee(
        bundle, fn_idx, cidx, code, code_base, rps, rdata_base, rdata,
        env, env_cal, param_env1, param_env2, pre_call_untouched, ext_tape,
        s1, s2, m, rem_cal, k_cal, use_alt_cal, exit_cal_env, policy.diverging_root,
    );
    let tr1_cal = spec_exec_concrete_steps(code, code_base, rps, tape_m, s1_cal_in, k_cal).unwrap();
    let tr2_cal = spec_exec_concrete_steps(code, code_base, rps, tape_m, s2_cal_in, k_cal).unwrap();
    let s1_cal_ret = tr1_cal.final_state;
    let s2_cal_ret = tr2_cal.final_state;
    let s1_res = SpecConcreteState { mem_readable: s1_m.mem_readable, mem_writable: s1_m.mem_writable, mem_sink: s1_m.mem_sink, ..s1_cal_ret };
    let s2_res = SpecConcreteState { mem_readable: s2_m.mem_readable, mem_writable: s2_m.mem_writable, mem_sink: s2_m.mem_sink, ..s2_cal_ret };
    let mk = m + k_cal;

    let (next_b, next_env) = choose|next_b: int, next_env: PubEnv|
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
        && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), pre_call_untouched)
        && spec_untouched_mem_holds(
            func.blocks@[next_b].nodes@, func.regions@,
            spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s1_m, s1_res,
        )
        && spec_untouched_mem_holds(
            func.blocks@[next_b].nodes@, func.regions@,
            spec_eff_m3_untouched(m3_func_opt, next_b), next_env, s2_m, s2_res,
        )
        && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env1, s1_res)
        && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env), param_env2, s2_res)
        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_res)
        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_res);

    let tape_mk = spec_ext_drop(ext_tape, mk);
    lemma_bundle_block_facts(bundle, layout_opt, rps, code, code_base, rdata, rdata_base, sentinel_rip, policy, fn_idx, next_b);
    lemma_symbolic_sim_call_at_mk(
        bundle, layout_opt, fn_idx, b_idx, next_b, code, code_base, rps, rdata_base, rdata,
        sentinel_rip, policy, env, next_env, param_env1, param_env2, ext_tape, s1, s2, m, k_cal, s1_cal_in,
    );

    if mk == fuel {
        lemma_symbolic_sim_call_mk_eq_fuel(
            bundle, layout_opt, fn_idx, next_b, code, code_base, rps, rdata_base, rdata,
            sentinel_rip, policy, next_env, param_env1, ext_tape, s1, s2, mk,
        );
        return;
    }

    let rem_after = (fuel - mk) as nat;
    lemma_symbolic_sim_block(
        bundle, layout_opt, fn_idx, next_b, code, code_base, rps, rdata_base, rdata, sentinel_rip, policy,
        next_env, param_env1, param_env2, tape_mk, s1_res, s2_res, rem_after,
    );

    lemma_symbolic_sim_call_after_ret(
        bundle, layout_opt, fn_idx, b_idx, next_b, code, code_base, rps, rdata_base, rdata,
        policy, env, next_env, param_env1, param_env2, pre_call_untouched, ext_tape,
        s1, s2, m, mk, fuel,
    );
}

/// Milestone M1 corollary adapter delegating directly to `lemma_symbolic_sim_block`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_m1_via_symbolic_sim(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    sentinel_rip: u64,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_symbolic_bundle_valid(bundle, None, Seq::empty(), code, code_base, rdata, rdata_base, sentinel_rip, SymbolicPolicy::M1),
        env.vars.len() >= (bundle.funcs@[0].num_func_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[0].func_nodes@, bundle.funcs@[0].preconditions@, env),
        rel_matches(spec_func_entry_rel(bundle.funcs@[0], env), param_env1, s1),
        rel_matches(spec_func_entry_rel(bundle.funcs@[0], env), param_env2, s2),
        spec_func_region_invs_hold(bundle.funcs@[0], env, s1),
        spec_func_region_invs_hold(bundle.funcs@[0], env, s2),
    ensures
        spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s1, fuel).is_some(),
        spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s2, fuel).is_some(),
        ({
            let tr1 = spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s1, fuel).unwrap();
            let tr2 = spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s2, fuel).unwrap();
            tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
                && (tr1.final_state.rip == sentinel_rip ==> exists|exit_env: PubEnv|
                    spec_env_agrees_func_prefix(bundle.funcs@[0].num_func_vars as nat, exit_env, env)
                    && #[trigger] rel_matches(spec_func_exit_rel(bundle.funcs@[0], exit_env), param_env1, tr1.final_state)
                    && rel_matches(spec_func_exit_rel(bundle.funcs@[0], exit_env), param_env2, tr2.final_state)
                    && spec_func_region_invs_hold(bundle.funcs@[0], exit_env, tr1.final_state)
                    && spec_func_region_invs_hold(bundle.funcs@[0], exit_env, tr2.final_state))
        }),
{
    reveal(spec_symbolic_bundle_valid);
    let root = bundle.funcs@[0];
    assert(spec_func_wf(root, rdata_base, rdata));
    lemma_func_entry_eq_block0_entry(root, rdata_base, rdata, env);
    lemma_eval_const_node(root.func_nodes@, root.ret_addr_node as nat, sentinel_rip, env);
    lemma_with_pub_ranges_empty(root.blocks@[0].nodes@, root.regions@, env, spec_block_entry_rel(root, root.blocks@[0], env));
    if root.uses_simd {
        let y0 = root.block_entry_ymms@[0].bytes@;
        assert(crate::symbolic::simd::spec_instantiate_ymm(root.blocks@[0].nodes@, y0, env)
            =~= crate::symbolic::simd::spec_instantiate_ymm(root.func_nodes@, y0, env)) by {
            assert(crate::symbolic::simd::spec_simd_entry_ymm_ok(y0));
            assert forall|i: int| 0 <= i < 512 implies
                crate::symbolic::simd::spec_instantiate_ymm(root.blocks@[0].nodes@, y0, env)[i]
                    == crate::symbolic::simd::spec_instantiate_ymm(root.func_nodes@, y0, env)[i]
            by {
                assert(crate::symbolic::simd::spec_abs_ymm_wf(y0, root.blocks@[0].entry_node_len as int));
                match y0[i] {
                    AbsByte::Const(_) | AbsByte::Secret | AbsByte::Param(_) | AbsByte::CallerXmm(_) => {}
                    AbsByte::PubExpr { .. } => {
                        assert(false);
                    }
                }
            };
        };
        assert(spec_eff_m3_block_entry_rel(root, root.blocks@[0], None, 0, env).ymm == spec_func_entry_rel(root, env).ymm);
        assert(rel_matches(spec_eff_m3_block_entry_rel(root, root.blocks@[0], None, 0, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_entry_rel(root, root.blocks@[0], None, 0, env), param_env2, s2));
    }
    lemma_symbolic_sim_block(
        bundle, None, 0, 0, code, code_base, Seq::empty(), rdata_base, rdata, sentinel_rip, SymbolicPolicy::M1,
        env, param_env1, param_env2, ext_tape, s1, s2, fuel,
    );
    if spec_m3_sim_diverged(code, code_base, Seq::empty(), ext_tape, s1, s2, fuel) {
        let kd = choose|kd: nat|
            kd <= fuel
            && #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, kd).is_some()
            && spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s2, kd).is_some()
            && ({
                let tr1_k = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, kd).unwrap();
                let tr2_k = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s2, kd).unwrap();
                forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                    #![trigger tr1_k.released.add(suf1), tr2_k.released.add(suf2)]
                    tr1_k.released.add(suf1) != tr2_k.released.add(suf2)
            });
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, kd);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s2, kd);
        let empty_rv = Seq::<ReleasedValue>::empty();
        assert(empty_rv.add(empty_rv) == empty_rv.add(empty_rv));
        assert(false);
    }
    if spec_m3_sim_exhausted_full(bundle, None, code, code_base, Seq::empty(), ext_tape, SymbolicPolicy::M1, s1, s2, fuel) {
        assert(spec_m3_sim_exhausted(code, code_base, Seq::empty(), ext_tape, s1, s2, fuel));
        assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, fuel).is_some());
        assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s2, fuel).is_some());
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, fuel);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s2, fuel);
        let empty_rv = Seq::<ReleasedValue>::empty();
        let tr1_f = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, fuel).unwrap();
        let tr2_f = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s2, fuel).unwrap();
        assert(tr1_f.released.add(empty_rv) == tr2_f.released.add(empty_rv));
        assert(tr1_f.obs == tr2_f.obs && tr1_f.final_state.rip == tr2_f.final_state.rip);
        lemma_steps_to_until_sentinel_exhausted(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s1, fuel);
        lemma_steps_to_until_sentinel_exhausted(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s2, fuel);
        assert(spec_fetch_decode(code, code_base, tr1_f.final_state.rip).is_some());
        assert(tr1_f.final_state.rip != sentinel_rip);
    } else {
        let (used_steps, use_alt, exit_env) = choose|used_steps: nat, use_alt: bool, exit_env: PubEnv|
            #[trigger] spec_symbolic_sim_returned(
                bundle.funcs@, None, 0,
                code, code_base, Seq::empty(), ext_tape, env, param_env1, param_env2, 0u64,
                s1, s2, fuel, used_steps, use_alt, exit_env, false,
            );
        assert(!use_alt);
        assert(spec_eff_m3_func_exit_rel_k(root, None, false, exit_env)
            == spec_with_pub_ranges(root.func_nodes@, root.regions@, Seq::empty(), exit_env, spec_func_exit_rel_k(root, false, exit_env)));
        assert(spec_func_exit_rel_k(root, false, exit_env) == spec_func_exit_rel(root, exit_env));
        lemma_with_pub_ranges_empty(root.func_nodes@, root.regions@, exit_env, spec_func_exit_rel_k(root, false, exit_env));
        lemma_steps_to_until_sentinel_returned(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s1, used_steps, fuel);
        lemma_steps_to_until_sentinel_returned(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s2, used_steps, fuel);
    }
}

} // verus!
