//! Milestone M2: Thin `check_m2_bundle` wrapper, frozen theorem
//! `lemma_m2_steady_state_safety_and_cfi` (`docs/design.md` §6.3), and M2 non-vacuity.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::block::*;
use crate::symbolic::bundle::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::step::*;
use vstd::prelude::*;

verus! {

pub open spec fn spec_m2_bundle_valid(
    bundle: CertBundle<'_>,
    layout: SteadyStateLayout,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
) -> bool {
    spec_symbolic_bundle_valid(
        bundle, Some(layout), Seq::empty(), code, code_base, rdata, rdata_base, layout.sentinel_rip, SymbolicPolicy::M2,
    )
}

/// Top-level Verus-verified Milestone M2 bundle checker (`0` preconditions!).
#[verifier::rlimit(25)]
pub fn check_m2_bundle(
    bundle: &CertBundle<'_>,
    layout: &SteadyStateLayoutExec<'_>,
    code: &[u8],
    code_base: u64,
    rdata: &[u8],
    rdata_base: u64,
) -> (ok: bool)
    ensures
        ok ==> spec_m2_bundle_valid(*bundle, layout@, code@, code_base, rdata@, rdata_base),
{
    let empty_rps: &[ReleasePointSpec] = &[];
    proof { assert(empty_rps@ =~= Seq::<ReleasePointSpec>::empty()); }
    check_symbolic_bundle(bundle, Some(layout), empty_rps, code, code_base, rdata, rdata_base, layout.sentinel_rip, SymbolicPolicy::M2)
}

/// Restricts a concrete state `s` matching `spec_layout_entry_rel(layout, env)` under
/// `rel_matches_perm_superset` to its permission-restricted substate `s_sub` matching
/// `rel_matches` with `spec_perm_substate(s_sub, s)`.
pub(crate) proof fn lemma_layout_perm_superset_substate(
    layout: SteadyStateLayout,
    env: PubEnv,
    param_env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env, s),
    ensures
        ({
            let rel = spec_layout_entry_rel(layout, env);
            let s_sub = SpecConcreteState {
                mem_readable: rel.mem_readable,
                mem_writable: rel.mem_writable,
                mem_sink: rel.mem_sink,
                ..s
            };
            rel_matches(rel, param_env, s_sub)
                && spec_perm_substate(s_sub, s)
                && (spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s)
                    ==> spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s_sub))
        }),
{
    let rel = spec_layout_entry_rel(layout, env);
    let s_sub = SpecConcreteState {
        mem_readable: rel.mem_readable,
        mem_writable: rel.mem_writable,
        mem_sink: rel.mem_sink,
        ..s
    };
    assert forall|a: u64| #[trigger] s_sub.mem_writable[a] implies
        s_sub.mem_sink[a] == s.mem_sink[a]
    by {
        lemma_all_u64_contains(a);
        assert(spec_region_addr_writable(layout.func_nodes, layout.regions, env, a));
        assert(spec_region_addr_readable(layout.func_nodes, layout.regions, env, a));
        assert(rel.mem_readable[a]);
        assert(s.mem_sink[a] == rel.mem_sink[a]);
    };
    assert(rel_matches(rel, param_env, s_sub));
    assert(spec_perm_substate(s_sub, s));
    if spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s) {
        assert forall|i: int| 0 <= i < layout.region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(layout.func_nodes, layout.regions, layout.region_invs[i], env, s_sub)
        by {
            assert(spec_single_region_inv_holds(layout.func_nodes, layout.regions, layout.region_invs[i], env, s));
            assert(s_sub.mem == s.mem);
        };
    }
}

/// **Frozen Milestone M2 Theorem (`docs/design.md` §6.3):**
/// Steady-State Memory Safety, Instruction-Boundary CFI, Call-Graph Acyclicity,
/// and 512 KiB Stack Bound (verbatim signature & postconditions).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_m2_steady_state_safety_and_cfi(
    bundle: CertBundle<'_>,
    layout: SteadyStateLayout,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    ext_tape: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_m2_bundle_valid(bundle, layout, code, code_base, rdata, rdata_base),
        spec_h_boot_1(layout, rdata_base, rdata, s0),
    ensures
        // (1) Execution never faults, and every load and store stays in a permitted region:
        spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s0, fuel).is_some(),
        ({
            let tr = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s0, fuel).unwrap();
            (forall|t: int| 0 <= t < tr.obs.len() ==> (
                (match (#[trigger] tr.obs[t]).mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s0.mem_readable[(addr + k) as u64]),
                })
                && (match tr.obs[t].mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s0.mem_writable[(addr + k) as u64]),
                })
                // (2) Every executed PC and every jump/call/ret/interrupt/iretq target lands on an
                //     instruction boundary listed in the certificate, with zero indirect branches:
                && spec_cert_listed_inst_boundary(bundle, code, code_base, tr.obs[t].rip)
                && spec_cert_listed_inst_boundary(bundle, code, code_base, tr.obs[t].next_rip)
                && !spec_inst_is_indirect_branch(code, code_base, tr.obs[t].rip)
            ))
            // (3) The static call graph has no cycles:
            && spec_call_graph_acyclic(bundle)
            // (4) The stack pointer, counting hardware interrupt frames and `uws_irq_eoi_isr` stack use,
            //     never goes below `stack_top - 512 KiB + 64`:
            && spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true)
                >= sub(layout.stack_top, (512u64 * 1024u64) as u64) + 64u64
            && spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true) <= layout.stack_top
        }),
{
    reveal(spec_symbolic_bundle_valid);
    let root = bundle.funcs@[0];
    assert(spec_func_wf(root, rdata_base, rdata));
    assert(spec_m2_func_stack_ok(root, layout.stack_top));

    let (env, param_env) = choose|env: PubEnv, param_env: Seq<u8>|
        env.vars.len() >= (layout.num_func_vars as nat)
        && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
        && spec_all_constraints_hold(layout.func_nodes, layout.preconditions, env)
        && spec_regions_env_valid(layout.func_nodes, layout.regions, rdata_base, rdata, env)
        && #[trigger] rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env, s0)
        && spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s0);

    let rel = spec_layout_entry_rel(layout, env);
    let s_sub = SpecConcreteState {
        mem_readable: rel.mem_readable,
        mem_writable: rel.mem_writable,
        mem_sink: rel.mem_sink,
        ..s0
    };
    lemma_layout_perm_superset_substate(layout, env, param_env, s0);

    assert(rel == spec_func_entry_rel(root, env));
    lemma_func_entry_eq_block0_entry(root, rdata_base, rdata, env);
    lemma_with_pub_ranges_empty(root.blocks@[0].nodes@, root.regions@, env, spec_block_entry_rel(root, root.blocks@[0], env));
    lemma_symbolic_sim_block(
        bundle, Some(layout), 0, 0, code, code_base, Seq::empty(), rdata_base, rdata, layout.sentinel_rip, SymbolicPolicy::M2,
        env, param_env, param_env, ext_tape, s_sub, s_sub, fuel,
    );
    if spec_m3_sim_diverged(code, code_base, Seq::empty(), ext_tape, s_sub, s_sub, fuel) {
        let kd = choose|kd: nat|
            kd <= fuel
            && #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s_sub, kd).is_some()
            && ({
                let tr_k = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s_sub, kd).unwrap();
                forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                    #![trigger tr_k.released.add(suf1), tr_k.released.add(suf2)]
                    tr_k.released.add(suf1) != tr_k.released.add(suf2)
            });
        let empty_rv = Seq::<ReleasedValue>::empty();
        let tr_k = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s_sub, kd).unwrap();
        assert(tr_k.released.add(empty_rv) == tr_k.released.add(empty_rv));
        assert(false);
    }
    lemma_exec_steps_perm_frame(code, code_base, Seq::empty(), ext_tape, s_sub, s0, fuel);
    lemma_exec_steps_mem_perms(code, code_base, Seq::empty(), ext_tape, s0, fuel);
}

/// Non-vacuity witness for `spec_h_boot_1`: constructs a `SteadyStateLayout` and matching
/// root `FuncCert` satisfying `spec_m2_func_stack_ok` WITH:
/// - the 128 B ISR stack headroom `[stack_top - 512 KiB, stack_top - 512 KiB + 128)` below
///   `regions[0]` (`RegionKind::StackFrame`), and
/// - a read-only `RegionKind::StackRetAddr` at `regions[1]` inside the 512 KiB stack,
/// together with a concrete machine state `s0` satisfying `spec_h_boot_1(layout, rdata_base, rdata, s0)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_h_boot_1_m2_non_vacuous()
    ensures
        exists|
            root: FuncCert<'static>,
            layout: SteadyStateLayout,
            rdata_base: u64,
            rdata: Seq<u8>,
            s0: SpecConcreteState,
            env: PubEnv,
        |
            #![trigger
                spec_h_boot_1(layout, rdata_base, rdata, s0),
                spec_m2_func_stack_ok(root, layout.stack_top),
                spec_layout_entry_rel(layout, env)
            ]
            spec_h_boot_1(layout, rdata_base, rdata, s0)
                && spec_m2_func_stack_ok(root, layout.stack_top)
                && root.entry_rip == layout.run_network_rip
                && root.expected_irq_rip == Some(layout.isr_entry_rip)
                && root.num_func_vars == layout.num_func_vars
                && root.func_nodes@ == layout.func_nodes
                && root.preconditions@ == layout.preconditions
                && root.regions@ == layout.regions
                && root.region_invs@ == layout.region_invs
                && root.entry_core == layout.entry_core
                && root.entry_overrides@ == layout.entry_overrides
                && layout.regions.len() >= 2
                && layout.regions[0].kind == RegionKind::StackFrame
                && spec_region_base(layout.func_nodes, layout.regions[0], env)
                    == add(sub(layout.stack_top, (512u64 * 1024u64) as u64), 128u64)
                && (match layout.regions[1].kind {
                    RegionKind::StackRetAddr { .. } => true,
                    _ => false,
                })
                && !spec_region_is_writable(layout.regions[1].kind)
                && sub(layout.stack_top, (512u64 * 1024u64) as u64)
                    <= spec_region_base(layout.func_nodes, layout.regions[1], env)
                && (spec_region_base(layout.func_nodes, layout.regions[1], env) as int)
                    + (spec_region_len(layout.func_nodes, layout.regions[1], env) as int)
                    <= (layout.stack_top as int)
                && !spec_layout_entry_rel(layout, env).mem_readable[sub(layout.stack_top, (512u64 * 1024u64) as u64)]
                && !spec_layout_entry_rel(layout, env).mem_writable[spec_region_base(layout.func_nodes, layout.regions[1], env)],
{
    let stack_base: u64 = 0x0008_0000u64;
    let stack_top: u64 = 0x0010_0000u64;
    let frame_base: u64 = 0x0008_0080u64; // stack_top - 512 KiB + 128
    let frame_len: u64 = 0x0007_FF78u64;  // 512 KiB - 128 - 8
    let ret_base: u64 = 0x000F_FFF8u64;   // stack_top - 8
    let ret_len: u64 = 8u64;
    let run_network_rip: u64 = 0x1400_1000u64;
    let isr_entry_rip: u64 = 0x1400_2000u64;
    let sentinel_rip: u64 = 0x1400_3000u64;
    let rdata_base: u64 = 0x1400_5000u64;
    let rdata: Seq<u8> = Seq::empty();

    let func_nodes_slice: &'static [SymNode] = &[
        SymNode::Const(0x0008_0080u64),
        SymNode::Const(0x0007_FF78u64),
        SymNode::Const(0x000F_FFF8u64),
        SymNode::Const(8u64),
        SymNode::Const(0x1400_3000u64),
    ];
    let regions_slice: &'static [MemRegionSpec] = &[
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 0u16,
            len_node: 1u16,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::StackRetAddr { ret_node: 4u16 },
            base_node: 2u16,
            len_node: 3u16,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
    ];
    let sb = AbsByte::Secret;
    let entry_core = SymCoreState {
        regs: [
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
            sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        ],
        flags: SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
        rip: run_network_rip,
    };
    let root: FuncCert<'static> = FuncCert {
        entry_rip: run_network_rip,
        expected_irq_rip: Some(isr_entry_rip),
        isr_frame_region: None,
        num_func_vars: 0u16,
        num_exit_vars: 0u16,
        entry_func_node_len: 5u16,
        ret_addr_node: 4u16,
        func_nodes: func_nodes_slice,
        preconditions: &[],
        precond_steps: &[],
        postconditions: &[],
        regions: regions_slice,
        region_invs: &[],
        entry_core,
        entry_overrides: &[],
        exit_core: entry_core,
        exit_overrides: &[],
        alt_exit: None,
        uses_simd: false,
        block_entry_ymms: &[],
        exit_ymm: None,
        blocks: &[],
    };
    let layout = SteadyStateLayout {
        stack_top,
        run_network_rip,
        isr_entry_rip,
        sentinel_rip,
        num_func_vars: 0u16,
        func_nodes: root.func_nodes@,
        preconditions: root.preconditions@,
        regions: root.regions@,
        region_invs: root.region_invs@,
        entry_core: root.entry_core,
        entry_overrides: root.entry_overrides@,
    };
    let func_nodes = layout.func_nodes;
    let regions = layout.regions;
    let env = PubEnv {
        vars: Seq::empty(),
        pub_mem: Map::new(spec_all_u64_set(), |_a: u64| 0u8),
        rw_pub_mem: Map::new(spec_all_u64_set(), |_a: u64| 0u8),
    };
    let rel = spec_layout_entry_rel(layout, env);
    let param_env: Seq<u8> = Seq::new(64, |_i: int| 0u8);

    let arch_flags = ArchFlags {
        cf: false,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    };
    let empty_rng: Map<nat, u64> = Map::empty();
    let regs_zero: Seq<u8> = Seq::new(128, |_i: int| 0u8);
    let s0 = SpecConcreteState {
        regs: regs_zero,
        ymm: Seq::new(512, |_i: int| 0u8),
        flags: arch_flags,
        if_flag: false,
        rip: run_network_rip,
        irq_handler_rip: isr_entry_rip,
        mem_readable: Map::new(
            spec_all_u64_set(),
            |a: u64| ((stack_base as int) <= (a as int) && (a as int) < (stack_top as int)) || rel.mem_readable[a],
        ),
        mem_writable: Map::new(
            spec_all_u64_set(),
            |a: u64| ((stack_base as int) <= (a as int) && (a as int) < (stack_top as int)) || rel.mem_writable[a],
        ),
        mem_sink: rel.mem_sink,
        mem_dma: rel.mem_dma,
        mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if (ret_base as int) <= (a as int) && (a as int) < (ret_base as int) + 8 {
                spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))
            } else {
                0u8
            },
        ),
        rng_tape: empty_rng,
        rng_pos: 0,
    };

    assert(root.regions@.len() == 2);
    assert(root.regions@[0].kind == RegionKind::StackFrame);
    assert(root.func_nodes@.len() == 5);
    assert forall|e: PubEnv|
        #[trigger] spec_all_constraints_hold(root.func_nodes@, root.preconditions@, e)
        && (spec_eval_node(root.func_nodes@, root.regions@[0].base_node as nat, e) as int)
            + (spec_eval_node(root.func_nodes@, root.regions@[0].len_node as nat, e) as int)
            <= (u64::MAX as int) + 1
    implies (
        spec_m2_non_isr_stack_floor(layout.stack_top)
            <= spec_eval_node(root.func_nodes@, root.regions@[0].base_node as nat, e)
        && (spec_eval_node(root.func_nodes@, root.regions@[0].base_node as nat, e) as int)
            + (spec_eval_node(root.func_nodes@, root.regions@[0].len_node as nat, e) as int)
            <= (layout.stack_top as int)
    ) by {
        lemma_eval_const_node(root.func_nodes@, 0, frame_base, e);
        lemma_eval_const_node(root.func_nodes@, 1, frame_len, e);
    };
    assert(spec_m2_func_stack_ok(root, layout.stack_top));

    lemma_eval_const_node(func_nodes, 0, frame_base, env);
    lemma_eval_const_node(func_nodes, 1, frame_len, env);
    lemma_eval_const_node(func_nodes, 2, ret_base, env);
    lemma_eval_const_node(func_nodes, 3, ret_len, env);
    lemma_eval_const_node(func_nodes, 4, sentinel_rip, env);
    assert(spec_region_base(func_nodes, regions[0], env) == frame_base);
    assert(spec_region_len(func_nodes, regions[0], env) == frame_len);
    assert(spec_region_base(func_nodes, regions[1], env) == ret_base);
    assert(spec_region_len(func_nodes, regions[1], env) == ret_len);
    assert(spec_regions_env_valid(func_nodes, regions, rdata_base, rdata, env));

    assert forall|k: int| 0 <= k < 512 * 1024 implies
        #[trigger] s0.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && s0.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && !s0.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
    by {
        let ak = (sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64;
        lemma_all_u64_contains(ak);
        assert(!regions[0].is_sink && !regions[1].is_sink);
        assert(!spec_region_addr_sink(func_nodes, regions, env, ak));
    };

    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies s0.mem_readable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|a: u64| #[trigger] rel.mem_writable[a] implies s0.mem_writable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|i: int| 0 <= i < 128 implies
        sec_byte_matches(#[trigger] rel.regs[i], param_env, s0.regs[i])
    by {
        assert(layout.entry_core.regs@[i] == AbsByte::Secret);
        assert(rel.regs[i] == SecByte::Secret);
    };
    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies
        sec_byte_matches(rel.mem[a], param_env, s0.mem[a])
    by {
        lemma_all_u64_contains(a);
        if spec_region_contains(frame_base, frame_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 0, a, 0);
            assert(rel.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
            assert(env.rw_pub_mem[a] == 0u8);
            assert(s0.mem[a] == 0u8);
        } else {
            assert(spec_region_contains(ret_base, ret_len, a));
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 1, a, 0);
            assert(rel.mem[a] == SecByte::Public(spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))));
            assert(s0.mem[a] == spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int)));
        }
    };

    lemma_all_u64_contains(stack_base);
    assert(!spec_region_contains(frame_base, frame_len, stack_base));
    assert(!spec_region_contains(ret_base, ret_len, stack_base));
    assert(!rel.mem_readable[stack_base]);

    lemma_all_u64_contains(ret_base);
    assert(!spec_region_contains(frame_base, frame_len, ret_base));
    assert(!spec_region_is_writable(regions[1].kind));
    assert(!rel.mem_writable[ret_base]);

    assert(rel_matches_perm_superset(rel, param_env, s0));
    assert(spec_all_constraints_hold(func_nodes, layout.preconditions, env));
    assert(spec_region_invs_hold(func_nodes, regions, layout.region_invs, env, s0));
    assert(spec_h_boot_1(layout, rdata_base, rdata, s0));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m2_decode_jmp_self_and_iretq(code: Seq<u8>, code_base: u64)
    requires
        code == seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8],
        code_base == 0x1400_1000u64,
    ensures
        spec_fetch_decode(code, code_base, 0x1400_1000u64)
            == Some((X86Inst::Jmp { target: 0x1400_1000u64 }, 2u64)),
        spec_fetch_decode(code, code_base, 0x1400_1002u64)
            == Some((X86Inst::Iretq, 2u64)),
{
    reveal(spec_decode_after_prefixes);
    reveal(spec_decode_primary_e0_ff);
    reveal(spec_decode_primary_c0_ff);
    reveal(spec_decode_primary_high);
    reveal_with_fuel(spec_scan_prefixes, 2);
    assert(spec_sext_u8_to_u64(0xfeu8) == 0xffff_ffff_ffff_fffeu64) by (bit_vector);
    let ft: u64 = 0x1400_1002u64;
    assert(ft.wrapping_add(0xffff_ffff_ffff_fffeu64) == 0x1400_1000u64);
    assert(0x48u8 >= 0x40u8 && 0x48u8 <= 0x4fu8);
    assert((0x48u8 & 0x08u8) != 0) by (bit_vector);
    assert((0x48u8 & 0x04u8) == 0) by (bit_vector);
    assert((0x48u8 & 0x02u8) == 0) by (bit_vector);
    assert((0x48u8 & 0x01u8) == 0) by (bit_vector);
}

proof fn lemma_assemble_bytes_eq_word(mem: Map<u64, u8>, ea: u64, v: u64)
    requires
        forall|j: int| 0 <= j < 8 ==> #[trigger] mem[(ea + j) as u64] == spec_extract_byte(v, j),
    ensures
        spec_post_mem_word_concrete(mem, ea, Width::W64) == v,
{
    let b0 = mem[(ea + 0) as u64];
    let b1 = mem[(ea + 1) as u64];
    let b2 = mem[(ea + 2) as u64];
    let b3 = mem[(ea + 3) as u64];
    let b4 = mem[(ea + 4) as u64];
    let b5 = mem[(ea + 5) as u64];
    let b6 = mem[(ea + 6) as u64];
    let b7 = mem[(ea + 7) as u64];
    assert(b0 == spec_extract_byte(v, 0));
    assert(b1 == spec_extract_byte(v, 1));
    assert(b2 == spec_extract_byte(v, 2));
    assert(b3 == spec_extract_byte(v, 3));
    assert(b4 == spec_extract_byte(v, 4));
    assert(b5 == spec_extract_byte(v, 5));
    assert(b6 == spec_extract_byte(v, 6));
    assert(b7 == spec_extract_byte(v, 7));
    assert(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) == v) by (bit_vector)
        requires
            b0 == (v & 0xffu64) as u8,
            b1 == ((v >> 8) & 0xffu64) as u8,
            b2 == ((v >> 16) & 0xffu64) as u8,
            b3 == ((v >> 24) & 0xffu64) as u8,
            b4 == ((v >> 32) & 0xffu64) as u8,
            b5 == ((v >> 40) & 0xffu64) as u8,
            b6 == ((v >> 48) & 0xffu64) as u8,
            b7 == ((v >> 56) & 0xffu64) as u8;
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m2_nonvac_eval_jmp_one(
    code: Seq<u8>,
    code_base: u64,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
)
    requires
        code == seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8],
        code_base == 0x1400_1000u64,
        s.rip == 0x1400_1000u64,
    ensures
        spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, 1nat).is_some(),
        ({
            let ext = spec_ext_head(ext_tape);
            let s_dma = spec_apply_dma(s, ext.dma_writes);
            let tr = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, 1nat).unwrap();
            tr.final_state == s_dma
                && tr.obs == seq![spec_obs_base(0x1400_1000u64, 0x1400_1000u64)]
                && tr.released == Seq::<ReleasedValue>::empty()
        }),
{
    lemma_m2_decode_jmp_self_and_iretq(code, code_base);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_stack_branch_spec);
    reveal_with_fuel(spec_exec_concrete_steps, 2);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_m2_nonvac_eval_iretq_one(
    isr: FuncCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    ext_tape: Seq<ExtStepInput>,
    env: PubEnv,
    param_env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        code == seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8],
        code_base == 0x1400_1000u64,
        spec_isr_func_shape_ok(isr, 8u32),
        isr.entry_rip == 0x1400_1002u64,
        isr.blocks@.len() >= 1,
        env.vars.len() >= 3,
        rel_matches(spec_block_entry_rel(isr, isr.blocks@[0], env), param_env, s),
        spec_isr_frame_inv_holds(isr, env, s),
        s.rip == 0x1400_1002u64,
        spec_regions_env_valid(isr.blocks@[0].nodes@, isr.regions@, 0x1400_5000u64, seq![0x5au8; 8], env),
        isr.blocks@[0].nodes@ == isr.func_nodes@,
        isr.blocks@[0].entry_core == isr.entry_core,
        isr.blocks@[0].entry_overrides@ == isr.entry_overrides@,
    ensures
        spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, 1nat).is_some(),
        ({
            let tr = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, 1nat).unwrap();
            let s_m = tr.final_state;
            s_m.rip == spec_eval_node(isr.func_nodes@, isr.ret_addr_node as nat, env)
                && rel_matches(spec_func_exit_rel_k(isr, false, env), param_env, s_m)
                && spec_func_region_invs_hold(isr, env, s_m)
        }),
{
    reveal(spec_isr_func_shape_ok);
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_hlt_iret_spec);
    reveal(spec_read_mem_concrete);
    reveal(spec_write_reg_concrete);
    reveal_with_fuel(spec_exec_concrete_steps, 2);
    lemma_m2_decode_jmp_self_and_iretq(code, code_base);

    let ext = spec_ext_head(ext_tape);
    let s_dma = spec_apply_dma(s, ext.dma_writes);
    let rbase = env.vars[1];
    lemma_eval_const_node(isr.func_nodes@, 5, 40u64, env);
    assert(spec_eval_node(isr.func_nodes@, 0nat, env) == env.vars[0]) by {
        reveal_with_fuel(spec_eval_node, 2);
    };
    assert(spec_eval_node(isr.func_nodes@, 1nat, env) == env.vars[1]) by {
        reveal_with_fuel(spec_eval_node, 2);
    };
    assert(spec_eval_node(isr.func_nodes@, 2nat, env) == env.vars[2]) by {
        reveal_with_fuel(spec_eval_node, 2);
    };
    assert(spec_region_base(isr.func_nodes@, isr.regions@[1], env) == rbase);
    assert(spec_region_len(isr.func_nodes@, isr.regions@[1], env) == 40u64);
    assert(!isr.regions@[0].is_dma && !isr.regions@[1].is_dma);
    let rel_e = spec_block_entry_rel(isr, isr.blocks@[0], env);
    assert forall|j: int| 0 <= j < 40 implies
        #[trigger] s_dma.mem[(rbase + j) as u64] == s.mem[(rbase + j) as u64]
    by {
        let a = (rbase + j) as u64;
        lemma_all_u64_contains(a);
        assert(spec_region_contains(rbase, 40u64, a));
        assert(rel_e.mem_readable[a]);
        assert(!rel_e.mem_dma[a]);
        assert(!s.mem_dma[a]);
        lemma_apply_dma_preserves_non_dma(s.mem_dma, s.mem, ext.dma_writes, a);
    };

    assert forall|j: int| 0 <= j < 8 implies
        #[trigger] sec_byte_matches(
            spec_instantiate_byte(isr.func_nodes@, isr.entry_core.regs@[32 + j], env),
            param_env,
            s.regs[32 + j],
        )
    by {
        assert(rel_e.regs[32 + j] == spec_instantiate_byte(isr.func_nodes@, isr.entry_core.regs@[32 + j], env));
    };
    lemma_rsp_matches_pub_node(isr.func_nodes@, isr.entry_core.regs@, env, param_env, s.regs, 1u16);
    assert(spec_read_reg_concrete(s_dma.regs, 4u8, Width::W64, true) == rbase);

    assert forall|j: int| 0 <= j < 40 implies #[trigger] s_dma.mem_readable[(rbase + j) as u64] by {
        let a = (rbase + j) as u64;
        lemma_all_u64_contains(a);
        assert(spec_region_contains(rbase, 40u64, a));
        assert(rel_e.mem_readable[a]);
    };

    // Show the 5 popped qwords match overrides / frame invariant.
    assert forall|off: int| 0 <= off < 40 implies
        sec_byte_matches(#[trigger] rel_e.mem[(rbase + off) as u64], param_env, s_dma.mem[(rbase + off) as u64])
    by {
        let a = (rbase + off) as u64;
        lemma_all_u64_contains(a);
        assert(spec_region_contains(rbase, 40u64, a));
        assert(rel_e.mem_readable[a]);
    };
    assert forall|j: int| 0 <= j < 8 implies
        #[trigger] s_dma.mem[(rbase + j) as u64] == spec_extract_byte(env.vars[0], j)
    by {
        let a = (rbase + j) as u64;
        lemma_all_u64_contains(a);
        assert(spec_region_contains(rbase, 40u64, a));
        assert(!spec_region_contains(
            spec_region_base(isr.func_nodes@, isr.regions@[0], env),
            spec_region_len(isr.func_nodes@, isr.regions@[0], env),
            a,
        ));
        lemma_scan_region_byte_exact(isr.func_nodes@, isr.regions@, 0x1400_5000u64, seq![0x5au8; 8], isr.entry_overrides@, env, 1, a, 0);
        assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, j) == Some(AbsByte::PubExpr { node: 0u16, byte_idx: j as u8 }));
        assert(rel_e.mem[a] == SecByte::Public(spec_extract_byte(env.vars[0], j)));
    };
    assert forall|j: int| 0 <= j < 8 implies
        #[trigger] s_dma.mem[((rbase + 8) as u64 + j) as u64] == spec_extract_byte(KERNEL_CS_SEL, j)
    by {
        let a = ((rbase + 8) as u64 + j) as u64;
        lemma_all_u64_contains(a);
        assert(a == (rbase + (8 + j)) as u64);
        assert(spec_region_contains(rbase, 40u64, a));
        assert(s_dma.mem[a] == s.mem[a]);
        lemma_scan_region_byte_exact(isr.func_nodes@, isr.regions@, 0x1400_5000u64, seq![0x5au8; 8], isr.entry_overrides@, env, 1, a, 0);
        assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, 8 + j) == Some(AbsByte::PubExpr { node: 6u16, byte_idx: j as u8 }));
        lemma_eval_const_node(isr.func_nodes@, 6, KERNEL_CS_SEL, env);
        assert(rel_e.mem[a] == SecByte::Public(spec_extract_byte(KERNEL_CS_SEL, j)));
    };
    assert forall|j: int| 0 <= j < 8 implies
        #[trigger] s_dma.mem[((rbase + 24) as u64 + j) as u64] == spec_extract_byte(env.vars[2], j)
    by {
        let a = ((rbase + 24) as u64 + j) as u64;
        lemma_all_u64_contains(a);
        assert(a == (rbase + (24 + j)) as u64);
        assert(spec_region_contains(rbase, 40u64, a));
        assert(s_dma.mem[a] == s.mem[a]);
        lemma_scan_region_byte_exact(isr.func_nodes@, isr.regions@, 0x1400_5000u64, seq![0x5au8; 8], isr.entry_overrides@, env, 1, a, 0);
        assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, 24 + j) == Some(AbsByte::PubExpr { node: 2u16, byte_idx: j as u8 }));
        assert(rel_e.mem[a] == SecByte::Public(spec_extract_byte(env.vars[2], j)));
    };
    assert forall|j: int| 0 <= j < 8 implies
        #[trigger] s_dma.mem[((rbase + 32) as u64 + j) as u64] == spec_extract_byte(KERNEL_SS_SEL, j)
    by {
        let a = ((rbase + 32) as u64 + j) as u64;
        lemma_all_u64_contains(a);
        assert(a == (rbase + (32 + j)) as u64);
        assert(spec_region_contains(rbase, 40u64, a));
        assert(s_dma.mem[a] == s.mem[a]);
        lemma_scan_region_byte_exact(isr.func_nodes@, isr.regions@, 0x1400_5000u64, seq![0x5au8; 8], isr.entry_overrides@, env, 1, a, 0);
        assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, 32 + j) == Some(AbsByte::PubExpr { node: 7u16, byte_idx: j as u8 }));
        lemma_eval_const_node(isr.func_nodes@, 7, KERNEL_SS_SEL, env);
        assert(rel_e.mem[a] == SecByte::Public(spec_extract_byte(KERNEL_SS_SEL, j)));
    };
    lemma_assemble_bytes_eq_word(s_dma.mem, rbase, env.vars[0]);
    lemma_assemble_bytes_eq_word(s_dma.mem, (rbase + 8) as u64, KERNEL_CS_SEL);
    lemma_assemble_bytes_eq_word(s_dma.mem, (rbase + 24) as u64, env.vars[2]);
    lemma_assemble_bytes_eq_word(s_dma.mem, (rbase + 32) as u64, KERNEL_SS_SEL);
    assert(spec_read_mem_concrete(s_dma, rbase, Width::W64) == Some(env.vars[0]));
    assert(spec_read_mem_concrete(s_dma, (rbase + 8) as u64, Width::W64) == Some(KERNEL_CS_SEL)) by {
        assert forall|j: int| 0 <= j < 8 implies #[trigger] s_dma.mem_readable[((rbase + 8) as u64 + j) as u64] by {
            assert(((rbase + 8) as u64 + j) as u64 == (rbase + (8 + j)) as u64);
        };
    };
    assert(spec_read_mem_concrete(s_dma, (rbase + 24) as u64, Width::W64) == Some(env.vars[2])) by {
        assert forall|j: int| 0 <= j < 8 implies #[trigger] s_dma.mem_readable[((rbase + 24) as u64 + j) as u64] by {
            assert(((rbase + 24) as u64 + j) as u64 == (rbase + (24 + j)) as u64);
        };
    };
    assert(spec_read_mem_concrete(s_dma, (rbase + 32) as u64, Width::W64) == Some(KERNEL_SS_SEL)) by {
        assert forall|j: int| 0 <= j < 8 implies #[trigger] s_dma.mem_readable[((rbase + 32) as u64 + j) as u64] by {
            assert(((rbase + 32) as u64 + j) as u64 == (rbase + (32 + j)) as u64);
        };
    };
    assert(spec_read_mem_concrete(s_dma, (rbase + 16) as u64, Width::W64).is_some()) by {
        assert forall|j: int| 0 <= j < 8 implies #[trigger] s_dma.mem_readable[((rbase + 16) as u64 + j) as u64] by {
            assert(((rbase + 16) as u64 + j) as u64 == (rbase + (16 + j)) as u64);
        };
    };
    assert(spec_post_mem_word_concrete(s_dma.mem, (rbase + 16) as u64, Width::W64)
        == spec_post_mem_word_concrete(s.mem, (rbase + 16) as u64, Width::W64)) by {
        assert forall|j: int| 0 <= j < 8 implies
            #[trigger] s_dma.mem[((rbase + 16) as u64 + j) as u64] == s.mem[((rbase + 16) as u64 + j) as u64]
        by {
            assert(((rbase + 16) as u64 + j) as u64 == (rbase + (16 + j)) as u64);
        };
    };
    let new_rflags = spec_post_mem_word_concrete(s_dma.mem, (rbase + 16) as u64, Width::W64);
    assert((new_rflags & 0x0600u64) == 0x0200u64);
    let (next_flags, next_if) = spec_unpack_rflags(new_rflags);
    let next_df = next_flags.df;
    assert(!next_df && next_if) by (bit_vector)
        requires (new_rflags & 0x0600u64) == 0x0200u64,
                 next_df == ((new_rflags & 0x0400u64) != 0u64),
                 next_if == ((new_rflags & 0x0200u64) != 0u64);

    assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, 1nat).is_some());
    let s_m = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, 1nat).unwrap().final_state;
    let rel_x = spec_func_exit_rel_k(isr, false, env);
    assert forall|i: int| 0 <= i < 128 implies
        sec_byte_matches(#[trigger] rel_x.regs[i], param_env, s_m.regs[i])
    by {
        if 32 <= i && i < 40 {
            assert(isr.exit_core.regs@[i] == AbsByte::PubExpr { node: 2u16, byte_idx: (i - 32) as u8 });
            assert(s_m.regs == spec_write_reg_concrete(s_dma.regs, 4u8, Width::W64, true, env.vars[2]));
            assert(i == 32 || i == 33 || i == 34 || i == 35 || i == 36 || i == 37 || i == 38 || i == 39);
            assert(s_m.regs[i] == spec_extract_byte(env.vars[2], i - 32));
        } else {
            assert(isr.exit_core.regs@[i] == AbsByte::Param(i as u8));
            assert(s_m.regs[i] == s.regs[i]);
            assert(rel_e.regs[i] == SecByte::Param(i as u8));
        }
    };
    assert forall|a: u64| #[trigger] rel_x.mem_readable[a] implies
        sec_byte_matches(rel_x.mem[a], param_env, s_m.mem[a])
    by {
        lemma_all_u64_contains(a);
        assert(isr.regions@[0].default_class == RegionDefault::Secret);
        assert(isr.regions@[1].default_class == RegionDefault::Secret);
        assert(isr.exit_overrides@.len() == 0);
        if spec_region_contains(
            spec_region_base(isr.func_nodes@, isr.regions@[0], env),
            spec_region_len(isr.func_nodes@, isr.regions@[0], env),
            a,
        ) {
            lemma_scan_region_byte_exact(isr.func_nodes@, isr.regions@, 0x1400_5000u64, seq![0x5au8; 8], isr.exit_overrides@, env, 0, a, 0);
        } else {
            assert(spec_region_contains(rbase, 40u64, a));
            lemma_scan_region_byte_exact(isr.func_nodes@, isr.regions@, 0x1400_5000u64, seq![0x5au8; 8], isr.exit_overrides@, env, 1, a, 0);
        }
        assert(rel_x.mem[a] == SecByte::Secret);
    };
}

#[verifier::opaque]
pub open spec fn spec_m2_nonvac_funcs() -> &'static [FuncCert<'static>] { &[
        FuncCert {
            entry_rip: 0x1400_1000u64,
            expected_irq_rip: Some(0x1400_1002u64),
            isr_frame_region: None,
            num_func_vars: 0u16,
            num_exit_vars: 0u16,
            entry_func_node_len: 7u16,
            ret_addr_node: 4u16,
            func_nodes: &[
                SymNode::Const(0x0008_0080u64),
                SymNode::Const(0x0007_FF78u64),
                SymNode::Const(0x000F_FFF8u64),
                SymNode::Const(8u64),
                SymNode::Const(0x1400_3000u64),
                SymNode::Const(0x0020_0000u64),
                SymNode::Const(16u64),
            ],
            preconditions: &[Constraint::RegionValid { base: 0u16, len: 1u16 }],
            precond_steps: &[],
            postconditions: &[],
            regions: &[
                MemRegionSpec {
                    kind: RegionKind::StackFrame,
                    base_node: 0u16,
                    len_node: 1u16,
                    default_class: RegionDefault::PubUnknown,
                    is_sink: false,
                    is_dma: false,
                },
                MemRegionSpec {
                    kind: RegionKind::StackRetAddr { ret_node: 4u16 },
                    base_node: 2u16,
                    len_node: 3u16,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                },
                MemRegionSpec {
                    kind: RegionKind::BufferRw,
                    base_node: 5u16,
                    len_node: 6u16,
                    default_class: RegionDefault::PubUnknown,
                    is_sink: false,
                    is_dma: false,
                },
            ],
            region_invs: &[
                RegionValInv {
                    region_idx: 2u8,
                    start_off: 0u32,
                    end_off: 8u32,
                    stride: 1u32,
                    field_off: 0u32,
                    kind: RegionValInvKind::WordRange {
                        width: Width::W8,
                        lo: 0u64,
                        hi: 255u64,
                    },
                },
            ],
            entry_core: SymCoreState {
                regs: [
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::PubExpr { node: 2u16, byte_idx: 0u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 1u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 2u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 3u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 4u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 5u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 6u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 7u8 },
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                ],
                flags: SymFlags {
                    cf: AbsFlag::Secret,
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag: AbsFlag::Const(false),
                },
                rip: 0x1400_1000u64,
            },
            entry_overrides: &[
                TrackedMemByte {
                    region_idx: 2u8,
                    off: 0u32,
                    val: AbsByte::PubExpr { node: 4u16, byte_idx: 1u8 },
                },
            ],
            exit_core: SymCoreState {
                regs: [
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::PubExpr { node: 2u16, byte_idx: 0u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 1u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 2u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 3u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 4u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 5u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 6u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 7u8 },
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                ],
                flags: SymFlags {
                    cf: AbsFlag::Secret,
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag: AbsFlag::Const(false),
                },
                rip: 0x1400_1000u64,
            },
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &[BlockCert {
                num_vars: 0u16,
                num_entry_vars: 0u16,
                num_entry_assumptions: 1u16,
                fresh_vars: &[],
                entry_node_len: 7u16,
                nodes: &[
                    SymNode::Const(0x0008_0080u64),
                    SymNode::Const(0x0007_FF78u64),
                    SymNode::Const(0x000F_FFF8u64),
                    SymNode::Const(8u64),
                    SymNode::Const(0x1400_3000u64),
                    SymNode::Const(0x0020_0000u64),
                    SymNode::Const(16u64),
                ],
                assumptions: &[Constraint::RegionValid { base: 0u16, len: 1u16 }],
                entry_core: SymCoreState {
                    regs: [
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::PubExpr { node: 2u16, byte_idx: 0u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 1u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 2u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 3u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 4u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 5u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 6u8 }, AbsByte::PubExpr { node: 2u16, byte_idx: 7u8 },
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                        AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret, AbsByte::Secret,
                    ],
                    flags: SymFlags {
                        cf: AbsFlag::Secret,
                        pf: AbsFlag::Secret,
                        af: AbsFlag::Secret,
                        zf: AbsFlag::Secret,
                        sf: AbsFlag::Secret,
                        of: AbsFlag::Secret,
                        df: AbsFlag::Const(false),
                        if_flag: AbsFlag::Const(false),
                    },
                    rip: 0x1400_1000u64,
                },
                entry_overrides: &[
                    TrackedMemByte {
                        region_idx: 2u8,
                        off: 0u32,
                        val: AbsByte::PubExpr { node: 4u16, byte_idx: 1u8 },
                    },
                ],
                steps: &[],
                inst_hints: &[],
                term: BlockTermCert::Jmp {
                    edge: EdgeCert {
                        target_block: 0u16,
                        var_subst: &[],
                        node_map: &[],
                        edge_hyps: &[],
                        edge_hyp_sources: &[],
                        edge_steps: &[],
                        assumption_proofs: &[],
                        reg_eq_steps: &[
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        ],
                        flag_eq_steps: [None, None, None, None, None, None, None, None],
                        ov_eq_steps: &[],
                    },
                },
            }],
        },
        FuncCert {
            entry_rip: 0x1400_1002u64,
            expected_irq_rip: None,
            isr_frame_region: Some(1u8),
            num_func_vars: 3u16,
            num_exit_vars: 3u16,
            entry_func_node_len: 8u16,
            ret_addr_node: 0u16,
            func_nodes: &[
                SymNode::Var(0u16),
                SymNode::Var(1u16),
                SymNode::Var(2u16),
                SymNode::Const(8u64),
                SymNode::AddrVal {
                    base: Some(1u16),
                    index: None,
                    scale: 1u8,
                    disp: 0xffff_ffff_ffff_fff8u64,
                    mask: u64::MAX,
                },
                SymNode::Const(40u64),
                SymNode::Const(KERNEL_CS_SEL),
                SymNode::Const(KERNEL_SS_SEL),
            ],
            preconditions: &[
                Constraint::RegionValid { base: 4u16, len: 3u16 },
                Constraint::RegionValid { base: 1u16, len: 5u16 },
                Constraint::Disjoint { b1: 4u16, l1: 3u16, b2: 1u16, l2: 5u16 },
            ],
            precond_steps: &[],
            postconditions: &[],
            regions: &[
                MemRegionSpec {
                    kind: RegionKind::StackFrame,
                    base_node: 4u16,
                    len_node: 3u16,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                },
                MemRegionSpec {
                    kind: RegionKind::StackArgRo,
                    base_node: 1u16,
                    len_node: 5u16,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                },
            ],
            region_invs: &[],
            entry_core: SymCoreState {
                regs: [
                    AbsByte::Param(0), AbsByte::Param(1), AbsByte::Param(2), AbsByte::Param(3),
                    AbsByte::Param(4), AbsByte::Param(5), AbsByte::Param(6), AbsByte::Param(7),
                    AbsByte::Param(8), AbsByte::Param(9), AbsByte::Param(10), AbsByte::Param(11),
                    AbsByte::Param(12), AbsByte::Param(13), AbsByte::Param(14), AbsByte::Param(15),
                    AbsByte::Param(16), AbsByte::Param(17), AbsByte::Param(18), AbsByte::Param(19),
                    AbsByte::Param(20), AbsByte::Param(21), AbsByte::Param(22), AbsByte::Param(23),
                    AbsByte::Param(24), AbsByte::Param(25), AbsByte::Param(26), AbsByte::Param(27),
                    AbsByte::Param(28), AbsByte::Param(29), AbsByte::Param(30), AbsByte::Param(31),
                    AbsByte::PubExpr { node: 1, byte_idx: 0 }, AbsByte::PubExpr { node: 1, byte_idx: 1 },
                    AbsByte::PubExpr { node: 1, byte_idx: 2 }, AbsByte::PubExpr { node: 1, byte_idx: 3 },
                    AbsByte::PubExpr { node: 1, byte_idx: 4 }, AbsByte::PubExpr { node: 1, byte_idx: 5 },
                    AbsByte::PubExpr { node: 1, byte_idx: 6 }, AbsByte::PubExpr { node: 1, byte_idx: 7 },
                    AbsByte::Param(40), AbsByte::Param(41), AbsByte::Param(42), AbsByte::Param(43),
                    AbsByte::Param(44), AbsByte::Param(45), AbsByte::Param(46), AbsByte::Param(47),
                    AbsByte::Param(48), AbsByte::Param(49), AbsByte::Param(50), AbsByte::Param(51),
                    AbsByte::Param(52), AbsByte::Param(53), AbsByte::Param(54), AbsByte::Param(55),
                    AbsByte::Param(56), AbsByte::Param(57), AbsByte::Param(58), AbsByte::Param(59),
                    AbsByte::Param(60), AbsByte::Param(61), AbsByte::Param(62), AbsByte::Param(63),
                    AbsByte::Param(64), AbsByte::Param(65), AbsByte::Param(66), AbsByte::Param(67),
                    AbsByte::Param(68), AbsByte::Param(69), AbsByte::Param(70), AbsByte::Param(71),
                    AbsByte::Param(72), AbsByte::Param(73), AbsByte::Param(74), AbsByte::Param(75),
                    AbsByte::Param(76), AbsByte::Param(77), AbsByte::Param(78), AbsByte::Param(79),
                    AbsByte::Param(80), AbsByte::Param(81), AbsByte::Param(82), AbsByte::Param(83),
                    AbsByte::Param(84), AbsByte::Param(85), AbsByte::Param(86), AbsByte::Param(87),
                    AbsByte::Param(88), AbsByte::Param(89), AbsByte::Param(90), AbsByte::Param(91),
                    AbsByte::Param(92), AbsByte::Param(93), AbsByte::Param(94), AbsByte::Param(95),
                    AbsByte::Param(96), AbsByte::Param(97), AbsByte::Param(98), AbsByte::Param(99),
                    AbsByte::Param(100), AbsByte::Param(101), AbsByte::Param(102), AbsByte::Param(103),
                    AbsByte::Param(104), AbsByte::Param(105), AbsByte::Param(106), AbsByte::Param(107),
                    AbsByte::Param(108), AbsByte::Param(109), AbsByte::Param(110), AbsByte::Param(111),
                    AbsByte::Param(112), AbsByte::Param(113), AbsByte::Param(114), AbsByte::Param(115),
                    AbsByte::Param(116), AbsByte::Param(117), AbsByte::Param(118), AbsByte::Param(119),
                    AbsByte::Param(120), AbsByte::Param(121), AbsByte::Param(122), AbsByte::Param(123),
                    AbsByte::Param(124), AbsByte::Param(125), AbsByte::Param(126), AbsByte::Param(127),
                ],
                flags: SymFlags {
                    cf: AbsFlag::Secret,
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag: AbsFlag::Const(false),
                },
                rip: 0x1400_1002u64,
            },
            entry_overrides: &[
                TrackedMemByte { region_idx: 1u8, off: 0u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 0u8 } },
                TrackedMemByte { region_idx: 1u8, off: 1u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 1u8 } },
                TrackedMemByte { region_idx: 1u8, off: 2u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 2u8 } },
                TrackedMemByte { region_idx: 1u8, off: 3u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 3u8 } },
                TrackedMemByte { region_idx: 1u8, off: 4u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 4u8 } },
                TrackedMemByte { region_idx: 1u8, off: 5u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 5u8 } },
                TrackedMemByte { region_idx: 1u8, off: 6u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 6u8 } },
                TrackedMemByte { region_idx: 1u8, off: 7u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 7u8 } },
                TrackedMemByte { region_idx: 1u8, off: 8u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 0u8 } },
                TrackedMemByte { region_idx: 1u8, off: 9u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 1u8 } },
                TrackedMemByte { region_idx: 1u8, off: 10u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 2u8 } },
                TrackedMemByte { region_idx: 1u8, off: 11u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 3u8 } },
                TrackedMemByte { region_idx: 1u8, off: 12u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 4u8 } },
                TrackedMemByte { region_idx: 1u8, off: 13u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 5u8 } },
                TrackedMemByte { region_idx: 1u8, off: 14u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 6u8 } },
                TrackedMemByte { region_idx: 1u8, off: 15u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 7u8 } },
                TrackedMemByte { region_idx: 1u8, off: 24u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 0u8 } },
                TrackedMemByte { region_idx: 1u8, off: 25u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 1u8 } },
                TrackedMemByte { region_idx: 1u8, off: 26u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 2u8 } },
                TrackedMemByte { region_idx: 1u8, off: 27u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 3u8 } },
                TrackedMemByte { region_idx: 1u8, off: 28u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 4u8 } },
                TrackedMemByte { region_idx: 1u8, off: 29u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 5u8 } },
                TrackedMemByte { region_idx: 1u8, off: 30u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 6u8 } },
                TrackedMemByte { region_idx: 1u8, off: 31u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 7u8 } },
                TrackedMemByte { region_idx: 1u8, off: 32u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 0u8 } },
                TrackedMemByte { region_idx: 1u8, off: 33u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 1u8 } },
                TrackedMemByte { region_idx: 1u8, off: 34u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 2u8 } },
                TrackedMemByte { region_idx: 1u8, off: 35u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 3u8 } },
                TrackedMemByte { region_idx: 1u8, off: 36u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 4u8 } },
                TrackedMemByte { region_idx: 1u8, off: 37u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 5u8 } },
                TrackedMemByte { region_idx: 1u8, off: 38u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 6u8 } },
                TrackedMemByte { region_idx: 1u8, off: 39u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 7u8 } },
            ],
            exit_core: SymCoreState {
                regs: [
                    AbsByte::Param(0), AbsByte::Param(1), AbsByte::Param(2), AbsByte::Param(3),
                    AbsByte::Param(4), AbsByte::Param(5), AbsByte::Param(6), AbsByte::Param(7),
                    AbsByte::Param(8), AbsByte::Param(9), AbsByte::Param(10), AbsByte::Param(11),
                    AbsByte::Param(12), AbsByte::Param(13), AbsByte::Param(14), AbsByte::Param(15),
                    AbsByte::Param(16), AbsByte::Param(17), AbsByte::Param(18), AbsByte::Param(19),
                    AbsByte::Param(20), AbsByte::Param(21), AbsByte::Param(22), AbsByte::Param(23),
                    AbsByte::Param(24), AbsByte::Param(25), AbsByte::Param(26), AbsByte::Param(27),
                    AbsByte::Param(28), AbsByte::Param(29), AbsByte::Param(30), AbsByte::Param(31),
                    AbsByte::PubExpr { node: 2, byte_idx: 0 }, AbsByte::PubExpr { node: 2, byte_idx: 1 },
                    AbsByte::PubExpr { node: 2, byte_idx: 2 }, AbsByte::PubExpr { node: 2, byte_idx: 3 },
                    AbsByte::PubExpr { node: 2, byte_idx: 4 }, AbsByte::PubExpr { node: 2, byte_idx: 5 },
                    AbsByte::PubExpr { node: 2, byte_idx: 6 }, AbsByte::PubExpr { node: 2, byte_idx: 7 },
                    AbsByte::Param(40), AbsByte::Param(41), AbsByte::Param(42), AbsByte::Param(43),
                    AbsByte::Param(44), AbsByte::Param(45), AbsByte::Param(46), AbsByte::Param(47),
                    AbsByte::Param(48), AbsByte::Param(49), AbsByte::Param(50), AbsByte::Param(51),
                    AbsByte::Param(52), AbsByte::Param(53), AbsByte::Param(54), AbsByte::Param(55),
                    AbsByte::Param(56), AbsByte::Param(57), AbsByte::Param(58), AbsByte::Param(59),
                    AbsByte::Param(60), AbsByte::Param(61), AbsByte::Param(62), AbsByte::Param(63),
                    AbsByte::Param(64), AbsByte::Param(65), AbsByte::Param(66), AbsByte::Param(67),
                    AbsByte::Param(68), AbsByte::Param(69), AbsByte::Param(70), AbsByte::Param(71),
                    AbsByte::Param(72), AbsByte::Param(73), AbsByte::Param(74), AbsByte::Param(75),
                    AbsByte::Param(76), AbsByte::Param(77), AbsByte::Param(78), AbsByte::Param(79),
                    AbsByte::Param(80), AbsByte::Param(81), AbsByte::Param(82), AbsByte::Param(83),
                    AbsByte::Param(84), AbsByte::Param(85), AbsByte::Param(86), AbsByte::Param(87),
                    AbsByte::Param(88), AbsByte::Param(89), AbsByte::Param(90), AbsByte::Param(91),
                    AbsByte::Param(92), AbsByte::Param(93), AbsByte::Param(94), AbsByte::Param(95),
                    AbsByte::Param(96), AbsByte::Param(97), AbsByte::Param(98), AbsByte::Param(99),
                    AbsByte::Param(100), AbsByte::Param(101), AbsByte::Param(102), AbsByte::Param(103),
                    AbsByte::Param(104), AbsByte::Param(105), AbsByte::Param(106), AbsByte::Param(107),
                    AbsByte::Param(108), AbsByte::Param(109), AbsByte::Param(110), AbsByte::Param(111),
                    AbsByte::Param(112), AbsByte::Param(113), AbsByte::Param(114), AbsByte::Param(115),
                    AbsByte::Param(116), AbsByte::Param(117), AbsByte::Param(118), AbsByte::Param(119),
                    AbsByte::Param(120), AbsByte::Param(121), AbsByte::Param(122), AbsByte::Param(123),
                    AbsByte::Param(124), AbsByte::Param(125), AbsByte::Param(126), AbsByte::Param(127),
                ],
                flags: SymFlags {
                    cf: AbsFlag::Secret,
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag: AbsFlag::Const(true),
                },
                rip: 0u64,
            },
            exit_overrides: &[],
            alt_exit: None,
            uses_simd: false,
            block_entry_ymms: &[],
            exit_ymm: None,
            blocks: &[BlockCert {
                num_vars: 3u16,
                num_entry_vars: 3u16,
                num_entry_assumptions: 3u16,
                fresh_vars: &[],
                entry_node_len: 8u16,
                nodes: &[
                    SymNode::Var(0u16),
                    SymNode::Var(1u16),
                    SymNode::Var(2u16),
                    SymNode::Const(8u64),
                    SymNode::AddrVal {
                        base: Some(1u16),
                        index: None,
                        scale: 1u8,
                        disp: 0xffff_ffff_ffff_fff8u64,
                        mask: u64::MAX,
                    },
                    SymNode::Const(40u64),
                    SymNode::Const(KERNEL_CS_SEL),
                    SymNode::Const(KERNEL_SS_SEL),
                ],
                assumptions: &[
                    Constraint::RegionValid { base: 4u16, len: 3u16 },
                    Constraint::RegionValid { base: 1u16, len: 5u16 },
                    Constraint::Disjoint { b1: 4u16, l1: 3u16, b2: 1u16, l2: 5u16 },
                ],
                entry_core: SymCoreState {
                    regs: [
                        AbsByte::Param(0), AbsByte::Param(1), AbsByte::Param(2), AbsByte::Param(3),
                        AbsByte::Param(4), AbsByte::Param(5), AbsByte::Param(6), AbsByte::Param(7),
                        AbsByte::Param(8), AbsByte::Param(9), AbsByte::Param(10), AbsByte::Param(11),
                        AbsByte::Param(12), AbsByte::Param(13), AbsByte::Param(14), AbsByte::Param(15),
                        AbsByte::Param(16), AbsByte::Param(17), AbsByte::Param(18), AbsByte::Param(19),
                        AbsByte::Param(20), AbsByte::Param(21), AbsByte::Param(22), AbsByte::Param(23),
                        AbsByte::Param(24), AbsByte::Param(25), AbsByte::Param(26), AbsByte::Param(27),
                        AbsByte::Param(28), AbsByte::Param(29), AbsByte::Param(30), AbsByte::Param(31),
                        AbsByte::PubExpr { node: 1, byte_idx: 0 }, AbsByte::PubExpr { node: 1, byte_idx: 1 },
                        AbsByte::PubExpr { node: 1, byte_idx: 2 }, AbsByte::PubExpr { node: 1, byte_idx: 3 },
                        AbsByte::PubExpr { node: 1, byte_idx: 4 }, AbsByte::PubExpr { node: 1, byte_idx: 5 },
                        AbsByte::PubExpr { node: 1, byte_idx: 6 }, AbsByte::PubExpr { node: 1, byte_idx: 7 },
                        AbsByte::Param(40), AbsByte::Param(41), AbsByte::Param(42), AbsByte::Param(43),
                        AbsByte::Param(44), AbsByte::Param(45), AbsByte::Param(46), AbsByte::Param(47),
                        AbsByte::Param(48), AbsByte::Param(49), AbsByte::Param(50), AbsByte::Param(51),
                        AbsByte::Param(52), AbsByte::Param(53), AbsByte::Param(54), AbsByte::Param(55),
                        AbsByte::Param(56), AbsByte::Param(57), AbsByte::Param(58), AbsByte::Param(59),
                        AbsByte::Param(60), AbsByte::Param(61), AbsByte::Param(62), AbsByte::Param(63),
                        AbsByte::Param(64), AbsByte::Param(65), AbsByte::Param(66), AbsByte::Param(67),
                        AbsByte::Param(68), AbsByte::Param(69), AbsByte::Param(70), AbsByte::Param(71),
                        AbsByte::Param(72), AbsByte::Param(73), AbsByte::Param(74), AbsByte::Param(75),
                        AbsByte::Param(76), AbsByte::Param(77), AbsByte::Param(78), AbsByte::Param(79),
                        AbsByte::Param(80), AbsByte::Param(81), AbsByte::Param(82), AbsByte::Param(83),
                        AbsByte::Param(84), AbsByte::Param(85), AbsByte::Param(86), AbsByte::Param(87),
                        AbsByte::Param(88), AbsByte::Param(89), AbsByte::Param(90), AbsByte::Param(91),
                        AbsByte::Param(92), AbsByte::Param(93), AbsByte::Param(94), AbsByte::Param(95),
                        AbsByte::Param(96), AbsByte::Param(97), AbsByte::Param(98), AbsByte::Param(99),
                        AbsByte::Param(100), AbsByte::Param(101), AbsByte::Param(102), AbsByte::Param(103),
                        AbsByte::Param(104), AbsByte::Param(105), AbsByte::Param(106), AbsByte::Param(107),
                        AbsByte::Param(108), AbsByte::Param(109), AbsByte::Param(110), AbsByte::Param(111),
                        AbsByte::Param(112), AbsByte::Param(113), AbsByte::Param(114), AbsByte::Param(115),
                        AbsByte::Param(116), AbsByte::Param(117), AbsByte::Param(118), AbsByte::Param(119),
                        AbsByte::Param(120), AbsByte::Param(121), AbsByte::Param(122), AbsByte::Param(123),
                        AbsByte::Param(124), AbsByte::Param(125), AbsByte::Param(126), AbsByte::Param(127),
                    ],
                    flags: SymFlags {
                        cf: AbsFlag::Secret,
                        pf: AbsFlag::Secret,
                        af: AbsFlag::Secret,
                        zf: AbsFlag::Secret,
                        sf: AbsFlag::Secret,
                        of: AbsFlag::Secret,
                        df: AbsFlag::Const(false),
                        if_flag: AbsFlag::Const(false),
                    },
                    rip: 0x1400_1002u64,
                },
                entry_overrides: &[
                    TrackedMemByte { region_idx: 1u8, off: 0u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 0u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 1u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 1u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 2u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 2u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 3u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 3u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 4u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 4u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 5u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 5u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 6u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 6u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 7u32, val: AbsByte::PubExpr { node: 0u16, byte_idx: 7u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 8u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 0u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 9u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 1u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 10u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 2u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 11u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 3u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 12u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 4u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 13u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 5u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 14u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 6u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 15u32, val: AbsByte::PubExpr { node: 6u16, byte_idx: 7u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 24u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 0u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 25u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 1u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 26u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 2u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 27u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 3u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 28u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 4u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 29u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 5u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 30u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 6u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 31u32, val: AbsByte::PubExpr { node: 2u16, byte_idx: 7u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 32u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 0u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 33u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 1u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 34u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 2u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 35u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 3u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 36u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 4u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 37u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 5u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 38u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 6u8 } },
                    TrackedMemByte { region_idx: 1u8, off: 39u32, val: AbsByte::PubExpr { node: 7u16, byte_idx: 7u8 } },
                ],
                steps: &[],
                inst_hints: &[],
                term: BlockTermCert::Iretq(IretqCert {
                    rsp_hint: PubOpHint { node: 1u16, eq_step: None },
                    cs_const_node: 6u16,
                    ss_const_node: 7u16,
                    frame_rip_mem: MemAccessCert {
                        base_node: None, index_node: None, raw_addr_node: 1u16, addr_node: 1u16,
                        addr_eq_step: None, region_idx: 1u8, const_off: None, off_node: 3u16,
                        off_add_node: 1u16, off_eq_step: None, wb_add_node: 1u16, no_ovf_step: None,
                        bound_step: None, load_pub_node: None, sub_range: None, stride_slot: None,
                        inv_val_cert: None,
                    },
                    rip_val_eq_step: None,
                    frame_cs_mem: MemAccessCert {
                        base_node: None, index_node: None, raw_addr_node: 1u16, addr_node: 1u16,
                        addr_eq_step: None, region_idx: 1u8, const_off: None, off_node: 3u16,
                        off_add_node: 1u16, off_eq_step: None, wb_add_node: 1u16, no_ovf_step: None,
                        bound_step: None, load_pub_node: None, sub_range: None, stride_slot: None,
                        inv_val_cert: None,
                    },
                    cs_val_eq_step: None,
                    frame_rflags_mem: MemAccessCert {
                        base_node: None, index_node: None, raw_addr_node: 1u16, addr_node: 1u16,
                        addr_eq_step: None, region_idx: 1u8, const_off: None, off_node: 3u16,
                        off_add_node: 1u16, off_eq_step: None, wb_add_node: 1u16, no_ovf_step: None,
                        bound_step: None, load_pub_node: None, sub_range: None, stride_slot: None,
                        inv_val_cert: None,
                    },
                    frame_rsp_mem: MemAccessCert {
                        base_node: None, index_node: None, raw_addr_node: 1u16, addr_node: 1u16,
                        addr_eq_step: None, region_idx: 1u8, const_off: None, off_node: 3u16,
                        off_add_node: 1u16, off_eq_step: None, wb_add_node: 1u16, no_ovf_step: None,
                        bound_step: None, load_pub_node: None, sub_range: None, stride_slot: None,
                        inv_val_cert: None,
                    },
                    new_rsp_hint: PubOpHint { node: 1u16, eq_step: None },
                    frame_ss_mem: MemAccessCert {
                        base_node: None, index_node: None, raw_addr_node: 1u16, addr_node: 1u16,
                        addr_eq_step: None, region_idx: 1u8, const_off: None, off_node: 3u16,
                        off_add_node: 1u16, off_eq_step: None, wb_add_node: 1u16, no_ovf_step: None,
                        bound_step: None, load_pub_node: None, sub_range: None, stride_slot: None,
                        inv_val_cert: None,
                    },
                    ss_val_eq_step: None,
                    exit_postcond_proofs: &[],
                    exit_reg_eq_steps: &[
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
                    ],
                    exit_flag_eq_steps: [None, None, None, None, None, None, None, None],
                    exit_ov_eq_steps: &[],
                }),
            }],
        },
    ] }

proof fn lemma_lookup_override_opt_hit(ovs: Seq<TrackedMemByte>, r_idx: u8, idx: int)
    requires
        0 <= idx < ovs.len(),
        ovs[idx].region_idx == r_idx,
        forall|j: int| idx < j < ovs.len() ==> !((#[trigger] ovs[j]).region_idx == r_idx && ovs[j].off == ovs[idx].off),
    ensures
        spec_lookup_override_opt(ovs, r_idx, ovs[idx].off as int) == Some(ovs[idx].val),
    decreases ovs.len() - idx,
{
    if idx == ovs.len() - 1 {
    } else {
        lemma_lookup_override_opt_hit(ovs.drop_last(), r_idx, idx);
    }
}

proof fn lemma_lookup_override_opt_miss(ovs: Seq<TrackedMemByte>, r_idx: u8, off: int)
    requires
        forall|j: int| 0 <= j < ovs.len() ==> !((#[trigger] ovs[j]).region_idx == r_idx && (ovs[j].off as int) == off),
    ensures
        spec_lookup_override_opt(ovs, r_idx, off).is_none(),
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        lemma_lookup_override_opt_miss(ovs.drop_last(), r_idx, off);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m2_nonvac_isr_block_safety(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        code == seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8],
        code_base == 0x1400_1000u64,
        bundle.funcs@.len() == 2,
        bundle.funcs@[1].entry_rip == 0x1400_1002u64,
        spec_isr_func_shape_ok(bundle.funcs@[1], 8u32),
        bundle.funcs@[1].blocks@.len() == 1,
        bundle.funcs@[1].blocks@[0].inst_hints@.len() == 0,
        bundle.funcs@[1].blocks@[0].nodes@ == bundle.funcs@[1].func_nodes@,
        bundle.funcs@[1].blocks@[0].entry_core == bundle.funcs@[1].entry_core,
        bundle.funcs@[1].blocks@[0].entry_overrides@ == bundle.funcs@[1].entry_overrides@,
        bundle.funcs@[1].blocks@[0].num_entry_vars == 3u16,
        bundle.funcs@[1].blocks@[0].num_entry_assumptions == 3u16,
        bundle.funcs@[1].blocks@[0].assumptions@ == bundle.funcs@[1].preconditions@,
        match bundle.funcs@[1].blocks@[0].term { BlockTermCert::Iretq(_) => true, _ => false },
    ensures
        spec_m2_block_safety(bundle, 1, 0, code, code_base, rdata_base, rdata),
{
    reveal(spec_isr_func_shape_ok);
    reveal_with_fuel(spec_block_inst_rip, 2);
    reveal_with_fuel(spec_exec_concrete_steps, 1);
    lemma_m2_decode_jmp_self_and_iretq(code, code_base);
    let isr = bundle.funcs@[1];
    let isr_blk0 = isr.blocks@[0];
    assert forall|k: nat| k <= 0nat implies
        match #[trigger] spec_block_inst_rip(code, code_base, isr_blk0.entry_core.rip, k) {
            Some(r) => spec_fetch_decode(code, code_base, r).is_some(),
            None => false,
        }
    by {
        assert(k == 0nat);
    };
    assert(spec_m2_block_prefix_safe(isr, isr_blk0, code, code_base, rdata_base, rdata, 0nat)) by {
        assert forall|e: PubEnv, pe: Seq<u8>, et: Seq<ExtStepInput>, st: SpecConcreteState|
            #![trigger
                rel_matches(spec_block_entry_rel(isr, isr_blk0, e), pe, st),
                spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st, 0nat)
            ]
            e.vars.len() >= (isr_blk0.num_entry_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
                && spec_all_constraints_hold(isr.func_nodes@, isr.preconditions@, e)
                && spec_all_constraints_hold(
                    isr_blk0.nodes@,
                    isr_blk0.assumptions@.subrange(0, isr_blk0.num_entry_assumptions as int),
                    e,
                )
                && spec_regions_env_valid(isr_blk0.nodes@, isr.regions@, rdata_base, rdata, e)
                && (spec_eval_node(isr_blk0.nodes@, isr.regions@[0].base_node as nat, e) as int)
                    + (spec_eval_node(isr_blk0.nodes@, isr.regions@[0].len_node as nat, e) as int)
                    <= (u64::MAX as int)
                && rel_matches(spec_block_entry_rel(isr, isr_blk0, e), pe, st)
                && spec_region_invs_hold(isr_blk0.nodes@, isr.regions@, isr.region_invs@, e, st)
            implies (
                forall|t: nat| t <= 0nat ==> (
                    #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st, t).is_some()
                    && ({
                        let tr = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st, t).unwrap();
                        Some(tr.final_state.rip) == spec_block_inst_rip(code, code_base, isr_blk0.entry_core.rip, t)
                            && spec_eval_node(isr_blk0.nodes@, isr.regions@[0].base_node as nat, e)
                                <= spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true)
                            && (spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true) as int)
                                <= (spec_eval_node(isr_blk0.nodes@, isr.regions@[0].base_node as nat, e) as int)
                                    + (spec_eval_node(isr_blk0.nodes@, isr.regions@[0].len_node as nat, e) as int)
                    })
                )
            )
        by {
            let rel_b = spec_block_entry_rel(isr, isr_blk0, e);
            assert(st.rip == rel_b.rip && rel_b.rip == isr_blk0.entry_core.rip);
            assert forall|j: int| 0 <= j < 8 implies
                #[trigger] sec_byte_matches(
                    spec_instantiate_byte(isr_blk0.nodes@, isr_blk0.entry_core.regs@[32 + j], e),
                    pe,
                    st.regs[32 + j],
                )
            by {
                assert(rel_b.regs[32 + j] == spec_instantiate_byte(isr_blk0.nodes@, isr_blk0.entry_core.regs@[32 + j], e));
            };
            lemma_rsp_matches_pub_node(isr_blk0.nodes@, isr_blk0.entry_core.regs@, e, pe, st.regs, 1u16);
            let frame_rsp = spec_eval_node(isr_blk0.nodes@, 1nat, e);
            lemma_eval_const_node(isr_blk0.nodes@, 3nat, 8u64, e);
            lemma_eval_addr_val_node(
                isr_blk0.nodes@,
                isr.num_exit_vars as int,
                4nat,
                Some(1u16),
                None,
                1u8,
                0u64.wrapping_sub(8u64),
                u64::MAX,
                e,
            );
            let sb = spec_eval_node(isr_blk0.nodes@, 4nat, e);
            let raw_sb = frame_rsp.wrapping_add(0u64).wrapping_add(0u64.wrapping_sub(8u64));
            assert((raw_sb & u64::MAX) == raw_sb && raw_sb == frame_rsp.wrapping_add(0u64.wrapping_sub(8u64))) by (bit_vector)
                requires raw_sb == frame_rsp.wrapping_add(0u64).wrapping_add(0u64.wrapping_sub(8u64));
            assert(spec_regions_env_valid(isr_blk0.nodes@, isr.regions@, rdata_base, rdata, e));
            assert((sb as int) + 8 <= (u64::MAX as int) + 1);
            assert(sb <= frame_rsp && (frame_rsp as int) <= (sb as int) + 8);
        };
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m2_nonvac_root_block_sound(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        code == seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8],
        code_base == 0x1400_1000u64,
        rdata_base == 0x1400_5000u64,
        rdata == seq![0x5au8; 8],
        bundle.funcs@.len() == 2,
        !bundle.funcs@[0].uses_simd,
        bundle.funcs@[0].blocks@.len() == 1,
        spec_func_wf(bundle.funcs@[0], rdata_base, rdata),
        bundle.funcs@[0].isr_frame_region.is_none(),
        bundle.funcs@[0].func_nodes@.len() == 7,
        bundle.funcs@[0].preconditions@ == seq![Constraint::RegionValid { base: 0u16, len: 1u16 }],
        bundle.funcs@[0].regions@.len() == 3,
        bundle.funcs@[0].func_nodes@[0] == SymNode::Const(0x0008_0080u64),
        bundle.funcs@[0].func_nodes@[1] == SymNode::Const(0x0007_FF78u64),
        bundle.funcs@[0].func_nodes@[2] == SymNode::Const(0x000F_FFF8u64),
        bundle.funcs@[0].func_nodes@[3] == SymNode::Const(8u64),
        bundle.funcs@[0].func_nodes@[4] == SymNode::Const(0x1400_3000u64),
        bundle.funcs@[0].func_nodes@[5] == SymNode::Const(0x0020_0000u64),
        bundle.funcs@[0].func_nodes@[6] == SymNode::Const(16u64),
        bundle.funcs@[0].blocks@[0].entry_core.rip == 0x1400_1000u64,
        bundle.funcs@[0].blocks@[0].inst_hints@.len() == 0,
        bundle.funcs@[0].blocks@[0].nodes@ == bundle.funcs@[0].func_nodes@,
        bundle.funcs@[0].blocks@[0].assumptions@ == bundle.funcs@[0].preconditions@,
        bundle.funcs@[0].blocks@[0].num_entry_vars == 0u16,
        bundle.funcs@[0].blocks@[0].num_entry_assumptions == 1u16,
        match bundle.funcs@[0].blocks@[0].term { BlockTermCert::Jmp { .. } => true, _ => false },
    ensures
        spec_block_local_sound_mode(bundle.funcs@, 0, 0, code, code_base, rdata_base, rdata, true),
{
    let root = bundle.funcs@[0];
    let root_blk0 = root.blocks@[0];
    let frame_base: u64 = 0x0008_0080u64;
    let frame_len: u64 = 0x0007_FF78u64;
    let ret_base: u64 = 0x000F_FFF8u64;
    let ret_len: u64 = 8u64;
    let buf_base: u64 = 0x0020_0000u64;
    let buf_len: u64 = 16u64;
    let sentinel_rip: u64 = 0x1400_3000u64;
    assert forall|e: PubEnv, pe1: Seq<u8>, pe2: Seq<u8>, et: Seq<ExtStepInput>, st1: SpecConcreteState, st2: SpecConcreteState|
        #![trigger
            rel_matches(spec_block_entry_rel(root, root_blk0, e), pe1, st1),
            rel_matches(spec_block_entry_rel(root, root_blk0, e), pe2, st2),
            spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, 1nat)
        ]
        e.vars.len() >= (root_blk0.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
            && spec_all_constraints_hold(root.func_nodes@, root.preconditions@, e)
            && spec_all_constraints_hold(root_blk0.nodes@, root_blk0.assumptions@.subrange(0, root_blk0.num_entry_assumptions as int), e)
            && spec_regions_env_valid(root_blk0.nodes@, root.regions@, rdata_base, rdata, e)
            && rel_matches(spec_block_entry_rel(root, root_blk0, e), pe1, st1)
            && rel_matches(spec_block_entry_rel(root, root_blk0, e), pe2, st2)
            && spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, e, st1)
            && spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, e, st2)
            && spec_expected_irq_matches(root, st1)
            && spec_expected_irq_matches(root, st2)
            && spec_isr_frame_inv_holds(root, e, st1)
            && spec_isr_frame_inv_holds(root, e, st2)
            && st1 == st2 && pe1 == pe2
        implies (
            (forall|t: nat| t <= 1nat ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).is_some()
                && ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).unwrap();
                    tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
                })
            ))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, 1nat).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, 1nat).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < root.blocks@.len()
                    && next_env.vars.len() >= (root.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(root.num_func_vars as nat, next_env, e)
                    && spec_all_constraints_hold(root.func_nodes@, root.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        root.blocks@[next_b].nodes@,
                        root.blocks@[next_b].assumptions@.subrange(0, root.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(root.blocks@[next_b].nodes@, root.regions@, rdata_base, rdata, next_env)
                    && #[trigger] rel_matches(spec_block_entry_rel(root, root.blocks@[next_b], next_env), pe1, s1_m)
                    && rel_matches(spec_block_entry_rel(root, root.blocks@[next_b], next_env), pe2, s2_m)
                    && spec_region_invs_hold(root.blocks@[next_b].nodes@, root.regions@, root.region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(root.blocks@[next_b].nodes@, root.regions@, root.region_invs@, next_env, s2_m)
                    && spec_expected_irq_matches(root, s1_m)
                    && spec_expected_irq_matches(root, s2_m)
                    && spec_isr_frame_inv_holds(root, next_env, s1_m)
                    && spec_isr_frame_inv_holds(root, next_env, s2_m)
            })
        )
    by {
        reveal_with_fuel(spec_exec_concrete_steps, 1);
        lemma_m2_nonvac_eval_jmp_one(code, code_base, et, st1);
        let ext0 = spec_ext_head(et);
        let s1_m = spec_apply_dma(st1, ext0.dma_writes);
        let rel_b = spec_block_entry_rel(root, root_blk0, e);
        let next_env = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_b.mem_dma, e.rw_pub_mem, ext0.dma_writes),
            ..e
        };
        lemma_apply_dma_preserves_rel_and_invs(
            root_blk0.nodes@, root.regions@, root.region_invs@, root.func_nodes@, root.precond_steps@,
            rdata_base, rdata, root_blk0.entry_core.regs@, root_blk0.entry_core.flags, root_blk0.entry_core.rip,
            root_blk0.entry_overrides@, e, pe1, pe2, st1, st2, ext0.dma_writes,
        );
        lemma_eval_const_node(root.func_nodes@, 0, frame_base, next_env);
        lemma_eval_const_node(root.func_nodes@, 1, frame_len, next_env);
        lemma_eval_const_node(root.func_nodes@, 2, ret_base, next_env);
        lemma_eval_const_node(root.func_nodes@, 3, ret_len, next_env);
        lemma_eval_const_node(root.func_nodes@, 4, sentinel_rip, next_env);
        lemma_eval_const_node(root.func_nodes@, 5, buf_base, next_env);
        lemma_eval_const_node(root.func_nodes@, 6, buf_len, next_env);
        assert(spec_eval_constraint(root.func_nodes@, root.preconditions@[0], next_env));
        assert(spec_all_constraints_hold(root.func_nodes@, root.preconditions@, next_env));
        assert(spec_all_constraints_hold(
            root_blk0.nodes@,
            root_blk0.assumptions@.subrange(0, root_blk0.num_entry_assumptions as int),
            next_env,
        ));
        assert(spec_env_agrees_func_prefix(root.num_func_vars as nat, next_env, e));
        assert(spec_regions_env_valid(root_blk0.nodes@, root.regions@, rdata_base, rdata, next_env));
        assert(spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, next_env, s1_m));
        assert(spec_expected_irq_matches(root, s1_m));
        assert(spec_isr_frame_inv_holds(root, next_env, s1_m));
        assert(rel_matches(spec_block_entry_rel(root, root_blk0, next_env), pe1, s1_m));
        assert(rel_matches(spec_block_entry_rel(root, root_blk0, next_env), pe2, s1_m));
        assert forall|t: nat| t <= 1nat implies (
            #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).is_some()
            && ({
                let tr1 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).unwrap();
                tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
            })
        ) by {
            assert(t == 0nat || t == 1nat);
        };
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m2_nonvac_isr_block_sound(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        code == seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8],
        code_base == 0x1400_1000u64,
        rdata_base == 0x1400_5000u64,
        rdata == seq![0x5au8; 8],
        bundle.funcs@.len() == 2,
        bundle.funcs@[1].entry_rip == 0x1400_1002u64,
        bundle.funcs@[1].blocks@.len() == 1,
        spec_isr_func_shape_ok(bundle.funcs@[1], 8u32),
        spec_func_wf(bundle.funcs@[1], rdata_base, rdata),
        bundle.funcs@[1].blocks@[0].inst_hints@.len() == 0,
        bundle.funcs@[1].blocks@[0].nodes@ == bundle.funcs@[1].func_nodes@,
        bundle.funcs@[1].blocks@[0].entry_core == bundle.funcs@[1].entry_core,
        bundle.funcs@[1].blocks@[0].entry_overrides@ == bundle.funcs@[1].entry_overrides@,
        bundle.funcs@[1].blocks@[0].num_entry_vars == 3u16,
        bundle.funcs@[1].blocks@[0].num_entry_assumptions == 3u16,
        bundle.funcs@[1].blocks@[0].assumptions@ == bundle.funcs@[1].preconditions@,
        match bundle.funcs@[1].blocks@[0].term { BlockTermCert::Iretq(_) => true, _ => false },
    ensures
        spec_block_local_sound_mode(bundle.funcs@, 1, 0, code, code_base, rdata_base, rdata, true),
{
    let isr = bundle.funcs@[1];
    let isr_blk0 = isr.blocks@[0];
    assert forall|e: PubEnv, pe1: Seq<u8>, pe2: Seq<u8>, et: Seq<ExtStepInput>, st1: SpecConcreteState, st2: SpecConcreteState|
        #![trigger
            rel_matches(spec_block_entry_rel(isr, isr_blk0, e), pe1, st1),
            rel_matches(spec_block_entry_rel(isr, isr_blk0, e), pe2, st2),
            spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, 1nat)
        ]
        e.vars.len() >= (isr_blk0.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
            && spec_all_constraints_hold(isr.func_nodes@, isr.preconditions@, e)
            && spec_all_constraints_hold(isr_blk0.nodes@, isr_blk0.assumptions@.subrange(0, isr_blk0.num_entry_assumptions as int), e)
            && spec_regions_env_valid(isr_blk0.nodes@, isr.regions@, rdata_base, rdata, e)
            && rel_matches(spec_block_entry_rel(isr, isr_blk0, e), pe1, st1)
            && rel_matches(spec_block_entry_rel(isr, isr_blk0, e), pe2, st2)
            && spec_region_invs_hold(isr_blk0.nodes@, isr.regions@, isr.region_invs@, e, st1)
            && spec_region_invs_hold(isr_blk0.nodes@, isr.regions@, isr.region_invs@, e, st2)
            && spec_expected_irq_matches(isr, st1)
            && spec_expected_irq_matches(isr, st2)
            && spec_isr_frame_inv_holds(isr, e, st1)
            && spec_isr_frame_inv_holds(isr, e, st2)
            && st1 == st2 && pe1 == pe2
        implies (
            (forall|t: nat| t <= 1nat ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).is_some()
                && ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).unwrap();
                    tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
                })
            ))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, 1nat).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, 1nat).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                s1_m.rip == spec_eval_node(isr.func_nodes@, isr.ret_addr_node as nat, e)
                    && s2_m.rip == s1_m.rip
                    && (exists|use_alt: bool, exit_env: PubEnv|
                        spec_func_exit_ok(isr, use_alt)
                        && exit_env.vars.len() >= (isr.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(isr.num_func_vars as nat, exit_env, e)
                        && spec_all_constraints_hold(isr.func_nodes@, spec_func_exit_postconditions(isr, use_alt), exit_env)
                        && #[trigger] rel_matches(spec_func_exit_rel_k(isr, use_alt, exit_env), pe1, s1_m)
                        && rel_matches(spec_func_exit_rel_k(isr, use_alt, exit_env), pe2, s2_m)
                        && spec_func_region_invs_hold(isr, exit_env, s1_m)
                        && spec_func_region_invs_hold(isr, exit_env, s2_m))
            })
        )
    by {
        reveal_with_fuel(spec_exec_concrete_steps, 1);
        lemma_m2_nonvac_eval_iretq_one(isr, code, code_base, et, e, pe1, st1);
        reveal(spec_isr_func_shape_ok);
        assert(spec_func_exit_ok(isr, false));
        assert(spec_env_agrees_func_prefix(isr.num_func_vars as nat, e, e));
        assert(spec_func_exit_postconditions(isr, false) == isr.postconditions@);
        assert(isr.postconditions@.len() == 0);
        assert(spec_all_constraints_hold(isr.func_nodes@, spec_func_exit_postconditions(isr, false), e));
        assert forall|t: nat| t <= 1nat implies (
            #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).is_some()
            && ({
                let tr1 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st2, t).unwrap();
                tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
            })
        ) by {
            assert(t == 0nat || t == 1nat);
        };
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_m2_nonvac_root_block_safety(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        code == seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8],
        code_base == 0x1400_1000u64,
        bundle.funcs@.len() == 2,
        !bundle.funcs@[0].uses_simd,
        bundle.funcs@[0].blocks@.len() == 1,
        bundle.funcs@[0].regions@.len() >= 1,
        bundle.funcs@[0].regions@[0].base_node == 0u16,
        bundle.funcs@[0].regions@[0].len_node == 1u16,
        bundle.funcs@[0].func_nodes@.len() == 7,
        bundle.funcs@[0].func_nodes@[0] == SymNode::Const(0x0008_0080u64),
        bundle.funcs@[0].func_nodes@[1] == SymNode::Const(0x0007_FF78u64),
        bundle.funcs@[0].func_nodes@[2] == SymNode::Const(0x000F_FFF8u64),
        bundle.funcs@[0].blocks@[0].entry_core.rip == 0x1400_1000u64,
        bundle.funcs@[0].blocks@[0].inst_hints@.len() == 0,
        bundle.funcs@[0].blocks@[0].nodes@ == bundle.funcs@[0].func_nodes@,
        bundle.funcs@[0].blocks@[0].entry_core.regs@.len() == 128,
        forall|j: int| 0 <= j < 8 ==> #[trigger] bundle.funcs@[0].blocks@[0].entry_core.regs@[32 + j] == (AbsByte::PubExpr { node: 2u16, byte_idx: j as u8 }),
        bundle.funcs@[0].blocks@[0].num_entry_vars == 0u16,
        bundle.funcs@[0].blocks@[0].num_entry_assumptions == 1u16,
        bundle.funcs@[0].blocks@[0].assumptions@.len() == 1,
        match bundle.funcs@[0].blocks@[0].term { BlockTermCert::Jmp { .. } => true, _ => false },
    ensures
        spec_m2_block_safety(bundle, 0, 0, code, code_base, rdata_base, rdata),
{
    let root = bundle.funcs@[0];
    let root_blk0 = root.blocks@[0];
    let frame_base: u64 = 0x0008_0080u64;
    let frame_len: u64 = 0x0007_FF78u64;
    let ret_base: u64 = 0x000F_FFF8u64;
    reveal_with_fuel(spec_block_inst_rip, 2);
    reveal_with_fuel(spec_exec_concrete_steps, 1);
    lemma_m2_decode_jmp_self_and_iretq(code, code_base);
    assert forall|k: nat| k <= 0nat implies
        match #[trigger] spec_block_inst_rip(code, code_base, root_blk0.entry_core.rip, k) {
            Some(r) => spec_fetch_decode(code, code_base, r).is_some(),
            None => false,
        }
    by {
        assert(k == 0nat);
    };
    assert(spec_m2_block_prefix_safe(root, root_blk0, code, code_base, rdata_base, rdata, 0nat)) by {
        assert forall|e: PubEnv, pe: Seq<u8>, et: Seq<ExtStepInput>, st: SpecConcreteState|
            #![trigger
                rel_matches(spec_block_entry_rel(root, root_blk0, e), pe, st),
                spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st, 0nat)
            ]
            e.vars.len() >= (root_blk0.num_entry_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
                && spec_all_constraints_hold(root.func_nodes@, root.preconditions@, e)
                && spec_all_constraints_hold(
                    root_blk0.nodes@,
                    root_blk0.assumptions@.subrange(0, root_blk0.num_entry_assumptions as int),
                    e,
                )
                && spec_regions_env_valid(root_blk0.nodes@, root.regions@, rdata_base, rdata, e)
                && (spec_eval_node(root_blk0.nodes@, root.regions@[0].base_node as nat, e) as int)
                    + (spec_eval_node(root_blk0.nodes@, root.regions@[0].len_node as nat, e) as int)
                    <= (u64::MAX as int)
                && rel_matches(spec_block_entry_rel(root, root_blk0, e), pe, st)
                && spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, e, st)
            implies (
                forall|t: nat| t <= 0nat ==> (
                    #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st, t).is_some()
                    && ({
                        let tr = spec_exec_concrete_steps(code, code_base, Seq::empty(), et, st, t).unwrap();
                        Some(tr.final_state.rip) == spec_block_inst_rip(code, code_base, root_blk0.entry_core.rip, t)
                            && spec_eval_node(root_blk0.nodes@, root.regions@[0].base_node as nat, e)
                                <= spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true)
                            && (spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true) as int)
                                <= (spec_eval_node(root_blk0.nodes@, root.regions@[0].base_node as nat, e) as int)
                                    + (spec_eval_node(root_blk0.nodes@, root.regions@[0].len_node as nat, e) as int)
                    })
                )
            )
        by {
            let rel_b = spec_block_entry_rel(root, root_blk0, e);
            assert(st.rip == rel_b.rip && rel_b.rip == root_blk0.entry_core.rip);
            lemma_eval_const_node(root_blk0.nodes@, 0, frame_base, e);
            lemma_eval_const_node(root_blk0.nodes@, 1, frame_len, e);
            lemma_eval_const_node(root_blk0.nodes@, 2, ret_base, e);
            assert forall|j: int| 0 <= j < 8 implies
                #[trigger] sec_byte_matches(
                    spec_instantiate_byte(root_blk0.nodes@, root_blk0.entry_core.regs@[32 + j], e),
                    pe,
                    st.regs[32 + j],
                )
            by {
                assert(rel_b.regs[32 + j] == spec_instantiate_byte(root_blk0.nodes@, root_blk0.entry_core.regs@[32 + j], e));
            };
            lemma_rsp_matches_pub_node(root_blk0.nodes@, root_blk0.entry_core.regs@, e, pe, st.regs, 2u16);
        };
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_m2_nonvac_root_wf(
    stack_top: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        stack_top == 0x0010_0000u64,
        rdata_base == 0x1400_5000u64,
        rdata == seq![0x5au8; 8],
    ensures
        ({
            let root = spec_m2_nonvac_funcs()[0];
            let root_blk0 = root.blocks@[0];
            spec_m2_nonvac_funcs()@.len() == 2
                && root.entry_rip == 0x1400_1000u64
                && root.expected_irq_rip == Some(0x1400_1002u64)
                && root.isr_frame_region.is_none()
                && !root.uses_simd
                && root.alt_exit.is_none()
                && root.ret_addr_node == 4u16
                && root.num_func_vars == 0u16
                && root.blocks@.len() == 1
                && spec_func_wf(root, rdata_base, rdata)
                && spec_m2_func_stack_ok(root, stack_top)
                && root.func_nodes@.len() == 7
                && root.func_nodes@[0] == SymNode::Const(0x0008_0080u64)
                && root.func_nodes@[1] == SymNode::Const(0x0007_FF78u64)
                && root.func_nodes@[2] == SymNode::Const(0x000F_FFF8u64)
                && root.func_nodes@[3] == SymNode::Const(8u64)
                && root.func_nodes@[4] == SymNode::Const(0x1400_3000u64)
                && root.func_nodes@[5] == SymNode::Const(0x0020_0000u64)
                && root.func_nodes@[6] == SymNode::Const(16u64)
                && root.preconditions@ == seq![Constraint::RegionValid { base: 0u16, len: 1u16 }]
                && root.regions@.len() == 3
                && root.regions@[0].kind == RegionKind::StackFrame
                && root.regions@[0].base_node == 0u16
                && root.regions@[0].len_node == 1u16
                && root.regions@[0].default_class == RegionDefault::PubUnknown
                && !root.regions@[0].is_sink
                && !root.regions@[0].is_dma
                && root.regions@[1].kind == (RegionKind::StackRetAddr { ret_node: 4u16 })
                && root.regions@[1].base_node == 2u16
                && root.regions@[1].len_node == 3u16
                && !root.regions@[1].is_sink
                && !root.regions@[1].is_dma
                && root.regions@[2].kind == RegionKind::BufferRw
                && root.regions@[2].base_node == 5u16
                && root.regions@[2].len_node == 6u16
                && root.regions@[2].default_class == RegionDefault::PubUnknown
                && !root.regions@[2].is_sink
                && !root.regions@[2].is_dma
                && root.region_invs@.len() == 1
                && root.region_invs@[0] == (RegionValInv {
                    region_idx: 2u8,
                    start_off: 0u32,
                    end_off: 8u32,
                    stride: 1u32,
                    field_off: 0u32,
                    kind: RegionValInvKind::WordRange {
                        width: Width::W8,
                        lo: 0u64,
                        hi: 255u64,
                    },
                })
                && root.entry_overrides@.len() == 1
                && root.entry_overrides@[0] == (TrackedMemByte {
                    region_idx: 2u8,
                    off: 0u32,
                    val: AbsByte::PubExpr { node: 4u16, byte_idx: 1u8 },
                })
                && root.entry_core.rip == 0x1400_1000u64
                && root.entry_core.flags == (SymFlags {
                    cf: AbsFlag::Secret,
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag: AbsFlag::Const(false),
                })
                && root.entry_core.regs@.len() == 128
                && (forall|i: int| 0 <= i < 128 ==> #[trigger] root.entry_core.regs@[i] == (
                    if 32 <= i && i < 40 {
                        AbsByte::PubExpr { node: 2u16, byte_idx: (i - 32) as u8 }
                    } else {
                        AbsByte::Secret
                    }
                ))
                && root_blk0.entry_core.rip == 0x1400_1000u64
                && root_blk0.entry_core.regs@ == root.entry_core.regs@
                && root_blk0.entry_core.flags == root.entry_core.flags
                && root_blk0.inst_hints@.len() == 0
                && root_blk0.nodes@ == root.func_nodes@
                && root_blk0.assumptions@ == root.preconditions@
                && root_blk0.num_entry_vars == 0u16
                && root_blk0.num_entry_assumptions == 1u16
                && match root_blk0.term { BlockTermCert::Jmp { .. } => true, _ => false }
        }),
{
    reveal(spec_m2_nonvac_funcs);
    let root = spec_m2_nonvac_funcs()[0];
    let root_blk0 = root.blocks@[0];
    let frame_base: u64 = 0x0008_0080u64;
    let frame_len: u64 = 0x0007_FF78u64;
    let ret_base: u64 = 0x000F_FFF8u64;
    let ret_len: u64 = 8u64;
    let buf_base: u64 = 0x0020_0000u64;
    let buf_len: u64 = 16u64;
    let sentinel_rip: u64 = 0x1400_3000u64;
    // 1. Prove `spec_func_wf(root, rdata_base, rdata)` and `spec_m2_func_stack_ok(root, stack_top)`.
    assert forall|e: PubEnv|
        spec_all_constraints_hold(root.func_nodes@, root.preconditions@, e)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
        implies #[trigger] spec_regions_env_valid(root.func_nodes@, root.regions@, rdata_base, rdata, e)
    by {
        lemma_eval_const_node(root.func_nodes@, 0, frame_base, e);
        lemma_eval_const_node(root.func_nodes@, 1, frame_len, e);
        lemma_eval_const_node(root.func_nodes@, 2, ret_base, e);
        lemma_eval_const_node(root.func_nodes@, 3, ret_len, e);
        lemma_eval_const_node(root.func_nodes@, 4, sentinel_rip, e);
        lemma_eval_const_node(root.func_nodes@, 5, buf_base, e);
        lemma_eval_const_node(root.func_nodes@, 6, buf_len, e);
    };
    assert(root.func_nodes@.subrange(0, root.entry_func_node_len as int) =~= root.func_nodes@);
    assert(root_blk0.nodes@.subrange(0, root_blk0.entry_node_len as int) =~= root_blk0.nodes@);
    assert(root_blk0.assumptions@.subrange(0, root_blk0.num_entry_assumptions as int) =~= root.preconditions@);
    assert(spec_nodes_wf(root.func_nodes@, root.num_exit_vars as int));
    assert(spec_regions_wf(root.regions@, root.func_nodes@.len() as int));
    assert(spec_region_inv_wf(root.region_invs@[0], root.regions@, root.func_nodes@, root.precond_steps@));
    assert(spec_region_invs_wf(root.region_invs@, root.regions@, root.func_nodes@, root.precond_steps@));
    assert(spec_constraints_wf(root.preconditions@, root.func_nodes@.len() as int));
    assert(spec_abs_regs_wf(root.entry_core.regs@, root.func_nodes@.len() as int));
    assert(spec_sym_flags_wf(root.entry_core.flags, root.func_nodes@.len() as int));
    assert(spec_overrides_wf(root.entry_overrides@, root.regions@.len() as int, root.func_nodes@.len() as int));
    assert(spec_overrides_default_compat(root.regions@, root.entry_overrides@));
    assert(spec_block_header_wf(root, root_blk0));
    assert(forall|bi: int| 0 <= bi < root.blocks@.len() ==> spec_block_header_wf(root, #[trigger] root.blocks@[bi]));
    assert(spec_func_wf(root, rdata_base, rdata));
    assert forall|e: PubEnv|
        #[trigger] spec_all_constraints_hold(root.func_nodes@, root.preconditions@, e)
        && (spec_eval_node(root.func_nodes@, root.regions@[0].base_node as nat, e) as int)
            + (spec_eval_node(root.func_nodes@, root.regions@[0].len_node as nat, e) as int)
            <= (u64::MAX as int) + 1
    implies (
        spec_m2_non_isr_stack_floor(stack_top)
            <= spec_eval_node(root.func_nodes@, root.regions@[0].base_node as nat, e)
        && (spec_eval_node(root.func_nodes@, root.regions@[0].base_node as nat, e) as int)
            + (spec_eval_node(root.func_nodes@, root.regions@[0].len_node as nat, e) as int)
            <= (stack_top as int)
    ) by {
        lemma_eval_const_node(root.func_nodes@, 0, frame_base, e);
        lemma_eval_const_node(root.func_nodes@, 1, frame_len, e);
    };
    assert(spec_m2_func_stack_ok(root, stack_top));


}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_m2_nonvac_isr_wf(
    stack_top: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        stack_top == 0x0010_0000u64,
        rdata_base == 0x1400_5000u64,
        rdata == seq![0x5au8; 8],
    ensures
        ({
            let isr = spec_m2_nonvac_funcs()[1];
            let isr_blk0 = isr.blocks@[0];
            spec_m2_nonvac_funcs()@.len() == 2
                && isr.entry_rip == 0x1400_1002u64
                && isr.expected_irq_rip.is_none()
                && isr.isr_frame_region.is_some()
                && isr.blocks@.len() == 1
                && spec_isr_func_shape_ok(isr, 8u32)
                && spec_func_wf(isr, rdata_base, rdata)
                && spec_m2_func_stack_ok(isr, stack_top)
                && isr_blk0.inst_hints@.len() == 0
                && isr_blk0.nodes@ == isr.func_nodes@
                && isr_blk0.entry_core == isr.entry_core
                && isr.entry_core.flags.if_flag == AbsFlag::Const(false)
                && isr_blk0.entry_overrides@ == isr.entry_overrides@
                && isr_blk0.num_entry_vars == 3u16
                && isr_blk0.num_entry_assumptions == 3u16
                && isr_blk0.assumptions@ == isr.preconditions@
                && match isr_blk0.term { BlockTermCert::Iretq(_) => true, _ => false }
        }),
{
    reveal(spec_m2_nonvac_funcs);
    let isr = spec_m2_nonvac_funcs()[1];
    let isr_blk0 = isr.blocks@[0];
    // 2. Prove `spec_func_wf(isr, rdata_base, rdata)` and `spec_m2_func_stack_ok(isr, stack_top)`.
    reveal(spec_isr_func_shape_ok);
    assert forall|off: int| 0 <= off && off < 40 implies
        #[trigger] spec_lookup_override_opt(isr.entry_overrides@, 1u8, off) == (
            if off < 8 {
                Some(AbsByte::PubExpr { node: 0, byte_idx: off as u8 })
            } else if off < 16 {
                Some(AbsByte::PubExpr { node: 6, byte_idx: (off - 8) as u8 })
            } else if off < 24 {
                None
            } else if off < 32 {
                Some(AbsByte::PubExpr { node: 2, byte_idx: (off - 24) as u8 })
            } else {
                Some(AbsByte::PubExpr { node: 7, byte_idx: (off - 32) as u8 })
            }
        )
    by {
        if off < 16 {
            lemma_lookup_override_opt_hit(isr.entry_overrides@, 1u8, off);
        } else if off < 24 {
            lemma_lookup_override_opt_miss(isr.entry_overrides@, 1u8, off);
        } else {
            lemma_lookup_override_opt_hit(isr.entry_overrides@, 1u8, off - 8);
        }
    };
    assert(isr.func_nodes@[4] == (SymNode::AddrVal {
        base: Some(1),
        index: None,
        scale: 1,
        disp: 0u64.wrapping_sub(8u64),
        mask: u64::MAX,
    }));
    assert(spec_isr_func_shape_ok(isr, 8u32));
    assert forall|e: PubEnv|
        spec_all_constraints_hold(isr.func_nodes@, isr.preconditions@, e)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
        implies #[trigger] spec_regions_env_valid(isr.func_nodes@, isr.regions@, rdata_base, rdata, e)
    by {
        assert(spec_eval_constraint(isr.func_nodes@, isr.preconditions@[0], e));
        assert(spec_eval_constraint(isr.func_nodes@, isr.preconditions@[1], e));
        assert(spec_eval_constraint(isr.func_nodes@, isr.preconditions@[2], e));
    };
    assert(isr.func_nodes@.subrange(0, isr.entry_func_node_len as int) =~= isr.func_nodes@);
    assert(isr_blk0.nodes@.subrange(0, isr_blk0.entry_node_len as int) =~= isr_blk0.nodes@);
    assert(isr_blk0.assumptions@.subrange(0, isr_blk0.num_entry_assumptions as int) =~= isr.preconditions@);
    assert(spec_nodes_wf(isr.func_nodes@, isr.num_exit_vars as int));
    assert(spec_regions_wf(isr.regions@, isr.func_nodes@.len() as int));
    assert(spec_constraints_wf(isr.preconditions@, isr.func_nodes@.len() as int));
    assert(spec_abs_regs_wf(isr.entry_core.regs@, isr.func_nodes@.len() as int));
    assert(spec_sym_flags_wf(isr.entry_core.flags, isr.func_nodes@.len() as int));
    assert(spec_overrides_wf(isr.entry_overrides@, isr.regions@.len() as int, isr.func_nodes@.len() as int));
    assert(spec_overrides_default_compat(isr.regions@, isr.entry_overrides@));
    assert(spec_block_header_wf(isr, isr_blk0));
    assert(forall|bi: int| 0 <= bi < isr.blocks@.len() ==> spec_block_header_wf(isr, #[trigger] isr.blocks@[bi]));
    assert(spec_func_wf(isr, rdata_base, rdata));
    assert(spec_m2_func_stack_ok(isr, stack_top));


}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_m2_nonvac_h_boot_1(
    layout: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    param_env: Seq<u8>,
    s0: SpecConcreteState,
)
    requires
        layout.stack_top == 0x0010_0000u64,
        layout.run_network_rip == 0x1400_1000u64,
        layout.isr_entry_rip == 0x1400_1002u64,
        layout.sentinel_rip == 0x1400_3000u64,
        layout.num_func_vars == 0u16,
        layout.func_nodes.len() == 7,
        layout.func_nodes[0] == SymNode::Const(0x0008_0080u64),
        layout.func_nodes[1] == SymNode::Const(0x0007_FF78u64),
        layout.func_nodes[2] == SymNode::Const(0x000F_FFF8u64),
        layout.func_nodes[3] == SymNode::Const(8u64),
        layout.func_nodes[4] == SymNode::Const(0x1400_3000u64),
        layout.func_nodes[5] == SymNode::Const(0x0020_0000u64),
        layout.func_nodes[6] == SymNode::Const(16u64),
        layout.preconditions == seq![Constraint::RegionValid { base: 0u16, len: 1u16 }],
        layout.regions.len() == 3,
        layout.regions[0].kind == RegionKind::StackFrame,
        layout.regions[0].base_node == 0u16,
        layout.regions[0].len_node == 1u16,
        layout.regions[0].default_class == RegionDefault::PubUnknown,
        !layout.regions[0].is_sink,
        layout.regions[1].kind == (RegionKind::StackRetAddr { ret_node: 4u16 }),
        layout.regions[1].base_node == 2u16,
        layout.regions[1].len_node == 3u16,
        !layout.regions[1].is_sink,
        layout.regions[2].kind == RegionKind::BufferRw,
        layout.regions[2].base_node == 5u16,
        layout.regions[2].len_node == 6u16,
        layout.regions[2].default_class == RegionDefault::PubUnknown,
        !layout.regions[2].is_sink,
        layout.region_invs.len() == 1,
        layout.region_invs[0] == (RegionValInv {
            region_idx: 2u8,
            start_off: 0u32,
            end_off: 8u32,
            stride: 1u32,
            field_off: 0u32,
            kind: RegionValInvKind::WordRange {
                width: Width::W8,
                lo: 0u64,
                hi: 255u64,
            },
        }),
        layout.entry_overrides.len() == 1,
        layout.entry_overrides[0] == (TrackedMemByte {
            region_idx: 2u8,
            off: 0u32,
            val: AbsByte::PubExpr { node: 4u16, byte_idx: 1u8 },
        }),
        layout.entry_core.rip == 0x1400_1000u64,
        layout.entry_core.flags == (SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        }),
        layout.entry_core.regs@.len() == 128,
        forall|i: int| 0 <= i < 128 ==> #[trigger] layout.entry_core.regs@[i] == (
            if 32 <= i && i < 40 {
                AbsByte::PubExpr { node: 2u16, byte_idx: (i - 32) as u8 }
            } else {
                AbsByte::Secret
            }
        ),
        rdata_base == 0x1400_5000u64,
        rdata == seq![0x5au8; 8],
        env.pub_mem == Map::new(spec_all_u64_set(), |a: u64| {
            if (0x1400_5000u64 as int) <= (a as int) && (a as int) < (0x1400_5000u64 as int) + 8 {
                0x5au8
            } else {
                0u8
            }
        }),
        env.rw_pub_mem == Map::new(spec_all_u64_set(), |_a: u64| 0u8),
        param_env.len() == 64,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        forall|i: int| 32 <= i < 40 ==> #[trigger] s0.regs[i] == spec_extract_byte(0x000F_FFF8u64, i - 32),
        !s0.flags.df,
        !s0.if_flag,
        s0.rip == 0x1400_1000u64,
        s0.irq_handler_rip == 0x1400_1002u64,
        s0.mem_readable == Map::new(
            spec_all_u64_set(),
            |a: u64| ((0x0008_0000u64 as int) <= (a as int) && (a as int) < (0x0010_0000u64 as int))
                || spec_layout_entry_rel(layout, env).mem_readable[a],
        ),
        s0.mem_writable == Map::new(
            spec_all_u64_set(),
            |a: u64| ((0x0008_0000u64 as int) <= (a as int) && (a as int) < (0x0010_0000u64 as int))
                || spec_layout_entry_rel(layout, env).mem_writable[a],
        ),
        s0.mem_sink == spec_layout_entry_rel(layout, env).mem_sink,
        s0.mem_dma == spec_layout_entry_rel(layout, env).mem_dma,
        s0.mem == Map::new(
            spec_all_u64_set(),
            |a: u64| if (0x000F_FFF8u64 as int) <= (a as int) && (a as int) < (0x000F_FFF8u64 as int) + 8 {
                spec_extract_byte(0x1400_3000u64, (a as int) - (0x000F_FFF8u64 as int))
            } else if a == 0x0020_0000u64 {
                0x30u8
            } else {
                0u8
            },
        ),
    ensures
        spec_h_boot_1(layout, rdata_base, rdata, s0),
        spec_region_base(layout.func_nodes, layout.regions[0], env)
            == add(sub(layout.stack_top, (512u64 * 1024u64) as u64), 128u64),
{
    reveal_with_fuel(spec_lookup_override_opt, 2);
    let frame_base: u64 = 0x0008_0080u64;
    let frame_len: u64 = 0x0007_FF78u64;
    let ret_base: u64 = 0x000F_FFF8u64;
    let ret_len: u64 = 8u64;
    let buf_base: u64 = 0x0020_0000u64;
    let buf_len: u64 = 16u64;
    let sentinel_rip: u64 = 0x1400_3000u64;
    let func_nodes = layout.func_nodes;
    let regions = layout.regions;
    let rel = spec_layout_entry_rel(layout, env);
    lemma_eval_const_node(func_nodes, 0, frame_base, env);
    lemma_eval_const_node(func_nodes, 1, frame_len, env);
    lemma_eval_const_node(func_nodes, 2, ret_base, env);
    lemma_eval_const_node(func_nodes, 3, ret_len, env);
    lemma_eval_const_node(func_nodes, 4, sentinel_rip, env);
    lemma_eval_const_node(func_nodes, 5, buf_base, env);
    lemma_eval_const_node(func_nodes, 6, buf_len, env);
    assert(spec_regions_env_valid(func_nodes, regions, rdata_base, rdata, env));
    assert forall|k: int| 0 <= k < 512 * 1024 implies
        #[trigger] s0.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && s0.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && !s0.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
    by {
        let ak = (sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64;
        lemma_all_u64_contains(ak);
        assert(!spec_region_addr_sink(func_nodes, regions, env, ak));
    };
    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies s0.mem_readable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|a: u64| #[trigger] rel.mem_writable[a] implies s0.mem_writable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|i: int| 0 <= i < 128 implies
        sec_byte_matches(#[trigger] rel.regs[i], param_env, s0.regs[i])
    by {
        if 32 <= i && i < 40 {
            lemma_eval_const_node(func_nodes, 2, ret_base, env);
            assert(layout.entry_core.regs@[i] == AbsByte::PubExpr { node: 2u16, byte_idx: (i - 32) as u8 });
            assert(rel.regs[i] == SecByte::Public(spec_extract_byte(ret_base, i - 32)));
            assert(s0.regs[i] == spec_extract_byte(ret_base, i - 32));
        } else {
            assert(layout.entry_core.regs@[i] == AbsByte::Secret);
            assert(rel.regs[i] == SecByte::Secret);
        }
    };
    assert forall|a: u64| #[trigger] rel.mem_readable.dom().contains(a) && rel.mem_readable[a] implies
        sec_byte_matches(rel.mem[a], param_env, s0.mem[a])
    by {
        lemma_all_u64_contains(a);
        if spec_region_contains(frame_base, frame_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 0, a, 0);
            assert(layout.entry_overrides.len() == 1 && layout.entry_overrides.drop_last().len() == 0);
            assert(layout.entry_overrides[0].region_idx == 2u8);
            assert(spec_lookup_override_opt(layout.entry_overrides, 0u8, (a as int) - (frame_base as int)).is_none());
            assert(rel.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
            assert(s0.mem[a] == 0u8);
        } else if spec_region_contains(ret_base, ret_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 1, a, 0);
            assert(rel.mem[a] == SecByte::Public(spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))));
            assert(s0.mem[a] == spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int)));
        } else {
            assert(spec_region_contains(buf_base, buf_len, a));
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 2, a, 0);
            if a == buf_base {
                assert(spec_extract_byte(sentinel_rip, 1) == 0x30u8) by (bit_vector)
                    requires sentinel_rip == 0x1400_3000u64;
                assert(rel.mem[a] == SecByte::Public(0x30u8));
                assert(s0.mem[a] == 0x30u8);
            } else {
                assert(rel.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
                assert(s0.mem[a] == 0u8);
            }
        }
    };
    assert forall|k: int| 0 <= k < rdata.len() implies
        env.pub_mem.dom().contains((rdata_base + k) as u64)
        && env.pub_mem[(rdata_base + k) as u64] == rdata[k]
    by {
        lemma_all_u64_contains((rdata_base + k) as u64);
    };
    assert(spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem));
    assert(spec_all_constraints_hold(func_nodes, layout.preconditions, env));
    assert forall|i: int| 0 <= i < layout.region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(func_nodes, regions, layout.region_invs[i], env, s0)
    by {
        let inv = layout.region_invs[i];
        assert(i == 0);
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv, buf_len, off) implies
            spec_inv_value_ok(func_nodes, regions, inv, env, spec_post_mem_word_concrete(s0.mem, (buf_base + off) as u64, Width::W8))
        by {
            lemma_all_u64_contains((buf_base + off) as u64);
            let b0 = s0.mem[(buf_base + off) as u64];
            assert(spec_pack_u64(b0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 255u64) by (bit_vector);
        };
    };
    assert(spec_region_invs_hold(func_nodes, regions, layout.region_invs, env, s0));
    assert(flags_match(rel.flags, s0.flags));
    assert(rel.irq_handler_rip == Some(0x1400_1002u64));
    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies sec_byte_matches(rel.mem[a], param_env, s0.mem[a]) by {
        lemma_all_u64_contains(a);
    };
    assert(rel_matches_perm_superset(rel, param_env, s0));
    assert(rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env, s0));
    assert(layout.stack_top >= 512u64 * 1024u64);
    assert((rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1);
    assert(s0.rip == layout.run_network_rip);
    assert(s0.irq_handler_rip == layout.isr_entry_rip);
    assert(!s0.flags.df);
    assert(env.vars.len() >= (layout.num_func_vars as nat));
    assert(spec_h_boot_1(layout, rdata_base, rdata, s0));
}

/// Full-theorem-antecedent non-vacuity witness for M2 (`lemma_m2_steady_state_safety_and_cfi`):
/// constructs a minimal valid looping `CertBundle<'static>` (with non-empty `blocks`, `rdata`,
/// `preconditions`, `region_invs`, `entry_overrides`, 128 B ISR gap, read-only `StackRetAddr`,
/// and a valid `iretq` ISR at `funcs[1]`), together with `code = [jmp -2; iretq]` and concrete `s0`,
/// proving BOTH `spec_m2_bundle_valid` AND `spec_h_boot_1` hold simultaneously with `fuel > 0`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_m2_theorem_non_vacuous()
    ensures
        exists|
            bundle: CertBundle<'static>,
            layout: SteadyStateLayout,
            code: Seq<u8>,
            code_base: u64,
            rdata: Seq<u8>,
            rdata_base: u64,
            ext_tape: Seq<ExtStepInput>,
            s0: SpecConcreteState,
            fuel: nat,
            env: PubEnv,
        |
            #![trigger
                spec_m2_bundle_valid(bundle, layout, code, code_base, rdata, rdata_base),
                spec_h_boot_1(layout, rdata_base, rdata, s0),
                spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s0, fuel),
                spec_region_base(layout.func_nodes, layout.regions[0], env)
            ]
            spec_m2_bundle_valid(bundle, layout, code, code_base, rdata, rdata_base)
                && spec_h_boot_1(layout, rdata_base, rdata, s0)
                && fuel > 0
                && bundle.funcs@.len() == 2
                && bundle.funcs@[0].blocks@.len() >= 1
                && bundle.funcs@[1].blocks@.len() >= 1
                && rdata.len() >= 1
                && layout.preconditions.len() >= 1
                && layout.region_invs.len() >= 1
                && layout.entry_overrides.len() >= 1
                && layout.regions.len() >= 3
                && layout.regions[0].kind == RegionKind::StackFrame
                && spec_region_base(layout.func_nodes, layout.regions[0], env)
                    == add(sub(layout.stack_top, (512u64 * 1024u64) as u64), 128u64)
                && (match layout.regions[1].kind {
                    RegionKind::StackRetAddr { .. } => true,
                    _ => false,
                })
                && !spec_region_is_writable(layout.regions[1].kind)
                && spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s0, fuel).is_some(),
{
    let stack_base: u64 = 0x0008_0000u64;
    let stack_top: u64 = 0x0010_0000u64;
    let frame_base: u64 = 0x0008_0080u64; // stack_top - 512 KiB + 128
    let frame_len: u64 = 0x0007_FF78u64;  // 512 KiB - 128 - 8
    let ret_base: u64 = 0x000F_FFF8u64;   // stack_top - 8
    let ret_len: u64 = 8u64;
    let buf_base: u64 = 0x0020_0000u64;
    let buf_len: u64 = 16u64;
    let code_base: u64 = 0x1400_1000u64;
    let run_network_rip: u64 = 0x1400_1000u64;
    let isr_entry_rip: u64 = 0x1400_1002u64;
    let sentinel_rip: u64 = 0x1400_3000u64;
    let rdata_base: u64 = 0x1400_5000u64;
    let code: Seq<u8> = seq![0xebu8, 0xfeu8, 0x48u8, 0xcfu8]; // jmp -2; iretq
    let rdata: Seq<u8> = seq![0x5au8; 8];

    let funcs_slice: &'static [FuncCert<'static>] = spec_m2_nonvac_funcs();
    lemma_m2_nonvac_root_wf(stack_top, rdata_base, rdata);
    lemma_m2_nonvac_isr_wf(stack_top, rdata_base, rdata);
    let root = funcs_slice[0];
    let root_blk0 = root.blocks[0];
    let isr = funcs_slice[1];
    let isr_blk0 = isr.blocks[0];
    let bundle: CertBundle<'static> = CertBundle {
        funcs: funcs_slice,
        irq_cert_idx: Some(1u16),
        m3_funcs: None,
    };
    let layout = SteadyStateLayout {
        stack_top,
        run_network_rip,
        isr_entry_rip,
        sentinel_rip,
        num_func_vars: 0u16,
        func_nodes: root.func_nodes@,
        preconditions: root.preconditions@,
        regions: root.regions@,
        region_invs: root.region_invs@,
        entry_core: root.entry_core,
        entry_overrides: root.entry_overrides@,
    };
    let env = PubEnv {
        vars: Seq::empty(),
        pub_mem: Map::new(spec_all_u64_set(), |a: u64| {
            if (rdata_base as int) <= (a as int) && (a as int) < (rdata_base as int) + 8 {
                0x5au8
            } else {
                0u8
            }
        }),
        rw_pub_mem: Map::new(spec_all_u64_set(), |_a: u64| 0u8),
    };
    let rel = spec_layout_entry_rel(layout, env);
    let param_env: Seq<u8> = Seq::new(64, |_i: int| 0u8);
    let arch_flags = ArchFlags {
        cf: false,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    };
    let empty_rng: Map<nat, u64> = Map::empty();
    let regs_zero: Seq<u8> = Seq::new(128, |i: int| if 32 <= i && i < 40 { spec_extract_byte(ret_base, i - 32) } else { 0u8 });
    let s0 = SpecConcreteState {
        regs: regs_zero,
        ymm: Seq::new(512, |_i: int| 0u8),
        flags: arch_flags,
        if_flag: false,
        rip: run_network_rip,
        irq_handler_rip: isr_entry_rip,
        mem_readable: Map::new(
            spec_all_u64_set(),
            |a: u64| ((stack_base as int) <= (a as int) && (a as int) < (stack_top as int)) || rel.mem_readable[a],
        ),
        mem_writable: Map::new(
            spec_all_u64_set(),
            |a: u64| ((stack_base as int) <= (a as int) && (a as int) < (stack_top as int)) || rel.mem_writable[a],
        ),
        mem_sink: rel.mem_sink,
        mem_dma: rel.mem_dma,
        mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if (ret_base as int) <= (a as int) && (a as int) < (ret_base as int) + 8 {
                spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))
            } else if a == buf_base {
                0x30u8
            } else {
                0u8
            },
        ),
        rng_tape: empty_rng,
        rng_pos: 0,
    };
    let ext_tape: Seq<ExtStepInput> = Seq::empty();
    let fuel: nat = 1nat;

    // 3. Prove `spec_block_local_sound_mode` for root (0, 0) and isr (1, 0).
    lemma_m2_decode_jmp_self_and_iretq(code, code_base);
    lemma_m2_nonvac_root_block_sound(bundle, code, code_base, rdata_base, rdata);
    lemma_m2_nonvac_isr_block_sound(bundle, code, code_base, rdata_base, rdata);

    // 4. Prove `spec_m2_block_safety` for root (0, 0) and isr (1, 0).
    lemma_m2_nonvac_root_block_safety(bundle, code, code_base, rdata_base, rdata);
    assert(spec_m2_block_safety(bundle, 0, 0, code, code_base, rdata_base, rdata));
    lemma_m2_nonvac_isr_block_safety(bundle, code, code_base, rdata_base, rdata);
    assert(spec_m2_block_safety(bundle, 1, 0, code, code_base, rdata_base, rdata));

    // 5. Prove `spec_m2_bundle_valid`.
    assert(spec_call_graph_acyclic(bundle)) by {
        assert forall|fi: int, bi: int|
            0 <= fi < bundle.funcs@.len() && 0 <= bi < (#[trigger] bundle.funcs@[fi]).blocks@.len()
            implies match (#[trigger] bundle.funcs@[fi].blocks@[bi]).term {
                BlockTermCert::Call(cc) =>
                    fi < (cc.callee_idx as int) && (cc.callee_idx as int) < bundle.funcs@.len(),
                BlockTermCert::Hlt(hc) => match hc.irq {
                    None => true,
                    Some(ic) =>
                        fi < (ic.isr_idx as int) && (ic.isr_idx as int) < bundle.funcs@.len(),
                },
                _ => true,
            }
        by {
            assert(bi == 0);
            assert(fi == 0 || fi == 1);
        };
    };
    assert(spec_symbolic_bundle_valid(bundle, Some(layout), Seq::empty(), code, code_base, rdata, rdata_base, sentinel_rip, SymbolicPolicy::M2)) by {
        reveal(spec_symbolic_bundle_valid);
        assert forall|fi: int| 0 <= fi < bundle.funcs@.len() implies match (#[trigger] bundle.funcs@[fi]).expected_irq_rip {
            None => true,
            Some(h_rip) => h_rip == bundle.funcs@[1].entry_rip,
        } by {
            assert(fi == 0 || fi == 1);
        };
        assert forall|fi: int| 0 <= fi < bundle.funcs@.len() implies spec_func_wf(#[trigger] bundle.funcs@[fi], rdata_base, rdata) by {
            assert(fi == 0 || fi == 1);
        };
        assert forall|fi: int, bi: int|
            0 <= fi < bundle.funcs@.len() && 0 <= bi < bundle.funcs@[fi].blocks@.len()
            implies #[trigger] spec_symbolic_block_local_sound(bundle.funcs@, spec_m3_funcs_opt_of_ref(None), fi, bi, code, code_base, rdata_base, rdata, Seq::empty(), SymbolicPolicy::M2)
        by {
            assert(bi == 0);
            assert(fi == 0 || fi == 1);
            let func = bundle.funcs@[fi];
            let block = func.blocks@[0];
            let m: nat = (block.inst_hints@.len() + 1) as nat;
            let empty_rps = Seq::<ReleasePointSpec>::empty();
            assert(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(None), fi) == None::<M3FuncCert<'_>>);
            assert(spec_m2_m3_block_if_ok(func, block, 0, code, code_base));
            assert(spec_block_local_sound_mode(bundle.funcs@, fi, 0, code, code_base, rdata_base, rdata, true));
            assert forall|e: PubEnv, pe1: Seq<u8>, pe2: Seq<u8>, et: Seq<ExtStepInput>, st1: SpecConcreteState, st2: SpecConcreteState|
                #![trigger
                    rel_matches(spec_eff_m3_block_entry_rel(func, block, None, 0, e), pe1, st1),
                    rel_matches(spec_eff_m3_block_entry_rel(func, block, None, 0, e), pe2, st2),
                    spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, m)
                ]
                #![trigger
                    rel_matches(spec_eff_m3_block_entry_rel(func, block, None, 0, e), pe1, st1),
                    rel_matches(spec_eff_m3_block_entry_rel(func, block, None, 0, e), pe2, st2),
                    spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, 1)
                ]
                e.vars.len() >= (block.num_entry_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e)
                    && spec_all_constraints_hold(
                        block.nodes@,
                        block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                        e,
                    )
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, e)
                    && rel_matches(spec_eff_m3_block_entry_rel(func, block, None, 0, e), pe1, st1)
                    && rel_matches(spec_eff_m3_block_entry_rel(func, block, None, 0, e), pe2, st2)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, e, st1)
                    && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, e, st2)
                    && spec_expected_irq_matches(func, st1)
                    && spec_expected_irq_matches(func, st2)
                    && spec_isr_frame_inv_holds(func, e, st1)
                    && spec_isr_frame_inv_holds(func, e, st2)
                    && (st1 == st2 && pe1 == pe2)
                implies (
                    (forall|t: nat| t <= m ==> (
                        #[trigger] spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, t).is_some()
                        && spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, t).is_some()
                    ))
                    && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                        #![trigger
                            spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, t).unwrap().released.add(suf1),
                            spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, t).unwrap().released.add(suf2)
                        ]
                        t <= m
                            && spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, t).unwrap().released.add(suf1)
                                == spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, t).unwrap().released.add(suf2)
                        ==> ({
                            let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, t).unwrap();
                            let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, t).unwrap();
                            tr1.released == tr2.released
                                && suf1 == suf2
                                && tr1.obs == tr2.obs
                                && tr1.final_state.rip == tr2.final_state.rip
                        }))
                    && ({
                        let tr1_m = spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, m).unwrap();
                        let tr2_m = spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, m).unwrap();
                        let s1_m = tr1_m.final_state;
                        let s2_m = tr2_m.final_state;
                        tr1_m.released == tr2_m.released ==> match block.term {
                            BlockTermCert::Jmp { .. }
                            | BlockTermCert::Jcc { .. }
                            | BlockTermCert::Rep(_)
                            | BlockTermCert::Fallthrough { .. } =>
                                exists|next_b: int, next_env: PubEnv|
                                    0 <= next_b < func.blocks@.len()
                                    && spec_m3_func_opt_block_lt(None, next_b)
                                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, e)
                                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                                    && spec_all_constraints_hold(
                                        func.blocks@[next_b].nodes@,
                                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                        next_env,
                                    )
                                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                                    && spec_mask_subset(spec_eff_m3_untouched(None, next_b), spec_eff_m3_untouched(None, 0))
                                    && spec_untouched_mem_holds(
                                        func.blocks@[next_b].nodes@,
                                        func.regions@,
                                        spec_eff_m3_untouched(None, next_b),
                                        next_env,
                                        st1,
                                        s1_m,
                                    )
                                    && spec_untouched_mem_holds(
                                        func.blocks@[next_b].nodes@,
                                        func.regions@,
                                        spec_eff_m3_untouched(None, next_b),
                                        next_env,
                                        st2,
                                        s2_m,
                                    )
                                    && #[trigger] rel_matches(
                                        spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], None, next_b, next_env),
                                        pe1,
                                        s1_m,
                                    )
                                    && rel_matches(
                                        spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], None, next_b, next_env),
                                        pe2,
                                        s2_m,
                                    )
                                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                                    && spec_expected_irq_matches(func, s1_m)
                                    && spec_expected_irq_matches(func, s2_m)
                                    && spec_isr_frame_inv_holds(func, next_env, s1_m)
                                    && spec_isr_frame_inv_holds(func, next_env, s2_m),
                            BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_) =>
                                s1_m.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, e)
                                && s2_m.rip == s1_m.rip
                                && (exists|use_alt: bool, exit_env: PubEnv|
                                    spec_func_exit_ok(func, use_alt)
                                    && exit_env.vars.len() >= (func.num_exit_vars as nat)
                                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, e)
                                    && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
                                    && (use_alt ==> (
                                        spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(None), spec_eff_m3_untouched(None, 0))
                                        && spec_untouched_mem_holds(
                                            func.func_nodes@,
                                            func.regions@,
                                            spec_eff_m3_func_alt_exit_untouched(None),
                                            exit_env,
                                            st1,
                                            s1_m,
                                        )
                                        && spec_untouched_mem_holds(
                                            func.func_nodes@,
                                            func.regions@,
                                            spec_eff_m3_func_alt_exit_untouched(None),
                                            exit_env,
                                            st2,
                                            s2_m,
                                        )
                                    ))
                                    && #[trigger] rel_matches(spec_eff_m3_func_exit_rel_k(func, None, use_alt, exit_env), pe1, s1_m)
                                    && rel_matches(spec_eff_m3_func_exit_rel_k(func, None, use_alt, exit_env), pe2, s2_m)
                                    && spec_func_region_invs_hold(func, exit_env, s1_m)
                                    && spec_func_region_invs_hold(func, exit_env, s2_m)),
                            _ => true,
                        }
                    })
                )
            by {
                reveal(spec_isr_func_shape_ok);
                assert(!func.uses_simd);
                assert(spec_eff_m3_block_entry_rel(func, block, None, 0, e) == spec_block_entry_rel(func, block, e));
                assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                    t <= m
                        && spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, t).unwrap().released.add(suf1)
                            == spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, t).unwrap().released.add(suf2)
                    implies ({
                        let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, t).unwrap();
                        let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, t).unwrap();
                        tr1.released == tr2.released
                            && suf1 == suf2
                            && tr1.obs == tr2.obs
                            && tr1.final_state.rip == tr2.final_state.rip
                    })
                by {
                    lemma_exec_steps_empty_rps_no_releases(code, code_base, et, st1, t);
                    lemma_exec_steps_empty_rps_no_releases(code, code_base, et, st2, t);
                    assert(Seq::<ReleasedValue>::empty().add(suf1) =~= suf1);
                    assert(Seq::<ReleasedValue>::empty().add(suf2) =~= suf2);
                };
                let tr1_m = spec_exec_concrete_steps(code, code_base, empty_rps, et, st1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, empty_rps, et, st2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                if fi == 0 {
                    let (next_b, next_env): (int, PubEnv) = choose|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, e)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                        && rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), pe1, s1_m)
                        && rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), pe2, s2_m)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                        && spec_expected_irq_matches(func, s1_m)
                        && spec_expected_irq_matches(func, s2_m)
                        && spec_isr_frame_inv_holds(func, next_env, s1_m)
                        && spec_isr_frame_inv_holds(func, next_env, s2_m);
                    lemma_untouched_mem_holds_zero(func.blocks@[next_b].nodes@, func.regions@, next_env, st1, s1_m);
                    lemma_untouched_mem_holds_zero(func.blocks@[next_b].nodes@, func.regions@, next_env, st2, s2_m);
                    assert(spec_mask_subset(0u64, 0u64));
                    assert(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], None, next_b, next_env)
                        == spec_block_entry_rel(func, func.blocks@[next_b], next_env));
                } else {
                    let (use_alt, exit_env): (bool, PubEnv) = choose|use_alt: bool, exit_env: PubEnv|
                        spec_func_exit_ok(func, use_alt)
                        && exit_env.vars.len() >= (func.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, e)
                        && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
                        && rel_matches(spec_func_exit_rel_k(func, use_alt, exit_env), pe1, s1_m)
                        && rel_matches(spec_func_exit_rel_k(func, use_alt, exit_env), pe2, s2_m)
                        && spec_func_region_invs_hold(func, exit_env, s1_m)
                        && spec_func_region_invs_hold(func, exit_env, s2_m);
                    lemma_with_pub_ranges_empty(
                        func.func_nodes@, func.regions@, exit_env, spec_func_exit_rel_k(func, use_alt, exit_env),
                    );
                    lemma_untouched_mem_holds_zero(func.func_nodes@, func.regions@, exit_env, st1, s1_m);
                    lemma_untouched_mem_holds_zero(func.func_nodes@, func.regions@, exit_env, st2, s2_m);
                    assert(spec_mask_subset(0u64, 0u64));
                    assert(spec_eff_m3_func_exit_rel_k(func, None, use_alt, exit_env)
                        == spec_func_exit_rel_k(func, use_alt, exit_env));
                }
            };
            assert(spec_m3_block_local_sound_core(bundle.funcs@, spec_m3_funcs_opt_of_ref(None), fi, 0, code, code_base, rdata_base, rdata, Seq::empty(), true));
        };
    };
    assert(spec_layout_matches_root_func(bundle, layout));
    assert(spec_m2_bundle_valid(bundle, layout, code, code_base, rdata, rdata_base));

    // 6. Prove `spec_h_boot_1(layout, rdata_base, rdata, s0)`.
    lemma_m2_nonvac_h_boot_1(layout, rdata_base, rdata, env, param_env, s0);

    // 7. Instantiate the frozen M2 theorem for `fuel = 1 > 0`!
    lemma_m2_steady_state_safety_and_cfi(bundle, layout, code, code_base, rdata, rdata_base, ext_tape, s0, fuel);
    assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s0, fuel).is_some());
}

} // verus!
