//! Milestone M3: Thin `check_m3_bundle` wrapper, frozen theorem
//! `lemma_m3_steady_state_secrecy_modulo_releases` (`docs/design.md` §6.4), and M3 non-vacuity.

use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::block::*;
use crate::symbolic::bundle::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use crate::symbolic::term::*;
use crate::symbolic::theorems::safety_cfi::*;
use vstd::prelude::*;

verus! {

/// Top-level Verus-verified Milestone M3 bundle checker (`0` preconditions!).
pub fn check_m3_bundle(
    bundle: &CertBundle<'_>,
    layout: &SteadyStateLayoutExec<'_>,
    rps: &[ReleasePointSpec],
    code: &[u8],
    code_base: u64,
    rdata: &[u8],
    rdata_base: u64,
) -> (ok: bool)
    ensures
        ok ==> spec_m3_bundle_valid(*bundle, layout@, rps@, code@, code_base, rdata@, rdata_base),
{
    check_symbolic_bundle(bundle, Some(layout), rps, code, code_base, rdata, rdata_base, layout.sentinel_rip, SymbolicPolicy::M3)
}

/// **Frozen Milestone M3 Theorem (`docs/design.md` §6.4):**
/// Steady-State Whole-Image Secrecy Modulo `RP-1..RP-8`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_m3_steady_state_secrecy_modulo_releases(
    bundle: CertBundle<'_>,
    layout: SteadyStateLayout,
    rps: Seq<ReleasePointSpec>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_m3_bundle_valid(bundle, layout, rps, code, code_base, rdata, rdata_base),
        spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2),
    ensures
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).is_some(),
        ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).unwrap();
            tr1.released == tr2.released ==> (
                tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
            )
        }),
{
    reveal(spec_symbolic_bundle_valid);
    let root = bundle.funcs@[0];
    let m3_funcs = bundle.m3_funcs.unwrap()@;
    let m3_root = m3_funcs[0];
    assert(spec_func_wf(root, rdata_base, rdata));
    assert(spec_m3_func_wf(root, m3_root));

    let (env, param_env1, param_env2) = choose|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>|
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
        && spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s2);

    let rel = spec_layout_entry_rel(layout, env);
    let s1_sub = SpecConcreteState {
        mem_readable: rel.mem_readable,
        mem_writable: rel.mem_writable,
        mem_sink: rel.mem_sink,
        ..s1
    };
    let s2_sub = SpecConcreteState {
        mem_readable: rel.mem_readable,
        mem_writable: rel.mem_writable,
        mem_sink: rel.mem_sink,
        ..s2
    };
    lemma_layout_perm_superset_substate(layout, env, param_env1, s1);
    lemma_layout_perm_superset_substate(layout, env, param_env2, s2);

    assert(rel == spec_func_entry_rel(root, env));
    lemma_m3_func_entry_eq_block0_entry(root, m3_root, rdata_base, rdata, env);
    let rel_f_m1 = spec_func_entry_rel(root, env);
    let rel_f_m3 = spec_m3_func_entry_rel(root, m3_root, env);
    assert(rel_f_m3 == rel_f_m1);
    assert(rel_matches(rel_f_m3, param_env1, s1_sub));
    assert(rel_matches(rel_f_m3, param_env2, s2_sub));

    // (1) Self-simulation on `(s1_sub, s1_sub)` rules out divergence -> safety for `s1_sub`.
    lemma_symbolic_sim_block(
        bundle, Some(layout), 0, 0, code, code_base, rps, rdata_base, rdata, layout.sentinel_rip, SymbolicPolicy::M3,
        env, param_env1, param_env1, ext_tape, s1_sub, s1_sub, fuel,
    );
    if spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1_sub, s1_sub, fuel) {
        let k1 = choose|k1: nat|
            k1 <= fuel
            && #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, k1).is_some()
            && ({
                let tr_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, k1).unwrap();
                forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                    #![trigger tr_k.released.add(suf1), tr_k.released.add(suf2)]
                    tr_k.released.add(suf1) != tr_k.released.add(suf2)
            });
        let empty_rv = Seq::<ReleasedValue>::empty();
        let tr_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, k1).unwrap();
        assert(tr_k.released.add(empty_rv) == tr_k.released.add(empty_rv));
        assert(false);
    }
    assert(spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1_sub, s1_sub, fuel));
    assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, fuel).is_some());

    // (2) Self-simulation on `(s2_sub, s2_sub)` -> safety for `s2_sub`.
    lemma_symbolic_sim_block(
        bundle, Some(layout), 0, 0, code, code_base, rps, rdata_base, rdata, layout.sentinel_rip, SymbolicPolicy::M3,
        env, param_env2, param_env2, ext_tape, s2_sub, s2_sub, fuel,
    );
    if spec_m3_sim_diverged(code, code_base, rps, ext_tape, s2_sub, s2_sub, fuel) {
        let k2 = choose|k2: nat|
            k2 <= fuel
            && #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, k2).is_some()
            && ({
                let tr_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, k2).unwrap();
                forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                    #![trigger tr_k.released.add(suf1), tr_k.released.add(suf2)]
                    tr_k.released.add(suf1) != tr_k.released.add(suf2)
            });
        let empty_rv = Seq::<ReleasedValue>::empty();
        let tr_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, k2).unwrap();
        assert(tr_k.released.add(empty_rv) == tr_k.released.add(empty_rv));
        assert(false);
    }
    assert(spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s2_sub, s2_sub, fuel));
    assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, fuel).is_some());

    // (3) Paired simulation `(s1_sub, s2_sub)` -> equal observations & PCs whenever released values match.
    lemma_symbolic_sim_block(
        bundle, Some(layout), 0, 0, code, code_base, rps, rdata_base, rdata, layout.sentinel_rip, SymbolicPolicy::M3,
        env, param_env1, param_env2, ext_tape, s1_sub, s2_sub, fuel,
    );
    lemma_exec_steps_perm_frame(code, code_base, rps, ext_tape, s1_sub, s1, fuel);
    lemma_exec_steps_perm_frame(code, code_base, rps, ext_tape, s2_sub, s2, fuel);
    let tr1_sub = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, fuel).unwrap();
    let tr2_sub = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, fuel).unwrap();
    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).unwrap();
    if tr1.released == tr2.released {
        assert(tr1_sub.released == tr2_sub.released);
        if spec_m3_sim_diverged(code, code_base, rps, ext_tape, s1_sub, s2_sub, fuel) {
            let kd = choose|kd: nat|
                kd <= fuel
                && #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, kd).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, kd).is_some()
                && ({
                    let tr1_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, kd).unwrap();
                    let tr2_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, kd).unwrap();
                    forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                        #![trigger tr1_k.released.add(suf1), tr2_k.released.add(suf2)]
                        tr1_k.released.add(suf1) != tr2_k.released.add(suf2)
                });
            let rem = (fuel - kd) as nat;
            lemma_exec_concrete_steps_split(code, code_base, rps, ext_tape, s1_sub, kd, rem);
            lemma_exec_concrete_steps_split(code, code_base, rps, ext_tape, s2_sub, kd, rem);
            let tr1_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1_sub, kd).unwrap();
            let tr2_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2_sub, kd).unwrap();
            let tr1_r = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, kd), tr1_k.final_state, rem).unwrap();
            let tr2_r = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, kd), tr2_k.final_state, rem).unwrap();
            assert(tr1_sub.released == tr1_k.released.add(tr1_r.released));
            assert(tr2_sub.released == tr2_k.released.add(tr2_r.released));
            assert(tr1_k.released.add(tr1_r.released) != tr2_k.released.add(tr2_r.released));
            assert(false);
        }
        assert(spec_m3_sim_exhausted(code, code_base, rps, ext_tape, s1_sub, s2_sub, fuel));
        let empty_rv = Seq::<ReleasedValue>::empty();
        assert(tr1_sub.released.add(empty_rv) == tr2_sub.released.add(empty_rv));
        assert(tr1_sub.obs == tr2_sub.obs && tr1_sub.final_state.rip == tr2_sub.final_state.rip);
        assert(tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip);
    }
}

/// Non-vacuity witness for `spec_h_boot_1_m3_pair`: constructs a `SteadyStateLayout` and matching
/// root `FuncCert` satisfying `spec_m2_func_stack_ok` WITH:
/// - the 128 B ISR stack headroom `[stack_top - 512 KiB, stack_top - 512 KiB + 128)` below
///   `regions[0]` (`RegionKind::StackFrame`),
/// - a read-only `RegionKind::StackRetAddr` at `regions[1]` inside the 512 KiB stack, and
/// - a 32-byte `BufferRw` secret buffer at `regions[2]`,
/// together with two concrete states `s1`, `s2` satisfying `spec_h_boot_1_m3_pair` that differ
/// in a readable byte classified `SecByte::Secret`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_h_boot_1_m3_pair_non_vacuous()
    ensures
        exists|
            root: FuncCert<'static>,
            layout: SteadyStateLayout,
            rdata_base: u64,
            rdata: Seq<u8>,
            s1: SpecConcreteState,
            s2: SpecConcreteState,
            secret_addr: u64,
            env: PubEnv,
        |
            #![trigger
                spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2),
                spec_m2_func_stack_ok(root, layout.stack_top),
                spec_layout_entry_rel(layout, env).mem[secret_addr]
            ]
            spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2)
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
                && layout.regions.len() >= 3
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
                && !spec_layout_entry_rel(layout, env).mem_writable[spec_region_base(layout.func_nodes, layout.regions[1], env)]
                && spec_layout_entry_rel(layout, env).mem.dom().contains(secret_addr)
                && spec_layout_entry_rel(layout, env).mem[secret_addr] == SecByte::Secret
                && s1.mem_readable.dom().contains(secret_addr)
                && s1.mem_readable[secret_addr]
                && s2.mem_readable.dom().contains(secret_addr)
                && s2.mem_readable[secret_addr]
                && s1.mem.dom().contains(secret_addr)
                && s2.mem.dom().contains(secret_addr)
                && s1.mem[secret_addr] != s2.mem[secret_addr],
{
    let stack_base: u64 = 0x0008_0000u64;
    let stack_top: u64 = 0x0010_0000u64;
    let frame_base: u64 = 0x0008_0080u64; // stack_top - 512 KiB + 128
    let frame_len: u64 = 0x0007_FF78u64;  // 512 KiB - 128 - 8
    let ret_base: u64 = 0x000F_FFF8u64;   // stack_top - 8
    let ret_len: u64 = 8u64;
    let secret_addr: u64 = 0x0020_0000u64;
    let secret_len: u64 = 0x0000_0020u64;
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
        SymNode::Const(0x0020_0000u64),
        SymNode::Const(0x0000_0020u64),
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 5u16,
            len_node: 6u16,
            default_class: RegionDefault::Secret,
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
        entry_func_node_len: 7u16,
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
    let s1 = SpecConcreteState {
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
    let s2 = SpecConcreteState {
        mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if a == secret_addr {
                0x42u8
            } else if (ret_base as int) <= (a as int) && (a as int) < (ret_base as int) + 8 {
                spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))
            } else {
                0u8
            },
        ),
        ..s1
    };

    assert(root.regions@.len() == 3);
    assert(root.regions@[0].kind == RegionKind::StackFrame);
    assert(root.func_nodes@.len() == 7);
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
    lemma_eval_const_node(func_nodes, 5, secret_addr, env);
    lemma_eval_const_node(func_nodes, 6, secret_len, env);
    assert(spec_region_base(func_nodes, regions[0], env) == frame_base);
    assert(spec_region_len(func_nodes, regions[0], env) == frame_len);
    assert(spec_region_base(func_nodes, regions[1], env) == ret_base);
    assert(spec_region_len(func_nodes, regions[1], env) == ret_len);
    assert(spec_region_base(func_nodes, regions[2], env) == secret_addr);
    assert(spec_region_len(func_nodes, regions[2], env) == secret_len);
    assert(spec_regions_env_valid(func_nodes, regions, rdata_base, rdata, env));

    assert forall|k: int| 0 <= k < 512 * 1024 implies
        #[trigger] s1.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && s1.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && !s1.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
    by {
        let ak = (sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64;
        lemma_all_u64_contains(ak);
        assert(!regions[0].is_sink && !regions[1].is_sink && !regions[2].is_sink);
        assert(!spec_region_addr_sink(func_nodes, regions, env, ak));
    };

    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies s1.mem_readable[a] && s2.mem_readable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|a: u64| #[trigger] rel.mem_writable[a] implies s1.mem_writable[a] && s2.mem_writable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|i: int| 0 <= i < 128 implies
        sec_byte_matches(#[trigger] rel.regs[i], param_env, s1.regs[i])
    by {
        assert(layout.entry_core.regs@[i] == AbsByte::Secret);
        assert(rel.regs[i] == SecByte::Secret);
    };

    lemma_all_u64_contains(secret_addr);
    assert(spec_region_contains(secret_addr, secret_len, secret_addr));
    assert(!spec_region_contains(frame_base, frame_len, secret_addr));
    assert(!spec_region_contains(ret_base, ret_len, secret_addr));
    assert(rel.mem_readable[secret_addr]);
    lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 2, secret_addr, 0);
    assert(rel.mem[secret_addr] == SecByte::Secret);

    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies
        sec_byte_matches(rel.mem[a], param_env, s1.mem[a])
        && sec_byte_matches(rel.mem[a], param_env, s2.mem[a])
    by {
        lemma_all_u64_contains(a);
        if spec_region_contains(frame_base, frame_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 0, a, 0);
            assert(rel.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
            assert(env.rw_pub_mem[a] == 0u8);
            assert(a != secret_addr);
            assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
        } else if spec_region_contains(ret_base, ret_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 1, a, 0);
            assert(rel.mem[a] == SecByte::Public(spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))));
            assert(a != secret_addr);
            assert(s1.mem[a] == spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int)));
            assert(s2.mem[a] == spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int)));
        } else {
            assert(spec_region_contains(secret_addr, secret_len, a));
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 2, a, 0);
            assert(rel.mem[a] == SecByte::Secret);
        }
    };

    lemma_all_u64_contains(stack_base);
    assert(!spec_region_contains(frame_base, frame_len, stack_base));
    assert(!spec_region_contains(ret_base, ret_len, stack_base));
    assert(!spec_region_contains(secret_addr, secret_len, stack_base));
    assert(!rel.mem_readable[stack_base]);

    lemma_all_u64_contains(ret_base);
    assert(!spec_region_contains(frame_base, frame_len, ret_base));
    assert(!spec_region_contains(secret_addr, secret_len, ret_base));
    assert(!spec_region_is_writable(regions[1].kind));
    assert(!rel.mem_writable[ret_base]);

    assert(rel_matches_perm_superset(rel, param_env, s1));
    assert(rel_matches_perm_superset(rel, param_env, s2));
    assert(spec_all_constraints_hold(func_nodes, layout.preconditions, env));
    assert(spec_region_invs_hold(func_nodes, regions, layout.region_invs, env, s1));
    assert(spec_region_invs_hold(func_nodes, regions, layout.region_invs, env, s2));
    assert(spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2));
    assert(s1.mem[secret_addr] == 0u8 && s2.mem[secret_addr] == 0x42u8);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_nonvac_eval_jmp_one(
    code: Seq<u8>,
    code_base: u64,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
)
    requires
        code == seq![0xebu8, 0xfeu8],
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
    reveal(crate::isa::decoder::spec_decode_after_prefixes);
    reveal(crate::isa::decoder::spec_decode_primary_high);
    reveal(crate::isa::decoder::spec_decode_primary_c0_ff);
    reveal(crate::isa::decoder::spec_decode_primary_e0_ff);
    reveal_with_fuel(crate::isa::decoder::spec_scan_prefixes, 2);
    assert(crate::isa::decoder::spec_sext_u8_to_u64(0xfeu8) == 0xffff_ffff_ffff_fffeu64) by (bit_vector);
    let ft: u64 = 0x1400_1002u64;
    assert(ft.wrapping_add(0xffff_ffff_ffff_fffeu64) == 0x1400_1000u64);
    assert(spec_fetch_decode(code, code_base, 0x1400_1000u64)
        == Some((X86Inst::Jmp { target: 0x1400_1000u64 }, 2u64)));
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_stack_branch_spec);
    reveal_with_fuel(spec_exec_concrete_steps, 2);
}

#[verifier::opaque]
pub open spec fn spec_m3_nonvac_funcs() -> &'static [FuncCert<'static>] { &[FuncCert {
        entry_rip: 0x1400_1000u64,
        expected_irq_rip: Some(0x1400_2000u64),
        isr_frame_region: None,
        num_func_vars: 0u16,
        num_exit_vars: 0u16,
        entry_func_node_len: 9u16,
        ret_addr_node: 4u16,
        func_nodes: &[
            SymNode::Const(0x0008_0080u64),
            SymNode::Const(0x0007_FF78u64),
            SymNode::Const(0x000F_FFF8u64),
            SymNode::Const(8u64),
            SymNode::Const(0x1400_3000u64),
            SymNode::Const(0x0020_0000u64),
            SymNode::Const(16u64),
            SymNode::Const(0x0021_0000u64),
            SymNode::Const(0x0000_0020u64),
        ],
        preconditions: &[
            Constraint::RegionValid { base: 0u16, len: 1u16 },
        ],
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
            MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: 7u16,
                len_node: 8u16,
                default_class: RegionDefault::Secret,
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
            entry_node_len: 9u16,
            nodes: &[
                SymNode::Const(0x0008_0080u64),
                SymNode::Const(0x0007_FF78u64),
                SymNode::Const(0x000F_FFF8u64),
                SymNode::Const(8u64),
                SymNode::Const(0x1400_3000u64),
                SymNode::Const(0x0020_0000u64),
                SymNode::Const(16u64),
                SymNode::Const(0x0021_0000u64),
                SymNode::Const(0x0000_0020u64),
            ],
            assumptions: &[
                Constraint::RegionValid { base: 0u16, len: 1u16 },
            ],
            entry_core: SymCoreState {
                regs: [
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
    }] }

#[verifier::opaque]
pub open spec fn spec_m3_nonvac_m3_funcs() -> &'static [M3FuncCert<'static>] { &[M3FuncCert {
        entry_pub_ranges: &[],
        exit_pub_ranges: &[],
        alt_exit_pub_ranges: &[],
        alt_exit_untouched_regions: 0u64,
        blocks: &[M3BlockCert {
            entry_pub_ranges: &[],
            inst_certs: &[],
            term_releases: &[],
            term_pub_range_load: None,
            term_pub_range_write: None,
            term_rep_strided_copy: None,
            term_pub_range_ops: &[],
            edge_ranges: &[],
            edge2_ranges: &[],
            call_cert: None,
            exit_ranges: &[],
            entry_untouched_regions: 0u64,
        }],
    }] }

/// Full-theorem-antecedent non-vacuity witness for M3 (`lemma_m3_steady_state_secrecy_modulo_releases`):
/// constructs a minimal valid looping `CertBundle<'static>` (with non-empty `blocks`, `rdata`,
/// `preconditions`, `region_invs`, `entry_overrides`, 128 B ISR gap, read-only `StackRetAddr`,
/// and a 32-byte `BufferRw` secret buffer), together with `code = [jmp -2]` and two concrete
/// states `s1`, `s2` differing at `secret_addr`, proving BOTH `spec_m3_bundle_valid` AND
/// `spec_h_boot_1_m3_pair` hold simultaneously with `fuel > 0` and `tr1.released == tr2.released`.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_m3_theorem_non_vacuous()
    ensures
        exists|
            bundle: CertBundle<'static>,
            layout: SteadyStateLayout,
            rps: Seq<ReleasePointSpec>,
            code: Seq<u8>,
            code_base: u64,
            rdata: Seq<u8>,
            rdata_base: u64,
            ext_tape: Seq<ExtStepInput>,
            s1: SpecConcreteState,
            s2: SpecConcreteState,
            secret_addr: u64,
            fuel: nat,
            env: PubEnv,
        |
            #![trigger
                spec_m3_bundle_valid(bundle, layout, rps, code, code_base, rdata, rdata_base),
                spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2),
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel),
                spec_layout_entry_rel(layout, env).mem[secret_addr]
            ]
            spec_m3_bundle_valid(bundle, layout, rps, code, code_base, rdata, rdata_base)
                && spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2)
                && fuel > 0
                && bundle.funcs@.len() == 1
                && bundle.funcs@[0].blocks@.len() >= 1
                && rdata.len() >= 1
                && layout.preconditions.len() >= 1
                && layout.region_invs.len() >= 1
                && layout.entry_overrides.len() >= 1
                && layout.regions.len() >= 4
                && layout.regions[0].kind == RegionKind::StackFrame
                && spec_region_base(layout.func_nodes, layout.regions[0], env)
                    == add(sub(layout.stack_top, (512u64 * 1024u64) as u64), 128u64)
                && (match layout.regions[1].kind {
                    RegionKind::StackRetAddr { .. } => true,
                    _ => false,
                })
                && !spec_region_is_writable(layout.regions[1].kind)
                && spec_layout_entry_rel(layout, env).mem.dom().contains(secret_addr)
                && spec_layout_entry_rel(layout, env).mem[secret_addr] == SecByte::Secret
                && s1.mem_readable.dom().contains(secret_addr)
                && s1.mem_readable[secret_addr]
                && s2.mem_readable.dom().contains(secret_addr)
                && s2.mem_readable[secret_addr]
                && s1.mem.dom().contains(secret_addr)
                && s2.mem.dom().contains(secret_addr)
                && s1.mem[secret_addr] != s2.mem[secret_addr]
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap().released
                    == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).unwrap().released,
{
    let stack_base: u64 = 0x0008_0000u64;
    let stack_top: u64 = 0x0010_0000u64;
    let frame_base: u64 = 0x0008_0080u64; // stack_top - 512 KiB + 128
    let frame_len: u64 = 0x0007_FF78u64;  // 512 KiB - 128 - 8
    let ret_base: u64 = 0x000F_FFF8u64;   // stack_top - 8
    let ret_len: u64 = 8u64;
    let pub_buf_base: u64 = 0x0020_0000u64;
    let pub_buf_len: u64 = 16u64;
    let secret_addr: u64 = 0x0021_0000u64;
    let secret_len: u64 = 0x0000_0020u64;
    let code_base: u64 = 0x1400_1000u64;
    let run_network_rip: u64 = 0x1400_1000u64;
    let isr_entry_rip: u64 = 0x1400_2000u64;
    let sentinel_rip: u64 = 0x1400_3000u64;
    let rdata_base: u64 = 0x1400_5000u64;
    let code: Seq<u8> = seq![0xebu8, 0xfeu8]; // jmp -2 (self-loop)
    let rdata: Seq<u8> = seq![0x5au8; 8];
    let rps: Seq<ReleasePointSpec> = Seq::empty();

    let func_nodes_slice: &'static [SymNode] = &[
        SymNode::Const(0x0008_0080u64),
        SymNode::Const(0x0007_FF78u64),
        SymNode::Const(0x000F_FFF8u64),
        SymNode::Const(8u64),
        SymNode::Const(0x1400_3000u64),
        SymNode::Const(0x0020_0000u64),
        SymNode::Const(16u64),
        SymNode::Const(0x0021_0000u64),
        SymNode::Const(0x0000_0020u64),
    ];
    let root_preconds_slice: &'static [Constraint] = &[
        Constraint::RegionValid { base: 0u16, len: 1u16 },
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
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 7u16,
            len_node: 8u16,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    let region_invs_slice: &'static [RegionValInv] = &[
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
    ];
    let entry_overrides_slice: &'static [TrackedMemByte] = &[
        TrackedMemByte {
            region_idx: 2u8,
            off: 0u32,
            val: AbsByte::PubExpr { node: 4u16, byte_idx: 1u8 }, // 0x30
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
    let none_128: &'static [Option<u16>; 128] = &[
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
        None, None, None, None, None, None, None, None, None, None, None, None, None, None, None, None,
    ];
    let funcs_slice: &'static [FuncCert<'static>] = spec_m3_nonvac_funcs();
    let m3_funcs_slice: &'static [M3FuncCert<'static>] = spec_m3_nonvac_m3_funcs();
    reveal(spec_m3_nonvac_funcs);
    reveal(spec_m3_nonvac_m3_funcs);
    let root = funcs_slice[0];
    let root_blk0 = root.blocks[0];
    let m3_root = m3_funcs_slice[0];
    let m3_blk0 = m3_root.blocks[0];
    let bundle: CertBundle<'static> = CertBundle {
        funcs: funcs_slice,
        irq_cert_idx: None,
        m3_funcs: Some(m3_funcs_slice),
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
    let regs_zero: Seq<u8> = Seq::new(128, |_i: int| 0u8);
    let s1 = SpecConcreteState {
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
            } else if a == pub_buf_base {
                0x30u8
            } else {
                0u8
            },
        ),
        rng_tape: empty_rng,
        rng_pos: 0,
    };
    let s2 = SpecConcreteState {
        mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if a == secret_addr {
                0x42u8
            } else if (ret_base as int) <= (a as int) && (a as int) < (ret_base as int) + 8 {
                spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))
            } else if a == pub_buf_base {
                0x30u8
            } else {
                0u8
            },
        ),
        ..s1
    };
    let ext_tape: Seq<ExtStepInput> = Seq::empty();
    let fuel: nat = 1nat;

    // 1. Prove `spec_func_wf(root, rdata_base, rdata)` and `spec_m3_func_wf(root, m3_root)`.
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
        lemma_eval_const_node(root.func_nodes@, 5, pub_buf_base, e);
        lemma_eval_const_node(root.func_nodes@, 6, pub_buf_len, e);
        lemma_eval_const_node(root.func_nodes@, 7, secret_addr, e);
        lemma_eval_const_node(root.func_nodes@, 8, secret_len, e);
    };
    assert(root.func_nodes@.subrange(0, root.entry_func_node_len as int) =~= root.func_nodes@);
    assert(root_blk0.nodes@.subrange(0, root_blk0.entry_node_len as int) =~= root_blk0.nodes@);
    assert(root_blk0.assumptions@.subrange(0, root_blk0.num_entry_assumptions as int) =~= root.preconditions@);
    assert(spec_nodes_wf(root.func_nodes@, root.num_exit_vars as int));
    assert(spec_region_inv_wf(root.region_invs@[0], root.regions@, root.func_nodes@, root.precond_steps@));
    assert(spec_region_invs_wf(root.region_invs@, root.regions@, root.func_nodes@, root.precond_steps@));
    assert(spec_block_header_wf(root, root_blk0));
    assert(spec_func_wf(root, rdata_base, rdata));
    lemma_untouched_mask_wf_zero(root.regions@);
    assert(spec_m3_func_wf(root, m3_root));

    // 2. Prove `spec_m3_block_local_sound` for (0, 0).
    let m3_opt = spec_m3_funcs_opt_of_ref(Some(m3_funcs_slice));
    assert(spec_m3_opt_at(m3_opt, 0) == Some(m3_root));
    assert(spec_eff_m3_untouched(Some(m3_root), 0) == m3_blk0.entry_untouched_regions);
    assert(spec_eff_m3_func_entry_prs(Some(m3_root)) == m3_root.entry_pub_ranges@);
    assert forall|e: PubEnv|
        spec_eff_m3_block_entry_rel(root, root_blk0, Some(m3_root), 0, e)
            == spec_m3_block_entry_rel(root, root_blk0, m3_blk0, e)
    by {};
    assert(spec_symbolic_block_local_sound(bundle.funcs@, m3_opt, 0, 0, code, code_base, rdata_base, rdata, rps, SymbolicPolicy::M3)) by {
        let m: nat = 1nat;
        assert forall|e: PubEnv, pe1: Seq<u8>, pe2: Seq<u8>, et: Seq<ExtStepInput>, st1: SpecConcreteState, st2: SpecConcreteState|
            #![trigger
                rel_matches(spec_eff_m3_block_entry_rel(root, root_blk0, Some(m3_root), 0, e), pe1, st1),
                rel_matches(spec_eff_m3_block_entry_rel(root, root_blk0, Some(m3_root), 0, e), pe2, st2),
                spec_exec_concrete_steps(code, code_base, rps, et, st1, m)
            ]
            e.vars.len() >= (root_blk0.num_entry_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, e.pub_mem)
                && spec_all_constraints_hold(root.func_nodes@, root.preconditions@, e)
                && spec_all_constraints_hold(root_blk0.nodes@, root_blk0.assumptions@.subrange(0, root_blk0.num_entry_assumptions as int), e)
                && spec_regions_env_valid(root_blk0.nodes@, root.regions@, rdata_base, rdata, e)
                && rel_matches(spec_eff_m3_block_entry_rel(root, root_blk0, Some(m3_root), 0, e), pe1, st1)
                && rel_matches(spec_eff_m3_block_entry_rel(root, root_blk0, Some(m3_root), 0, e), pe2, st2)
                && spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, e, st1)
                && spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, e, st2)
                && spec_expected_irq_matches(root, st1)
                && spec_expected_irq_matches(root, st2)
                && spec_isr_frame_inv_holds(root, e, st1)
                && spec_isr_frame_inv_holds(root, e, st2)
            implies (
                (forall|t: nat| t <= m ==> (
                    #[trigger] spec_exec_concrete_steps(code, code_base, rps, et, st1, t).is_some()
                    && spec_exec_concrete_steps(code, code_base, rps, et, st2, t).is_some()
                ))
                && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                    #![trigger
                        spec_exec_concrete_steps(code, code_base, rps, et, st1, t).unwrap().released.add(suf1),
                        spec_exec_concrete_steps(code, code_base, rps, et, st2, t).unwrap().released.add(suf2)
                    ]
                    t <= m
                        && spec_exec_concrete_steps(code, code_base, rps, et, st1, t).unwrap().released.add(suf1)
                            == spec_exec_concrete_steps(code, code_base, rps, et, st2, t).unwrap().released.add(suf2)
                    ==> ({
                        let tr1 = spec_exec_concrete_steps(code, code_base, rps, et, st1, t).unwrap();
                        let tr2 = spec_exec_concrete_steps(code, code_base, rps, et, st2, t).unwrap();
                        tr1.released == tr2.released
                            && suf1 == suf2
                            && tr1.obs == tr2.obs
                            && tr1.final_state.rip == tr2.final_state.rip
                    }))
                && ({
                    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, et, st1, m).unwrap();
                    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, et, st2, m).unwrap();
                    let s1_m = tr1_m.final_state;
                    let s2_m = tr2_m.final_state;
                    tr1_m.released == tr2_m.released ==> (
                        exists|next_b: int, next_env: PubEnv|
                            0 <= next_b < root.blocks@.len()
                            && spec_m3_func_opt_block_lt(Some(m3_root), next_b)
                            && next_env.vars.len() >= (root.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(root.num_func_vars as nat, next_env, e)
                            && spec_all_constraints_hold(root.func_nodes@, root.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                root.blocks@[next_b].nodes@,
                                root.blocks@[next_b].assumptions@.subrange(0, root.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(root.blocks@[next_b].nodes@, root.regions@, rdata_base, rdata, next_env)
                            && spec_mask_subset(spec_eff_m3_untouched(Some(m3_root), next_b), spec_eff_m3_untouched(Some(m3_root), 0))
                            && spec_untouched_mem_holds(
                                root.blocks@[next_b].nodes@, root.regions@,
                                spec_eff_m3_untouched(Some(m3_root), next_b), next_env, st1, s1_m,
                            )
                            && spec_untouched_mem_holds(
                                root.blocks@[next_b].nodes@, root.regions@,
                                spec_eff_m3_untouched(Some(m3_root), next_b), next_env, st2, s2_m,
                            )
                            && #[trigger] rel_matches(
                                spec_eff_m3_block_entry_rel(root, root.blocks@[next_b], Some(m3_root), next_b, next_env),
                                pe1, s1_m,
                            )
                            && rel_matches(
                                spec_eff_m3_block_entry_rel(root, root.blocks@[next_b], Some(m3_root), next_b, next_env),
                                pe2, s2_m,
                            )
                            && spec_region_invs_hold(root.blocks@[next_b].nodes@, root.regions@, root.region_invs@, next_env, s1_m)
                            && spec_region_invs_hold(root.blocks@[next_b].nodes@, root.regions@, root.region_invs@, next_env, s2_m)
                            && spec_expected_irq_matches(root, s1_m)
                            && spec_expected_irq_matches(root, s2_m)
                            && spec_isr_frame_inv_holds(root, next_env, s1_m)
                            && spec_isr_frame_inv_holds(root, next_env, s2_m)
                    )
                })
            )
        by {
            reveal_with_fuel(spec_exec_concrete_steps, 1);
            let rel_b = spec_block_entry_rel(root, root_blk0, e);
            let rel_m3 = spec_m3_block_entry_rel(root, root_blk0, m3_blk0, e);
            lemma_with_pub_ranges_subsumes_base(root_blk0.nodes@, root.regions@, m3_blk0.entry_pub_ranges@, e, rel_b);
            lemma_rel_subsumes_matches(rel_b, rel_m3, pe1, st1);
            lemma_rel_subsumes_matches(rel_b, rel_m3, pe2, st2);
            lemma_m3_nonvac_eval_jmp_one(code, code_base, et, st1);
            lemma_m3_nonvac_eval_jmp_one(code, code_base, et, st2);
            assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, et, st1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, et, st2, t).unwrap().released.add(suf2)
                implies ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, et, st1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, et, st2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                })
            by {
                let e_rv = Seq::<ReleasedValue>::empty();
                assert(e_rv.add(suf1) =~= suf1);
                assert(e_rv.add(suf2) =~= suf2);
            };
            let ext0 = spec_ext_head(et);
            let s1_m = spec_apply_dma(st1, ext0.dma_writes);
            let s2_m = spec_apply_dma(st2, ext0.dma_writes);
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
            lemma_eval_const_node(root.func_nodes@, 5, pub_buf_base, next_env);
            lemma_eval_const_node(root.func_nodes@, 6, pub_buf_len, next_env);
            lemma_eval_const_node(root.func_nodes@, 7, secret_addr, next_env);
            lemma_eval_const_node(root.func_nodes@, 8, secret_len, next_env);
            assert(spec_eval_constraint(root.func_nodes@, root.preconditions@[0], next_env));
            assert(spec_all_constraints_hold(root.func_nodes@, root.preconditions@, next_env));
            assert(spec_all_constraints_hold(
                root_blk0.nodes@,
                root_blk0.assumptions@.subrange(0, root_blk0.num_entry_assumptions as int),
                next_env,
            ));
            assert(spec_env_agrees_func_prefix(root.num_func_vars as nat, next_env, e));
            assert(spec_regions_env_valid(root_blk0.nodes@, root.regions@, rdata_base, rdata, next_env));
            assert(spec_m3_block_entry_rel(root, root_blk0, m3_blk0, next_env)
                == spec_block_entry_rel(root, root_blk0, next_env));
            assert(spec_mask_subset(0u64, 0u64));
            assert(spec_untouched_mem_holds(root_blk0.nodes@, root.regions@, 0u64, next_env, st1, s1_m)) by {
                assert forall|r: int, a: u64| spec_mask_has_region(0u64, r) && spec_region_contains(
                    spec_region_base(root_blk0.nodes@, root.regions@[r], next_env),
                    spec_region_len(root_blk0.nodes@, root.regions@[r], next_env),
                    a,
                ) implies s1_m.mem[a] == st1.mem[a] by {
                    lemma_mask_has_region_zero(r);
                };
            };
            assert(spec_untouched_mem_holds(root_blk0.nodes@, root.regions@, 0u64, next_env, st2, s2_m)) by {
                assert forall|r: int, a: u64| spec_mask_has_region(0u64, r) && spec_region_contains(
                    spec_region_base(root_blk0.nodes@, root.regions@[r], next_env),
                    spec_region_len(root_blk0.nodes@, root.regions@[r], next_env),
                    a,
                ) implies s2_m.mem[a] == st2.mem[a] by {
                    lemma_mask_has_region_zero(r);
                };
            };
            assert(spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, next_env, s1_m));
            assert(spec_region_invs_hold(root_blk0.nodes@, root.regions@, root.region_invs@, next_env, s2_m));
            assert(spec_expected_irq_matches(root, s1_m));
            assert(spec_expected_irq_matches(root, s2_m));
            assert(spec_isr_frame_inv_holds(root, next_env, s1_m));
            assert(spec_isr_frame_inv_holds(root, next_env, s2_m));
            assert(spec_eff_m3_block_entry_rel(root, root_blk0, Some(m3_root), 0, next_env)
                == spec_m3_block_entry_rel(root, root_blk0, m3_blk0, next_env));
            assert(rel_matches(spec_m3_block_entry_rel(root, root_blk0, m3_blk0, next_env), pe1, s1_m));
            assert(rel_matches(spec_m3_block_entry_rel(root, root_blk0, m3_blk0, next_env), pe2, s2_m));
            assert(spec_m3_func_opt_block_lt(Some(m3_root), 0));
            assert forall|t: nat| t <= m implies (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, et, st1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, et, st2, t).is_some()
            ) by {
                assert(t == 0nat || t == 1nat);
            };
        };
    };

    // 3. Prove `spec_m3_bundle_valid`.
    assert(SymbolicPolicy::M3.spec_valid());
    assert(spec_call_graph_acyclic(bundle));
    assert(spec_layout_matches_root_func(bundle, layout));
    assert(spec_m3_funcs_opt_len_eq(bundle.funcs@, m3_opt));
    assert(spec_eff_m3_func_entry_prs(spec_m3_opt_at(m3_opt, 0)).len() == 0);
    assert(forall|bi: int| 0 <= bi < bundle.funcs@[0].blocks@.len() ==> match (#[trigger] bundle.funcs@[0].blocks@[bi]).term {
        BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_) => false,
        _ => true,
    });
    assert(forall|fi: int| 0 <= fi < bundle.funcs@.len() ==>
        spec_func_wf(#[trigger] bundle.funcs@[fi], rdata_base, rdata)
        && spec_m3_func_opt_wf(bundle.funcs@[fi], spec_m3_opt_at(m3_opt, fi)));
    assert(forall|fi: int, bi: int|
        0 <= fi < bundle.funcs@.len() && 0 <= bi < bundle.funcs@[fi].blocks@.len()
        ==> #[trigger] spec_symbolic_block_local_sound(
            bundle.funcs@, m3_opt, fi, bi, code, code_base, rdata_base, rdata, rps, SymbolicPolicy::M3,
        ));
    assert(spec_m3_bundle_valid(bundle, layout, rps, code, code_base, rdata, rdata_base)) by { reveal(spec_symbolic_bundle_valid); };

    // 4. Prove `spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2)`.
    let func_nodes = layout.func_nodes;
    let regions = layout.regions;
    lemma_eval_const_node(func_nodes, 0, frame_base, env);
    lemma_eval_const_node(func_nodes, 1, frame_len, env);
    lemma_eval_const_node(func_nodes, 2, ret_base, env);
    lemma_eval_const_node(func_nodes, 3, ret_len, env);
    lemma_eval_const_node(func_nodes, 4, sentinel_rip, env);
    lemma_eval_const_node(func_nodes, 5, pub_buf_base, env);
    lemma_eval_const_node(func_nodes, 6, pub_buf_len, env);
    lemma_eval_const_node(func_nodes, 7, secret_addr, env);
    lemma_eval_const_node(func_nodes, 8, secret_len, env);
    assert(spec_regions_env_valid(func_nodes, regions, rdata_base, rdata, env));
    assert forall|k: int| 0 <= k < 512 * 1024 implies
        #[trigger] s1.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && s1.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
        && !s1.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
    by {
        let ak = (sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64;
        lemma_all_u64_contains(ak);
        assert(!spec_region_addr_sink(func_nodes, regions, env, ak));
    };
    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies s1.mem_readable[a] && s2.mem_readable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|a: u64| #[trigger] rel.mem_writable[a] implies s1.mem_writable[a] && s2.mem_writable[a] by {
        lemma_all_u64_contains(a);
    };
    assert forall|i: int| 0 <= i < 128 implies
        sec_byte_matches(#[trigger] rel.regs[i], param_env, s1.regs[i])
    by {
        assert(layout.entry_core.regs@[i] == AbsByte::Secret);
        assert(rel.regs[i] == SecByte::Secret);
    };
    lemma_all_u64_contains(secret_addr);
    assert(spec_region_contains(secret_addr, secret_len, secret_addr));
    assert(!spec_region_contains(frame_base, frame_len, secret_addr));
    assert(!spec_region_contains(ret_base, ret_len, secret_addr));
    assert(!spec_region_contains(pub_buf_base, pub_buf_len, secret_addr));
    assert(rel.mem_readable[secret_addr]);
    lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 3, secret_addr, 0);
    reveal_with_fuel(spec_lookup_override_opt, 2);
    assert(layout.entry_overrides.len() == 1);
    assert(layout.entry_overrides.drop_last().len() == 0);
    assert(layout.entry_overrides[0].region_idx == 2u8);
    assert(spec_lookup_override_opt(layout.entry_overrides, 3u8, 0).is_none());
    assert(rel.mem[secret_addr] == SecByte::Secret);

    assert forall|a: u64| #[trigger] rel.mem_readable[a] implies
        sec_byte_matches(rel.mem[a], param_env, s1.mem[a])
        && sec_byte_matches(rel.mem[a], param_env, s2.mem[a])
    by {
        lemma_all_u64_contains(a);
        if spec_region_contains(frame_base, frame_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 0, a, 0);
            assert(rel.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
            assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
        } else if spec_region_contains(ret_base, ret_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 1, a, 0);
            assert(rel.mem[a] == SecByte::Public(spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int))));
            assert(s1.mem[a] == spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int)));
            assert(s2.mem[a] == spec_extract_byte(sentinel_rip, (a as int) - (ret_base as int)));
        } else if spec_region_contains(pub_buf_base, pub_buf_len, a) {
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 2, a, 0);
            if a == pub_buf_base {
                assert(spec_extract_byte(sentinel_rip, 1) == 0x30u8) by (bit_vector)
                    requires sentinel_rip == 0x1400_3000u64;
                assert(rel.mem[a] == SecByte::Public(0x30u8));
                assert(s1.mem[a] == 0x30u8 && s2.mem[a] == 0x30u8);
            } else {
                assert(rel.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
                assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
            }
        } else {
            assert(spec_region_contains(secret_addr, secret_len, a));
            lemma_scan_region_byte_exact(func_nodes, regions, rdata_base, rdata, layout.entry_overrides, env, 3, a, 0);
            assert(rel.mem[a] == SecByte::Secret);
        }
    };
    assert(spec_all_constraints_hold(func_nodes, layout.preconditions, env));
    assert forall|i: int| 0 <= i < layout.region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(func_nodes, regions, layout.region_invs[i], env, s1)
        && spec_single_region_inv_holds(func_nodes, regions, layout.region_invs[i], env, s2)
    by {
        let inv = layout.region_invs[i];
        assert(i == 0);
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv, pub_buf_len, off) implies
            spec_inv_value_ok(func_nodes, regions, inv, env, spec_post_mem_word_concrete(s1.mem, (pub_buf_base + off) as u64, Width::W8))
            && spec_inv_value_ok(func_nodes, regions, inv, env, spec_post_mem_word_concrete(s2.mem, (pub_buf_base + off) as u64, Width::W8))
        by {
            let b1 = s1.mem[(pub_buf_base + off) as u64];
            let b2 = s2.mem[(pub_buf_base + off) as u64];
            assert(spec_pack_u64(b1, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 255u64) by (bit_vector);
            assert(spec_pack_u64(b2, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 255u64) by (bit_vector);
        };
    };
    assert(spec_region_invs_hold(func_nodes, regions, layout.region_invs, env, s1));
    assert forall|i: int| 0 <= i < layout.region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(func_nodes, regions, layout.region_invs[i], env, s2)
    by {
        let inv = layout.region_invs[i];
        assert(i == 0);
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv, pub_buf_len, off) implies
            spec_inv_value_ok(func_nodes, regions, inv, env, spec_post_mem_word_concrete(s2.mem, (pub_buf_base + off) as u64, Width::W8))
        by {
            let b2 = s2.mem[(pub_buf_base + off) as u64];
            assert(spec_pack_u64(b2, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 255u64) by (bit_vector);
        };
    };
    assert(spec_region_invs_hold(func_nodes, regions, layout.region_invs, env, s2));
    assert forall|k: int| 0 <= k < rdata.len() implies
        env.pub_mem.dom().contains((rdata_base + k) as u64)
        && env.pub_mem[(rdata_base + k) as u64] == rdata[k]
    by {
        lemma_all_u64_contains((rdata_base + k) as u64);
    };
    assert(spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem));
    assert(rel_matches_perm_superset(rel, param_env, s1));
    assert(rel_matches_perm_superset(rel, param_env, s2));
    assert(spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2));
    assert(s1.mem[secret_addr] == 0u8 && s2.mem[secret_addr] == 0x42u8);

    // 5. Execute `fuel = 1 > 0` on both states and instantiate the frozen M3 theorem!
    lemma_m3_nonvac_eval_jmp_one(code, code_base, ext_tape, s1);
    lemma_m3_nonvac_eval_jmp_one(code, code_base, ext_tape, s2);
    lemma_m3_steady_state_secrecy_modulo_releases(
        bundle, layout, rps, code, code_base, rdata, rdata_base, ext_tape, s1, s2, fuel,
    );
    assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap().released
        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).unwrap().released);
}

} // verus!
