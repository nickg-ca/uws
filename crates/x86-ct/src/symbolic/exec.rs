//! Concrete multi-step `x86_64` execution traces, `ReleasePointSpec`-parameterized
//! permission/memory framing lemmas, and instruction-stream decoding helpers.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Concrete Decoded Execution Semantics & Multi-Step Permission Framing
// ============================================================================

/// Complete multi-step concrete execution trace (`final_state`, `SpecObs` leakage trace, and `ReleasedValue`s).
pub struct ConcreteExecTrace {
    pub final_state: SpecConcreteState,
    pub obs: Seq<SpecObs>,
    pub released: Seq<ReleasedValue>,
}

pub open spec fn spec_ext_head(ext_tape: Seq<ExtStepInput>) -> ExtStepInput {
    if ext_tape.len() > 0 {
        ext_tape[0]
    } else {
        spec_default_ext_input()
    }
}

pub open spec fn spec_ext_tail(ext_tape: Seq<ExtStepInput>) -> Seq<ExtStepInput> {
    if ext_tape.len() > 0 {
        ext_tape.subrange(1, ext_tape.len() as int)
    } else {
        Seq::empty()
    }
}

pub open spec fn spec_ext_drop(ext_tape: Seq<ExtStepInput>, k: nat) -> Seq<ExtStepInput> {
    if (k as int) < ext_tape.len() {
        ext_tape.subrange(k as int, ext_tape.len() as int)
    } else {
        Seq::empty()
    }
}

pub proof fn lemma_ext_drop_props(ext_tape: Seq<ExtStepInput>, k: nat)
    ensures
        spec_ext_drop(ext_tape, 0) == ext_tape,
        spec_ext_drop(spec_ext_tail(ext_tape), k) == spec_ext_drop(ext_tape, k + 1),
        spec_ext_tail(spec_ext_drop(ext_tape, k)) == spec_ext_drop(ext_tape, k + 1),
{
    assert(spec_ext_drop(ext_tape, 0) =~= ext_tape);
    assert(spec_ext_drop(spec_ext_tail(ext_tape), k) =~= spec_ext_drop(ext_tape, k + 1));
    assert(spec_ext_tail(spec_ext_drop(ext_tape, k)) =~= spec_ext_drop(ext_tape, k + 1));
}

pub proof fn lemma_ext_drop_add(ext_tape: Seq<ExtStepInput>, n1: nat, n2: nat)
    ensures
        spec_ext_drop(spec_ext_drop(ext_tape, n1), n2) == spec_ext_drop(ext_tape, n1 + n2),
{
    assert(spec_ext_drop(spec_ext_drop(ext_tape, n1), n2) =~= spec_ext_drop(ext_tape, n1 + n2));
}

/// Fetches and decodes one `x86_64` instruction at `rip` from `[code_base, code_base + code.len())`.
pub open spec fn spec_fetch_decode(
    code: Seq<u8>,
    code_base: u64,
    rip: u64,
) -> Option<(X86Inst, u64)> {
    if rip < code_base || (rip as int) - (code_base as int) >= code.len() {
        None
    } else {
        let off = (rip as int) - (code_base as int);
        match spec_decode_x86_64(code, off, rip) {
            None => None,
            Some((inst, len)) => Some((inst, len as u64)),
        }
    }
}

/// Executes exactly `steps` concrete `x86_64` instructions decoded from `(code, code_base)`
/// under external hardware/DMA/interrupt tape `ext_tape` and release specifications `rps`.
pub open spec fn spec_exec_concrete_steps(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
    steps: nat,
) -> Option<ConcreteExecTrace>
    decreases steps,
{
    if steps == 0 {
        Some(ConcreteExecTrace {
            final_state: s,
            obs: Seq::empty(),
            released: Seq::empty(),
        })
    } else {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s, ext.dma_writes);
        match spec_collect_releases_at_rip(rps, s_dma) {
            None => None,
            Some(rel_now) => match spec_fetch_decode(code, code_base, s_dma.rip) {
                None => None,
                Some((inst, inst_len)) => match eval_inst_ext_spec(inst, inst_len, ext, s_dma) {
                    None => None,
                    Some((s_next, obs)) => match spec_exec_concrete_steps(
                        code,
                        code_base,
                        rps,
                        rest_tape,
                        s_next,
                        (steps - 1) as nat,
                    ) {
                        None => None,
                        Some(rest_tr) => Some(ConcreteExecTrace {
                            final_state: rest_tr.final_state,
                            obs: seq![obs].add(rest_tr.obs),
                            released: rel_now.add(rest_tr.released),
                        }),
                    },
                },
            },
        }
    }
}

/// Runs concrete `x86_64` instructions decoded from `(code, code_base)` until either
/// `s.rip == sentinel_rip` (function return) or `fuel` instructions have executed,
/// returning `None` on any decode/memory/division/release fault.
pub open spec fn spec_run_until_sentinel(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    sentinel_rip: u64,
    s: SpecConcreteState,
    fuel: nat,
) -> Option<ConcreteExecTrace>
    decreases fuel,
{
    if s.rip == sentinel_rip || fuel == 0 {
        Some(ConcreteExecTrace {
            final_state: s,
            obs: Seq::empty(),
            released: Seq::empty(),
        })
    } else {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s, ext.dma_writes);
        match spec_collect_releases_at_rip(rps, s_dma) {
            None => None,
            Some(rel_now) => match spec_fetch_decode(code, code_base, s_dma.rip) {
                None => None,
                Some((inst, inst_len)) => match eval_inst_ext_spec(inst, inst_len, ext, s_dma) {
                    None => None,
                    Some((s_next, obs)) => match spec_run_until_sentinel(
                        code,
                        code_base,
                        rps,
                        rest_tape,
                        sentinel_rip,
                        s_next,
                        (fuel - 1) as nat,
                    ) {
                        None => None,
                        Some(rest_tr) => Some(ConcreteExecTrace {
                            final_state: rest_tr.final_state,
                            obs: seq![obs].add(rest_tr.obs),
                            released: rel_now.add(rest_tr.released),
                        }),
                    },
                },
            },
        }
    }
}

pub proof fn lemma_exec_concrete_steps_concat(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    n1: nat,
    n2: nat,
)
    requires
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1).is_some(),
        ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1).unwrap();
            spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, n1), tr1.final_state, n2).is_some()
        }),
    ensures
        ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, n1), tr1.final_state, n2).unwrap();
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1 + n2)
                == Some(ConcreteExecTrace {
                    final_state: tr2.final_state,
                    obs: tr1.obs.add(tr2.obs),
                    released: tr1.released.add(tr2.released),
                })
        }),
    decreases n1,
{
    lemma_ext_drop_props(ext_tape, (n1 - 1) as nat);
    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1).unwrap();
    let tr2 = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, n1), tr1.final_state, n2).unwrap();
    if n1 == 0 {
        assert(spec_ext_drop(ext_tape, 0) == ext_tape);
        assert(tr1.obs.add(tr2.obs) =~= tr2.obs);
        assert(tr1.released.add(tr2.released) =~= tr2.released);
    } else {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s0, ext.dma_writes);
        let rel_head = spec_collect_releases_at_rip(rps, s_dma).unwrap();
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_dma.rip).unwrap();
        let (s1, o_head) = eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap();
        let tr1_tail = spec_exec_concrete_steps(code, code_base, rps, rest_tape, s1, (n1 - 1) as nat).unwrap();
        assert(spec_ext_drop(rest_tape, (n1 - 1) as nat) == spec_ext_drop(ext_tape, n1));
        lemma_exec_concrete_steps_concat(code, code_base, rps, rest_tape, s1, (n1 - 1) as nat, n2);
        assert(((n1 - 1) as nat) + n2 == ((n1 + n2 - 1) as nat));
        assert(seq![o_head].add(tr1_tail.obs).add(tr2.obs) =~= seq![o_head].add(tr1_tail.obs.add(tr2.obs)));
        assert(rel_head.add(tr1_tail.released).add(tr2.released) =~= rel_head.add(tr1_tail.released.add(tr2.released)));
    }
}


#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) proof fn lemma_exec_concrete_steps_split(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    n1: nat,
    n2: nat,
)
    requires
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1 + n2).is_some(),
    ensures
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1).is_some(),
        ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1).unwrap();
            let tr2_opt = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, n1), tr1.final_state, n2);
            let tr_tot = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1 + n2).unwrap();
            tr2_opt.is_some()
                && tr_tot.final_state == tr2_opt.unwrap().final_state
                && tr_tot.obs == tr1.obs.add(tr2_opt.unwrap().obs)
                && tr_tot.released == tr1.released.add(tr2_opt.unwrap().released)
        }),
    decreases n1,
{
    if n1 == 0 {
        lemma_ext_drop_props(ext_tape, 0);
        let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, 0).unwrap();
        let tr2 = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, 0), tr1.final_state, n2).unwrap();
        assert(tr1.obs.add(tr2.obs) =~= tr2.obs);
        assert(tr1.released.add(tr2.released) =~= tr2.released);
    } else {
        lemma_ext_drop_props(ext_tape, (n1 - 1) as nat);
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s0, ext.dma_writes);
        let rel_head = spec_collect_releases_at_rip(rps, s_dma).unwrap();
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_dma.rip).unwrap();
        let (s1, o_head) = eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap();
        assert((n1 - 1) as nat + n2 == (n1 + n2 - 1) as nat);
        lemma_exec_concrete_steps_split(code, code_base, rps, rest_tape, s1, (n1 - 1) as nat, n2);
        let tr1_tail = spec_exec_concrete_steps(code, code_base, rps, rest_tape, s1, (n1 - 1) as nat).unwrap();
        let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, n1).unwrap();
        assert(spec_ext_drop(rest_tape, (n1 - 1) as nat) == spec_ext_drop(ext_tape, n1));
        let tr2 = spec_exec_concrete_steps(code, code_base, rps, spec_ext_drop(ext_tape, n1), tr1.final_state, n2).unwrap();
        assert(seq![o_head].add(tr1_tail.obs).add(tr2.obs) =~= seq![o_head].add(tr1_tail.obs.add(tr2.obs)));
        assert(rel_head.add(tr1_tail.released).add(tr2.released) =~= rel_head.add(tr1_tail.released.add(tr2.released)));
    }
}

proof fn lemma_collect_releases_perm_frame(
    rps: Seq<ReleasePointSpec>,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_collect_releases_at_rip(rps, s_sub).is_some(),
    ensures
        spec_collect_releases_at_rip(rps, s_sup) == spec_collect_releases_at_rip(rps, s_sub),
    decreases rps.len(),
{
    if rps.len() > 0 {
        lemma_collect_releases_perm_frame(rps.drop_last(), s_sub, s_sup);
        let last = rps[rps.len() - 1];
        if last.rip == s_sub.rip {
            reveal(spec_read_mem_concrete);
            assert(s_sub.regs == s_sup.regs && s_sub.mem == s_sup.mem);
            assert(forall|a: u64| s_sub.mem_readable[a] ==> s_sup.mem_readable[a]);
            match last.what {
                ReleaseWhat::Reg { .. } => {}
                ReleaseWhat::MemSlice { ptr_src, len_src, .. } => {
                    match ptr_src {
                        ReleaseValSource::StackSlot { disp, width } => {
                            let rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
                            let ea = rsp.wrapping_add(disp as u64);
                            assert(spec_read_mem_concrete(s_sup, ea, width) == spec_read_mem_concrete(s_sub, ea, width));
                        }
                        _ => {}
                    }
                    match len_src {
                        ReleaseValSource::StackSlot { disp, width } => {
                            let rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
                            let ea = rsp.wrapping_add(disp as u64);
                            assert(spec_read_mem_concrete(s_sup, ea, width) == spec_read_mem_concrete(s_sub, ea, width));
                        }
                        _ => {}
                    }
                    let ptr = spec_eval_release_val_source(s_sub, ptr_src).unwrap();
                    let len = spec_eval_release_val_source(s_sub, len_src).unwrap();
                    assert forall|k: int| 0 <= k < (len as int) implies
                        #[trigger] s_sup.mem_readable[(ptr + k) as u64]
                    by {
                        assert(s_sub.mem_readable[(ptr + k) as u64]);
                    };
                    assert(spec_eval_one_release(s_sup, last) == spec_eval_one_release(s_sub, last));
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn lemma_exec_steps_perm_frame(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    steps: nat,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s_sub, steps).is_some(),
    ensures
        ({
            let tr_sub = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s_sub, steps).unwrap();
            let s_sub_fin = tr_sub.final_state;
            let s_sup_fin = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_fin
            };
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s_sup, steps)
                == Some(ConcreteExecTrace {
                    final_state: s_sup_fin,
                    obs: tr_sub.obs,
                    released: tr_sub.released,
                })
                && spec_perm_substate(s_sub_fin, s_sup_fin)
                && s_sub_fin.mem_readable == s_sub.mem_readable
                && s_sub_fin.mem_writable == s_sub.mem_writable
                && s_sub_fin.mem_sink == s_sub.mem_sink
                && s_sub_fin.mem_dma == s_sub.mem_dma
                && s_sub_fin.irq_handler_rip == s_sub.irq_handler_rip
                && (forall|a: u64|
                    !#[trigger] s_sub.mem_writable[a] && !s_sub.mem_dma[a]
                    ==> s_sub_fin.mem[a] == s_sub.mem[a])
        }),
    decreases steps,
{
    if steps == 0 {
        let s_sup_fin = SpecConcreteState {
            mem_readable: s_sup.mem_readable,
            mem_writable: s_sup.mem_writable,
            mem_sink: s_sup.mem_sink,
            ..s_sub
        };
        assert(s_sup_fin == s_sup);
    } else {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_sub_dma = spec_apply_dma(s_sub, ext.dma_writes);
        let s_sup_dma = spec_apply_dma(s_sup, ext.dma_writes);
        assert(s_sub_dma.mem == s_sup_dma.mem);
        assert(spec_perm_substate(s_sub_dma, s_sup_dma));
        assert(s_sup_dma.rip == s_sub_dma.rip);
        lemma_collect_releases_perm_frame(rps, s_sub_dma, s_sup_dma);
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_sub_dma.rip).unwrap();
        lemma_eval_inst_ext_perm_frame(inst, inst_len, ext, s_sub_dma, s_sup_dma);
        let (s_sub_next, _) = eval_inst_ext_spec(inst, inst_len, ext, s_sub_dma).unwrap();
        let s_sup_next = SpecConcreteState {
            mem_readable: s_sup.mem_readable,
            mem_writable: s_sup.mem_writable,
            mem_sink: s_sup.mem_sink,
            ..s_sub_next
        };
        assert forall|a: u64| !#[trigger] s_sub.mem_writable[a] && !s_sub.mem_dma[a] implies
            s_sub_next.mem[a] == s_sub.mem[a]
        by {
            lemma_apply_dma_preserves_non_dma(s_sub.mem_dma, s_sub.mem, ext.dma_writes, a);
            assert(!s_sub_dma.mem_writable[a]);
        };
        lemma_exec_steps_perm_frame(code, code_base, rps, rest_tape, s_sub_next, s_sup_next, (steps - 1) as nat);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn lemma_exec_steps_pair_non_writable_agree(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    steps: nat,
    a: u64,
)
    requires
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, steps).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, steps).is_some(),
        !s1.mem_writable[a],
        !s2.mem_writable[a],
        s1.mem_dma[a] == s2.mem_dma[a],
        s1.mem[a] == s2.mem[a],
    ensures
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, steps).unwrap().final_state.mem[a]
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, steps).unwrap().final_state.mem[a],
    decreases steps,
{
    if steps > 0 {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s1_dma = spec_apply_dma(s1, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2, ext.dma_writes);
        lemma_apply_dma_mem_agree_on_readable(s1.mem_dma, s2.mem_dma, s1.mem, s2.mem, ext.dma_writes, a);
        let (inst1, len1) = spec_fetch_decode(code, code_base, s1_dma.rip).unwrap();
        let (inst2, len2) = spec_fetch_decode(code, code_base, s2_dma.rip).unwrap();
        assert(spec_perm_substate(s1_dma, s1_dma));
        assert(spec_perm_substate(s2_dma, s2_dma));
        lemma_eval_inst_ext_perm_frame(inst1, len1, ext, s1_dma, s1_dma);
        lemma_eval_inst_ext_perm_frame(inst2, len2, ext, s2_dma, s2_dma);
        let (s1_next, _) = eval_inst_ext_spec(inst1, len1, ext, s1_dma).unwrap();
        let (s2_next, _) = eval_inst_ext_spec(inst2, len2, ext, s2_dma).unwrap();
        assert(s1_next.mem[a] == s1_dma.mem[a]);
        assert(s2_next.mem[a] == s2_dma.mem[a]);
        lemma_exec_steps_pair_non_writable_agree(code, code_base, rps, rest_tape, s1_next, s2_next, (steps - 1) as nat, a);
    }
}

/// Bridges `spec_exec_concrete_steps` to `spec_run_until_sentinel` when `sentinel_rip` lies
/// strictly outside `[code_base, code_base + code.len())` (so no step can ever be fetched at `sentinel_rip`).
pub proof fn lemma_steps_to_until_sentinel_exhausted(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    sentinel_rip: u64,
    s: SpecConcreteState,
    fuel: nat,
)
    requires
        sentinel_rip < code_base || (sentinel_rip as int) >= (code_base as int) + code.len(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, fuel).is_some(),
    ensures
        spec_run_until_sentinel(code, code_base, rps, ext_tape, sentinel_rip, s, fuel)
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, fuel),
    decreases fuel,
{
    if fuel > 0 {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s, ext.dma_writes);
        assert(spec_fetch_decode(code, code_base, s_dma.rip).is_some());
        assert(s.rip == s_dma.rip);
        assert(s.rip != sentinel_rip);
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_dma.rip).unwrap();
        let (s_next, _) = eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap();
        lemma_steps_to_until_sentinel_exhausted(code, code_base, rps, rest_tape, sentinel_rip, s_next, (fuel - 1) as nat);
    }
}

pub proof fn lemma_steps_to_until_sentinel_returned(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    sentinel_rip: u64,
    s: SpecConcreteState,
    used_steps: nat,
    fuel: nat,
)
    requires
        sentinel_rip < code_base || (sentinel_rip as int) >= (code_base as int) + code.len(),
        used_steps <= fuel,
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, used_steps).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, used_steps).unwrap().final_state.rip == sentinel_rip,
    ensures
        spec_run_until_sentinel(code, code_base, rps, ext_tape, sentinel_rip, s, fuel)
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, used_steps),
    decreases used_steps,
{
    if used_steps == 0 {
        assert(s.rip == sentinel_rip);
    } else {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s, ext.dma_writes);
        assert(spec_fetch_decode(code, code_base, s_dma.rip).is_some());
        assert(s.rip == s_dma.rip);
        assert(s.rip != sentinel_rip);
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_dma.rip).unwrap();
        let (s_next, _) = eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap();
        lemma_steps_to_until_sentinel_returned(
            code,
            code_base,
            rps,
            rest_tape,
            sentinel_rip,
            s_next,
            (used_steps - 1) as nat,
            (fuel - 1) as nat,
        );
    }
}

/// Decoded address of instruction index `k` inside a basic block starting at `start_rip`.
pub open spec fn spec_block_inst_rip(
    code: Seq<u8>,
    code_base: u64,
    start_rip: u64,
    k: nat,
) -> Option<u64>
    decreases k,
{
    if k == 0 {
        Some(start_rip)
    } else {
        match spec_block_inst_rip(code, code_base, start_rip, (k - 1) as nat) {
            None => None,
            Some(prev_rip) => match spec_fetch_decode(code, code_base, prev_rip) {
                None => None,
                Some((_, len)) => Some(prev_rip.wrapping_add(len)),
            },
        }
    }
}

pub open spec fn spec_m2_stack_floor(stack_top: u64) -> u64 {
    add(sub(stack_top, (512u64 * 1024u64) as u64), 64u64)
}

pub open spec fn spec_m2_non_isr_stack_floor(stack_top: u64) -> u64 {
    add(spec_m2_stack_floor(stack_top), 64u64)
}

// ============================================================================
// 2. Concrete Step Memory-Permission, Observation, and HLT-IRQ Lemmas
// ============================================================================

proof fn lemma_read_mem_concrete_perms(
    s: SpecConcreteState,
    addr: u64,
    w: Width,
)
    requires
        spec_read_mem_concrete(s, addr, w).is_some(),
    ensures
        (addr as int) + (spec_width_u8(w) as int) <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < (spec_width_u8(w) as int) ==> #[trigger] s.mem_readable[(addr + k) as u64],
{
    reveal(spec_read_mem_concrete);
}

proof fn lemma_write_mem_concrete_perms(
    s: SpecConcreteState,
    addr: u64,
    w: Width,
    v: u64,
)
    requires
        spec_write_mem_concrete(s, addr, w, v).is_some(),
    ensures
        (addr as int) + (spec_width_u8(w) as int) <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < (spec_width_u8(w) as int) ==> #[trigger] s.mem_writable[(addr + k) as u64],
{
    reveal(spec_write_mem_concrete);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_stack_rep_mem_perms(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_stack_branch_spec);
    reveal(eval_rep_spec);
    reveal(spec_read_mem_concrete);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_reg_concrete);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_hlt_iret_mem_perms(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Hlt | X86Inst::Iretq),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_hlt_iret_spec);
    reveal(spec_write_reg_concrete);
    match inst {
        X86Inst::Iretq => {
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            lemma_read_mem_concrete_perms(s, rsp, Width::W64);
            lemma_read_mem_concrete_perms(s, (rsp + 8) as u64, Width::W64);
            lemma_read_mem_concrete_perms(s, (rsp + 16) as u64, Width::W64);
            lemma_read_mem_concrete_perms(s, (rsp + 24) as u64, Width::W64);
            lemma_read_mem_concrete_perms(s, (rsp + 32) as u64, Width::W64);
            assert forall|k: int| 0 <= k < 40 implies #[trigger] s.mem_readable[(rsp + k) as u64] by {
                if k < 8 {
                    assert(s.mem_readable[(rsp + k) as u64]);
                } else if k < 16 {
                    assert(s.mem_readable[((rsp + 8) as u64 + (k - 8)) as u64]);
                } else if k < 24 {
                    assert(s.mem_readable[((rsp + 16) as u64 + (k - 16)) as u64]);
                } else if k < 32 {
                    assert(s.mem_readable[((rsp + 24) as u64 + (k - 24)) as u64]);
                } else {
                    assert(s.mem_readable[((rsp + 32) as u64 + (k - 32)) as u64]);
                }
            };
        }
        X86Inst::Hlt => {
            if ext.irq_deliver && s.if_flag {
                let old_rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
                let aligned: u64 = old_rsp & !0xfu64;
                let frame_rsp: u64 = (aligned - 40u64) as u64;
                assert forall|k: int| 0 <= k < 40 implies #[trigger] s.mem_writable[(frame_rsp + k) as u64] by {
                    if k < 8 {
                        assert(s.mem_writable[(frame_rsp + k) as u64]);
                    } else if k < 16 {
                        assert(s.mem_writable[((frame_rsp + 8) as u64 + (k - 8)) as u64]);
                    } else if k < 24 {
                        assert(s.mem_writable[((frame_rsp + 16) as u64 + (k - 16)) as u64]);
                    } else if k < 32 {
                        assert(s.mem_writable[((frame_rsp + 24) as u64 + (k - 24)) as u64]);
                    } else {
                        assert(s.mem_writable[((frame_rsp + 32) as u64 + (k - 32)) as u64]);
                    }
                };
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_eval_mov_alu_mem_perms(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std
            | X86Inst::Cli | X86Inst::Sti | X86Inst::Mov { .. } | X86Inst::Movzx { .. }
            | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }
            | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. }),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_mem_concrete);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_reg_concrete);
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
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_shift_mem_perms(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_mem_concrete);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_reg_concrete);
    match inst {
        X86Inst::Shift { .. } => {
            reveal(eval_shift_spec);
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            reveal(eval_dshift_bt_spec);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_mul_misc_mem_perms(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Mul { .. } | X86Inst::Div { .. }
            | X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_mem_concrete);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_reg_concrete);
    match inst {
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            reveal(eval_mul_div_spec);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            reveal(eval_misc_cond_spec);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_ext_rmw_mem_perms(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::PortIn { .. } | X86Inst::PortOut { .. }
            | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }
            | X86Inst::Cpuid | X86Inst::Rdtsc
            | X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_mem_concrete);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_reg_concrete);
    match inst {
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } => {
            reveal(eval_port_io_spec);
        }
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => {
            reveal(eval_hw_rng_spec);
        }
        X86Inst::Cpuid | X86Inst::Rdtsc => {
            reveal(eval_cpuid_rdtsc_spec);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(eval_rmw_spec);
        }
        _ => {}
    }
}

/// Every successful concrete step `eval_inst_ext_spec` preserves `mem_readable`/`mem_writable`,
/// records `obs.rip == s.rip` and `obs.next_rip == s_next.rip`, and checks every observed
/// `mem_read`/`mem_write` byte against `s.mem_readable`/`s.mem_writable`.
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_eval_simd_mem_perms_alu(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s).is_some(),
        matches!(si,
            crate::isa::simd::SimdInst::SimdBin { .. }
            | crate::isa::simd::SimdInst::SimdShiftImm { .. }
            | crate::isa::simd::SimdInst::SimdShuffleImm { .. }
            | crate::isa::simd::SimdInst::SimdBinImm { .. }
        ),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(crate::isa::simd::eval_simd_inst_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    use crate::isa::simd::SimdInst;
    match si {
        SimdInst::SimdBin { is_256, src2_is_mem: true, src2_mem, .. } => {
            let ea = spec_eval_addr_concrete(s, src2_mem, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, n));
        }
        SimdInst::SimdShuffleImm { is_256, src_is_mem: true, src_mem, .. } => {
            let ea = spec_eval_addr_concrete(s, src_mem, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, n));
        }
        SimdInst::SimdBinImm { op, is_256, src2_is_mem: true, src2_mem, .. } => {
            let ea = spec_eval_addr_concrete(s, src2_mem, fallthrough).unwrap();
            let n: nat = if matches!(op, crate::isa::simd::SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, n));
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_eval_simd_mem_perms(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s).is_some(),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    use crate::isa::simd::SimdInst;
    if matches!(si, SimdInst::SimdBin { .. } | SimdInst::SimdShiftImm { .. } | SimdInst::SimdShuffleImm { .. } | SimdInst::SimdBinImm { .. }) {
        lemma_eval_simd_mem_perms_alu(si, inst_len, ext, s);
        return;
    }
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_reg_concrete);
    reveal(crate::isa::simd::eval_simd_inst_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdquLoad { is_256, src, .. } | SimdInst::VmovdqaLoad { is_256, src, .. } => {
            let ea = spec_eval_addr_concrete(s, src, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, n));
            assert(forall|k: int| 0 <= k < n as int ==> #[trigger] s.mem_readable[(ea + k) as u64]);
        }
        SimdInst::VmovdquStore { is_256, dst, .. } | SimdInst::VmovdqaStore { is_256, dst, .. } => {
            let ea = spec_eval_addr_concrete(s, dst, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            assert(crate::isa::simd::spec_mem_bytes_writable(s.mem_writable, ea, n));
            assert(forall|k: int| 0 <= k < n as int ==> #[trigger] s.mem_writable[(ea + k) as u64]);
        }
        SimdInst::Vextracti128 { dst_is_mem: true, dst_mem, .. } => {
            let ea = spec_eval_addr_concrete(s, dst_mem, fallthrough).unwrap();
            assert(crate::isa::simd::spec_mem_bytes_writable(s.mem_writable, ea, 16));
            assert(forall|k: int| 0 <= k < 16int ==> #[trigger] s.mem_writable[(ea + k) as u64]);
        }
        SimdInst::Vbroadcasti128 { src, .. } => {
            let ea = spec_eval_addr_concrete(s, src, fallthrough).unwrap();
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, 16));
            assert(forall|k: int| 0 <= k < 16int ==> #[trigger] s.mem_readable[(ea + k) as u64]);
        }
        SimdInst::Vpbroadcast { elem, src_is_mem: true, src_mem, .. } => {
            reveal(spec_read_mem_concrete);
            let ea = spec_eval_addr_concrete(s, src_mem, fallthrough).unwrap();
            let w = crate::isa::simd::spec_elem_width(elem);
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, w.spec_bytes() as nat));
            assert(forall|k: int| 0 <= k < w.spec_bytes() as int ==> #[trigger] s.mem_readable[(ea + k) as u64]);
        }
        SimdInst::VmovdToXmm { src: RegOrMem::Mem(addr), .. } => {
            reveal(spec_read_mem_concrete);
            let ea = spec_eval_addr_concrete(s, addr, fallthrough).unwrap();
            assert(forall|k: int| 0 <= k < 4int ==> #[trigger] s.mem_readable[(ea + k) as u64]);
        }
        SimdInst::VmovqToXmm { src: RegOrMem::Mem(addr), .. } => {
            reveal(spec_read_mem_concrete);
            let ea = spec_eval_addr_concrete(s, addr, fallthrough).unwrap();
            assert(forall|k: int| 0 <= k < 8int ==> #[trigger] s.mem_readable[(ea + k) as u64]);
        }
        SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(addr), .. } => {
            reveal(spec_write_mem_concrete);
            let ea = spec_eval_addr_concrete(s, addr, fallthrough).unwrap();
            assert(forall|k: int| 0 <= k < 4int ==> #[trigger] s.mem_writable[(ea + k) as u64]);
        }
        SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(addr), .. } => {
            reveal(spec_write_mem_concrete);
            let ea = spec_eval_addr_concrete(s, addr, fallthrough).unwrap();
            assert(forall|k: int| 0 <= k < 8int ==> #[trigger] s.mem_writable[(ea + k) as u64]);
        }
        SimdInst::SimdBin { is_256, src2_is_mem: true, src2_mem, .. } => {
            let ea = spec_eval_addr_concrete(s, src2_mem, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, n));
        }
        SimdInst::SimdShuffleImm { is_256, src_is_mem: true, src_mem, .. } => {
            let ea = spec_eval_addr_concrete(s, src_mem, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, n));
        }
        SimdInst::SimdBinImm { op, is_256, src2_is_mem: true, src2_mem, .. } => {
            let ea = spec_eval_addr_concrete(s, src2_mem, fallthrough).unwrap();
            let n: nat = if matches!(op, crate::isa::simd::SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
            assert(crate::isa::simd::spec_mem_bytes_readable(s.mem_readable, ea, n));
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_eval_inst_ext_mem_perms(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            s_next.mem_readable == s.mem_readable
                && s_next.mem_writable == s.mem_writable
                && s_next.mem_sink == s.mem_sink
                && s_next.mem_dma == s.mem_dma
                && s_next.irq_handler_rip == s.irq_handler_rip
                && (s.regs.len() == 128 ==> s_next.regs.len() == 128)
                && obs.rip == s.rip
                && obs.next_rip == s_next.rip
                && (match obs.mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_readable[(addr + k) as u64]),
                })
                && (match obs.mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s.mem_writable[(addr + k) as u64]),
                })
        }),
{
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. }
        | X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }
        | X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => {
            lemma_eval_mov_alu_mem_perms(inst, inst_len, ext, s);
        }
        X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            lemma_eval_shift_mem_perms(inst, inst_len, ext, s);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. }
        | X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            lemma_eval_mul_misc_mem_perms(inst, inst_len, ext, s);
        }
        X86Inst::Mulx { width, src, .. }
        | X86Inst::Adcx { width, src, .. }
        | X86Inst::Adox { width, src, .. } => {
            reveal(eval_inst_ext_spec);
            reveal(eval_inst_raw_spec);
            reveal(eval_bmi2_adx_spec);
            reveal(spec_resolve_rm_concrete);
            reveal(spec_read_loc_concrete);
            reveal(spec_read_mem_concrete);
            reveal(spec_write_reg_concrete);
            let fallthrough = s.rip.wrapping_add(inst_len);
            if let RegOrMem::Mem(addr) = src {
                let ea = spec_eval_addr_concrete(s, addr, fallthrough).unwrap();
                assert(spec_mem_range_ok(s.mem_readable, ea, width));
                assert(forall|k: int| 0 <= k < width.spec_bytes() as int ==> #[trigger] s.mem_readable[(ea + k) as u64]);
            }
        }
        X86Inst::Simd(si) => {
            lemma_eval_simd_mem_perms(si, inst_len, ext, s);
        }
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. }
        | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }
        | X86Inst::Cpuid | X86Inst::Rdtsc
        | X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            lemma_eval_ext_rmw_mem_perms(inst, inst_len, ext, s);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
        | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            lemma_eval_stack_rep_mem_perms(inst, inst_len, ext, s);
        }
        X86Inst::Hlt | X86Inst::Iretq => {
            lemma_eval_hlt_iret_mem_perms(inst, inst_len, ext, s);
        }
        X86Inst::Ud2 => {
            reveal(eval_inst_ext_spec);
            reveal(eval_inst_raw_spec);
        }
    }
}

/// Multi-step version: any non-faulting `spec_exec_concrete_steps` preserves `mem_readable`/`mem_writable`
/// and satisfies Clause (1) of Theorem M2 at every step `0 <= t < tr.obs.len()`.
pub proof fn lemma_exec_steps_mem_perms(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    steps: nat,
)
    requires
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, steps).is_some(),
    ensures
        ({
            let tr = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, steps).unwrap();
            tr.obs.len() == steps
                && tr.final_state.mem_readable == s0.mem_readable
                && tr.final_state.mem_writable == s0.mem_writable
                && tr.final_state.mem_sink == s0.mem_sink
                && tr.final_state.mem_dma == s0.mem_dma
                && tr.final_state.irq_handler_rip == s0.irq_handler_rip
                && (s0.regs.len() == 128 ==> tr.final_state.regs.len() == 128)
                && (forall|t: int| 0 <= t < tr.obs.len() ==> (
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
                ))
        }),
    decreases steps,
{
    if steps > 0 {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s0, ext.dma_writes);
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_dma.rip).unwrap();
        lemma_eval_inst_ext_mem_perms(inst, inst_len, ext, s_dma);
        let (s1, _o_head) = eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap();
        lemma_exec_steps_mem_perms(code, code_base, rps, rest_tape, s1, (steps - 1) as nat);
    }
}

/// Decomposes the final step (`t -> t + 1`) of `spec_exec_concrete_steps` into `tr_t` plus one step.
pub(crate) proof fn lemma_exec_steps_snoc(
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    ext_tape: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    t: nat,
)
    requires
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, t + 1).is_some(),
    ensures
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, t).is_some(),
        ({
            let tr_t = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, t).unwrap();
            let tr_next = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, t + 1).unwrap();
            let ext = spec_ext_head(spec_ext_drop(ext_tape, t));
            let s_dma = spec_apply_dma(tr_t.final_state, ext.dma_writes);
            tr_t.obs.len() == t
                && tr_next.obs.len() == t + 1
                && tr_next.obs.subrange(0, t as int) == tr_t.obs
                && spec_fetch_decode(code, code_base, tr_t.final_state.rip).is_some()
                && ({
                    let (inst, inst_len) = spec_fetch_decode(code, code_base, tr_t.final_state.rip).unwrap();
                    eval_inst_ext_spec(inst, inst_len, ext, s_dma).is_some()
                        && eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap().0 == tr_next.final_state
                        && tr_next.obs[t as int].rip == tr_t.final_state.rip
                        && tr_next.obs[t as int].next_rip == tr_next.final_state.rip
                })
        }),
    decreases t,
{
    let ext0 = spec_ext_head(ext_tape);
    let rest_tape = spec_ext_tail(ext_tape);
    let s_dma0 = spec_apply_dma(s0, ext0.dma_writes);
    let (inst0, len0) = spec_fetch_decode(code, code_base, s_dma0.rip).unwrap();
    lemma_eval_inst_ext_mem_perms(inst0, len0, ext0, s_dma0);
    let (s1, _o0) = eval_inst_ext_spec(inst0, len0, ext0, s_dma0).unwrap();
    if t == 0 {
        let tr_0 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, 0).unwrap();
        let tr_1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, 1).unwrap();
        assert(tr_1.obs.subrange(0, 0) =~= tr_0.obs);
    } else {
        let tm1: nat = (t - 1) as nat;
        lemma_exec_steps_snoc(code, code_base, rps, rest_tape, s1, tm1);
        lemma_ext_drop_add(ext_tape, 1, tm1);
        assert(spec_ext_drop(ext_tape, 1) =~= rest_tape);
        assert(spec_ext_drop(ext_tape, t) =~= spec_ext_drop(rest_tape, tm1));
        let tr_t = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, t).unwrap();
        let tr_next = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s0, t + 1).unwrap();
        let tr_r_tm1 = spec_exec_concrete_steps(code, code_base, rps, rest_tape, s1, tm1).unwrap();
        let tr_r_t = spec_exec_concrete_steps(code, code_base, rps, rest_tape, s1, t).unwrap();
        assert(tr_next.obs.subrange(0, t as int) =~= tr_t.obs);
        assert(tr_next.obs[t as int] == tr_r_t.obs[tm1 as int]);
    }
}

/// Concrete `HLT` instruction preserves `stack_floor + 9 <= rsp <= stack_top` whenever
/// `stack_floor + 64 <= old_rsp <= stack_top` (accounting for 16-byte stack alignment + 40-byte
/// x86-64 hardware interrupt frame).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_hlt_step_rsp_bound(
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    stack_top: u64,
)
    requires
        stack_top >= 512u64 * 1024u64,
        s.regs.len() == 128,
        eval_inst_ext_spec(X86Inst::Hlt, inst_len, ext, s).is_some(),
        spec_m2_non_isr_stack_floor(stack_top) <= spec_read_reg_concrete(s.regs, 4u8, Width::W64, true),
        spec_read_reg_concrete(s.regs, 4u8, Width::W64, true) <= stack_top,
    ensures
        ({
            let (s_next, _obs) = eval_inst_ext_spec(X86Inst::Hlt, inst_len, ext, s).unwrap();
            let rsp_next = spec_read_reg_concrete(s_next.regs, 4u8, Width::W64, true);
            add(spec_m2_stack_floor(stack_top), 9u64) <= rsp_next && rsp_next <= stack_top
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_hlt_iret_spec);
    reveal(spec_read_reg_concrete);
    reveal(spec_write_reg_concrete);
    let old_rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
    let floor = spec_m2_stack_floor(stack_top);
    let non_isr_floor = spec_m2_non_isr_stack_floor(stack_top);
    assert(non_isr_floor == floor + 64);
    if ext.irq_deliver && s.if_flag {
        let aligned: u64 = old_rsp & !0xfu64;
        assert(old_rsp - 15 <= aligned && aligned <= old_rsp) by (bit_vector)
            requires
                aligned == (old_rsp & !0xfu64),
                old_rsp >= 64u64;
        let frame_rsp: u64 = (aligned - 40u64) as u64;
        assert(floor + 9 <= frame_rsp && frame_rsp <= stack_top);
        let (s_next, _obs) = eval_inst_ext_spec(X86Inst::Hlt, inst_len, ext, s).unwrap();
        let b0 = #[verifier::truncate] ((frame_rsp & 0xffu64) as u8);
        let b1 = #[verifier::truncate] (((frame_rsp >> 8u64) & 0xffu64) as u8);
        let b2 = #[verifier::truncate] (((frame_rsp >> 16u64) & 0xffu64) as u8);
        let b3 = #[verifier::truncate] (((frame_rsp >> 24u64) & 0xffu64) as u8);
        let b4 = #[verifier::truncate] (((frame_rsp >> 32u64) & 0xffu64) as u8);
        let b5 = #[verifier::truncate] (((frame_rsp >> 40u64) & 0xffu64) as u8);
        let b6 = #[verifier::truncate] (((frame_rsp >> 48u64) & 0xffu64) as u8);
        let b7 = #[verifier::truncate] (((frame_rsp >> 56u64) & 0xffu64) as u8);
        assert(s_next.regs[32] == b0 && s_next.regs[33] == b1 && s_next.regs[34] == b2 && s_next.regs[35] == b3
            && s_next.regs[36] == b4 && s_next.regs[37] == b5 && s_next.regs[38] == b6 && s_next.regs[39] == b7);
        let rsp_next = spec_read_reg_concrete(s_next.regs, 4u8, Width::W64, true);
        assert(rsp_next == frame_rsp) by (bit_vector)
            requires
                b0 == (frame_rsp & 0xffu64) as u8,
                b1 == ((frame_rsp >> 8u64) & 0xffu64) as u8,
                b2 == ((frame_rsp >> 16u64) & 0xffu64) as u8,
                b3 == ((frame_rsp >> 24u64) & 0xffu64) as u8,
                b4 == ((frame_rsp >> 32u64) & 0xffu64) as u8,
                b5 == ((frame_rsp >> 40u64) & 0xffu64) as u8,
                b6 == ((frame_rsp >> 48u64) & 0xffu64) as u8,
                b7 == ((frame_rsp >> 56u64) & 0xffu64) as u8,
                rsp_next
                    == (b0 as u64)
                    | ((b1 as u64) << 8u64)
                    | ((b2 as u64) << 16u64)
                    | ((b3 as u64) << 24u64)
                    | ((b4 as u64) << 32u64)
                    | ((b5 as u64) << 40u64)
                    | ((b6 as u64) << 48u64)
                    | ((b7 as u64) << 56u64);
    }
}

/// When `rps` is empty (M1/M2), concrete execution produces zero released values.
pub proof fn lemma_exec_steps_empty_rps_no_releases(
    code: Seq<u8>,
    code_base: u64,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
    steps: nat,
)
    requires
        spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, steps).is_some(),
    ensures
        spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, steps).unwrap().released
            == Seq::<ReleasedValue>::empty(),
    decreases steps,
{
    if steps > 0 {
        let ext = spec_ext_head(ext_tape);
        let rest_tape = spec_ext_tail(ext_tape);
        let s_dma = spec_apply_dma(s, ext.dma_writes);
        let (inst, inst_len) = spec_fetch_decode(code, code_base, s_dma.rip).unwrap();
        let (s_next, _obs) = eval_inst_ext_spec(inst, inst_len, ext, s_dma).unwrap();
        lemma_exec_steps_empty_rps_no_releases(code, code_base, rest_tape, s_next, (steps - 1) as nat);
        assert(spec_collect_releases_at_rip(Seq::empty(), s_dma) == Some(Seq::<ReleasedValue>::empty()));
        assert(Seq::<ReleasedValue>::empty().add(Seq::<ReleasedValue>::empty()) =~= Seq::<ReleasedValue>::empty());
    }
}

} // verus!
