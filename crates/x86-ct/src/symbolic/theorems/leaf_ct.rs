//! Milestone M1: Thin `check_m1_cert_bundle` wrapper and frozen theorem
//! `lemma_m1_cert_noninterference_all_public_inputs` (`docs/design.md` §6.2).

use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::block::*;
use crate::symbolic::bundle::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::exec::*;
use vstd::prelude::*;

verus! {

/// Pure bundle validity specification established by `check_m1_cert_bundle`.
pub open spec fn spec_m1_bundle_valid(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    sentinel_rip: u64,
) -> bool {
    spec_symbolic_bundle_valid(
        bundle, None, Seq::empty(), code, code_base, rdata, rdata_base, sentinel_rip, SymbolicPolicy::M1,
    )
}

/// Top-level Verus-verified constant-time certificate bundle checker (`0` preconditions!).
pub fn check_m1_cert_bundle(
    bundle: &CertBundle<'_>,
    code: &[u8],
    code_base: u64,
    rdata: &[u8],
    rdata_base: u64,
    sentinel_rip: u64,
) -> (ok: bool)
    ensures
        ok ==> spec_m1_bundle_valid(*bundle, code@, code_base, rdata@, rdata_base, sentinel_rip),
{
    let empty_rps: &[ReleasePointSpec] = &[];
    proof { assert(empty_rps@ =~= Seq::<ReleasePointSpec>::empty()); }
    check_symbolic_bundle(bundle, None, empty_rps, code, code_base, rdata, rdata_base, sentinel_rip, SymbolicPolicy::M1)
}

/// **Milestone M1 Whole-Function Inductive Constant-Time Non-Interference Theorem:**
pub proof fn lemma_m1_cert_noninterference_all_public_inputs(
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
        spec_m1_bundle_valid(bundle, code, code_base, rdata, rdata_base, sentinel_rip),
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
    lemma_m1_via_symbolic_sim(bundle, code, code_base, rdata, rdata_base, sentinel_rip, env, param_env1, param_env2, ext_tape, s1, s2, fuel);
}

} // verus!
